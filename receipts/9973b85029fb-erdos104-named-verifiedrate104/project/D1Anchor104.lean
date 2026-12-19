import D1Relation104

namespace Erdos104D1
open Erdos104.OrderDet Erdos104C4 Finset Matrix
noncomputable section
open scoped Classical
variable {K X Y : Type} [Field K] {P I : Type*} {S : Finset P}
    {v : P → LocalOrder K} {B D E T : ℝ} {L : Finset I} {w : I → ℝ}
    {J : Finset Idx} {b d e N : ℕ} {a : Y → Jet K} {c : Label b b → K}
    {R : I → X → Y → Prop} {u : X → Jet K}

theorem tagCost (de : e≤d) (amount : scale b d N * B ≤ E)
    {z : Jet K} (budget : Paid S v B z) :
    Priced S v E (mono4 z : Label d e → K) := by
  obtain ⟨g,q,m⟩ := budget
  refine ⟨_,(q.mul (scale_pos b d N).le).weaken amount,?_⟩
  intro p i
  have t : 4*(d:ℝ) ≤ scale b d N := by unfold scale;linarith
  exact (v p).filter.down (by linarith only [mul_le_mul_of_nonneg_right t (q.pos p)])
    (premium de (q.pos p) (m p) i)

def allRows (A : Finset Y) (f : ∀ y, y∈A → Bank S v E (a y) c d e N J)
    (i : A × J) : Label d e → K := (f i.1 i.1.property).rows i.2

theorem carried {A : Finset Y} (f : ∀ y, y∈A → Bank S v E (a y) c d e N J)
    (y : Y) (hy : y∈A) {x : Label d e → K} (h : carrier (f y hy).rows x) :
    carrier (allRows A f) x :=
  Submodule.span_mono (show Set.range (f y hy).rows ⊆ Set.range (allRows A f) from by
    rintro _ ⟨i,rfl⟩; exact ⟨(⟨y,hy⟩,i),rfl⟩) h

theorem heavy (pr : productBound S v) (s : Steps L w S T)
    (ord4 : ∀ p∈S, (v p).ord 4=0)
    (de : e ≤ d) (nz : 0<e) (ep : 0 ≤ E) (amount : scale b d N * B ≤ E)
    (A : Finset Y) (f : ∀ y, y∈A → Bank S v E (a y) c d e N J)
    (size : 2*(A.card * J.card) ≤ Fintype.card (Label d e))
    (paid : ∀ x, Paid S v B (u x))
    (good : ∀ i ∈ L, ∀ x y, ∀ hy:y∈A, R i x y →
      near (v (s.place i)) (s.h i / 100) (u x) (a y) ∧
      law c (u x) = 0 ∧ (f y hy).tax (s.place i) ≤ s.h i / 200) :
    ∃ z : Label d e → K, z ≠ 0 ∧ Priced S v (Fintype.card (Label d e)*E) z ∧
      ∀ x, 400*E < load L w R A x → law z (u x) = 0 := by
  let U (r : Label d e → K) := ∃ x, 400*E < load L w R A x ∧ mono4 (u x) = r
  have prices : ∀ r, U r → Priced S v E r := by
    rintro _ ⟨x,_,rfl⟩
    exact tagCost de amount (paid x)
  suffices killed : ∀ M : Matrix (Label d e) (Label d e) K, (∀ i, U (M i)) → M.det = 0 by
    obtain ⟨z,n,h,t⟩ := relation killed ep prices
    exact ⟨z,n,h,fun x l => t _ ⟨x,l,rfl⟩⟩
  have hsize : 2*Fintype.card (↥A × ↥J) ≤ Fintype.card (Label d e) := by
    simpa only [Fintype.card_prod,Fintype.card_coe] using size
  have pos : 0 < Fintype.card (Label d e) := by
    have dp := nz.trans_le de
    simp only [Label,Fintype.card_prod,Fintype.card_fin]
    positivity
  intro M hM
  refine impossibleSpan S v (allRows A f) pos hsize U ep ?_ ?_ ?_ M hM
  · intro Z F ok n
    apply pr _ n
    intro p hp
    have reg (i j) : (v p).filter.high 0 (F i j) := by
      by_cases eq : i∈Z
      · obtain ⟨⟨y,t⟩,g⟩ := ok.1 i eq
        rw [←g]
        let h := f y y.property
        change (v p).filter.high 0 (h.rows t j)
        simpa only [h.cheap.free p hp,neg_zero] using h.integral p t j
      obtain ⟨g,r,w⟩ := prices _ (ok.2 i eq)
      simpa [r.free p hp] using w p j
    simpa only [sum_const_zero] using det_fee (v p) F (fun _ => 0) reg
  · rintro ⟨y,i⟩
    let h := f y y.property
    refine ⟨fun p => -(h.tax p),?_,fun p _ j => h.integral p i j⟩
    rw [sum_neg_distrib]
    exact neg_le_neg h.cheap.cost
  rintro _ ⟨x,k,rfl⟩
  obtain ⟨g,q,m⟩ := paid x
  let T := hit R x A
  let u₀ p := s.localMass T p / 200 - scale b d N*g p
  refine ⟨u₀,?_,?_⟩
  · have kg : scale b d N * (∑ i ∈ S,g i) ≤ E :=
      (mul_le_mul_of_nonneg_left q.cost (scale_pos _ _ _).le).trans amount
    dsimp only [u₀]
    simp only [div_eq_mul_inv,sum_sub_distrib,←mul_sum,←sum_mul,s.split]
    change 400*E < mass L w T at k
    linarith
  intro p hp
  by_cases k : 0 < s.localMass T p
  · obtain ⟨i,hi,z,⟨y,hy,hy'⟩,r⟩ := s.find T hp k
    obtain ⟨l,qz,t⟩ := good i hi x y hy hy'
    rw [z] at l t
    have h : 0 < s.h i/100 := by linarith
    obtain ⟨a,g0,b0⟩ := (f y hy).localize p hp (ord4 p hp) (u x) _ _ h (q.pos p) (m p) l qz
    refine .inr ⟨a,carried f y hy g0,?_⟩
    intro j
    exact (v p).filter.down (by dsimp only [u₀];linarith only [r,t]) (b0 j)
  refine .inl fun j => (v p).filter.down ?_ (premium de (q.pos p) (m p) j)
  have l : 4*(d:ℝ) ≤ scale b d N := by unfold scale;linarith
  dsimp only [u₀]
  linarith only [k,mul_le_mul_of_nonneg_right l (q.pos p)]

end
end Erdos104D1
#print axioms Erdos104D1.heavy
