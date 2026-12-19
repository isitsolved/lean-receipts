import D2Average104
import D2Gram104

/-! Ward off layers with a single rich near-four partner.
The Gram certificate uses only the bounded candidate neighbors. -/
namespace Erdos104C4.FourEdge
open UnitCircleNetwork Erdos104.OrderDet Finset UnitCircleNetwork.Chords
noncomputable section
open scoped Classical

variable {K F Y : Type} [Field K] [Field F] [CharZero F]
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {L : Finset I} {w : I → ℝ}
    {n p : ℕ} {T : Finset Y} {e : Y → Pt F} {a : ℝ}

def valid3 (e : Y → Pt F) (u : Y × Y × Y) :=
  gram (e u.1) (e u.2.1) (e u.2.2) ≠ 0

theorem batchCount (h : Erdos104D1.Clear T e 6 p n) (hp : 0<p) (le : (n:ℝ) ≤ p*a)
    (sep : ∀ x y, x ≠ y → Triad.disc (e x) (e y) ≠ 0)
    (A : Finset Y) (sub : A ⊆ T) (ha : 1 ≤ a) (sz : 2*a ≤ A.card) :
    a^3 ≤ (((triples A).filter (valid3 e)).card : ℝ) := by
  have nn : 0 ≤ a := by linarith
  have one (x y : Y) (ne : x ≠ y) :
      a ≤ ((A.filter (fun z => gram (e x) (e y) (e z) ≠ 0)).card : ℝ) := by
    let test (z : Y) := gram (e x) (e y) (e z) = 0
    have c := h _ (gramPlane (e x) (e y)) (witness (sep x y ne))
    have r : p * (A.filter test).card ≤ n :=
      le_trans (Nat.mul_le_mul_left p (card_le_card (filter_subset_filter test sub))) c
    have b : ((A.filter test).card : ℝ) ≤ a :=
      le_of_mul_le_mul_left ((show (p:ℝ)*(A.filter test).card ≤ n by exact_mod_cast r).trans le)
        (show 0 < (p:ℝ) by exact_mod_cast hp)
    have sum : ((A.filter test).card : ℝ) + (A.filter (fun z => ¬ test z)).card = A.card :=
      by exact_mod_cast card_filter_add_card_filter_not (s:=A) test
    change a ≤ ((A.filter (fun z => ¬test z)).card : ℝ)
    linarith
  have two (x : Y) (hx : x∈A) :
      a^2 ≤ ∑ y∈A, ∑ z∈A, (if valid3 e (x,y,z) then (1:ℝ) else 0) := by
    have len : a ≤ ((A.erase x).card:ℝ) := by
      have eq : ((A.erase x).card:ℝ)+1 = A.card := by exact_mod_cast card_erase_add_one hx
      linarith
    calc
      a^2 ≤ (A.erase x).card*a := by rw [pow_two];exact mul_le_mul_of_nonneg_right len nn
      _ = ∑ _y∈A.erase x, a := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ y∈A.erase x, ∑ z∈A, (if valid3 e (x,y,z) then (1:ℝ) else 0) := by
        apply sum_le_sum
        intro y hy
        rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
        refine (one x y (Ne.symm (mem_erase.mp hy).1)).trans (Nat.cast_le.mpr (card_le_card ?_))
        intro z hz
        have enter (P : Y → Prop) (hP : z ∈ A ∧ P z) : z ∈ A.filter P := mem_filter.mpr hP
        exact enter (fun u => valid3 e (x, y, u)) (mem_filter.mp hz)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun _ _ _ => sum_nonneg (fun _ _ => by split <;> norm_num))
  calc
    _ ≤ A.card*a^2 := by
      rw [show a^3=a*a^2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = ∑ _x∈A, a^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (sum_le_sum two).trans_eq (by simp only [←sum_boole,triples,sum_product])

variable {x : Y → Pt K} {D : ℝ}

def full (s : Steps L w S 0) (v : P → LocalOrder K) (x : Y → Pt K)
    (T : Finset Y) (a : ℝ) (i : I) :=
  ∃ (c : Pt K) (A : Finset Y), A ⊆ T ∧ 2*a ≤ A.card ∧
    ∀ y∈A, fine (stage s v i).filter (-(th s i)) (x y) ∧
      (stage s v i).filter.high (2*s.h i) (Triad.disc (x y) c-4)

theorem thick (s : Steps L w S 0) (pr : productBound S v)
    (hp : ∀ i∈L, 0 < s.h i) (hd : 0≤D)
    (bound : T.card ≤ n) (h : Erdos104D1.Clear T e 6 p n)
    (pp : 0<p) (le : (n:ℝ) ≤ p*a) (ha : 1 ≤ a)
    (sep : ∀ x y, x ≠ y → Triad.disc (e x) (e y) ≠ 0)
    (ev : K →+* F) (link : ∀ y, (ev (x y).1,ev (x y).2) = e y)
    (fee : ∀ y, cap S v D (x y)) :
    mass L w (full s v x T a) ≤ 72*((n:ℝ)/a)^3 * D := by
  let bank := (triples T).filter (valid3 e)
  let hits (i) (u : Y × Y × Y) :=
    (stage s v i).filter.high (s.h i) (gram (x u.1) (x u.2.1) (x u.2.2))
  have paid (u) (hu : u∈bank) : mass L w (fun i => hits i u) ≤ 72*D := by
    have nz : gram (x u.1) (x u.2.1) (x u.2.2) ≠ 0 := by
      intro g
      have f := congrArg ev g
      rw [gram_map,link,link,link,map_zero] at f
      exact (mem_filter.mp hu).2 f
    simpa only [one_mul] using Toll.price pr s (fun i => hits i u)
      (gramCost (fee _) (fee _) (fee _)) nz zero_le_one
      (fun i _ hi => by rw [one_mul];exact hi)
  have many (i) (hi : i∈L) (t : full s v x T a i) :
      a^3 ≤ ((bank.filter (hits i)).card:ℝ) := by
    obtain ⟨c,A,sub,sz,f⟩ := t
    refine (batchCount h pp le sep A sub ha sz).trans (Nat.cast_le.mpr (card_le_card ?_))
    rintro ⟨y,z,r⟩ b
    obtain ⟨g,l⟩ := mem_filter.mp b
    obtain ⟨cy,cz,cr⟩ := mem_triples.mp g
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_triples.mpr ⟨sub cy,sub cz,sub cr⟩,l⟩,?_⟩
    have d : 1000 * th s i = s.h i := by unfold th; ring
    have p := gramHigh (c:=c) (t:=th s i) (div_pos (hp _ hi) (by norm_num))
      (f _ cy).1 (f _ cz).1 (f _ cr).1 (by rw [d]; exact (f _ cy).2)
      (by rw [d]; exact (f _ cz).2) (by rw [d]; exact (f _ cr).2)
    rw [d] at p
    exact p
  have bnd : bank.card ≤ n^3 :=
    (card_filter_le _ _).trans ((triples_card T).le.trans (Nat.pow_le_pow_left bound _))
  have pa : 0 < a := by linarith
  refine le_of_mul_le_mul_left ?_ (show 0 < a^3 by positivity)
  refine (weighted s.pos bank hits _ paid many).trans ?_
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bnd)
    (show (0:ℝ) ≤ 72*D by positivity)).trans_eq ?_
  push_cast
  field_simp

end
end Erdos104C4.FourEdge
