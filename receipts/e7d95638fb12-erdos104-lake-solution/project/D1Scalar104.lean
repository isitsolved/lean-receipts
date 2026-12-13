import D1Top104
import B2Finish104

namespace Erdos104D1
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open Finset
noncomputable section
open scoped Classical

variable {K F X Y : Type} [Field K] [Field F]
    {b d n r : ℕ} {ι : Type} {V : Finset Y} {a : Y → Jet K}
    {ev : K →+* F} {z : Y → Pt F}

def Clear (V : Finset Y) (z : Y → Pt F) (d r n : ℕ) :=
  ∀ f : Pt F → F, Plane d f → (∃ p, f p ≠ 0) →
    r * (V.filter fun y => f (z y)=0).card ≤ n

theorem Clear.down {D R : ℕ} (h : Clear V z D R n) (a : d ≤ D) (b : r ≤ R) :
    Clear V z d r n :=
  fun _ g w => (Nat.mul_le_mul_right _ b).trans (h _ (upPlane g a) w)

theorem Clear.swap (h : Clear V z d r n) : Clear V (fun y => (z y).swap) d r n := by
  intro f p w
  have t : Plane d (fun x => f x.swap) := by
    clear h w
    induction p with
    | const x => exact .const _
    | x => exact .y
    | y => exact .x
    | add _ _ p q => exact p.add q
    | mul _ _ p q => exact p.mul q
    | step _ p => exact p.step
  obtain ⟨x,y⟩ := w
  exact h _ t ⟨x.swap,y⟩

theorem planeSum (A : Finset ι) (f : ι → Pt F → F)
    (planes : ∀ i ∈ A, Plane d (f i)) : Plane d (fun p => ∑ i ∈ A, f i p) := by
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty]; exact upPlane (.const _) (Nat.zero_le _)
  | @insert i A hi ih =>
    simp only [sum_insert hi]
    exact (planes i (by simp)).add (ih (fun j hj => planes j (mem_insert_of_mem hj)))

theorem planePow {f : Pt F → F} (h : Plane 1 f) (k : ℕ) :
    Plane k (fun p => f p ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact .const _
  | succ k ih => simp only [pow_succ]; exact ih.mul h

theorem facePlane (c : Label b b → F) (s : ℕ) (q x y : F) :
    Plane (2*b) (fun p => face c s q (p.1+x) (p.2+y)) := by
  unfold face
  apply planeSum
  intro i _
  refine upPlane ((((Plane.const _).mul (planePow ((Plane.x).add (Plane.const x).step) _)).mul
    (planePow ((Plane.y).add (Plane.const y).step) _)).mul (Plane.const _)) ?_
  omega

def points (ev : K →+* F) (a : Y → Jet K) := fun y => (ev (a y).1.1,ev (a y).1.2)

theorem clearLive [CharZero K] [Infinite K] {c : Label b b → K} (nc : c ≠ 0)
    (ok : Clear V (points ev a) (2*b) r n) :
    r * (V.filter (fun y => ¬Live c (a y))).card ≤ n := by
  obtain ⟨s,x,y,q,⟨u,t,m⟩,g⟩ := obstruct nc
  let f : Pt F → F := fun p => face (fun j => ev (c j)) s (ev q) (p.1+ev x) (p.2+ev y)
  have tf (z w) : f (ev z,ev w) = ev (face c s q (z+x) (w+y)) := by
    simp only [f,face,map_sum,map_mul,map_add,map_pow]
  have small := ok f (facePlane _ _ _ _ _) ⟨(ev u,ev t), by
    rw [tf];exact (map_ne_zero ev).mpr m⟩
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans small
  intro j hj
  obtain ⟨a₀,hj⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨a₀,by rw [points,tf,g _ hj,map_zero]⟩

theorem fixedPlane (c : Label d 1 → F) (t : F) :
    Plane (2*d) (fun p => law c (p,(t,1))) := by
  unfold law
  apply planeSum
  intro i _
  simp only [mono4]
  refine upPlane ((Plane.const _).mul ((((planePow Plane.x _).mul (planePow Plane.y _)).mul
    (Plane.const _)).mul (Plane.const _))) ?_
  omega

theorem speedPlane (c : Label d 1 → F) (p : Pt F) :
    Plane (2*d) (fun t => law c (p,(t.2,1))) := by
  unfold law
  apply planeSum
  intro i _
  simp only [mono4]
  refine upPlane ((Plane.const _).mul (((Plane.const _).mul (planePow Plane.y _)).mul (Plane.const _))) ?_
  omega

def encode (ev : K →+* F) (c : Label d 1 → K) : Velocity.Scalar F (2*d) where
  ev p t := law (fun i => ev (c i)) (p,(t,1))
  plane t := fixedPlane _ t
  vertical p := (speedPlane _ p).vertical 0

theorem encoded (ev : K →+* F) (c : Label d 1 → K) (a : Jet K) :
    (encode ev c).ev (ev a.1.1,ev a.1.2) (ev a.2.1) = ev (law c a) := by
  simp only [encode,law,map_sum,map_mul,map_pow,mono4,Fin.val_eq_zero,pow_zero,map_one]

theorem enc_good [Infinite K] {c : Label d 1 → K} (nz : c ≠ 0)
    (ok : Clear V (points ev a) (2*d) r n) :
    r * (V.filter fun y => ¬ ∃ t, (encode ev c).ev (points ev a y) t ≠ 0).card ≤ n := by
  obtain ⟨x,h⟩ := diverse nz
  have small := ok _ ((encode ev c).plane (ev x.2.1)) ⟨(ev x.1.1,ev x.1.2),by
    rw [encoded];exact (map_ne_zero ev).mpr h⟩
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans small
  intro i hi
  obtain ⟨l,t⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨l,Classical.byContradiction fun e => t ⟨_,e⟩⟩

end
end Erdos104D1
#print axioms Erdos104D1.clearLive
#print axioms Erdos104D1.enc_good
