import Count
namespace Cho
variable {n k : Nat}
-- Single-decoration polynomials, with ranks retained.
def rankSums : List Site → List Nat
 | [] => [0]
 | (h,_)::l => (List.range (h+1)).flatMap fun i => (rankSums l).map (i+·)
theorem zero_rank (l : List Site) : 0 ∈ rankSums l := by
  induction l with
  | nil => simp [rankSums]
  | cons x l ih =>
    cases x
    exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨0,ih,rfl⟩⟩
def single (l : List Site) (f : Site → Nat) (w : Nat) :=
  ((rankSums l).map fun i => if i≤w then (l.map f).count (w-i) else 0).sum
theorem cancel_ranks (l : List Site) (f g : Site → Nat)
    (a : ∀ w, single l f w=single l g w) (w : Nat) :
    (l.map f).count w=(l.map g).count w := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    have e (r : List Nat) (u : 0∈r) :
        ((r.map fun i => if i≤w then (l.map f).count (w-i) else 0).sum =
         (r.map fun i => if i≤w then (l.map g).count (w-i) else 0).sum) →
        (l.map f).count w=(l.map g).count w := by
      suffices cmp : ∀ r : List Nat,
          (r.map fun i => if i≤w then (l.map f).count (w-i) else 0).sum +
            r.count 0 * (l.map g).count w =
          (r.map fun i => if i≤w then (l.map g).count (w-i) else 0).sum +
            r.count 0 * (l.map f).count w by
        intro h
        have v := cmp r
        rw [h] at v
        exact (Nat.eq_of_mul_eq_mul_left (List.count_pos_iff.mpr u) (Nat.add_left_cancel v)).symm
      intro t
      induction t with
      | nil => simp
      | cons i t h =>
        cases i with
        | zero => simp [Nat.add_mul]; omega
        | succ i =>
          simp
          by_cases b : i+1≤w
          · rw [if_pos b,if_pos b,ih _ (by omega)]; omega
          · rw [if_neg b,if_neg b]; omega
    exact e _ (zero_rank l) (a w)

def Aexp (x : Site) := x.1
def Cexp (x : Site) := 2*x.2
theorem fixed_criterion (p : H n k) :
    (∀ w, single (sites p 0) Aexp w=single (sites p 0) Cexp w) ↔
    (downs p≤1 ∧ ∀ x ∈ sites p 0, x.1=2*x.2) := by
  constructor
  · intro h
    apply rigid
    intro j
    have e := cancel_ranks _ _ _ h j
    have u : j ∈ (sites p 0).map Aexp ↔ j ∈ (sites p 0).map Cexp := by
      rw [← List.count_pos_iff,e,List.count_pos_iff]
    simpa [Aexp,Cexp] using u
  · rintro ⟨_,h⟩ w
    have e : (sites p 0).map Aexp=(sites p 0).map Cexp := List.map_congr_left h
    simp [single,e]

-- Two palettes. Read their colors in the order of the marked closings.
structure Colored (α β : Type) (n k : Nat) where
  obj : Match n k
  ls : List α
  rs : List β
  left : ls.length=(score obj).a
  right : rs.length=(score obj).c
def colorSwap {α β} (x : Colored α β n k) : Colored β α n k :=
  ⟨S x.obj,x.rs,x.ls,by rw [symmetry]; exact x.right,by rw [symmetry]; exact x.left⟩
theorem colors {α β} (x : Colored α β n k) :
    colorSwap (colorSwap x)=x ∧ (score (colorSwap x).obj).w=(score x.obj).w ∧
    (colorSwap x).ls=x.rs ∧ (colorSwap x).rs=x.ls := by
  constructor
  · cases x; simp [colorSwap]
  · exact ⟨by simp [colorSwap,symmetry,W.sw],rfl,rfl⟩
end Cho
