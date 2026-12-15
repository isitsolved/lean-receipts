import Real
namespace LF
open Classical
noncomputable section
def more (k j : Nat) : Rat := if k < j then 1 else 0
def tally (z : Rat) (l : List W) (w : Mark → W → Rat) (r : W → Nat) : Table where
  q f k := total l (fun a => w f a * flag (k+1) (r a))
  v f i := z * total l (fun a => w f a * more i (r a))

theorem tally_rows {z : Rat} {l : List W} {w : Mark → W → Rat} {r : W → Nat}
    {k : Nat} (h : ∀ a ∈ l, r a ≤ k) : Rows z k (tally z l w r) := by
  constructor
  · intro f i
    simp only [tally,← Rat.mul_add,← total_add]
    congr 1; apply total_congr
    intro a _
    unfold more flag
    split <;> split <;> split <;> first | omega | grind
  · intro f i e
    simp only [tally]
    rw [← Rat.mul_zero z,← total_zero l]
    congr 1; apply total_congr
    intro a ha
    rw [more,if_neg (Nat.not_lt.mpr (Nat.le_trans (h a ha) e)),Rat.mul_zero]

theorem rmin_le (w : W) : rmin w ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih => rw [rmin,List.length_cons]; split <;> omega

variable (v : Params) {s : W} {m n : Nat}
def pt (s : W) := tally v.z (pool s) (fun f => wt v.t v.z v.x f v.c 0) rmin
theorem pt_rows (hs : good s) : Rows v.z s.length (pt v s) := by
  apply tally_rows
  intro a ha
  rw [← ((pool_mem hs).mp ha).length_eq]
  exact rmin_le a

theorem pt_eq (hs : good s) (hm : small m s) (pm : 0 < m) :
    pt v (m::s) = tab (mainHead v) (tails v) m s := by
  have q (f : Mark) (k : Nat) :
      (pt v (m::s)).q f k = (tab (mainHead v) (tails v) m s).q f k := by
    exact (real_cut v v.x f hs hm pm k).trans
      (put_formula (mainHead v) v.cfg f m ((tails v).R k) s).symm
  have r := pt_rows v (show good (m::s) from List.pairwise_cons.mpr ⟨hm,hs⟩)
  have a (f : Mark) (i : Nat) :
      (pt v (m::s)).v f i = (tab (mainHead v) (tails v) m s).v f i := by
    induction i with
    | zero =>
      change v.z * total (pool (m::s)) _ = v.z * whole v.t v.z v.x f v.c 0 (m::s)
      congr 1; apply total_congr
      intro w _
      by_cases hw : w = []
      · simp [hw,Rat.zero_mul]
      · simp only [more,if_pos (rmin_pos hw)]
    | succ i ih =>
      have h := r.1 f i
      rw [ih,q] at h
      have j := tab_row (mainHead v) (tails v) hs hm pm rfl f i
      change _ = v.z * _ + _ at j
      grind only
  exact (by
    have e := funext (fun f => funext (q f))
    have d := funext (fun f => funext (a f))
    have ext (P Q : Table) (u : P.q = Q.q) (v : P.v = Q.v) : P = Q := by
      cases P; cases Q; simp_all
    exact ext _ _ e d)

theorem pt_step (hs : good s) (hn : small n s) (hm : small m (n::s)) (pm : 0 < m) :
    Step v.x v.z (gate v.c n v.t) m n (pt v (n::s)) (pt v (m::n::s)) := by
  have pn := Nat.lt_trans pm (hm n List.mem_cons_self)
  rw [pt_eq v hs hn pn,pt_eq v (List.pairwise_cons.mpr ⟨hn,hs⟩) hm pm]
  exact tab_step (mainHead v) (tails v) hs hn pn rfl m
end
end LF
