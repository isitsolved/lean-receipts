import Match
import Dom

/-! Interfaces between predicate cardinalities, edge lists and enumerated graphs.
    All witnesses are for the original `DMatch.Graph` type. -/
namespace DMatch.Sharp
open Classical Graph
noncomputable section
set_option autoImplicit false

variable {α : Type} {n : Nat}

/-- Every list matching induces a covered set of exactly twice its length. -/
theorem fromEdges (G : Graph α) {L : List (α × α)} (m : G.IsMatching L) :
    ∃ P, G.Covered P ∧ (∀ x, P x ↔ x ∈ ends L) ∧ G.c P = 2 * L.length := by
  induction L with
  | nil => exact ⟨noneV,.nil,by simp [noneV,ends],G.nilc⟩
  | cons e L ih =>
    rcases e with ⟨x,y⟩
    have xy : G.E x y := m.1 (x,y) (by simp)
    have nd : (x :: y :: ends L).Nodup := m.2
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons,not_or] at nd
    obtain ⟨P,hp,mem,ct⟩ := ih ⟨fun e he => m.1 e (List.mem_cons_of_mem _ he),nd.2.2⟩
    have nx : ¬P x := fun h => nd.1.2 ((mem x).mp h)
    have ny : ¬P y := fun h => nd.2.1 ((mem y).mp h)
    have dis : apart P (two x y) := by
      intro z hz h; rcases h with rfl|rfl; exact nx hz; exact ny hz
    refine ⟨_,.edge xy nx ny hp,?_,?_⟩
    · intro z; change (P z ∨ z=x ∨ z=y) ↔ z ∈ x::y::ends L
      rw [List.mem_cons,List.mem_cons,mem]; simp only [or_comm,or_left_comm,or_assoc]
    · rw [G.sep dis,G.twoc (G.ne xy),ct,List.length_cons]; omega

/-- A vertex cover K pays for one endpoint of every edge. -/
theorem coverBound (G : Graph α) {K : S α} (cover : ∀ x y, G.E x y → K x ∨ K y)
    {P : S α} (hp : G.Covered P) : G.c P ≤ 2 * G.c K := by
  suffices G.c P ≤ 2 * G.c (P ∩ₛ K) by
    exact Nat.le_trans this (Nat.mul_le_mul_left _ (G.mono fun _ h => h.2))
  induction hp with
  | nil => rw [G.nilc]; omega
  | @edge x y P xy nx ny _ ih =>
    have dis : apart P (two x y) := by
      intro z hz h; rcases h with rfl|rfl; exact nx hz; exact ny hz
    have inc : (P ∩ₛ K) ⊑ ((P ∪ₛ two x y) ∩ₛ K) := fun _ h => ⟨Or.inl h.1,h.2⟩
    rw [G.sep dis,G.twoc (G.ne xy)]
    rcases cover x y xy with a|a
    · have := G.up (x:=x) inc (fun u => nx u.1) ⟨Or.inr (Or.inl rfl),a⟩; omega
    · have := G.up (x:=y) inc (fun u => ny u.1) ⟨Or.inr (Or.inr rfl),a⟩; omega

/-- Count a set by any injection into the first k natural numbers. -/
theorem encodeBound (G : Graph α) (f : α → Nat) {P : S α} {k : Nat}
    (small : ∀ x, P x → f x < k)
    (inj : ∀ x y, P x → P y → f x = f y → x = y) : G.c P ≤ k := by
  induction k generalizing P with
  | zero => rw [G.zero (A:=P) (fun x px => Nat.not_lt_zero _ (small x px))]; omega
  | succ k ih =>
    by_cases e : ∃ z, P z ∧ f z = k
    · obtain ⟨z,pz,eq⟩ := e
      have ub := ih (P:=P ∖ₛ one z) (by
        intro x h
        have := small x h.1
        have : f x ≠ k := fun t => h.2 (inj x z h.1 pz (t.trans eq.symm))
        omega) (fun x y a b => inj x y a.1 b.1)
      have := G.drop pz; omega
    · have ub := ih (P:=P) (by
        intro x h; have := small x h; have : f x ≠ k := fun t => e ⟨x,h,t⟩; omega) inj
      omega

def multi (n : Nat) (color : Nat → Nat) : Graph (Fin n) where
  vs := List.finRange n
  uniq := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    rw [List.getElem_finRange,List.getElem_finRange] at eq
    have ij : i = j := congrArg Fin.val eq
    omega
  full := by
    intro x; apply List.mem_iff_getElem.mpr
    refine ⟨x.val,by simp,?_⟩
    rw [List.getElem_finRange]; rfl
  E x y := color x.val ≠ color y.val
  sym := fun {_ _} h => Ne.symm h
  irr := fun _ h => h rfl

theorem multiCount (n : Nat) (f : Nat → Nat) : (multi n f).c allV = n := by
  rw [Graph.cardall]; exact List.length_finRange

/-- The first d vertices have cardinality d (no implicit Fintype instance). -/
theorem initial (G : Graph (Fin n)) {d : Nat} (hd : d ≤ n)
    (size : G.c allV = n) : G.c (fun x => x.val < d) = d := by
  let K : S (Fin n) := fun x => x.val < d
  have a := encodeBound G Fin.val (P:=K) (k:=d) (fun _ h => h) (fun _ _ _ _ e => Fin.ext e)
  have b := encodeBound G (fun x => x.val - d) (P:=allV ∖ₛ K) (k:=n-d) (by
    intro x h; have : ¬x.val < d := h.2; change x.val - d < n-d; omega) (by
    intro x y hx hy e; have : ¬ x.val < d := hx.2; have : ¬ y.val < d := hy.2
    change x.val-d = y.val-d at e; apply Fin.ext; omega)
  have := G.sumdiff (A:=allV) (B:=K) (fun _ _ => trivial)
  change G.c K = d
  omega

/-- If all equal labels have span strictly less than w, each class has at most w
vertices. Subtract its least index to obtain an injection into [0,w). -/
theorem fiberBound (G : Graph (Fin n)) (f : Nat → Nat) (w : Nat)
    (span : ∀ i j, i < n → j < n → f i = f j → j < i+w) (x : Fin n) :
    G.c (fun y => f x.val = f y.val) ≤ w := by
  let P : S (Fin n) := fun y => f x.val = f y.val
  obtain ⟨z,hz,lo⟩ := minBy P Fin.val ⟨x,rfl⟩
  refine encodeBound G (fun y => y.val-z.val) (P:=P) ?_ ?_
  · intro y hy
    have b := span z.val y.val z.isLt y.isLt (Eq.trans (Eq.symm hz) hy)
    have := lo y hy; change y.val - z.val < w; omega
  · intro u v hu hv e; have := lo u hu; have := lo v hv; change u.val-z.val = v.val-z.val at e; apply Fin.ext; omega

/-- Construct, rather than assume, the half-shift matching. The two
index intervals are disjoint even if several middle vertices are unused. -/
theorem shift (G : Graph (Fin n)) (m s : Nat) (dis : m ≤ s) (fits : m+s = n)
    (edge : ∀ x y : Fin n, y.val = x.val + s → G.E x y) :
    ∃ P, G.Covered P ∧ G.c P = 2*m := by
  suffices ∀ k, k ≤ m → ∃ P, G.Covered P ∧ G.c P = 2*k ∧
      ∀ z : Fin n, P z → z.val < k ∨ (s ≤ z.val ∧ z.val < s+k) by
    obtain ⟨P,hp,c,_⟩ := this m (Nat.le_refl _); exact ⟨P,hp,c⟩
  intro k; induction k with
  | zero => exact fun _ => ⟨noneV,.nil,G.nilc,fun _ h => False.elim h⟩
  | succ k ih =>
    intro hk
    obtain ⟨P,hp,c,b⟩ := ih (by omega)
    let x : Fin n := ⟨k,by omega⟩
    let y : Fin n := ⟨k+s,by omega⟩
    have vx : x.val = k := rfl
    have vy : y.val = k+s := rfl
    have xy := edge x y rfl
    have nx : ¬P x := by intro h; have := b x h; omega
    have ny : ¬P y := by intro h; have := b y h; omega
    have sep' : apart P (two x y) := by
      intro z hz h; rcases h with rfl|rfl; exact nx hz; exact ny hz
    refine ⟨_,.edge xy nx ny hp,?_,?_⟩
    · rw [G.sep sep',G.twoc (G.ne xy),c]; omega
    · intro z hz; rcases hz with h|(rfl|rfl)
      · have := b z h; omega
      · omega
      · omega

end
end DMatch.Sharp
