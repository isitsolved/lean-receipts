import PathMinimum

/-!
# From threshold implications to the tetrahedral order
The threshold relation is the reflexive transitive closure of exactly the four
implications in Kogiso, arXiv:2612.38378v1, Definition 7.1.
-/

namespace ASMPath
set_option maxHeartbeats 3000000

structure Threshold where
  r : Int
  j : Int
  k : Int
  deriving DecidableEq, Repr

def Active (n : Int) (t : Threshold) :=
  1 ≤ t.j ∧ t.j ≤ t.r ∧ t.r < n ∧ t.j < t.k ∧ t.k ≤ t.j + n - t.r

def impliesT (v u : Threshold) :=
  u = ⟨v.r,v.j,v.k-1⟩ ∨ u = ⟨v.r,v.j+1,v.k+1⟩ ∨
  u = ⟨v.r-1,v.j,v.k⟩ ∨ u = ⟨v.r+1,v.j+1,v.k⟩

/-- u ≤ v in the threshold poset. Every vertex in a witnessing chain is active. -/
inductive Reaches (n : Int) : Threshold → Threshold → Prop where
  | refl {t} : Active n t → Reaches n t t
  | step {t u v} : Reaches n t u → Active n v → impliesT v u → Reaches n t v

def tet (n : Int) (t : Threshold) : V :=
  ⟨t.j-1,t.r-t.j,t.k-t.j-1,n-t.r-t.k+t.j⟩

def triple (x : V) : Threshold := ⟨x.a+x.b+1,x.a+1,x.a+x.c+2⟩

theorem active_iff (n : Int) (t : Threshold) :
    Active n t ↔ Valid (n-2) (tet n t) := by
  simp only [Active,Valid,tet,mass]
  omega

theorem triple_tet (n : Int) (t : Threshold) : triple (tet n t) = t := by
  cases t
  simp [triple,tet]
  omega

theorem tet_triple {n : Int} {x : V} (hx : mass x = n-2) : tet n (triple x) = x := by
  unfold mass at hx
  apply ext <;> simp [triple,tet] <;> omega

theorem active_triple {n : Int} {x : V} (hx : Valid (n-2) x) : Active n (triple x) := by
  rw [active_iff,tet_triple hx.1]
  exact hx

theorem implication_le (n : Int) {u v : Threshold} (h : impliesT v u) :
    LEp (tet n u) (tet n v) := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [LEp,tet] <;> omega

theorem move_implication (x : V) (C : Color) :
    impliesT (triple (move true C 1 x)) (triple x) := by
  cases C <;> simp [move,offset,triple,impliesT] <;> omega

theorem reaches_le {n : Int} {u v : Threshold} (h : Reaches n u v) :
    LEp (tet n u) (tet n v) := by
  induction h with
  | refl ha => simp [LEp]
  | step _ _ h ih =>
    have he := implication_le n h
    simp only [LEp] at he ih ⊢
    omega

theorem move_down_implication (x : V) (C : Color) :
    impliesT (triple x) (triple (move false C 1 x)) := by
  cases C <;> simp [move,offset,triple,impliesT] <;> omega

def rank (x : V) := x.b+x.c

theorem rank_down (x : V) (C : Color) :
    rank (move false C 1 x) = rank x - 1 := by
  cases C <;> simp [rank,move,offset] <;> omega

theorem le_reaches {n : Int} {x y : V}
    (hx : Valid (n-2) x) (hy : Valid (n-2) y) (hl : LEp x y) :
    Reaches n (triple x) (triple y) := by
  by_cases he : y = x
  · subst y
    exact .refl (active_triple hx)
  obtain ⟨C,hb⟩ := down_first hy hx hl he
  have h' : Valid (n-2) (move false C 1 y) :=
    move_valid_between hy hx hb ((mass_move _ _ _ _).trans hy.1)
  exact .step (le_reaches hx h' hb.2) (active_triple hy) (move_down_implication y C)
termination_by (rank y - rank x).toNat
decreasing_by
  have hr := rank_down y C
  have hp : rank x ≤ rank (move false C 1 y) := by
    have h : LEp x (move false C 1 y) := hb.2
    simp only [LEp,rank] at h ⊢
    omega
  omega

theorem threshold_order {n : Int} {u v : Threshold} (hu : Active n u) (hv : Active n v) :
    Reaches n u v ↔ LEp (tet n u) (tet n v) := by
  refine ⟨reaches_le,?_⟩
  intro h
  simpa only [triple_tet] using
    le_reaches ((active_iff _ _).mp hu) ((active_iff _ _).mp hv) h

def thresholdGoes (n : Int) (s : Bool) (u v : Threshold) :=
  if s then Reaches n u v else Reaches n v u

theorem threshold_goes {n : Int} {u v : Threshold} (hu : Active n u) (hv : Active n v)
    (s : Bool) : thresholdGoes n s u v ↔ Goes s (tet n u) (tet n v) := by
  cases s
  · exact threshold_order hv hu
  · exact threshold_order hu hv

structure ThresholdEmbedded (N : Nat) (n : Int) (w : Nat → Bool) (p : Nat → Threshold) : Prop where
  valid : ∀ i, i ≤ N → Active n (p i)
  induced : ∀ i j, i < j → j ≤ N → ∀ s, thresholdGoes n s (p i) (p j) ↔ Flat w i j s
  convex : ∀ i j, i < j → j ≤ N → ∀ s z, Active n z →
    thresholdGoes n s (p i) z → thresholdGoes n s z (p j) →
      ∃ l, i ≤ l ∧ l ≤ j ∧ p l = z

theorem threshold_model (N n w p) :
    ThresholdEmbedded N n w p ↔ Embedded N (n-2) w (fun i => tet n (p i)) := by
  constructor
  · intro h
    constructor
    · exact fun i hi => (active_iff _ _).mp (h.valid i hi)
    · intro i j hi hj s
      rw [← threshold_goes (h.valid i (by omega)) (h.valid j hj)]
      exact h.induced _ _ hi hj _
    · intro i j hi hj s z hz hb
      have ht := active_triple hz
      have h₁ := (threshold_goes (h.valid i (by omega)) ht s).mpr (by
        rw [tet_triple hz.1]
        exact hb.1)
      have h₂ := (threshold_goes ht (h.valid j hj) s).mpr (by
        rw [tet_triple hz.1]
        exact hb.2)
      obtain ⟨l,hl,hl',he⟩ := h.convex _ _ hi hj _ _ ht h₁ h₂
      exact ⟨l,hl,hl',by rw [he,tet_triple hz.1]⟩
  · intro h
    have ha := fun i hi => (active_iff _ _).mpr (h.valid i hi)
    constructor
    · exact ha
    · intro i j hi hj s
      rw [threshold_goes (ha i (by omega)) (ha j hj)]
      exact h.induced _ _ hi hj _
    · intro i j hi hj s z hz h₁ h₂
      obtain ⟨l,hl,hl',he⟩ := h.convex _ _ hi hj _ _ ((active_iff _ _).mp hz)
        ⟨(threshold_goes (ha i (by omega)) hz s).mp h₁,(threshold_goes hz (ha j hj) s).mp h₂⟩
      exact ⟨l,hl,hl',by simpa only [triple_tet] using congrArg triple he⟩

theorem threshold_minimum (N : Nat) (w : Nat → Bool) (n : Int) :
    (∃ p, ThresholdEmbedded N n w p) ↔ 2 + minCost N w ≤ n := by
  constructor
  · rintro ⟨p,hp⟩
    have h := (embedded_iff_min N (n-2) w).mp
      ⟨_,(threshold_model N n w p).mp hp⟩
    omega
  · intro h
    obtain ⟨p,hp⟩ := (embedded_iff_min N (n-2) w).mpr (by omega)
    refine ⟨fun i => triple (p i),(threshold_model _ _ _ _).mpr ?_⟩
    exact embedded_congr hp (fun i hi => (tet_triple (hp.valid i hi).1).symm)

#print axioms threshold_order
#print axioms threshold_model
#print axioms threshold_minimum
end ASMPath

