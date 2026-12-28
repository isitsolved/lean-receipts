import PathMinimum

/-! Reversal and uniqueness of the two traversals of an unindexed image. -/
namespace ASMPath
set_option maxHeartbeats 3000000

variable {N : Nat} {m : Int} {w v : Nat → Bool} {p q : Nat → V}

def revWord (N : Nat) (w : Nat → Bool) (i : Nat) := !(w (N-1-i))
def revPath (N : Nat) (p : Nat → V) (i : Nat) := p (N-i)

theorem flip_goes (s : Bool) (x y : V) : Goes s x y ↔ Goes (!s) y x := by
  cases s <;> rfl

theorem flip_flat {i j : Nat} (hj : j ≤ N) (s : Bool) :
    Flat (revWord N w) i j s ↔ Flat w (N-j) (N-i) (!s) := by
  constructor
  · intro h k hki hkj
    have e := h (N-1-k) (by omega) (by omega)
    rw [revWord,show N-1-(N-1-k) = k by omega] at e
    rw [←e,Bool.not_not]
  · intro h k hki hkj
    rw [revWord,h _ (by omega) (by omega),Bool.not_not]

theorem reverse_embedding (h : Embedded N m w p) :
    Embedded N m (revWord N w) (revPath N p) := by
  constructor
  · exact fun i _ => h.valid _ (by omega)
  · intro i j hij hj s
    rw [revPath,revPath,flip_goes,flip_flat hj]
    exact h.induced _ _ (by omega) (by omega) _
  · intro i j hij hj s z hz hb
    obtain ⟨k,h₁,h₂,he⟩ := h.convex (N-j) (N-i) (by omega) (by omega) (!s) z hz
      ⟨(flip_goes _ _ _).mp hb.2,(flip_goes _ _ _).mp hb.1⟩
    exact ⟨N-k,by omega,by omega,by rw [revPath,show N-(N-k)=k by omega,he]⟩

theorem path_injective (h : Embedded N m w p) {i j : Nat} (hi : i ≤ N)
    (hj : j ≤ N) (he : p i = p j) : i = j := by
  by_cases h₁ : i < j
  · exact False.elim (embedded_inj h h₁ hj he)
  by_cases h₂ : j < i
  · exact False.elim (embedded_inj h h₂ hi he.symm)
  omega

theorem oriented_edge (h : Embedded N m w p) (i : Nat) (hi : i < N) :
    Goes (w i) (p i) (p (i+1)) := by
  apply (h.induced _ _ (by omega) hi _).mpr
  intro k h₁ h₂
  rw [show k=i by omega]

theorem word_unique (h : Embedded N m w p) (h' : Embedded N m v q)
    (he : ∀ i, i ≤ N → p i = q i) (i : Nat) (hi : i < N) : w i = v i := by
  have hg := oriented_edge h' i hi
  rw [←he i (by omega),←he _ hi] at hg
  exact (h.induced _ _ (by omega) hi _).mp hg i (by omega) (by omega)

def Adjacent (i j : Nat) := i+1=j ∨ j+1=i

theorem adjacent_at (h : Embedded N m w p) (h' : Embedded N m v q)
    {i a b : Nat} (hi : i < N) (ha : a ≤ N) (hb : b ≤ N)
    (e₁ : p i = q a) (e₂ : p (i+1) = q b) : Adjacent a b := by
  have hg := oriented_edge h i hi
  rw [e₁,e₂] at hg
  have hab : a ≠ b := by
    intro e
    exact embedded_inj h (i:=i) (j:=i+1) (by omega) hi (by rw [e₁,e₂,e])
  have notMid (k : Nat) (hk : k ≤ N) (hka : k ≠ a) (hkb : k ≠ b)
      (hm : Between (w i) (q a) (q b) (q k)) : False := by
    rw [←e₁,←e₂] at hm
    obtain ⟨l,hl,hl',el⟩ := h.convex i (i+1) (by omega) hi _ _ (h'.valid _ hk) hm
    by_cases hli : l=i
    · rw [hli,e₁] at el
      exact hka (path_injective h' hk ha el.symm)
    have hli' : l=i+1 := by omega
    rw [hli',e₂] at el
    exact hkb (path_injective h' hk hb el.symm)
  have mid (x y : Nat) (lt : x+1 < y) (hy : y ≤ N) (s : Bool) (g : Goes s (q x) (q y)) :
      Between s (q x) (q y) (q (x+1)) := by
    have hf := (h'.induced _ _ (by omega) hy _).mp g
    exact ⟨(h'.induced _ _ (by omega) (by omega) _).mpr
      (fun k hk hk' => hf k hk (by omega)),
      (h'.induced _ _ lt hy _).mpr (fun k hk hk' => hf k (by omega) hk')⟩
  by_cases h₁ : a+1 < b
  · exact False.elim (notMid _ (by omega) (by omega) (by omega) (mid a b h₁ hb _ hg))
  by_cases h₂ : b+1 < a
  · have hm := mid b a h₂ ha _ ((flip_goes _ _ _).mp hg)
    exact False.elim (notMid (b+1) (by omega) (by omega) (by omega)
      ⟨(flip_goes _ _ _).mpr hm.2,(flip_goes _ _ _).mpr hm.1⟩)
  unfold Adjacent
  omega

theorem forward_indices (f : Nat → Nat) (hb : ∀ i, i ≤ N → f i ≤ N)
    (ha : ∀ i, i < N → Adjacent (f i) (f (i+1)))
    (hi : ∀ i j, i < j → j ≤ N → f i ≠ f j)
    (h₀ : f 0 + 1 = f 1) : ∀ i, i ≤ N → f i = i := by
  have step : ∀ i, i < N → f i + 1 = f (i+1) := by
    intro i h
    induction i with
    | zero => exact h₀
    | succ i ih =>
      specialize ih (by omega)
      have e := hi i (i+1+1) (by omega) h
      rcases ha (i+1) h with h'|h'
      · exact h'
      · omega
  have he : ∀ i, i ≤ N → f i = f 0 + i := by
    intro i h
    induction i with
    | zero => omega
    | succ i ih =>
      have hs := step i h
      specialize ih (by omega)
      omega
  intro i h
  have := he _ h
  have := he N (by omega)
  have := hb N (by omega)
  omega

theorem index_order (f : Nat → Nat) (hb : ∀ i, i ≤ N → f i ≤ N)
    (ha : ∀ i, i < N → Adjacent (f i) (f (i+1)))
    (hi : ∀ i j, i < j → j ≤ N → f i ≠ f j) :
    (∀ i, i ≤ N → f i = i) ∨ (∀ i, i ≤ N → f i = N-i) := by
  by_cases hz : N = 0
  · exact Or.inl (fun i h => by have := hb _ h; omega)
  rcases ha 0 (by omega) with e|e
  · exact Or.inl (forward_indices f hb ha hi e)
  let g := fun i => N - f i
  have hb' : ∀ i, i ≤ N → g i ≤ N := by intro i _; unfold g; omega
  have ha' : ∀ i, i < N → Adjacent (g i) (g (i+1)) := by
    intro i h
    have := hb i (by omega)
    have := hb (i+1) h
    have h' := ha i h
    unfold Adjacent at h' ⊢
    unfold g
    omega
  have hi' : ∀ i j, i < j → j ≤ N → g i ≠ g j := by
    intro i j hij hj
    have := hb i (by omega)
    have := hb j hj
    have := hi i j hij hj
    unfold g
    omega
  have ge : g 0 + 1 = g 1 := by
    change f 1 + 1 = f 0 at e
    have := hb 0 (by omega)
    unfold g
    omega
  right
  intro i h
  have h' := forward_indices g hb' ha' hi' ge i h
  have := hb _ h
  unfold g at h'
  omega

def SameImage (N : Nat) (p q : Nat → V) :=
  ∀ x, (∃ i, i ≤ N ∧ p i = x) ↔ (∃ i, i ≤ N ∧ q i = x)

theorem reverse_image (N : Nat) (p : Nat → V) : SameImage N (revPath N p) p := by
  intro x
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨N-i,by omega,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨N-i,by omega,by rw [revPath,show N-(N-i)=i by omega,h]⟩

theorem only_traversals (h : Embedded N m w p) (h' : Embedded N m v q)
    (same : SameImage N p q) :
    ((∀ i, i ≤ N → p i = q i) ∧ ∀ i, i < N → w i = v i) ∨
    ((∀ i, i ≤ N → p i = revPath N q i) ∧ ∀ i, i < N → w i = revWord N v i) := by
  classical
  have hchoice : ∀ i, ∃ j, i ≤ N → j ≤ N ∧ p i = q j := by
    intro i
    by_cases hi : i ≤ N
    · obtain ⟨j,hj,e⟩ := (same (p i)).mp ⟨i,hi,rfl⟩
      exact ⟨j,fun _ => ⟨hj,e.symm⟩⟩
    · exact ⟨0,fun h₀ => False.elim (hi h₀)⟩
  let f := fun i => Classical.choose (hchoice i)
  have hf : ∀ i, i ≤ N → f i ≤ N ∧ p i = q (f i) := fun i => Classical.choose_spec (hchoice i)
  have hb := fun i hi => (hf i hi).1
  have ha : ∀ i, i < N → Adjacent (f i) (f (i+1)) :=
    fun i hi => adjacent_at h h' hi (hb i (by omega)) (hb _ hi)
      (hf i (by omega)).2 (hf _ hi).2
  have hinj : ∀ i j, i < j → j ≤ N → f i ≠ f j := by
    intro i j hij hj he
    exact embedded_inj h hij hj (by rw [(hf i (by omega)).2,(hf j hj).2,he])
  rcases index_order f hb ha hinj with e|e
  · have he : ∀ i, i ≤ N → p i = q i := fun i hi => by rw [(hf _ hi).2,e _ hi]
    exact Or.inl ⟨he,word_unique h h' he⟩
  · have he : ∀ i, i ≤ N → p i = revPath N q i :=
      fun i hi => by rw [(hf _ hi).2,e _ hi,revPath]
    exact Or.inr ⟨he,word_unique h (reverse_embedding h') he⟩

theorem reverse_distinct (h : Embedded N m w p) (hn : 0 < N) :
    p 0 ≠ revPath N p 0 := by
  rw [revPath,Nat.sub_zero]
  exact embedded_inj h hn (by omega)

#print axioms reverse_embedding
#print axioms only_traversals
#print axioms reverse_distinct
end ASMPath

