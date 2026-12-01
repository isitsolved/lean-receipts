import SparsePalette

namespace ProgressionColours

def SafeFor (α : Type*) (N k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ c : ℕ → α, Valid N k c → ∀ a d, 0<d → progression a d k ⊆ S → ¬ Mono c (progression a d k)

theorem safe_of_hits {α : Type*} {N k : ℕ} (S : Finset ℕ) (hs : S⊆Finset.range N)
    (hit : Hits N k (Finset.range N \ S)) : SafeFor α N k S := by
  intro c hv a d hd sub hm
  have hin := Finset.mem_range.mp (hs (sub (term_mem (j:=k) le_rfl)))
  obtain ⟨x,hx,hp⟩ := hit a d (mono_blocked hv hd hin hm)
  exact (Finset.mem_sdiff.mp hx).2 (sub hp)

/-- A proof that every blocked progression is attainable proves sharpness for a fixed palette. -/
theorem safe_iff_hits_of_attainable {α : Type*} {N k : ℕ} (S : Finset ℕ) (hs : S⊆Finset.range N)
    (att : ∀ a d, Blocked N k a d → ∃ c : ℕ → α, Valid N k c ∧ Mono c (progression a d k)) :
    SafeFor α N k S ↔ Hits N k (Finset.range N \ S) := by
  refine ⟨?_,safe_of_hits S hs⟩
  intro safe a d hb
  obtain ⟨c,hc,hm⟩ := att a d hb
  by_contra! h
  apply safe c hc a d hb.1 _ hm
  intro x hx
  obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp hx
  have hj' : j≤k := by have := Finset.mem_range.mp hj;omega
  have hn : x ∈ Finset.range N := Finset.mem_range.mpr (by have := Nat.mul_le_mul_right d hj';have := hb.2.1;omega)
  by_contra hn';exact h x (Finset.mem_sdiff.mpr ⟨hn,hn'⟩) hx

/-- When `N=3q` and `q` is coprime to six, a single additional colour already makes
`2q` the sharp universal-domain size. -/
theorem sharp_with_one_extra {q K : ℕ} (hq : 0<q) (hc : q.Coprime 6)
    (c : ℕ → Fin K) (hv : Valid (3*q) 2 c) :
    ∃ S ⊆ Finset.range (3*q), SafeFor (Fin (K+1)) (3*q) 2 S ∧ S.card=2*q ∧
      ∀ A ⊆ Finset.range (3*q), SafeFor (Fin (K+1)) (3*q) 2 A → A.card ≤ S.card := by
  obtain ⟨S,hs,hu,hcard,_⟩ := sharp_for_erdos160 (3*q) (by omega)
  refine ⟨S,hs,safe_of_hits S hs ((universal_iff (by decide) S hs).1 hu),by omega,?_⟩
  intro A hA safe
  let T := Finset.range (3*q) \ A
  have elem (i : Fin q) : ∃ x ∈ T, x ∈ progression i.val q 2 := by
    have hb : Blocked (3*q) 2 i.val q := ⟨hq,by omega,i.isLt,by omega⟩
    obtain ⟨c',hv',hm⟩ := bounded_palette_coprime hb (by simpa using hc) c hv
    by_contra! nh
    apply safe c' hv' i.val q hq _ hm
    intro x hxin
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hxin
    have jj : j≤2 := by have := Finset.mem_range.mp hj;omega
    have hlim := Nat.mul_le_mul_right q jj
    by_contra hn
    exact nh x (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩) hxin
  choose f hf hg using elem
  let g : Fin q → ↥T := fun i => ⟨f i,hf i⟩
  have residue (i : Fin q) : f i%q=i.val := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hg i)
    rw [←hj,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt]
  have inj : Function.Injective g := by
    intro i j hh;have he : f i=f j := congrArg Subtype.val hh
    exact Fin.ext ((residue i).symm.trans ((congrArg (· % q) he).trans (residue j)))
  have card : q≤(Finset.range (3*q) \ A).card := by simpa [T] using Fintype.card_le_of_injective g inj
  rw [Finset.card_sdiff_of_subset hA,Finset.card_range] at card
  have := Finset.card_le_card hA
  simp only [Finset.card_range] at *;omega

end ProgressionColours
