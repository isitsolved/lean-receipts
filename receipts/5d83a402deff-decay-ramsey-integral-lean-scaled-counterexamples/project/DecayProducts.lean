import Mathlib.Tactic

namespace DecayProducts

def OneColor {V L : Type*} (c : V → V → L) (p : L) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x y = p

def BoundedCliques {V L : Type*} (c : V → V → L) (k : ℕ) : Prop :=
  ∀ p s, OneColor c p s → s.card ≤ k

def lexSame {U V L : Type*} [DecidableEq U] (c : U → U → L) (d : V → V → L)
    (x y : U × V) : L := if x.1 = y.1 then d x.2 y.2 else c x.1 y.1

def lexApart {U V L H : Type*} [DecidableEq U] (c : U → U → L) (d : V → V → H)
    (x y : U × V) : L ⊕ H := if x.1 = y.1 then Sum.inr (d x.2 y.2) else Sum.inl (c x.1 y.1)

section Finite
variable {U V L H : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]

def fiber (s : Finset (U × V)) (u : U) : Finset V := Finset.univ.filter fun v => (u,v) ∈ s

theorem count_fibers (s : Finset (U × V)) (p q : ℕ)
    (first : (s.image Prod.fst).card ≤ p)
    (rest : ∀ u ∈ s.image Prod.fst, (fiber s u).card ≤ q) : s.card ≤ p*q := by
  classical
  calc
    s.card ≤ ((s.image Prod.fst).sigma (fiber s)).card := by
      apply Finset.card_le_card_of_injOn (fun z => (⟨z.1,z.2⟩ : Σ _ : U, V))
      · intro z hz
        exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hz,by simpa [fiber] using hz⟩
      · intro a _ b _ heq
        exact congrArg (fun v : Σ _ : U, V => (v.1,v.2)) heq
    _ = ∑ u ∈ s.image Prod.fst, (fiber s u).card := Finset.card_sigma _ _
    _ ≤ ∑ _u ∈ s.image Prod.fst, q := Finset.sum_le_sum rest
    _ ≤ p*q := by simpa using Nat.mul_le_mul_right q first

theorem lex_same_clique (c : U → U → L) (d : V → V → L) {p q : ℕ}
    (hc : BoundedCliques c p) (hd : BoundedCliques d q) :
    BoundedCliques (lexSame c d) (p*q) := by
  intro col s hmono
  apply count_fibers s p q
  · apply hc col
    intro u hu v hv ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have neq : x ≠ y := fun eq => ne (congrArg Prod.fst eq)
    simpa [lexSame,ne] using hmono x hx y hy neq
  · intro u _
    apply hd col
    intro v hv w hw ne
    have hx : (u,v) ∈ s := by simpa [fiber] using hv
    have hy : (u,w) ∈ s := by simpa [fiber] using hw
    simpa [lexSame] using hmono (u,v) hx (u,w) hy (fun eq => ne (congrArg Prod.snd eq))

theorem lex_apart_clique (c : U → U → L) (d : V → V → H) {p q : ℕ}
    (hc : BoundedCliques c p) (hd : BoundedCliques d q) :
    BoundedCliques (lexApart c d) (max p q) := by
  intro col s hmono
  cases col with
  | inl col =>
    apply le_trans _ (le_max_left p q)
    rw [← Nat.mul_one p]
    apply count_fibers
    · apply hc col
      intro u hu v hv ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
      have neq : x ≠ y := fun eq => ne (congrArg Prod.fst eq)
      simpa [lexApart,ne] using hmono x hx y hy neq
    · intro u _
      apply Finset.card_le_one.mpr
      intro v hv w hw
      by_contra ne
      have hx : (u,v) ∈ s := by simpa [fiber] using hv
      have hy : (u,w) ∈ s := by simpa [fiber] using hw
      have bad := hmono (u,v) hx (u,w) hy (fun eq => ne (congrArg Prod.snd eq))
      simp [lexApart] at bad
  | inr col =>
    apply le_trans _ (le_max_right p q)
    rw [← Nat.one_mul q]
    apply count_fibers
    · apply Finset.card_le_one.mpr
      intro u hu v hv
      by_contra ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
      have bad := hmono x hx y hy (fun eq => ne (congrArg Prod.fst eq))
      simp [lexApart,ne] at bad
    · intro u _
      apply hd col
      intro v hv w hw ne
      have hx : (u,v) ∈ s := by simpa [fiber] using hv
      have hy : (u,w) ∈ s := by simpa [fiber] using hw
      simpa [lexApart] using hmono (u,v) hx (u,w) hy (fun eq => ne (congrArg Prod.snd eq))

/-- The fraction of edges internal to P equal fibers is at most 1/P. -/
theorem equal_fibers (P m : ℕ) (hP : 0 < P) : P*(P * m.choose 2) ≤ (P*m).choose 2 := by
  have h1 : m.choose 2 * 2 = m*(m-1) := by simpa using Nat.choose_succ_right_eq m 1
  have h2 : (P*m).choose 2 * 2 = (P*m)*(P*m-1) := by
    simpa using Nat.choose_succ_right_eq (P*m) 1
  have le : P*(m-1) ≤ P*m-1 := by rw [Nat.mul_sub, Nat.mul_one]; omega
  have big := Nat.mul_le_mul_left (P*m) le
  have replace : P*(P*(m.choose 2))*2 = (P*m)*(P*(m-1)) := by
    calc
      _ = (P*P)*(m.choose 2 * 2) := by ring
      _ = _ := by rw [h1]; ring
  omega

end Finite

end DecayProducts
