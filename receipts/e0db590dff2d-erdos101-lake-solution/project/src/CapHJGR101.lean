import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fintype.EquivFin

noncomputable section
open Classical Combinatorics

namespace CapHJ101
variable {A B C I J T D : Type}

abbrev Cube (D A I : Type) := Combinatorics.Subspace D A I

def full (I A : Type) : Cube I A I := ⟨Sum.inr, fun i => ⟨i, rfl⟩⟩

def comp (X : Cube I A J) (Y : Cube D A I) : Cube D A J where
  idxFun j := (X.idxFun j).elim Sum.inl Y.idxFun
  proper d := by
    obtain ⟨i, hi⟩ := Y.proper d
    obtain ⟨j, hj⟩ := X.proper i
    exact ⟨j, by simp [hj, hi]⟩

theorem comp_apply (X : Cube I A J) (Y : Cube D A I) (x : D → A) :
    comp X Y x = X (Y x) := by
  funext j
  simp only [Subspace.apply_def, comp]
  cases X.idxFun j <;> rfl

def up (X : Cube I A J) : Cube I (Option A) J where
  idxFun j := (X.idxFun j).map some id
  proper d := by
    obtain ⟨j, hj⟩ := X.proper d
    exact ⟨j, by simp [hj]⟩

theorem up_comp (X : Cube I A J) (Y : Cube D A I) (x : D → Option A) :
    up (comp X Y) x = up X (up Y x) := by
  funext j
  simp only [Subspace.apply_def, up, comp]
  cases X.idxFun j <;> rfl

def filled (x : I → A) : I → Option A := some ∘ x

def fill (a : A) (x : I → Option A) : I → A := fun i => (x i).getD a

theorem up_filled (X : Cube I A J) (x : I → A) :
    up X (filled x) = filled (X x) := by
  funext j
  simp only [Subspace.apply_def, up, filled, Function.comp_apply]
  cases X.idxFun j <;> rfl

theorem fill_up (X : Cube I A J) (x : I → Option A) (a : A) :
    fill a (up X x) = X (fill a x) := by
  funext j
  simp only [Subspace.apply_def, fill, up]
  cases X.idxFun j <;> rfl

def Wild (x : I → Option A) : Prop := ∃ i, x i = none

theorem up_wild (X : Cube I A J) {x : I → Option A} (h : Wild x) :
    Wild (up X x) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := X.proper i
  exact ⟨j, by simp [Subspace.apply_def, up, hj, hi]⟩

def lineComp (X : Cube I A J) (l : Line A I) : Line A J :=
  ⟨up X l.idxFun, up_wild X l.proper⟩

theorem lineComp_apply (X : Cube I A J) (l : Line A I) (a : A) :
    lineComp X l a = X (l a) := fill_up X l.idxFun a

structure Tail (T I A J : Type) where
  idx : J → A ⊕ (T ⊕ I)
  proper : ∀ i, ∃ j, idx j = Sum.inr (Sum.inr i)

def applyTail (Z : Tail T I A J) (u : T → Option A) (v : I → Option A) : J → Option A :=
  fun j => (Z.idx j).elim some (Sum.elim u v)

def inserted (t : T) (W : Cube D (Option A) I) (i : I) : A ⊕ (T ⊕ D) :=
  (W.idxFun i).elim (fun q => q.elim (.inr (.inl t)) Sum.inl) (fun d => .inr (.inr d))

def extend (Z : Tail T I A J) (t : T) (W : Cube D (Option A) I) : Tail T D A J where
  idx j := (Z.idx j).elim Sum.inl (Sum.elim (fun s => .inr (.inl s)) (inserted t W))
  proper d := by
    obtain ⟨i, hi⟩ := W.proper d
    obtain ⟨j, hj⟩ := Z.proper i
    exact ⟨j, by simp [hj, inserted, hi]⟩

def auxWord (t : T) (W : Cube D (Option A) I) (u : T → Option A) (v : D → Option A) :
    I → Option A := fun i => (inserted t W i).elim some (Sum.elim u v)

theorem applyTail_extend (Z : Tail T I A J) (t : T) (W : Cube D (Option A) I)
    (u : T → Option A) (v : D → Option A) :
    applyTail (extend Z t W) u v = applyTail Z u (auxWord t W u v) := by
  funext j
  simp only [applyTail, extend]
  rcases Z.idx j with a|s|i <;> rfl

theorem auxWord_none (t : T) (W : Cube D (Option A) I)
    (u : T → Option A) (v : D → Option A) (ht : u t = none) :
    auxWord t W u v = W v := by
  funext i
  simp only [auxWord, inserted, Subspace.apply_def]
  rcases W.idxFun i with (_|a)|d
  · exact ht
  · rfl
  · rfl

theorem stableList (A C T : Type) [Finite A] [Finite C]
    (us : List (T → Option A)) (hu : ∀ u ∈ us, Wild u) (D : Type) [Fintype D] :
    ∃ J : Type, ∃ _ : Fintype J, ∀ f : (T → Option A) → (J → Option A) → C,
    ∃ Z : Tail T D A J, ∀ u ∈ us, ∀ v w, f u (applyTail Z u v) = f u (applyTail Z u w) := by
  induction us generalizing D with
  | nil =>
    exact ⟨D, inferInstance, fun _ => ⟨⟨fun d => .inr (.inr d), fun d => ⟨d,rfl⟩⟩,
      fun _ h => (List.not_mem_nil h).elim⟩⟩
  | cons u us ih =>
    obtain ⟨t, ht⟩ := hu u (by simp)
    obtain ⟨I, fi, hI⟩ := Subspace.exists_mono_in_high_dimension (Option A) C D
    obtain ⟨J, fj, hJ⟩ := ih (fun u' h => hu u' (by simp [h])) I
    refine ⟨J, fj, fun f => ?_⟩
    obtain ⟨Z, hZ⟩ := hJ f
    obtain ⟨W, c, hW⟩ := hI (fun v => f u (applyTail Z u v))
    refine ⟨extend Z t W, fun x hx v w => ?_⟩
    rw [applyTail_extend, applyTail_extend]
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [auxWord_none _ _ _ _ ht, auxWord_none _ _ _ _ ht]
      exact (hW v).trans (hW w).symm
    · exact hZ _ hx _ _

theorem stable (A C T D : Type) [Fintype A] [Fintype C] [Fintype T] [Fintype D] :
    ∃ J : Type, ∃ _ : Fintype J, ∀ f : (T → Option A) → (J → Option A) → C,
    ∃ Z : Tail T D A J, ∀ u, Wild u → ∀ v w, f u (applyTail Z u v) = f u (applyTail Z u w) := by
  let us : List (T → Option A) := (Finset.univ.filter Wild).toList
  have h : ∀ u, u ∈ us ↔ Wild u := by simp [us]
  obtain ⟨J, fj, hj⟩ := stableList A C T us (fun u => (h u).mp) D
  refine ⟨J, fj, fun f => ?_⟩
  obtain ⟨Z, hZ⟩ := hj f
  exact ⟨Z, fun u hu => hZ u ((h u).mpr hu)⟩

def split (Z : Tail T I A J) (l : Line A T) (S : Cube D A I) : Cube (Unit ⊕ D) A (T ⊕ J) where
  idxFun := Sum.elim
    (fun t => (l.toSubspaceUnit.idxFun t).map id Sum.inl)
    (fun j => (Z.idx j).elim Sum.inl (Sum.elim
      (fun t => (l.toSubspaceUnit.idxFun t).map id Sum.inl)
      (fun i => (S.idxFun i).map id Sum.inr)))
  proper d := by
    cases d with
    | inl u =>
      obtain ⟨t, ht⟩ := l.toSubspaceUnit.proper u
      exact ⟨.inl t, by simp [ht]⟩
    | inr d =>
      obtain ⟨i, hi⟩ := S.proper d
      obtain ⟨j, hj⟩ := Z.proper i
      exact ⟨.inr j, by simp [hj, hi]⟩

def prefixWord (l : Line A T) (a : Option A) : T → Option A :=
  fun t => (l.idxFun t).elim a some

theorem split_apply (Z : Tail T I A J) (l : Line A T) (S : Cube D A I)
    (x : Unit ⊕ D → Option A) :
    up (split Z l S) x =
      Sum.elim (prefixWord l (x (.inl ()))) (applyTail Z (prefixWord l (x (.inl ())))
        (up S (x ∘ Sum.inr))) := by
  funext k
  rcases k with t|j
  · simp only [up, Subspace.apply_def, split, Sum.elim_inl, prefixWord, Line.toSubspaceUnit]
    cases l.idxFun t <;> rfl
  · simp only [up, Subspace.apply_def, split, Sum.elim_inr, applyTail]
    rcases Z.idx j with a|t|i
    · rfl
    · simp only [Sum.elim_inr, Sum.elim_inl, Line.toSubspaceUnit, prefixWord]
      cases l.idxFun t <;> rfl
    · simp only [Sum.elim_inr, Subspace.apply_def]
      cases S.idxFun i <;> rfl

theorem prefix_some (l : Line A T) (a : A) : prefixWord l (some a) = filled (l a) := by
  funext t
  simp only [prefixWord, filled, Function.comp_apply, Line.apply_def]
  cases l.idxFun t <;> rfl

theorem prefix_wild (l : Line A T) : Wild (prefixWord l none) := by
  obtain ⟨t, ht⟩ := l.proper
  exact ⟨t, by simp [prefixWord, ht]⟩

theorem pregr (A C : Type) [Fintype A] [Nonempty A] [Fintype C] (n : ℕ) :
    ∃ I : Type, ∃ _ : Fintype I, Fintype.card I = n ∧
    ∃ J : Type, ∃ _ : Fintype J, ∀ c : (J → Option A) → C, ∃ S : Cube I A J,
    ∃ g : I → C, ∀ x, Wild x → ∃ i, x i = none ∧ c (up S x) = g i := by
  induction n generalizing C with
  | zero =>
    refine ⟨Empty, inferInstance, by simp, Empty, inferInstance,
      fun _ => ⟨full _ _, Empty.elim, fun x h => ?_⟩⟩
    obtain ⟨i, _⟩ := h
    exact Empty.elim i
  | succ n ih =>
    obtain ⟨T, ft, hT⟩ := Line.exists_mono_in_high_dimension A (Fin n → C)
    obtain ⟨I, fi, hi, P, fp, hP⟩ := ih ((T → A) → C)
    obtain ⟨J, fj, hJ⟩ := stable A C T P
    refine ⟨Unit ⊕ I, inferInstance, by simp [hi, Nat.add_comm],
      T ⊕ J, inferInstance, fun c => ?_⟩
    let f := fun u v => c (Sum.elim u v)
    obtain ⟨Z, hz⟩ := hJ f
    obtain ⟨S, g, hg⟩ := hP (fun v a => f (filled a) (applyTail Z (filled a) v))
    let e := Fintype.equivFinOfCardEq hi
    obtain ⟨l, d, hd⟩ := hT (fun a j => g (e.symm j) a)
    let u := prefixWord l none
    let b := f u (applyTail Z u (fun _ => none))
    refine ⟨split Z l S, Sum.elim (fun _ => b) (fun i => d (e i)), fun x hx => ?_⟩
    rw [split_apply]
    cases he : x (.inl ()) with
    | none =>
      exact ⟨.inl (), he, hz _ (prefix_wild l) _ _⟩
    | some a =>
      have hw : Wild (x ∘ Sum.inr) := by
        obtain ⟨i, h⟩ := hx
        rcases i with _|i
        · simp [he] at h
        · exact ⟨i,h⟩
      obtain ⟨i, hi', hc⟩ := hg _ hw
      refine ⟨.inr i, hi', ?_⟩
      rw [prefix_some]
      have eq : g i (l a) = d (e i) := by simpa using congrFun (hd a) (e i)
      exact (congrFun hc (l a)).trans eq

def select (e : D ↪ I) (a : A) : Cube D A I where
  idxFun i := if h : ∃ d, e d = i then Sum.inr h.choose else Sum.inl a
  proper d := by
    have h : ∃ d', e d' = e d := ⟨d, rfl⟩
    exact ⟨e d, by rw [dif_pos h, e.injective h.choose_spec]⟩

theorem select_spec (e : D ↪ I) (a : A) (x : D → Option A) {i : I}
    (hi : up (select e a) x i = none) : ∃ d, e d = i := by
  by_contra hn
  simp [Subspace.apply_def, up, select, hn] at hi

theorem binary_fiber [Fintype I] [Fintype D]
    (h : 2 * Fintype.card D ≤ Fintype.card I) (g : I → Bool) :
    ∃ e : D ↪ I, ∃ b, ∀ d, g (e d) = b := by
  let p := fun i => g i = true
  by_cases hp : Fintype.card D ≤ Fintype.card {i // p i}
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hp
    exact ⟨e.trans (Function.Embedding.subtype p), true, fun d => (e d).property⟩
  · have hq : Fintype.card D ≤ Fintype.card {i // ¬p i} := by
      rw [Fintype.card_subtype_compl]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hq
    exact ⟨e.trans (Function.Embedding.subtype (fun i => ¬p i)), false, fun d =>
      Bool.eq_false_iff.mpr (e d).property⟩

/-- Graham–Rothschild for two-colorings of all wildcard lines. -/
theorem gr (A D : Type) [Fintype A] [Nonempty A] [Fintype D] :
    ∃ J : Type, ∃ _ : Fintype J, ∀ c : (J → Option A) → Bool, ∃ S : Cube D A J,
    ∃ b, ∀ x, Wild x → c (up S x) = b := by
  obtain ⟨I, fi, hi, J, fj, hJ⟩ := pregr A Bool (2 * Fintype.card D)
  refine ⟨J, fj, fun c => ?_⟩
  obtain ⟨S, g, hg⟩ := hJ c
  obtain ⟨e, b, he⟩ := binary_fiber hi.ge g
  let a : A := Classical.arbitrary A
  refine ⟨comp S (select e a), b, fun x hx => ?_⟩
  rw [up_comp]
  obtain ⟨i, hi', h⟩ := hg _ (up_wild (select e a) hx)
  obtain ⟨d, rfl⟩ := select_spec e a x hi'
  exact h.trans (he d)

end CapHJ101

