import Std

/-!
# Finite incidence seeds from a sequence of windows

A vertex is determined once two distinct incident marks each have all of their
other vertices known. Pair uniqueness ensures that each unavailable companion
can spoil at most one proposed mark. Every window is processed in full, so a
vertex missed earlier can be recovered later.
-/

namespace CapSeed101

variable {V E : Type}

/-- Any two distinct vertices lie in at most one common mark. -/
def PairUnique (I : V → E → Prop) : Prop :=
  ∀ ⦃x y : V⦄ ⦃e f : E⦄, y ≠ x → I x e → I y e → I x f → I y f → e = f

/-- A mark is usable for `x` if all its other vertices avoid the forbidden list. -/
def Clean (I : V → E → Prop) (x : V) (bad : List V) (e : E) : Prop :=
  ∀ y ∈ bad, y ≠ x → ¬ I y e

/-- Remove at most one proposed mark per forbidden companion. -/
theorem clean_sublist (I : V → E → Prop) (hI : PairUnique I)
    (x : V) (bad : List V) (marks : List E)
    (hn : marks.Nodup) (hx : ∀ e ∈ marks, I x e) :
    ∃ kept : List E, kept ⊆ marks ∧ kept.Nodup ∧
      marks.length ≤ kept.length + bad.length ∧ ∀ e ∈ kept, Clean I x bad e := by
  classical
  induction bad generalizing marks with
  | nil => exact ⟨marks, fun _ h => h, hn, by simp, by simp [Clean]⟩
  | cons y bad ih =>
    by_cases hbad : ∃ e ∈ marks, y ≠ x ∧ I y e
    · obtain ⟨e, he, hne, hye⟩ := hbad
      obtain ⟨kept, hs, hnd, hlen, hclean⟩ :=
        ih (marks.erase e) (hn.erase e) (fun f hf => hx f (List.erase_subset hf))
      refine ⟨kept, fun _ h => List.erase_subset (hs h), hnd, ?_, ?_⟩
      · rw [List.length_erase_of_mem he] at hlen
        rw [List.length_cons]
        omega
      · intro f hf z hz hzx hzf
        rcases List.mem_cons.mp hz with heq | htail
        · subst z
          have hfe : f = e := hI hne (hx f (List.erase_subset (hs hf))) hzf
            (hx e he) hye
          exact hn.not_mem_erase (hfe ▸ hs hf)
        · exact hclean f hf z htail hzx hzf
    · obtain ⟨kept, hs, hnd, hlen, hclean⟩ := ih marks hn hx
      refine ⟨kept, hs, hnd, ?_, ?_⟩
      · rw [List.length_cons]; omega
      · intro f hf z hz hzx hzf
        rcases List.mem_cons.mp hz with heq | htail
        · subst z; exact hbad ⟨f, hs hf, hzx, hzf⟩
        · exact hclean f hf z htail hzx hzf

/-- The strict surplus of two is enough, even when the forbidden list contains `x`. -/
theorem two_clean (I : V → E → Prop) (hI : PairUnique I)
    (x : V) (bad : List V) (marks : List E)
    (hn : marks.Nodup) (hx : ∀ e ∈ marks, I x e)
    (hcount : bad.length + 2 ≤ marks.length) :
    ∃ e ∈ marks, ∃ f ∈ marks, e ≠ f ∧ Clean I x bad e ∧ Clean I x bad f := by
  obtain ⟨kept, hs, hnd, hlen, hclean⟩ := clean_sublist I hI x bad marks hn hx
  have htwo : 2 ≤ kept.length := by omega
  match kept with
  | [] => simp at htwo
  | [_] => simp at htwo
  | e :: f :: rest =>
    have he : e ∈ e :: f :: rest := List.mem_cons_self
    have hf : f ∈ e :: f :: rest := by simp
    have hne : e ≠ f := by
      intro hef
      exact (List.nodup_cons.mp hnd).1 (List.mem_cons.mpr (.inl hef))
    exact ⟨e, hs he, f, hs hf, hne, hclean e he, hclean f hf⟩

/-- Membership in the closure of a finite seed after at most `n` rounds. -/
def Built (I : V → E → Prop) (seed : List V) : Nat → V → Prop
  | 0, x => x ∈ seed
  | n+1, x =>
      Built I seed n x ∨
      ∃ e f, e ≠ f ∧ I x e ∧ I x f ∧
        ∀ y, y ≠ x → (I y e ∨ I y f) → Built I seed n y

/-- Each unexceptional vertex in the new window has sufficiently many distinct
marks whose other vertices all lie in the preceding window. -/
def Surplus (I : V → E → Prop) (win bad : Nat → List V) : Prop :=
  ∀ n x, x ∈ win (n+1) → x ∉ bad (n+1) →
    ∃ marks : List E, marks.Nodup ∧ (bad n).length + 2 ≤ marks.length ∧
      ∀ e ∈ marks, I x e ∧ ∀ y, y ≠ x → I y e → y ∈ win n

/-- Every vertex declared good at a given stage is generated, whether or not
it belonged to earlier windows or earlier exceptional lists. -/
theorem built_at (I : V → E → Prop) (hI : PairUnique I)
    (win bad : Nat → List V) (hw : Surplus I win bad)
    (n : Nat) (x : V) (hx : x ∈ win n) (hg : x ∉ bad n) :
    Built I (win 0) n x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    obtain ⟨marks, hnd, hlen, hm⟩ := hw n x hx hg
    obtain ⟨e, he, f, hf, hef, hce, hcf⟩ := two_clean I hI x (bad n) marks hnd
      (fun a ha => (hm a ha).1) hlen
    rw [Built]
    refine .inr ⟨e, f, hef, (hm e he).1, (hm f hf).1, ?_⟩
    intro y hy hi
    rcases hi with h | h
    · exact ih y ((hm e he).2 y hy h) (fun hbad => hce y hbad hy h)
    · exact ih y ((hm f hf).2 y hy h) (fun hbad => hcf y hbad hy h)

/-- Hitting a single good stage per vertex suffices for generation at finite depth.
A claim about the fraction of exceptions alone would not imply this hypothesis. -/
theorem finite_seed (I : V → E → Prop) (hI : PairUnique I)
    (win bad : Nat → List V) (hw : Surplus I win bad)
    (hex : ∀ x, ∃ n, x ∈ win n ∧ x ∉ bad n) :
    ∀ x, ∃ n, Built I (win 0) n x := by
  intro x
  obtain ⟨n, hx, hg⟩ := hex x
  exact ⟨n, built_at I hI win bad hw n x hx hg⟩

variable {A : Type}

/-- Local uniqueness of a value given the companions in two distinct marked records. -/
def LocalUnique (I : V → E → Prop) (u v : V → A) : Prop :=
  ∀ x e f, e ≠ f → I x e → I x f →
    (∀ y, y ≠ x → (I y e ∨ I y f) → u y = v y) → u x = v x

theorem agree_built (I : V → E → Prop) (seed : List V)
    (u v : V → A) (huv : LocalUnique I u v)
    (hs : ∀ x ∈ seed, u x = v x)
    (n : Nat) (x : V) (hx : Built I seed n x) :
    u x = v x := by
  induction n generalizing x with
  | zero => exact hs x hx
  | succ n ih =>
    rw [Built] at hx
    rcases hx with already | ⟨e, f, hne, he, hf, hc⟩
    · exact ih x already
    · exact huv x e f hne he hf (fun y hy h => ih y (hc y hy h))

/-- Agreement on the initial list forces agreement on all vertices.
The local rigidity hypothesis is explicit and is not inferred from combinatorics. -/
theorem seed_determines (I : V → E → Prop) (hI : PairUnique I)
    (win bad : Nat → List V) (hw : Surplus I win bad)
    (hex : ∀ x, ∃ n, x ∈ win n ∧ x ∉ bad n)
    (u v : V → A) (huv : LocalUnique I u v)
    (hs : ∀ x ∈ win 0, u x = v x) :
    u = v := by
  funext x
  obtain ⟨n, hn⟩ := finite_seed I hI win bad hw hex x
  exact agree_built I (win 0) u v huv hs n x hn

end CapSeed101

#print axioms CapSeed101.clean_sublist
#print axioms CapSeed101.two_clean
#print axioms CapSeed101.built_at
#print axioms CapSeed101.finite_seed
#print axioms CapSeed101.agree_built
#print axioms CapSeed101.seed_determines
