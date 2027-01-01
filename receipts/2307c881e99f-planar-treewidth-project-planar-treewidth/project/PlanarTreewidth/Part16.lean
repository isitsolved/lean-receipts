import PlanarTreewidth.Part15

/-!
# Movement at the boundary
-/

set_option linter.unusedSectionVars false

-- Planar.SweepExitProfile
section
/-!
# Exit assignments on the dual interface

Record one label per oriented cut occurrence, equal on the two ends of
a dual edge, and one set of exterior labels per active rim. Except at
the named rims the label set is the singleton prescribed by every
incident cut occurrence. All entries off the interface are fixed.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D L : Type} [Fintype D] {σ τ : Perm D}

abbrev Profile (σ : Perm D) (L : Type) :=
  (D → Option L) × (Quotient (orb σ) → Finset L)

structure Valid (σ τ : Perm D) (M : Finset (Quotient (orb σ))) (P : Profile σ L) : Prop where
  unused : ∀ d ∉ moved τ, P.1 d = none
  along : ∀ d, P.1 (τ d) = P.1 d
  outside : ∀ q ∉ active σ τ, P.2 q = ∅
  single : ∀ d ∈ moved τ, Quotient.mk (orb σ) d ∉ M →
    ∃ l, P.1 d = some l ∧ P.2 (Quotient.mk _ d) = {l}

noncomputable def namedEnds (σ τ : Perm D) (M : Finset (Quotient (orb σ))) : Finset D := by
  classical
  exact (moved τ).filter (fun d => Quotient.mk _ d ∈ M)

theorem mem_namedEnds {M : Finset (Quotient (orb σ))} {d : D} :
    d ∈ namedEnds σ τ M ↔ d ∈ moved τ ∧ Quotient.mk _ d ∈ M := by
  classical
  exact mem_filter

noncomputable def sample (q : networks σ τ) : D :=
  (mem_networks.mp q.property).choose

theorem sample_spec (q : networks σ τ) :
    sample q ∈ moved τ ∧ Quotient.mk (conn σ τ) (sample q) = q.val :=
  (mem_networks.mp q.property).choose_spec

abbrev Code (σ τ : Perm D) (M : Finset (Quotient (orb σ))) (L : Type) :=
  (networks σ τ → Option L) × (namedEnds σ τ M → Option L) × (M → Finset L)

noncomputable def encode (σ τ : Perm D) (M : Finset (Quotient (orb σ))) (P : Profile σ L) :
    Code σ τ M L :=
  ⟨fun q => P.1 (sample q),fun d => P.1 d,fun q => P.2 q⟩

theorem moved_next (τ : Perm D) {d : D} (hd : d ∈ moved τ) : τ d ∈ moved τ :=
  mem_moved.mpr fun h => mem_moved.mp hd (τ.injective h)

variable {M : Finset (Quotient (orb σ))} {P Q : Profile σ L}

theorem Valid.agree (hp : Valid σ τ M P) (hq : Valid σ τ M Q)
    (he : encode σ τ M P = encode σ τ M Q)
    {d e : D} (hd : d ∈ moved τ) (hd' : e ∈ moved τ)
    (ho : Quotient.mk (orb σ) d = Quotient.mk _ e) (h : P.1 d = Q.1 d) :
    P.1 e = Q.1 e := by
  by_cases hm : Quotient.mk (orb σ) e ∈ M
  · exact congrFun (Prod.mk.inj (Prod.mk.inj he).2).1
      ⟨e,mem_namedEnds.mpr ⟨hd',hm⟩⟩
  have hn : Quotient.mk (orb σ) d ∉ M := by rwa [ho]
  obtain ⟨a,ha,ha'⟩ := hp.single d hd hn
  obtain ⟨b,hb,hb'⟩ := hq.single d hd hn
  obtain ⟨a',hA,hA'⟩ := hp.single e hd' hm
  obtain ⟨b',hB,hB'⟩ := hq.single e hd' hm
  rw [ho,hA'] at ha'
  rw [ho,hB'] at hb'
  rw [hA,hB,singleton_inj.mp ha',singleton_inj.mp hb',← ha,← hb,h]

end Planar.Sweep.Interface
end

-- Planar.SweepExitReal
section
/-!
# Profiles from actual exterior labels

On the rim permutation σ, every retained dart crosses the known
mask. For each crossing take the corner on the exterior side and
record its label. Both orientations of the crossing have the same
label. A rim is mixed just when it is active and contains more than
one exterior label.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D L : Type} [Fintype D] {σ τ : Perm D} {p : D → Prop} {g : D → L}

structure Exterior (σ τ : Perm D) (p : D → Prop) (g : D → L) : Prop where
  inv : Function.Involutive τ
  transition : ∀ d, d ∈ moved τ ↔ ¬ (p d ↔ p (σ d))
  side : ∀ d ∈ moved τ, p (τ d) ↔ p (σ d)
  label : ∀ d ∈ moved τ, g (τ d) = g (σ d)

noncomputable def outside (σ : Perm D) (p : D → Prop) (d : D) : D := by
  classical
  exact if p d then σ d else d

noncomputable def labels (σ : Perm D) (p : D → Prop) (g : D → L)
    (q : Quotient (orb σ)) : Finset L := by
  classical
  exact (univ.filter fun d => Quotient.mk _ d = q ∧ ¬ p d).image g

theorem mem_labels {q : Quotient (orb σ)} {l : L} :
    l ∈ labels σ p g q ↔ ∃ d, Quotient.mk _ d = q ∧ ¬ p d ∧ g d = l := by
  classical
  simp [labels,and_assoc]

noncomputable def mixed (σ τ : Perm D) (p : D → Prop) (g : D → L) :=
  (active σ τ).filter (fun q => 2 ≤ (labels σ p g q).card)

noncomputable def profile (σ τ : Perm D) (p : D → Prop) (g : D → L) : Profile σ L := by
  classical
  exact ⟨fun d => if d ∈ moved τ then some (g (outside σ p d)) else none,
    fun q => if q ∈ active σ τ then labels σ p g q else ∅⟩

theorem profile_edge {d : D} (hd : d ∈ moved τ) :
    (profile σ τ p g).1 d = some (g (outside σ p d)) := by
  classical
  simp [profile,mem_moved.mp hd]

theorem profile_rim {q : Quotient (orb σ)} (hq : q ∈ active σ τ) :
    (profile σ τ p g).2 q = labels σ p g q := by
  classical
  simp [profile,hq]

theorem Exterior.other (h : Exterior σ τ p g) {d : D} (hd : d ∈ moved τ) :
    p (τ d) ↔ ¬ p d := by
  have hh := (h.transition d).mp hd
  rw [h.side d hd]
  exact ⟨fun ht hp => hh (iff_of_true hp ht),fun hp => Classical.byContradiction
    (fun ht => hh (iff_of_false hp ht))⟩

theorem Exterior.corner (h : Exterior σ τ p g) {d : D} (hd : d ∈ moved τ) :
    Quotient.mk (orb σ) (outside σ p d) = Quotient.mk _ d ∧ ¬ p (outside σ p d) := by
  classical
  by_cases hp : p d
  · have hh : ¬ p (σ d) := fun h' => (h.transition _).mp hd (iff_of_true hp h')
    simpa [outside,hp] using And.intro (Quotient.sound (orb_apply σ d)) hh
  · simp [outside,hp]

theorem Exterior.same (h : Exterior σ τ p g) {d : D} (hd : d ∈ moved τ) :
    g (outside σ p (τ d)) = g (outside σ p d) := by
  classical
  by_cases hp : p d
  · simpa [outside,h.other hd,hp] using h.label d hd
  · have hh := h.label (τ d) (moved_next τ hd)
    simpa [outside,h.other hd,hp,h.inv d] using hh.symm

end Planar.Sweep.Interface
end

-- Planar.SweepExitUnique
section
/-!
# Uniqueness from sampled exit labels

Knowledge of all corner labels at a mixed rim propagates through
adjacent dual edges. On every other rim, agreement at one corner
forces agreement throughout the rim. It suffices to start at one
sample per nonempty component.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D L : Type} [Fintype D] {σ τ : Perm D}
  {M : Finset (Quotient (orb σ))} {P Q : Profile σ L}

theorem Valid.unique (hp : Valid σ τ M P) (hq : Valid σ τ M Q)
    (he : encode σ τ M P = encode σ τ M Q) : P = Q := by
  let agree := fun d => P.1 d = Q.1 d
  let good := fun d => ∀ e ∈ moved τ, orb σ e d → agree e
  have hh (d : D) (hd : d ∈ moved τ) : good d ↔ agree d := by
    refine ⟨fun h => h d hd ((orb _).refl d),?_⟩
    exact fun h e he' ho => hp.agree hq he hd he' (Quotient.sound ((orb _).symm ho)) h
  have hv (d : D) : good (σ d) = good d := by
    apply propext
    exact ⟨fun h e ht ho => h e ht ((orb _).trans ho ((orb _).symm (orb_apply σ d))),
      fun h e ht ho => h e ht ((orb _).trans ho (orb_apply σ d))⟩
  have ht (d : D) : good (τ d) = good d := by
    by_cases h : τ d = d
    · rw [h]
    have hd := mem_moved.mpr h
    have ha : agree (τ d) = agree d := by unfold agree; rw [hp.along,hq.along]
    exact (propext (hh _ (moved_next τ hd))).trans (ha.trans (propext (hh _ hd).symm))
  have hc : ∀ a b, conn σ τ a b → good a = good b := by
    refine closure_orbit_le (t := Setoid.ker good) ?_
    rintro g (rfl|rfl) d
    · exact hv d
    · exact ht d
  have hall (d : D) : P.1 d = Q.1 d := by
    by_cases hd : d ∈ moved τ
    · let q : networks σ τ := ⟨Quotient.mk _ d,mem_networks.mpr ⟨d,hd,rfl⟩⟩
      obtain ⟨ha,hb⟩ := sample_spec q
      have hh' : agree (sample q) := congrFun (Prod.mk.inj he).1 q
      have h := hc (sample q) d (Quotient.exact hb)
      exact (hh _ hd).mp (h.mp ((hh _ ha).mpr hh'))
    · rw [hp.unused _ hd,hq.unused _ hd]
  refine Prod.ext (funext hall) (funext ?_)
  intro q
  by_cases hm : q ∈ M
  · exact congrFun (Prod.mk.inj (Prod.mk.inj he).2).2 ⟨q,hm⟩
  by_cases ha : q ∈ active σ τ
  · obtain ⟨d,hd,rfl⟩ := mem_active.mp ha
    obtain ⟨a,ha,ha'⟩ := hp.single d hd hm
    obtain ⟨b,hb,hb'⟩ := hq.single d hd hm
    have hh := hall d
    rw [ha,hb] at hh
    rw [ha',hb',Option.some.inj hh]
  · rw [hp.outside _ ha,hq.outside _ ha]

end Planar.Sweep.Interface
end

-- Planar.SweepExitEnds
section
/-!
# Number of incidences at named rims

Every rim of degree two contributes at most two labels. The total
cost of all higher degrees is already bounded by the binary rank
estimate, independently of the chosen rims.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D : Type} [Fintype D]

theorem named_bound (σ τ : Perm D) (M : Finset (Quotient (orb σ))) :
    (namedEnds σ τ M).card ≤ 2 * M.card + branchDegree σ τ := by
  classical
  let A := M ∩ active σ τ
  let f := Quotient.mk (orb σ)
  have he (d : D) (hd : d ∈ namedEnds σ τ M) : f d ∈ A :=
    mem_inter.mpr ⟨(mem_namedEnds.mp hd).2,mem_active.mpr
      ⟨d,(mem_namedEnds.mp hd).1,rfl⟩⟩
  have hc : (namedEnds σ τ M).card ≤ ∑ q ∈ A, degree σ τ q := by
    rw [card_eq_sum_card_fiberwise (s := namedEnds σ τ M) (t := A) (f := f) he]
    apply sum_le_sum
    intro q _
    apply card_le_card
    intro d hd
    exact mem_corners.mpr ⟨(mem_namedEnds.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  have hh : ∑ q ∈ A, degree σ τ q ≤ ∑ q ∈ A, (2 +
      if 3 ≤ degree σ τ q then degree σ τ q else 0) := by
    apply sum_le_sum
    intro q _
    split <;> omega
  rw [sum_add_distrib,← sum_filter,sum_const_nat (fun _ _ => rfl),Nat.mul_comm] at hh
  have h₁ : A.card ≤ M.card := card_le_card inter_subset_left
  have hs : A.filter (fun q => 3 ≤ degree σ τ q) ⊆ branches σ τ := by
    intro q hq
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hq).1).2,(mem_filter.mp hq).2⟩
  have h₂ : (∑ q ∈ A with 3 ≤ degree σ τ q, degree σ τ q) ≤ branchDegree σ τ :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  omega

end Planar.Sweep.Interface
end

-- Planar.SweepExitCount
section
/-!
# Number of profiles for a fixed choice of named rims

Only the number of labels, the interface rank, and the number of
mixed rims enter this bound. In particular the other rims may be
arbitrarily numerous.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D L : Type} [Fintype D] [Fintype L] {σ τ : Perm D}
  {M : Finset (Quotient (orb σ))} {P : Profile σ L} {r m : ℕ}

noncomputable def candidates (σ τ : Perm D) (L : Type) [Fintype L]
    (M : Finset (Quotient (orb σ))) : Finset (Profile σ L) := by
  classical
  exact univ.filter (Valid σ τ M)

theorem mem_candidates : P ∈ candidates σ τ L M ↔ Valid σ τ M P := by
  classical
  simp [candidates]

def profileBound (b r m : ℕ) :=
  (b + 1) ^ r * ((b + 1) ^ (2 * m + 4 * r) * (2 ^ b) ^ m)

theorem candidate_count (L : Type) [Fintype L] (hn : (networks σ τ).card ≤ r)
    (hb : branchDegree σ τ ≤ 4 * r) (hm : M.card ≤ m) :
    (candidates σ τ L M).card ≤ profileBound (Fintype.card L) r m := by
  classical
  let f (z : candidates σ τ L M) := encode σ τ M z.val
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext ((mem_candidates.mp x.property).unique (mem_candidates.mp y.property) he)
  have hc := Fintype.card_le_of_injective f hi
  simp only [Code,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_finset,Fintype.card_option] at hc
  have hh : (namedEnds σ τ M).card ≤ 2 * m + 4 * r := by
    have := named_bound σ τ M
    omega
  apply hc.trans
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) hn)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) hh)
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hm))

end Planar.Sweep.Interface
end

-- Planar.SweepExitMarks
section
/-!
# Naming mixed rims by occurrences

A name is a dart on the rim, so it may carry a prescribed witness as
well as identify the rim. Empty slots permit using fewer than the
given bound on the number of mixed rims.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D : Type} [Fintype D] {σ : Perm D} {m : ℕ}

abbrev Marks (D : Type) (m : ℕ) := Fin m → Option D

noncomputable def names (σ : Perm D) (f : Marks D m) : Finset (Quotient (orb σ)) := by
  classical
  exact univ.filter (fun q => ∃ i d, f i = some d ∧ Quotient.mk _ d = q)

theorem mem_names {f : Marks D m} {q : Quotient (orb σ)} :
    q ∈ names σ f ↔ ∃ i d, f i = some d ∧ Quotient.mk _ d = q := by
  classical
  simp [names]

theorem names_card (σ : Perm D) (f : Marks D m) : (names σ f).card ≤ m := by
  classical
  let g (i : Fin m) := (f i).map (Quotient.mk (orb σ))
  have hs : (names σ f).image some ⊆ univ.image g := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨i,d,hi,rfl⟩ := mem_names.mp hq
    exact mem_image.mpr ⟨i,mem_univ _,by simp [g,hi]⟩
  have hc := (card_le_card hs).trans card_image_le
  rw [card_image_of_injective _ (Option.some_injective _),card_univ,Fintype.card_fin] at hc
  exact hc

theorem mark_all {M : Finset (Quotient (orb σ))} (hm : M.card ≤ m) (p : D → Prop)
    (hp : ∀ q ∈ M, ∃ d, Quotient.mk _ d = q ∧ p d) :
    ∃ f : Marks D m, names σ f = M ∧ (∀ i d, f i = some d → p d) ∧
      ∀ q ∈ M, ∃ i d,
      f i = some d ∧ Quotient.mk _ d = q ∧ p d := by
  classical
  obtain ⟨e⟩ : Nonempty (M ↪ Fin m) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_coe,Fintype.card_fin])
  choose a ha hb using (fun q : M => hp _ q.property)
  let f : Marks D m := fun i =>
    if h : ∃ q, e q = i then some (a h.choose) else none
  have he (q : M) : f (e q) = some (a q) := by
    unfold f
    split
    · rename_i h
      rw [e.injective h.choose_spec]
    · rename_i h
      exact (h ⟨q,rfl⟩).elim
  have hj : ∀ q ∈ M, ∃ i d, f i = some d ∧ Quotient.mk _ d = q ∧ p d :=
    fun q hq => ⟨e ⟨q,hq⟩,a ⟨q,hq⟩,he _,ha _,hb _⟩
  have hs (i : Fin m) (d : D) (hd : f i = some d) : p d := by
    unfold f at hd
    split at hd
    · rw [← Option.some.inj hd]
      exact hb _
    · contradiction
  refine ⟨f,?_,hs,hj⟩
  ext q
  rw [mem_names]
  constructor
  · rintro ⟨i,d,hd,rfl⟩
    unfold f at hd
    split at hd
    · rename_i h
      rw [← Option.some.inj hd,ha]
      exact h.choose.property
    · contradiction
  · intro hq
    obtain ⟨i,d,hi,hd,_⟩ := hj _ hq
    exact ⟨i,d,hi,hd⟩

end Planar.Sweep.Interface
end

-- Planar.SweepExitProposals
section
/-!
# A finite list for all mixed-rim choices

The list depends only on the rotation, the interface, the label type
and the bound on mixed rims. Its cardinality is at most a constant
times the m-th power of the number of dart names plus one.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D L : Type} [Fintype D] [Fintype L] {σ τ : Perm D}
  {m r : ℕ} {P : Profile σ L} {f : Marks D m}

noncomputable def proposals (σ τ : Perm D) (L : Type) [Fintype L] (m : ℕ) :
    Finset (Marks D m × Profile σ L) := by
  classical
  exact univ.biUnion (fun f : Marks D m => (candidates σ τ L (names σ f)).image (Prod.mk f))

theorem mem_proposals : (f,P) ∈ proposals σ τ L m ↔ Valid σ τ (names σ f) P := by
  classical
  simp [proposals,mem_candidates]

theorem proposal_count (L : Type) [Fintype L] (m : ℕ)
    (hn : (networks σ τ).card ≤ r) (hb : branchDegree σ τ ≤ 4 * r) :
    (proposals σ τ L m).card ≤ (Fintype.card D + 1) ^ m * profileBound (Fintype.card L) r m := by
  classical
  have hh : (univ : Finset (Marks D m)).card = (Fintype.card D + 1) ^ m := by
    rw [card_univ,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
  rw [← hh]
  apply card_biUnion_le_card_mul
  intro f _
  exact card_image_le.trans (candidate_count L hn hb (names_card σ f))

theorem Valid.proposed {M : Finset (Quotient (orb σ))} (h : Valid σ τ M P) (hm : M.card ≤ m)
    (p : D → Prop) (hp : ∀ q ∈ M, ∃ d, Quotient.mk _ d = q ∧ p d) :
    ∃ f : Marks D m, (f,P) ∈ proposals σ τ L m ∧ (∀ i d, f i = some d → p d) ∧
      ∀ q ∈ M, ∃ i d,
      f i = some d ∧ Quotient.mk _ d = q ∧ p d := by
  obtain ⟨f,he,hs,hh⟩ := mark_all hm p hp
  exact ⟨f,mem_proposals.mpr (by rwa [he]),hs,hh⟩

end Planar.Sweep.Interface
end

-- Planar.SweepExitCoverage
section
/-!
# Coverage of actual exit profiles

Every site partition of the outside determines an entry on the
list, provided the number of mixed rims is at most the given bound.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D L : Type} [Fintype D] {σ τ : Perm D} {p : D → Prop} {g : D → L} {m : ℕ}

theorem Exterior.valid (h : Exterior σ τ p g) :
    Valid σ τ (mixed σ τ p g) (profile σ τ p g) := by
  classical
  constructor
  · intro d hd
    simp only [profile,hd,↓reduceIte]
  · intro d
    by_cases hd : d ∈ moved τ
    · rw [profile_edge (moved_next τ hd),profile_edge hd,h.same hd]
    · rw [not_not.mp (mt mem_moved.mpr hd)]
  · intro q hq
    simp [profile,hq]
  · intro d hd hn
    have ha : Quotient.mk (orb σ) d ∈ active σ τ := mem_active.mpr ⟨d,hd,rfl⟩
    have h₁ : (labels σ p g (Quotient.mk _ d)).card ≤ 1 := by
      by_contra! hh
      exact hn (mem_filter.mpr ⟨ha,hh⟩)
    have h₂ : g (outside σ p d) ∈ labels σ p g (Quotient.mk _ d) :=
      mem_labels.mpr ⟨_,(h.corner hd).1,(h.corner hd).2,rfl⟩
    refine ⟨_,profile_edge hd,?_⟩
    rw [profile_rim ha]
    exact Subset.antisymm (fun x hx => mem_singleton.mpr (card_le_one.mp h₁ _ hx _ h₂))
      (singleton_subset_iff.mpr h₂)

theorem exterior_dual (hi : Function.Involutive τ) (p : D → Prop) (g : D → L)
    (hp : ∀ d, p (σ d) ↔ p d) (hg : ∀ d, g (σ d) = g d) :
    Exterior (σ * τ) (dual hi p) p g := by
  refine ⟨keep_inv hi (crossing_stable hi p),?_,?_,?_⟩
  · intro d
    rw [moved_dual,Perm.mul_apply,hp,ne_eq,eq_iff_iff]
  · intro d hd
    rw [dual,keep_eq _ _ ((moved_dual hi p d).mp hd),Perm.mul_apply,hp]
  · intro d hd
    rw [dual,keep_eq _ _ ((moved_dual hi p d).mp hd),Perm.mul_apply,hg]

variable [Fintype L]

theorem Exterior.covered (h : Exterior σ τ p g) (hm : (mixed σ τ p g).card ≤ m) :
    ∃ f, (f,profile σ τ p g) ∈ proposals σ τ L m := by
  obtain ⟨f,hf,_⟩ := h.valid.proposed hm (fun _ => True) (fun q _ =>
    ⟨q.out,Quotient.out_eq _,trivial⟩)
  exact ⟨f,hf⟩

end Planar.Sweep.Interface
end

-- Planar.SweepExitRepresentatives
section
/-!
# Recovering representatives for two exterior parts

Every active rim has an exterior corner at a crossing. Prescribe
a corner of the opposite label as its identifier when both labels
occur. The known rotation and the proposal then determine a
representative of each label, independently of the unknown partition.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D : Type} [Fintype D] {σ τ : Perm D} {p : D → Prop} {g : D → Bool} {m : ℕ}

noncomputable def first (q : active σ τ) : D :=
  (mem_active.mp q.property).choose

theorem first_spec (q : active σ τ) :
    first q ∈ moved τ ∧ Quotient.mk (orb σ) (first q) = q.val :=
  (mem_active.mp q.property).choose_spec

def second (σ τ : Perm D) (p : D → Prop) (g : D → Bool) (d : D) : Prop :=
  ¬ p d ∧ ∀ q : active σ τ, Quotient.mk _ d = q.val →
    g d ≠ g (outside σ p (first q))

theorem second_exists (q : Quotient (orb σ)) (hq : q ∈ mixed σ τ p g) :
    ∃ d, Quotient.mk _ d = q ∧ second σ τ p g d := by
  obtain ⟨ha,hc⟩ := mem_filter.mp hq
  let a : active σ τ := ⟨q,ha⟩
  let b := g (outside σ p (first a))
  have hh : ∃ l ∈ labels σ p g q, l ≠ b := by
    by_contra hn
    have hu : ∀ l ∈ labels σ p g q, l = b :=
      fun l hl => Classical.byContradiction fun he => hn ⟨l,hl,he⟩
    have h₁ : (labels σ p g q).card ≤ 1 :=
      card_le_one.mpr (fun x hx y hy => (hu x hx).trans (hu y hy).symm)
    omega
  obtain ⟨l,hl,hn⟩ := hh
  obtain ⟨d,hd,hd',rfl⟩ := mem_labels.mp hl
  refine ⟨d,hd,hd',?_⟩
  intro r hr
  have he : r = a := Subtype.ext (hr.symm.trans hd)
  rw [he]
  exact hn

noncomputable def representative (p : D → Prop) (f : Marks D m)
    (P : Profile σ Bool) (q : active σ τ) (l : Bool) : D := by
  classical
  exact if P.1 (first q) = some l then outside σ p (first q)
    else if h : ∃ d, (∃ i, f i = some d) ∧ Quotient.mk (orb σ) d = q.val
    then h.choose else outside σ p (first q)

private theorem other_label {x y z : Bool} (h : x ≠ y) (h' : y ≠ z) : x = z := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem Exterior.represented (h : Exterior σ τ p g) (hm : (mixed σ τ p g).card ≤ m) :
    ∃ f, (f,profile σ τ p g) ∈ proposals σ τ Bool m ∧
      ∀ q : active σ τ, ∀ l ∈ labels σ p g q.val,
        let d := representative p f (profile σ τ p g) q l
        Quotient.mk (orb σ) d = q.val ∧ ¬ p d ∧ g d = l := by
  classical
  obtain ⟨f,hf,hs,hh⟩ := h.valid.proposed hm (second σ τ p g) second_exists
  refine ⟨f,hf,?_⟩
  intro q l hl
  obtain ⟨ha,hb⟩ := first_spec q
  obtain ⟨hc,hd⟩ := h.corner ha
  have hq := hc.trans hb
  dsimp only [representative]
  split
  · rename_i he
    rw [profile_edge ha] at he
    exact ⟨hq,hd,Option.some.inj he⟩
  · rename_i hn
    rw [profile_edge ha] at hn
    have hne : g (outside σ p (first q)) ≠ l := fun he => hn (congrArg some he)
    have hm' : q.val ∈ mixed σ τ p g := by
      refine mem_filter.mpr ⟨q.property,?_⟩
      by_contra! hlt
      exact hne (card_le_one.mp (show (labels σ p g q.val).card ≤ 1 by omega)
        _ (mem_labels.mpr ⟨_,hq,hd,rfl⟩) _ hl)
    obtain ⟨i,d,hi,he,_⟩ := hh q.val hm'
    split
    · rename_i h'
      obtain ⟨⟨j,hj⟩,hq'⟩ := h'.choose_spec
      obtain ⟨hd',hn'⟩ := hs j _ hj
      have hne' := hn' q hq'
      exact ⟨hq',hd',other_label hne' hne⟩
    · rename_i h'
      exact (h' ⟨d,⟨i,hi⟩,he⟩).elim

end Planar.Sweep.Interface
end

-- Planar.SweepInterfaceResult
section
/-!
# Rank and branch bounds in terms of actual cell components

For a connected site graph with at least one site, the rank of the
dual interface equals the total number of ordinary cell components
minus one. In the binary case only the component counts of the mask
and of its complement enter the bound.
-/

namespace Planar.Sweep.Interface

open Finset Demand Equiv Rotation

variable {V D C : Type} [Fintype D] [Fintype V] [DecidableEq V] [Nonempty V]
  {es : Edges V} {σ τ : Perm D} {v : D → V}

theorem RotationMap.connected (h : RotationMap es σ τ v) (hc : Connects es) :
    comps σ τ = 1 := by
  obtain ⟨d,_⟩ := h.onto (Classical.choice ‹Nonempty V›)
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quotient.mk _ d,?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | _ e =>
    exact Quotient.sound (h.lift τ (fun _ _ _ => rfl) (spans_ordinary.mp (spans_univ hc))
      (mem_univ (v e)) (mem_univ (v d)))

noncomputable def edgeCount (τ : Perm D) := (moved τ).card / 2

theorem RotationMap.partition (h : RotationMap es σ τ v) (hc : Connects es) (c : V → C) :
    let β := dual h.inv (c ∘ v)
    let r := (pieces es c).card
    edgeCount β + (networks (σ * τ) β).card + 1 = r + (active (σ * τ) β).card ∧
    (∀ q ∈ active (σ * τ) β, 2 ≤ degree (σ * τ) β q) ∧
    (networks (σ * τ) β).card ≤ r - 1 ∧ branchDegree (σ * τ) β ≤ 6 * (r - 1) := by
  have hv (d : D) : (c ∘ v) (σ d) = (c ∘ v) d :=
    congrArg c ((h.vertices ..).mp (orb_apply σ d))
  have hh := Interface.partition h.flat h.inv (c ∘ v) hv
  dsimp only at hh ⊢
  rw [h.connected hc,h.cell_count] at hh
  refine ⟨?_,dual_degree h.inv _ hv,hh.2⟩
  unfold edgeCount
  omega

theorem RotationMap.binary (h : RotationMap es σ τ v) (hc : Connects es) (X : Finset V) :
    let β := dual h.inv ((· ∈ X) ∘ v)
    let r := (components es X).card + (components es Xᶜ).card
    edgeCount β + (networks (σ * τ) β).card + 1 = r + (active (σ * τ) β).card ∧
    (∀ q ∈ active (σ * τ) β, 2 ≤ degree (σ * τ) β q) ∧
    (∀ q, ∃ n, degree (σ * τ) β q = 2 * n) ∧
    (networks (σ * τ) β).card ≤ r - 1 ∧ branchDegree (σ * τ) β ≤ 4 * (r - 1) := by
  have ha := h.partition hc (· ∈ X)
  have hb := Interface.binary h.flat h.inv ((· ∈ X) ∘ v) (fun d =>
    Iff.of_eq (congrArg (· ∈ X) ((h.vertices ..).mp (orb_apply σ d))))
  dsimp only at ha ⊢
  rw [binary_count] at ha
  rw [h.connected hc,h.cell_count,binary_count] at hb
  exact ⟨ha.1,ha.2.1,hb.1,ha.2.2.1,hb.2⟩

end Planar.Sweep.Interface
end

-- Planar.SweepExitResult
section
/-!
# Exit classification on a known ordinary cut

Only the rotation, the mask, the label type, and the bound on mixed
rims are used to form the list. Its size is controlled by the total
number of ordinary components on the two shores. For two parts the
same list supplies representatives on every active rim.
-/

namespace Planar.Sweep.Interface

open Finset Demand Rotation Equiv

variable {V D L : Type} [Fintype D] {es : Edges V}
  {σ τ : Perm D} {v : D → V} {X : Finset V} {m r : ℕ}

namespace RotationMap

noncomputable abbrev exits (h : RotationMap es σ τ v) (X : Finset V) :=
  dual h.inv ((· ∈ X) ∘ v)

noncomputable abbrev assignments (h : RotationMap es σ τ v) (X : Finset V) (L : Type)
    [Fintype L] (m : ℕ) := proposals (σ * τ) (h.exits X) L m

theorem exterior (h : RotationMap es σ τ v) (X : Finset V) (g : V → L) :
    Exterior (σ * τ) (h.exits X) ((· ∈ X) ∘ v) (g ∘ v) :=
  exterior_dual h.inv _ _
    (fun d => Iff.of_eq (congrArg (· ∈ X) ((h.vertices ..).mp (orb_apply σ d))))
    (fun d => congrArg g ((h.vertices ..).mp (orb_apply σ d)))

theorem covers [Fintype L] (h : RotationMap es σ τ v) (g : V → L)
    (hm : (mixed (σ * τ) (h.exits X) ((· ∈ X) ∘ v) (g ∘ v)).card ≤ m) :
    ∃ f, (f,profile (σ * τ) (h.exits X) ((· ∈ X) ∘ v) (g ∘ v)) ∈ h.assignments X L m :=
  (h.exterior X g).covered hm

theorem representatives (h : RotationMap es σ τ v) (g : V → Bool)
    (hm : (mixed (σ * τ) (h.exits X) ((· ∈ X) ∘ v) (g ∘ v)).card ≤ m) :
    let P := profile (σ * τ) (h.exits X) ((· ∈ X) ∘ v) (g ∘ v)
    ∃ f, (f,P) ∈ h.assignments X Bool m ∧
      ∀ q : active (σ * τ) (h.exits X), ∀ l ∈ P.2 q.val,
        let d := representative ((· ∈ X) ∘ v) f P q l
        Quotient.mk (orb (σ * τ)) d = q.val ∧ v d ∉ X ∧ g (v d) = l := by
  obtain ⟨f,hf,hr⟩ := (h.exterior X g).represented hm
  refine ⟨f,hf,?_⟩
  intro q l hl
  exact hr q l (by rwa [← profile_rim q.property])

variable [Fintype V] [Nonempty V] [DecidableEq V]

theorem size (h : RotationMap es σ τ v) (hc : Connects es) (L : Type) [Fintype L]
    (m : ℕ) (hr : (components es X).card + (components es Xᶜ).card ≤ r + 1) :
    (h.assignments X L m).card ≤ (Fintype.card D + 1) ^ m *
      profileBound (Fintype.card L) r m := by
  obtain ⟨_,_,_,hn,hb⟩ := h.binary hc X
  exact proposal_count L m (hn.trans (by omega)) (hb.trans (by omega))

end RotationMap

end Planar.Sweep.Interface
end

-- Planar.SweepInterfaceIncidence
section
/-!
# Distinct components on a two-shore rim force branching

Suppose a rim sees only the center I and one outside shore U.
Whenever a component of I changes membership along the rim, the
other endpoint is in U. Thus different components of I use disjoint
sets of crossing occurrences. Two such components already force
degree at least four on the binary dual cut of U.
-/

namespace Planar.Sweep.Interface.RotationMap

open Finset Demand Rotation Equiv

variable {V D : Type} [Fintype D] [DecidableEq V] {σ τ : Perm D}
  {v : D → V} {es : Edges V} {q : Quotient (orb (σ * τ))}
  {I U C E : Finset V} {d : D}

theorem component_step (h : RotationMap es σ τ v)
    (hc : Component es C I)
    (hr : rim v q ⊆ I ∪ U)
    (he : d ∈ changes (σ * τ) q (fun a => v a ∈ C)) :
    (v d ∈ C ∧ v ((σ * τ) d) ∈ U) ∨ (v ((σ * τ) d) ∈ C ∧ v d ∈ U) := by
  obtain ⟨hq,hn⟩ := mem_changes.mp he
  obtain ⟨hx,hy⟩ := rim_pair (v := v) hq
  have hh : Disjoint C (I \ C) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  by_cases ha : v d ∈ C
  · have hb : v ((σ * τ) d) ∉ C := fun hb => hn (iff_of_true ha hb)
    exact .inl ⟨ha,(mem_union.mp (hr hy)).resolve_left
      (fun hi => h.no_step hc.closed hh ha (mem_sdiff.mpr ⟨hi,hb⟩))⟩
  · have hb : v ((σ * τ) d) ∈ C := by
      by_contra hb
      exact hn (iff_of_false ha hb)
    have ht : ¬ Links es (I \ C) C := fun he => hc.closed he.symm
    exact .inr ⟨hb,(mem_union.mp (hr hx)).resolve_left
      (fun hi => h.no_step ht hh.symm (mem_sdiff.mpr ⟨hi,ha⟩) hb)⟩

theorem component_corners (h : RotationMap es σ τ v)
    (hc : Component es C I) (hd : Disjoint I U) (hr : rim v q ⊆ I ∪ U) :
    changes (σ * τ) q (fun a => v a ∈ C) ⊆ corners (σ * τ) (h.exits U) q := by
  intro d he
  have ha := (mem_changes.mp he).1
  apply mem_corners.mpr
  refine ⟨?_,ha⟩
  rw [exits,moved_dual,Function.comp_apply,Function.comp_apply,← h.next]
  rcases h.component_step hc hr he with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact fun he => disjoint_left.mp hd (hc.subset hx) (he.mpr hy)
  · exact fun he => disjoint_left.mp hd (hc.subset hy) (he.mp hx)

theorem separate_changes (h : RotationMap es σ τ v)
    (hc : Component es C I) (he : Component es E I) (hn : C ≠ E)
    (hd : Disjoint I U) (hr : rim v q ⊆ I ∪ U) :
    Disjoint (changes (σ * τ) q (fun a => v a ∈ C))
      (changes (σ * τ) q (fun a => v a ∈ E)) := by
  apply disjoint_left.mpr
  intro d h₁ h₂
  rcases h.component_step hc hr h₁ with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;>
    rcases h.component_step he hr h₂ with ⟨hx',hy'⟩ | ⟨hy',hx'⟩
  · exact disjoint_left.mp (hc.disjoint he hn) hx hx'
  · exact disjoint_left.mp hd (hc.subset hx) hx'
  · exact disjoint_left.mp hd (hc.subset hy) hy'
  · exact disjoint_left.mp (hc.disjoint he hn) hy hy'

theorem branching (h : RotationMap es σ τ v)
    (hc : Component es C I) (he : Component es E I) (hn : C ≠ E)
    (hd : Disjoint I U) (hr : rim v q ⊆ I ∪ U)
    (h₁ : Split (rim v q) C) (h₂ : Split (rim v q) E) :
    4 ≤ degree (σ * τ) (h.exits U) q := by
  classical
  have hh := card_le_card (union_subset (h.component_corners hc hd hr)
    (h.component_corners he hd hr))
  rw [card_union_of_disjoint (h.separate_changes hc he hn hd hr)] at hh
  have := rim_changes h₁
  have := rim_changes h₂
  unfold degree
  omega

end Planar.Sweep.Interface.RotationMap
end

-- Planar.SweepRimBudget
section
/-!
# The cost of joining through a rim

If a rim touches k distinct ordinary components of one shore, it
has at least 2k transitions unless k is zero or one. Charging k−1
to that rim whenever k is positive uses at most the total binary
excess. This estimate treats all components on a face simultaneously.
-/

namespace Planar.Sweep.Interface

open Finset Demand Rotation Equiv

variable {V D : Type} [Fintype D] [DecidableEq V]
  {σ τ : Perm D} {v : D → V} {es : Edges V}
  {q : Quotient (orb (σ * τ))} {I U : Finset V}
  {t : Finset (Finset V)}

noncomputable def touched (v : D → V) (t : Finset (Finset V))
    {ρ : Perm D} (q : Quotient (orb ρ)) : Finset (Finset V) := by
  classical
  exact t.filter (fun C => ¬ Disjoint (rim v q) C)

theorem mem_touched {ρ : Perm D} {q : Quotient (orb ρ)} {C : Finset V} :
    C ∈ touched v t q ↔ C ∈ t ∧ ¬ Disjoint (rim v q) C := by
  classical
  exact mem_filter

theorem RotationMap.touched_cost (h : RotationMap es σ τ v)
    (ht : ∀ C ∈ t, Component es C I) (hd : Disjoint I U) (hr : rim v q ⊆ I ∪ U)
    (hn : 2 ≤ (touched v t q).card) :
    2 * (touched v t q).card ≤ degree (σ * τ) (h.exits U) q := by
  classical
  let T := touched v t q
  let f := fun C : Finset V => changes (σ * τ) q (fun a => v a ∈ C)
  have hc (C : Finset V) (hC : C ∈ T) := ht C (mem_touched.mp hC).1
  have hh (C : Finset V) (hC : C ∈ T) : 2 ≤ (f C).card := by
    obtain ⟨E,hE,hne⟩ : ∃ E ∈ T, E ≠ C := by
      by_contra hn'
      have h₁ : T ⊆ {C} := fun E h => mem_singleton.mpr (Classical.byContradiction
        (fun he => hn' ⟨E,h,he⟩))
      have h₂ := card_le_card h₁
      rw [card_singleton] at h₂
      change 2 ≤ T.card at hn
      omega
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (mem_touched.mp hC).2
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp (mem_touched.mp hE).2
    exact rim_changes ⟨⟨x,hx,hx'⟩,y,hy,
      disjoint_left.mp ((hc E hE).disjoint (hc C hC) hne) hy'⟩
  have hp : (T : Set (Finset V)).PairwiseDisjoint f :=
    fun C hC E hE hn => h.separate_changes (hc C hC) (hc E hE) hn hd hr
  have hs : T.biUnion f ⊆ corners (σ * τ) (h.exits U) q := by
    intro d he
    obtain ⟨C,hC,hh'⟩ := mem_biUnion.mp he
    exact h.component_corners (hc C hC) hd hr hh'
  have he := card_le_card hs
  rw [card_biUnion hp] at he
  have hl := sum_le_sum hh
  rw [sum_const_nat (fun _ _ => rfl),Nat.mul_comm] at hl
  exact hl.trans he

end Planar.Sweep.Interface
end

-- Planar.SweepRimTotal
section
/-!
# Total cost of overt joins on a binary interface

Only the ordinary components of the two shores enter this bound.
A face may be counted even when other faces are left unused.
-/

namespace Planar.Sweep.Interface

open Finset Demand Rotation Equiv

variable {V D : Type} [Fintype D] [DecidableEq V]
  {σ τ : Perm D} {v : D → V} {es : Edges V}
  {q : Quotient (orb (σ * τ))} {I U : Finset V}
  {t : Finset (Finset V)}

theorem positive_active {σ τ : Perm D} {q : Quotient (orb σ)} (h : 0 < degree σ τ q) :
    q ∈ active σ τ := by
  obtain ⟨d,hd⟩ := card_pos.mp h
  exact mem_active.mpr ⟨d,mem_corners.mp hd⟩

noncomputable def joinCost (v : D → V) (t : Finset (Finset V))
    {ρ : Perm D} (q : Quotient (orb ρ)) := (touched v t q).card - 1

variable [Fintype V] [Nonempty V]

theorem RotationMap.join_cost (h : RotationMap es σ τ v) (hc : Connects es)
    (ht : ∀ C ∈ t, Component es C I) (s : Finset (Quotient (orb (σ * τ)))) :
    (∑ q ∈ s, joinCost v t q) + 1 ≤ (components es I).card + (components es Iᶜ).card := by
  classical
  let ρ := σ * τ
  let β := h.exits Iᶜ
  let F := active ρ β
  have hd : Disjoint I Iᶜ := disjoint_left.mpr fun _ h h' => mem_compl.mp h' h
  have hr (q : Quotient (orb ρ)) : rim v q ⊆ I ∪ Iᶜ := by
    rw [union_compl]
    exact subset_univ _
  have bound (q : Quotient (orb ρ)) (hn : 2 ≤ (touched v t q).card) :
      2 * (touched v t q).card ≤ degree ρ β q := h.touched_cost ht hd (hr q) hn
  have he : ∑ q ∈ s ∩ F, joinCost v t q = ∑ q ∈ s, joinCost v t q := by
    apply sum_subset inter_subset_left
    intro q hq hn
    unfold joinCost
    by_cases h : 2 ≤ (touched v t q).card
    · exact (hn (mem_inter.mpr ⟨hq,positive_active ((by omega :
        0 < 2 * (touched v t q).card).trans_le (bound q h))⟩)).elim
    · omega
  have hh : (∑ q ∈ s, joinCost v t q) ≤ ∑ q ∈ F, joinCost v t q := by
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => Nat.zero_le _)
  have hc' := h.binary hc Iᶜ
  dsimp only at hc'
  rw [compl_compl] at hc'
  have hu : ∀ q ∈ F, 2 * joinCost v t q + 2 ≤ degree ρ β q := by
    intro q hq
    have hl : 2 ≤ degree ρ β q := hc'.2.1 q hq
    unfold joinCost
    by_cases ht : 2 ≤ (touched v t q).card
    · have := bound q ht
      omega
    · omega
  have hs := sum_le_sum hu
  rw [sum_add_distrib,← mul_sum,sum_const_nat (fun _ _ => rfl),degree_sum] at hs
  have hk : edgeCount β + (networks ρ β).card + 1 =
      (components es Iᶜ).card + (components es I).card + F.card := hc'.1
  unfold edgeCount at hk
  omega

end Planar.Sweep.Interface
end

-- Planar.SweepShoreClosure
section
/-!
# Closing an exterior family under ordinary connectivity

Keep just the components of a domain meeting a specified set. The
number of components cannot exceed that of the specified set when
it lies in the domain.
-/

namespace Planar.Sweep

open Finset Demand

variable {V : Type} [DecidableEq V] {es : Edges V}
  {X Y A B C D E : Finset V} {x : V} {n : ℕ}

noncomputable def shore (es : Edges V) (X A : Finset V) : Finset V := by
  classical
  exact X.filter (fun x => ∃ D, Component es D X ∧ x ∈ D ∧ ¬ Disjoint D A)

theorem mem_shore : x ∈ shore es X A ↔ ∃ D, Component es D X ∧ x ∈ D ∧ ¬ Disjoint D A := by
  classical
  unfold shore
  rw [mem_filter]
  exact ⟨And.right,fun h => ⟨h.elim (fun _ hd => hd.1.subset hd.2.1),h⟩⟩

theorem shore_subset : shore es X A ⊆ X := by
  intro x hx
  obtain ⟨D,hd,hh,_⟩ := mem_shore.mp hx
  exact hd.subset hh

theorem subset_shore (ha : A ⊆ X) : A ⊆ shore es X A := by
  intro x hx
  obtain ⟨D,hd,hh⟩ := Component.covers es (ha hx)
  exact mem_shore.mpr ⟨D,hd,hh,fun h => disjoint_left.mp h hh hx⟩

theorem Component.on_shore (h : Component es D X) (ha : ¬ Disjoint D A) :
    D ⊆ shore es X A := fun _ hx => mem_shore.mpr ⟨D,h,hx,ha⟩

theorem shore_closed : ¬ Links es (shore es X A) (X \ shore es X A) := by
  rintro ⟨⟨x,y⟩,he,h|h⟩
  · obtain ⟨D,hd,hh,ha⟩ := mem_shore.mp h.1
    obtain ⟨hy,hn⟩ := mem_sdiff.mp h.2
    exact hd.closed ⟨_,he,.inl ⟨hh,mem_sdiff.mpr ⟨hy,fun h => hn (hd.on_shore ha h)⟩⟩⟩
  · obtain ⟨D,hd,hh,ha⟩ := mem_shore.mp h.1
    obtain ⟨hx,hn⟩ := mem_sdiff.mp h.2
    exact hd.closed ⟨_,he,.inr ⟨hh,mem_sdiff.mpr ⟨hx,fun h => hn (hd.on_shore ha h)⟩⟩⟩

theorem Few.touching (h : (components es Y).card ≤ n) (hy : Y ⊆ X) :
    Few es X (fun D => ¬ Disjoint D Y) n := by
  apply (Few.all.mpr h).lift
  intro D hd hD
  obtain ⟨E,he,hsub⟩ := hd.contains hy hD
  exact ⟨E,he,trivial,hsub⟩

theorem shore_count (es : Edges V) (ha : A ⊆ X) :
    (components es (shore es X A)).card ≤ (components es A).card := by
  apply Few.all.mp
  apply (Few.touching le_rfl (subset_shore ha)).of_imp
  intro D hd _ hn
  obtain ⟨x,hx⟩ := hd.nonempty
  obtain ⟨C,hc,hx',ha'⟩ := mem_shore.mp (hd.subset hx)
  exact ha' (hn.mono_left (hc.connected.trapped (hc.on_shore ha') hd.closed ⟨x,hx',hx⟩))

theorem component_count_union (es : Edges V) (A B : Finset V) :
    (components es (A ∪ B)).card ≤ (components es A).card + (components es B).card := by
  apply Few.all.mp
  apply (Few.touching le_rfl subset_union_left).combine (Few.touching le_rfl subset_union_right)
  intro D hd _
  obtain ⟨x,hx⟩ := hd.nonempty
  rcases mem_union.mp (hd.subset hx) with ha|hb
  · exact .inl (not_disjoint_iff.mpr ⟨x,hx,ha⟩)
  · exact .inr (not_disjoint_iff.mpr ⟨x,hx,hb⟩)

end Planar.Sweep
end

-- Planar.SweepRimSelection
section
/-!
# Restricting the interface to specified components

Retain a family of whole ordinary components on one shore. Components
left out join the other shore without increasing its component count,
provided at least one component was retained.
-/

namespace Planar.Sweep.Interface

open Finset Demand Rotation Equiv

variable {V D : Type} [DecidableEq V] {es : Edges V}
  {X Y C : Finset V} {t : Finset (Finset V)}

theorem selection_subset (ht : t ⊆ components es X) : t.biUnion id ⊆ X := by
  intro x hx
  obtain ⟨C,hC,hx'⟩ := mem_biUnion.mp hx
  exact (mem_components.mp (ht hC)).subset hx'

theorem selection_component (ht : t ⊆ components es X) (hc : C ∈ t) :
    Component es C (t.biUnion id) :=
  (mem_components.mp (ht hc)).restrict (subset_biUnion_of_mem id hc) (selection_subset ht)

theorem selection_eq (ht : t ⊆ components es X) : components es (t.biUnion id) = t := by
  ext C
  rw [mem_components]
  refine ⟨?_,selection_component ht⟩
  intro h
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨E,hE,he⟩ := mem_biUnion.mp (h.subset hx)
  rwa [h.same (selection_component ht hE) (fun hn => disjoint_left.mp hn hx he)]

theorem selection_closed (ht : t ⊆ components es X) :
    ¬ Links es (t.biUnion id) (X \ t.biUnion id) := by
  rintro ⟨e,he,h|h⟩
  · obtain ⟨C,hC,hh⟩ := mem_biUnion.mp h.1
    have hs : C ⊆ t.biUnion id := subset_biUnion_of_mem id hC
    exact (mem_components.mp (ht hC)).closed
      ⟨_,he,.inl ⟨hh,sdiff_subset_sdiff Subset.rfl hs h.2⟩⟩
  · obtain ⟨C,hC,hh⟩ := mem_biUnion.mp h.1
    have hs : C ⊆ t.biUnion id := subset_biUnion_of_mem id hC
    exact (mem_components.mp (ht hC)).closed
      ⟨_,he,.inr ⟨hh,sdiff_subset_sdiff Subset.rfl hs h.2⟩⟩

variable [Fintype V]

theorem selection_complement (hc : Connects es) (ht : t ⊆ components es X) (hn : t.Nonempty) :
    (components es (t.biUnion id)ᶜ).card ≤ (components es Xᶜ).card := by
  have hh : Xᶜ ⊆ (t.biUnion id)ᶜ := compl_subset_compl.mpr (selection_subset ht)
  apply Few.all.mp
  apply (Few.touching le_rfl hh).of_imp
  intro C hC _ hd
  obtain ⟨D,hD⟩ := hn
  have hn' : (t.biUnion id)ᶜᶜ.Nonempty := by
    rw [compl_compl]
    exact (mem_components.mp (ht hD)).nonempty.mono (subset_biUnion_of_mem id hD)
  have he := hC.exit hc hn'
  rw [compl_compl] at he
  have hs : C ⊆ X \ t.biUnion id := by
    intro x hx
    exact mem_sdiff.mpr ⟨not_not.mp (fun h => disjoint_left.mp hd hx (mem_compl.mpr h)),
      mem_compl.mp (hC.subset hx)⟩
  exact selection_closed ht (he.symm.mono Subset.rfl hs)

variable [Fintype D] [Nonempty V] {σ τ : Perm D} {v : D → V}

theorem RotationMap.selected_cost (h : RotationMap es σ τ v) (hc : Connects es)
    (ht : t ⊆ components es X) (hn : t.Nonempty)
    (s : Finset (Quotient (orb (σ * τ)))) :
    (∑ q ∈ s, joinCost v t q) + 1 ≤ t.card + (components es Xᶜ).card := by
  have hh := h.join_cost hc (fun _ => selection_component ht) s
  rw [selection_eq ht] at hh
  exact hh.trans (Nat.add_le_add_left (selection_complement hc ht hn) _)

end Planar.Sweep.Interface
end

-- Planar.SweepJoinBudget
section
/-!
# Counting the cost of a connected family of joins

A set of k points can add at most k−1 new points to a connected
search that has already reached it. Summing this bound requires no
choice of a spanning tree.
-/

namespace Planar.Sweep

open Finset

variable {V Q : Type} [DecidableEq V] [DecidableEq Q]
  {t u : Finset V} {s : Finset Q} {f : Q → Finset V}

def JoinsAcross (s : Finset Q) (f : Q → Finset V) (w : Finset V) :=
  ∃ q ∈ s, ¬ Disjoint (f q) w ∧ ¬ f q ⊆ w

theorem join_growth (hu : u ⊆ t) (hf : ∀ q ∈ s, f q ⊆ t)
    (hc : ∀ w, u ⊆ w → w ⊂ t → JoinsAcross s f w) :
    t.card ≤ u.card + ∑ q ∈ s, ((f q).card - 1) := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases h : t ⊆ u
    · exact (card_le_card h).trans (Nat.le_add_right ..)
    obtain ⟨q,hq,hn,_⟩ := hc u Subset.rfl ⟨hu,h⟩
    have hs : ∀ w, u ∪ f q ⊆ w → w ⊂ t → JoinsAcross (s.erase q) f w := by
      intro w hw ht
      obtain ⟨r,hr,hd,hn'⟩ := hc w (subset_union_left.trans hw) ht
      have he : r ≠ q := by
        intro he
        subst r
        exact hn' (subset_union_right.trans hw)
      exact ⟨r,mem_erase.mpr ⟨he,hr⟩,hd,hn'⟩
    have hh := ih _ (erase_ssubset hq) (union_subset hu (hf q hq))
      (fun r hr => hf r (mem_erase.mp hr).2) hs
    have hm := card_union_add_card_inter u (f q)
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hn
    have hp : 0 < (u ∩ f q).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx',hx⟩⟩
    rw [← add_sum_erase _ _ hq]
    omega

theorem join_budget (hf : ∀ q ∈ s, f q ⊆ t)
    (hc : ∀ w, w ⊂ t → w.Nonempty → JoinsAcross s f w) :
    t.card ≤ 1 + ∑ q ∈ s, ((f q).card - 1) := by
  by_cases hn : t.Nonempty
  · obtain ⟨a,ha⟩ := hn
    have hh := join_growth (singleton_subset_iff.mpr ha) hf
      (fun w hw h => hc w h ((singleton_nonempty a).mono hw))
    rwa [card_singleton] at hh
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

end Planar.Sweep
end

-- Planar.SweepRimOverlap
section
/-!
# Overlap of two systems of rim joins

Two connected systems use disjoint sets of faces to connect ordinary
components on the same shore. Their overlap, counted in those
ordinary components, is bounded by the number of components on
the opposite shore plus one.
-/

namespace Planar.Sweep.Interface

open Finset Demand Rotation Equiv

variable {V D : Type} [DecidableEq V] [Fintype D]
  {σ τ ρ : Perm D} {v : D → V} {es : Edges V}
  {t u w : Finset (Finset V)} {s p : Finset (Quotient (orb ρ))}

def Carried (v : D → V) (t : Finset (Finset V)) (s : Finset (Quotient (orb ρ))) :=
  ∀ w, w ⊂ t → w.Nonempty → JoinsAcross s (touched v t) w

theorem Carried.count (hc : Carried v t s) (ht : t ⊆ w) :
    t.card ≤ 1 + ∑ q ∈ s, joinCost v w q := by
  classical
  have hh : t.card ≤ 1 + ∑ q ∈ s, joinCost v t q :=
    join_budget (fun _ _ _ h => (mem_touched.mp h).1) hc
  apply hh.trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro q _
  apply Nat.sub_le_sub_right
  apply card_le_card
  intro C hC
  exact mem_touched.mpr ⟨ht (mem_touched.mp hC).1,(mem_touched.mp hC).2⟩

variable [Fintype V] [Nonempty V] {X : Finset V}

theorem RotationMap.overlap (h : RotationMap es σ τ v) (hc : Connects es)
    {s p : Finset (Quotient (orb (σ * τ)))}
    (ht : t ⊆ components es X) (hu : u ⊆ components es X)
    (hs : Carried v t s) (hp : Carried v u p) (hd : Disjoint s p) :
    (t ∩ u).card ≤ (components es Xᶜ).card + 1 := by
  classical
  by_cases hn : (t ∪ u).Nonempty
  · have hh := h.selected_cost hc (union_subset ht hu) hn (s ∪ p)
    rw [sum_union hd] at hh
    have h₁ := hs.count (w := t ∪ u) subset_union_left
    have h₂ := hp.count (w := t ∪ u) subset_union_right
    have h₃ := card_union_add_card_inter t u
    omega
  · have hh : t = ∅ := not_nonempty_iff_eq_empty.mp (fun h => hn (h.mono subset_union_left))
    simp [hh]

end Planar.Sweep.Interface
end

-- Planar.SweepRimWalk
section
/-!
# Projecting a connected drawing to ordinary components

A drawing using only sites in X can move inside an ordinary component
of X, or use one of its specified face centers. Project it to the
components of X that contain its sites. Every proper cut of these
components must then be bridged on a specified rim.
-/

namespace Planar.Sweep.Interface

open Finset Demand Rotation Equiv

variable {V D : Type} [DecidableEq V] [Fintype D]
  {σ τ ρ : Perm D} {v : D → V} {es js : Edges V}
  {X Y A B C : Finset V} {s : Finset (Quotient (orb ρ))}

noncomputable def visits (es : Edges V) (X A : Finset V) : Finset (Finset V) := by
  classical
  exact (components es X).filter (fun C => ¬ Disjoint C A)

theorem mem_visits : C ∈ visits es X A ↔ Component es C X ∧ ¬ Disjoint C A := by
  classical
  simp [visits]

theorem visits_subset : visits es X A ⊆ components es X :=
  fun _ h => mem_components.mpr (mem_visits.mp h).1

theorem visits_cover (ha : A ⊆ X) : A ⊆ (visits es X A).biUnion id := by
  intro x hx
  obtain ⟨C,hC,h'⟩ := Component.covers es (ha hx)
  exact mem_biUnion.mpr ⟨C,mem_visits.mpr ⟨hC,fun h => disjoint_left.mp h h' hx⟩,h'⟩

theorem visits_split {w : Finset (Finset V)} (hw : w ⊂ visits es X A) (hn : w.Nonempty) :
    Split A (w.biUnion id) := by
  obtain ⟨C,hC⟩ := hn
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (mem_visits.mp (hw.1 hC)).2
  obtain ⟨E,hE,hE'⟩ := exists_of_ssubset hw
  obtain ⟨he,hne⟩ := mem_visits.mp hE
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hne
  refine ⟨⟨x,hx',mem_biUnion.mpr ⟨C,hC,hx⟩⟩,y,hy',?_⟩
  intro hh
  obtain ⟨D,hD,hh'⟩ := mem_biUnion.mp hh
  exact hE' ((he.same (mem_visits.mp (hw.1 hD)).1
    (fun h => disjoint_left.mp h hy hh')).symm ▸ hD)

def Uses (es js : Edges V) (v : D → V) (s : Finset (Quotient (orb ρ))) (X A : Finset V) :=
  ∀ e ∈ js, {e.1,e.2} ⊆ A → (∃ E, Spans es E ∧ E ⊆ X ∧ {e.1,e.2} ⊆ E) ∨
    ∃ q ∈ s, {e.1,e.2} ⊆ rim v q

theorem carried (ha : A ⊆ X) (hc : Spans js A) (hf : Uses es js v s X A) :
    Carried v (visits es X A) s := by
  intro w hw hn
  obtain ⟨e,he,hsub,hh⟩ := hc.split_edge (visits_split hw hn)
  rcases hf e he hsub with ⟨E,hE,hE',hp⟩ | ⟨q,hq,hq'⟩
  · obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := hh
    exact (hy' (hE.trapped hE' (selection_closed (hw.1.trans visits_subset))
      ⟨x,hp hx,hx'⟩ (hp hy))).elim
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := hh
  obtain ⟨C,hC,hh⟩ := mem_biUnion.mp hx'
  obtain ⟨E,hE,hh'⟩ := mem_biUnion.mp (visits_cover (es := es) ha (hsub hy))
  refine ⟨q,hq,not_disjoint_iff.mpr ⟨C,mem_touched.mpr
    ⟨hw.1 hC,not_disjoint_iff.mpr ⟨x,hq' hx,hh⟩⟩,hC⟩,?_⟩
  intro hs
  have hw' := hs (mem_touched.mpr ⟨hE,not_disjoint_iff.mpr ⟨y,hq' hy,hh'⟩⟩)
  exact hy' (mem_biUnion.mpr ⟨E,hw',hh'⟩)

end Planar.Sweep.Interface
end

-- Planar.SweepInterfaceSharing
section
/-!
# Components sharing a rim

Charge a component sharing a two-shore rim with another component
to a distinct branching occurrence of the binary outside cut. The
number of such ordinary components is consequently bounded without
drawing a contour of any of the joined classes.
-/

namespace Planar.Sweep.Interface

open Finset Demand Rotation Equiv

variable {V D : Type} [Fintype D] [DecidableEq V] {σ τ : Perm D}
  {v : D → V} {es : Edges V} {q : Quotient (orb (σ * τ))}
  {I U C E : Finset V}

omit [DecidableEq V] in
theorem branch_card (σ τ : Perm D) :
    (namedEnds σ τ (branches σ τ)).card = branchDegree σ τ := by
  classical
  have he (d : D) (hd : d ∈ namedEnds σ τ (branches σ τ)) :
      Quotient.mk (orb σ) d ∈ branches σ τ := (mem_namedEnds.mp hd).2
  rw [card_eq_sum_card_fiberwise he]
  apply sum_congr rfl
  intro q hq
  unfold degree
  congr 1
  ext d
  rw [mem_filter,mem_namedEnds,mem_corners]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hq⟩,h.2⟩⟩

def Sharing (σ : Perm D) (v : D → V) (I U C : Finset V) :=
  ∃ q : Quotient (orb σ), rim v q ⊆ I ∪ U ∧
    ¬ Disjoint (rim v q) C ∧ ¬ Disjoint (rim v q) (I \ C)

namespace RotationMap

theorem sharing_witness (h : RotationMap es σ τ v) (hd : Disjoint I U)
    (hc : Component es C I) (hs : Sharing (σ * τ) v I U C) :
    ∃ d ∈ namedEnds (σ * τ) (h.exits U) (branches (σ * τ) (h.exits U)),
      d ∈ changes (σ * τ) (Quotient.mk _ d) (fun a => v a ∈ C) ∧
        rim v (Quotient.mk (orb (σ * τ)) d) ⊆ I ∪ U := by
  obtain ⟨q,hr,h₁,h₂⟩ := hs
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp h₁
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp h₂
  obtain ⟨he,hne⟩ := mem_sdiff.mp hy'
  obtain ⟨E,hE,hy''⟩ := Component.covers es he
  have hn : C ≠ E := fun e => hne (e.symm ▸ hy'')
  have ht : Split (rim v q) C := ⟨⟨x,hx,hx'⟩,y,hy,hne⟩
  have ht' : Split (rim v q) E :=
    ⟨⟨y,hy,hy''⟩,x,hx,disjoint_left.mp (hc.disjoint hE hn) hx'⟩
  have hb := h.branching hc hE hn hd hr ht ht'
  obtain ⟨d,hD⟩ := card_pos.mp ((show 0 < 2 by decide).trans_le (rim_changes ht))
  obtain ⟨hm,hq⟩ := mem_corners.mp (h.component_corners hc hd hr hD)
  subst q
  exact ⟨d,mem_namedEnds.mpr ⟨hm,mem_filter.mpr
    ⟨mem_active.mpr ⟨d,hm,rfl⟩,by omega⟩⟩,hD,hr⟩

theorem sharing (h : RotationMap es σ τ v) (hd : Disjoint I U) :
    Few es I (Sharing (σ * τ) v I U) (branchDegree (σ * τ) (h.exits U)) := by
  intro t ht
  choose d ha hb hc using (fun i : t => h.sharing_witness hd
    (ht i i.property).1 (ht i i.property).2)
  let f (i : t) : namedEnds (σ * τ) (h.exits U) (branches (σ * τ) (h.exits U)) :=
    ⟨d i,ha i⟩
  have hi : Function.Injective f := by
    intro i j he
    have hh : d i = d j := congrArg Subtype.val he
    have h₁ := hb i
    rw [hh] at h₁
    by_contra hn
    have hn' : i.val ≠ j.val := fun h => hn (Subtype.ext h)
    exact disjoint_left.mp (h.separate_changes (ht i i.property).1 (ht j j.property).1
      hn' hd (hc j)) h₁ (hb j)
  have he := Fintype.card_le_of_injective f hi
  rwa [Fintype.card_coe,Fintype.card_coe,branch_card] at he

end RotationMap

end Planar.Sweep.Interface
end

-- Planar.SweepRetained
section
/-!
# Retained portions of the two exterior shores

Retention requires every ordinary neighbor and a representative of
each billed support on the shore. In particular a contact that used
a discarded site may use the retained representative on the same rim.
-/

namespace Planar.Sweep

open Finset Demand

variable {V : Type} [DecidableEq V] {es : Edges V} {ds : Charges V}
  {I A B C D E U O G T : Finset V} {n : ℕ}

structure Retained (es : Edges V) (ds : Charges V) (I U A : Finset V) : Prop where
  subset : A ⊆ U
  neighbors : ¬ Links es I (U \ A)
  sees : ∀ ⦃D⦄, Billed es ds D → ¬ Disjoint D I → ¬ Disjoint D U → ¬ Disjoint D A

theorem Retained.all (es : Edges V) (ds : Charges V) (I U : Finset V) :
    Retained es ds I U U := by
  refine ⟨Subset.rfl,?_,fun _ _ _ h => h⟩
  intro h
  have hh := h.symm.nonempty_left
  simp at hh

theorem Retained.link (h : Retained es ds I U A) (hc : C ⊆ I) (he : Links es C U) :
    Links es C A := by
  have hs : U ⊆ A ∪ (U \ A) := by
    intro x hx
    by_cases h : x ∈ A
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact (he.mono Subset.rfl hs).union_right.resolve_right
    (fun h' => h.neighbors (h'.mono hc Subset.rfl))

theorem Retained.exceptions (h : Retained es ds I U A)
    (hf : Few es I (fun D => ¬ Links es D U) n) :
    Few es I (fun D => ¬ Links es D A) n :=
  hf.of_imp (fun _ hd hn he => hn (h.link hd.subset he))

theorem Retained.contact (h : Retained es ds I G A) (hc : C ⊆ I)
    (he : Contact es ds U C G T) : Contact es ds U C A T := by
  obtain ⟨D,hd,h₁,h₂,hh⟩ := he
  exact ⟨D,hd,h₁,h.sees hd (fun h => h₁ (h.mono_right hc)) h₂,hh⟩

theorem Retained.last (h : Retained es ds I T B)
    (he : Contact es ds U C G T) : Contact es ds U C G B := by
  obtain ⟨D,hd,h₁,h₂,hh⟩ := he
  exact ⟨D,hd,h₁,h₂,hh.imp_right (fun h' => h'.mono_right h.subset)⟩

theorem Retained.left (h : Retained es ds I U A) (G : Finset V) :
    Retained es ds I (G ∪ U) (G ∪ A) := by
  refine ⟨union_subset_union_right h.subset,?_,?_⟩
  · intro he
    apply h.neighbors
    apply he.mono Subset.rfl
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_union.mp ha).resolve_left (fun h => hb (mem_union_left _ h)),
      fun h => hb (mem_union_right _ h)⟩
  · intro D hd hi hu hh
    obtain ⟨hg,ha⟩ := disjoint_union_right.mp hh
    exact h.sees hd hi (fun h => hu (disjoint_union_right.mpr ⟨hg,h⟩)) ha

end Planar.Sweep
end

-- Planar.SweepShoreOpposite
section
/-!
# Components on the complementary shore

Close A within the complement of the center I and the opposite
terminal B. Every component on the other side meets B, or contains
a component of I with no exit to B. A component meeting neither
would be isolated in the whole ordinary graph.
-/

namespace Planar.Sweep

open Finset Demand

variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V}
  {X Y I A B C D E : Finset V} {n : ℕ}

theorem shore_opposite : X ⊆ (shore es Xᶜ A)ᶜ :=
  fun _ hx => mem_compl.mpr (fun h => mem_compl.mp (shore_subset h) hx)

theorem Component.hits_opposite (h : Component es D (shore es Xᶜ A)ᶜ)
    (hc : Connects es) (hn : X.Nonempty) : ¬ Disjoint D X := by
  intro hd
  have hh : D ⊆ Xᶜ \ shore es Xᶜ A :=
    fun _ hx => mem_sdiff.mpr ⟨mem_compl.mpr (disjoint_left.mp hd hx),
      mem_compl.mp (h.subset hx)⟩
  have he : ¬ Links es D (univ \ D) := by
    intro he
    have hu : univ \ D ⊆ ((shore es Xᶜ A)ᶜ \ D) ∪ shore es Xᶜ A := by
      intro x hx
      by_cases ha : x ∈ shore es Xᶜ A
      · exact mem_union_right _ ha
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_compl.mpr ha,(mem_sdiff.mp hx).2⟩)
    have ht := (he.mono Subset.rfl hu).union_right.resolve_left h.closed
    exact shore_closed (ht.symm.mono Subset.rfl hh)
  obtain ⟨x,hx⟩ := h.nonempty
  have hu := (spans_univ hc).trapped Subset.rfl he ⟨x,mem_univ _,hx⟩
  obtain ⟨y,hy⟩ := hn
  exact disjoint_left.mp hd (hu (mem_univ y)) hy

theorem opposite_count (hc : Connects es) (hn : I.Nonempty)
    (hf : Few es I (fun D => ¬ Links es D B) n) (A : Finset V) :
    (components es (shore es (I ∪ B)ᶜ A)ᶜ).card ≤ (components es B).card + n := by
  have hb : B ⊆ (shore es (I ∪ B)ᶜ A)ᶜ := subset_union_right.trans shore_opposite
  have hi : I ⊆ (shore es (I ∪ B)ᶜ A)ᶜ := subset_union_left.trans shore_opposite
  apply Few.all.mp
  apply (Few.touching le_rfl hb).combine
    (q := fun D => Disjoint D B) (m := n)
  · apply hf.lift
    intro D hd hD
    have hh := hd.hits_opposite hc (hn.mono subset_union_left)
    have ha : ¬ Disjoint D I :=
      fun h => hh (disjoint_union_right.mpr ⟨h,hD⟩)
    obtain ⟨E,he,hsub⟩ := hd.contains hi ha
    exact ⟨E,he,fun h => hd.closed (h.mono hsub
      (subset_sdiff.mpr ⟨hb,hD.symm⟩)),hsub⟩
  · intro D _ _
    exact or_iff_not_imp_left.mpr not_not.mp

end Planar.Sweep
end

-- Planar.SweepRetainedShore
section
/-!
# Binary cuts through retained terminals

For a shore U whose retained part is A, close A under ordinary
connectivity while avoiding the center and the opposite terminal.
Every connected support meeting the center and contained in I ∪ U
remains on this side of the new binary cut, together with the center.
-/

namespace Planar.Sweep

open Finset Demand

variable {V : Type} [DecidableEq V] {es : Edges V} {ds : Charges V}
  {I A B C D E U O G T X : Finset V}

theorem Retained.closed (h : Retained es ds I U A) (hu : U ⊆ X) :
    ¬ Links es (I ∪ shore es X A) ((I ∪ U) \ (I ∪ shore es X A)) := by
  intro he
  have hh : (I ∪ U) \ (I ∪ shore es X A) ⊆ U \ shore es X A := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_union.mp ha).resolve_left (fun h => hb (mem_union_left _ h)),
      fun h => hb (mem_union_right _ h)⟩
  rcases (he.mono Subset.rfl hh).symm.union_right with h₁ | h₂
  · have hs : A ⊆ shore es X A := subset_shore (h.subset.trans hu)
    exact h.neighbors (h₁.symm.mono Subset.rfl (sdiff_subset_sdiff Subset.rfl hs))
  · exact shore_closed (h₂.symm.mono Subset.rfl (sdiff_subset_sdiff hu Subset.rfl))

theorem Retained.support (h : Retained es ds I U A) (hu : U ⊆ X)
    (hd : Spans es D) (hs : D ⊆ I ∪ U) (hi : ¬ Disjoint D I) :
    D ⊆ I ∪ shore es X A := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hi
  exact hd.trapped hs (h.closed hu) ⟨x,hx,mem_union_left _ hx'⟩

variable [Fintype V] {n : ℕ}

theorem Retained.cut (h : Retained es ds I U A) (hc : Connects es)
    (hn : I.Nonempty) (hu : U ⊆ (I ∪ B)ᶜ) (hf : Few es I (fun D => ¬ Links es D B) n) :
    ∃ W, Disjoint I W ∧
      (components es W).card + (components es Wᶜ).card ≤
        (components es A).card + (components es B).card + n ∧
      ∀ D, Spans es D → D ⊆ I ∪ U → ¬ Disjoint D I → D ⊆ I ∪ W := by
  refine ⟨shore es (I ∪ B)ᶜ A,?_,?_,fun _ => h.support hu⟩
  · exact disjoint_left.mpr fun _ hi hx =>
      mem_compl.mp (shore_subset hx) (mem_union_left _ hi)
  · have ha := shore_count es (h.subset.trans hu)
    have hb := opposite_count hc hn hf A
    omega

end Planar.Sweep
end

-- Planar.SweepSharingDemand
section
/-!
# Bounding components sharing a billed support

A support that joins different ordinary center components is facial.
If it misses one outside shore, closure of the opposite retained
portion places it entirely on a two-shore rim. The binary branch
bound now applies. Components using neither kind of shared support
are whole joined classes.
-/

namespace Planar.Sweep

open Finset Demand Rotation Equiv Interface

variable {V D : Type} [DecidableEq V] [Fintype D] {σ τ : Perm D}
  {v : D → V} {es : Edges V} {ds : Charges V}
  {I U O A B C E T : Finset V} {n : ℕ}

def Facial (es : Edges V) (ds : Charges V) (σ : Perm D) (v : D → V) : Prop :=
  ∀ E, Billed es ds E → Spans es E ∧
    ((∃ e ∈ es, {e.1,e.2} = E) ∨ ∃ q : Quotient (orb σ), rim v q = E)

def Shares (es : Edges V) (ds : Charges V) (I U C : Finset V) :=
  ∃ E, Billed es ds E ∧ E ⊆ I ∪ U ∧ ¬ Disjoint E C ∧ ¬ Disjoint E (I \ C)

omit [Fintype D] in
theorem Component.not_pair (hc : Component es C I)
    (h₁ : ¬ Disjoint E C) (h₂ : ¬ Disjoint E (I \ C)) :
    ¬ ∃ e ∈ es, {e.1,e.2} = E := by
  rintro ⟨⟨x,y⟩,he,rfl⟩
  obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp h₁
  obtain ⟨b,hb,hb'⟩ := not_disjoint_iff.mp h₂
  apply hc.closed
  refine ⟨_,he,?_⟩
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ((mem_sdiff.mp hb').2 ha').elim
  · exact .inl ⟨ha',hb'⟩
  · exact .inr ⟨ha',hb'⟩
  · exact ((mem_sdiff.mp hb').2 ha').elim

variable [Fintype V]

theorem Component.unshared (h : Component es C I) (hp : I ∪ U ∪ O = univ)
    (h₁ : ¬ Shares es ds I U C) (h₂ : ¬ Shares es ds I O C) :
    Component (joins es ds U O) C I := by
  refine ⟨h.nonempty,h.subset,h.connected.lift (ordinary_joins ds U O),?_⟩
  rintro ⟨e,he,hh⟩
  rcases mem_joins.mp he with he | ⟨E,hd,hx,hy,hu⟩
  · exact h.closed ⟨e,he,hh⟩
  have hc : ¬ Disjoint E C := fun hc => hh.elim
    (fun h => disjoint_left.mp hc hx h.1) (fun h => disjoint_left.mp hc hy h.1)
  have he' : ¬ Disjoint E (I \ C) := fun hc => hh.elim
    (fun h => disjoint_left.mp hc hy h.2) (fun h => disjoint_left.mp hc hx h.2)
  have hsub : E ⊆ I ∪ U ∪ O := by rw [hp]; exact subset_univ _
  rcases hu with hu | hu
  · apply h₂
    refine ⟨E,hd,?_,hc,he'⟩
    intro x h'
    rcases mem_union.mp (hsub h') with h|h
    · exact mem_union_left _ ((mem_union.mp h).resolve_right (disjoint_left.mp hu h'))
    · exact mem_union_right _ h
  · exact h₁ ⟨E,hd,fun _ h => (mem_union.mp (hsub h)).resolve_right
      (disjoint_left.mp hu h),hc,he'⟩

theorem Retained.shared [Nonempty V] (h : Retained es ds I U A)
    (hm : RotationMap es σ τ v) (hd : Facial es ds (σ * τ) v) (hc : Connects es)
    (hn : I.Nonempty) (hu : U ⊆ (I ∪ B)ᶜ) (hf : Few es I (fun D => ¬ Links es D B) n) :
    Few es I (Shares es ds I U)
      (4 * ((components es A).card + (components es B).card + n - 1)) := by
  obtain ⟨W,hw,hc',ha⟩ := h.cut hc hn hu hf
  have hb := (hm.binary hc W).2.2.2.2
  apply ((hm.sharing hw).mono (hb.trans (by omega))).of_imp
  rintro C hC ⟨E,he,hsub,h₁,h₂⟩
  obtain ⟨hs,hq⟩ := hd E he
  obtain ⟨q,rfl⟩ := hq.resolve_left (hC.not_pair h₁ h₂)
  exact ⟨q,ha _ hs hsub (fun hh => h₁ (hh.mono_right hC.subset)),h₁,h₂⟩

end Planar.Sweep
end

-- Planar.SweepRimSystems
section
/-!
# Opposite families of joining faces

A drawing on the new side can cross components of a shore containing
the complement of C only through faces missing J. A joined old center
J can cross components of the same shore using only faces meeting J,
even if it includes one additional ordinary connected set.
-/

namespace Planar.Sweep.Interface

open Finset Demand Rotation Equiv

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ ρ : Perm D} {v : D → V} {es : Edges V} {ds : Charges V}
  {X Y A B C J G S O : Finset V} {s : Finset (Quotient (orb ρ))}

theorem uses_joins (hf : Facial es ds ρ v) (ha : A ⊆ X)
    (hs : ∀ q, q ∉ s → (Disjoint (rim v q) S ∨ Disjoint (rim v q) O) →
      Spans es (rim v q) → ∃ E, Spans es E ∧ E ⊆ X ∧ A ∩ rim v q ⊆ E) :
    Uses es (joins es ds S O) v s X A := by
  intro e he hp
  rcases mem_joins.mp he with he | ⟨B,hb,hx,hy,hd⟩
  · exact .inl ⟨_,Spans.edge he,hp.trans ha,Subset.rfl⟩
  have hh : {e.1,e.2} ⊆ B := insert_subset hx (singleton_subset_iff.mpr hy)
  obtain ⟨hc,⟨⟨a,b⟩,he,rfl⟩|⟨q,rfl⟩⟩ := hf B hb
  · by_cases hn : e.1 = e.2
    · exact .inl ⟨{e.1},spans_singleton es _,singleton_subset_iff.mpr
        (ha (hp (mem_insert_self ..))),by simp [hn]⟩
    have heq : {e.1,e.2} = ({a,b} : Finset V) := by
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with h|h <;> rcases hy with h'|h'
      · exact (hn (h.trans h'.symm)).elim
      · simp [h,h']
      · simp [h,h',pair_comm]
      · exact (hn (h.trans h'.symm)).elim
    exact .inl ⟨_,hc,heq ▸ hp.trans ha,hh⟩
  · by_cases h : q ∈ s
    · exact .inr ⟨q,h,hh⟩
    obtain ⟨E,hE,hE',hp'⟩ := hs q h hd hc
    exact .inl ⟨E,hE,hE',(subset_inter hp hh).trans hp'⟩

theorem overlap_joins [Nonempty V] (hm : RotationMap es σ τ v)
    (hc : Connects es) (hf : Facial es ds (σ * τ) v)
    (ha : A ⊆ X) (hJ : J ∪ G ⊆ X) (hx : Cᶜ ⊆ X)
    (h₁ : Spans (joins es ds J C) A) (h₂ : Spans (joins es ds S O) (J ∪ G))
    (hg : Spans es G) :
    (visits es X A ∩ visits es X (J ∪ G)).card ≤ (components es Xᶜ).card + 1 := by
  classical
  let s := univ.filter (fun q : Quotient (orb (σ * τ)) => Disjoint (rim v q) J)
  apply hm.overlap hc visits_subset visits_subset (s := s) (p := sᶜ) _ _
    (disjoint_left.mpr fun _ h h' => mem_compl.mp h' h)
  · apply carried ha h₁ (uses_joins hf ha _)
    intro q hq hd hr
    have hd' := hd.resolve_left (fun h => hq (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact ⟨_,hr,(fun x hh => hx (mem_compl.mpr (disjoint_left.mp hd' hh))),inter_subset_right⟩
  · apply carried hJ h₂ (uses_joins hf hJ _)
    intro q hq _ _
    have hd : Disjoint (rim v q) J := (mem_filter.mp (notMem_compl.mp hq)).2
    refine ⟨G,hg,subset_union_right.trans hJ,?_⟩
    intro x hh
    obtain ⟨hu,hr⟩ := mem_inter.mp hh
    exact (mem_union.mp hu).resolve_left (disjoint_left.mp hd hr)

end Planar.Sweep.Interface
end

-- Planar.SweepRimExit
section
/-!
# Ordinary exits from the shared components

Among ordinary components meeting both a child drawing and the
preceding center, only a bounded number can lack an ordinary exit
to the held group. When there is no held group, the bound applies
to the entire family.
-/

namespace Planar.Sweep.Interface

open Finset Demand Rotation Equiv

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V} {ds : Charges V}
  {X Y A B C J G S O : Finset V}

theorem shared_exits (hm : RotationMap es σ τ v)
    (hc : Connects es) (hf : Facial es ds (σ * τ) v)
    (ha : A ⊆ Cᶜ) (hj : J ⊆ Cᶜ) (hg : G ⊆ C) (hsp : Spans es G)
    (h₁ : Spans (joins es ds J C) A) (h₂ : Spans (joins es ds S O) (J ∪ G)) :
    Few es Cᶜ (fun E => ¬ Disjoint E A ∧ ¬ Disjoint E J ∧ ¬ Links es E G)
      ((components es (C \ G)).card + 1) := by
  intro t ht
  by_cases hn : A.Nonempty
  swap
  · have he : t = ∅ := eq_empty_of_forall_notMem fun E h => (ht E h).2.1
      (disjoint_left.mpr fun x _ hx => hn ⟨x,hx⟩)
    simp [he]
  have : Nonempty V := ⟨hn.choose⟩
  have hx : Cᶜ ⊆ (C \ G)ᶜ := compl_subset_compl.mpr sdiff_subset
  have hgg : G ⊆ (C \ G)ᶜ :=
    fun _ h => mem_compl.mpr fun hh => (mem_sdiff.mp hh).2 h
  have hh := overlap_joins hm hc hf (ha.trans hx) (union_subset (hj.trans hx) hgg)
    hx h₁ h₂ hsp
  rw [compl_compl] at hh
  apply le_trans (card_le_card _) hh
  intro E hE
  obtain ⟨he,hA,hJ,hG⟩ := ht E hE
  have heq : Cᶜ = (C \ G)ᶜ \ G := by
    ext x
    by_cases h : x ∈ G
    · simp [h,hg h]
    · simp [h]
  rw [heq] at he
  have he' := he.extend hG
  exact mem_inter.mpr ⟨mem_visits.mpr ⟨he',hA⟩,mem_visits.mpr
    ⟨he',fun h => hJ (h.mono_right subset_union_left)⟩⟩

end Planar.Sweep.Interface
end

-- Planar.SweepRimDrawing
section
/-!
# Realizing joined networks in one plane graph

The site graph is extended by a set of face centers. Every billed
support is an ordinary edge or the rim of some center. A network
uses an arbitrary subset of centers together with its sites.
-/

namespace Planar.Sweep

open Finset Demand Rotation Equiv

structure RimDrawing {V : Type} [DecidableEq V] (es : Edges V) (ds : Charges V)
    (Q : Type) where
  graph : SimpleGraph (V ⊕ Q)
  rim : Q → Finset V
  ordinary : ∀ x y, (ordinaryGraph es).Adj x y → graph.Adj (.inl x) (.inl y)
  spoke : ∀ q x, x ∈ rim q → graph.Adj (.inl x) (.inr q)
  supports : ∀ D, Billed es ds D → (∃ e ∈ es, {e.1,e.2} = D) ∨ ∃ q, rim q = D
  plane : ∃ (D : Type) (_ : Fintype D) (ρ τ : Perm D) (v : D → V ⊕ Q),
    Presentation graph ρ τ v

namespace RimDrawing

variable {V Q : Type} [DecidableEq V] {es js : Edges V} {ds : Charges V}
  (R : RimDrawing es ds Q) {X Y U O : Finset V} {c d : Q → Prop}

def network (X : Finset V) (c : Q → Prop) : Set (V ⊕ Q) :=
  {z | Sum.elim (fun x => x ∈ X) c z}

omit [DecidableEq V] in
theorem separate (h : Disjoint X Y) (hc : ∀ q, c q → ¬ d q) :
    Disjoint (network X c) (network Y d) := by
  apply Set.disjoint_left.mpr
  rintro (x|q)
  · exact fun hx hy => disjoint_left.mp h (show x ∈ X from hx) hy
  · exact hc q

theorem touching (h : Links es X Y) (hd : Disjoint X Y) :
    Touching R.graph (network X c) (network Y d) := by
  obtain ⟨x,hx,y,hy,he⟩ := h.touching hd
  exact ⟨.inl x,hx,.inl y,hy,R.ordinary _ _ he⟩

theorem touching_rim {q : Q} (h : c q) (he : ¬ Disjoint (R.rim q) Y) :
    Touching R.graph (network X c) (network Y d) := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp he
  exact ⟨.inr q,h,.inl x,hy,(R.spoke _ _ hx).symm⟩

def Realizes (X : Finset V) (c : Q → Prop) (js : Edges V) :=
  ∀ e ∈ js, e.1 ∈ X → e.2 ∈ X → e.1 ≠ e.2 →
    (ordinaryGraph es).Adj e.1 e.2 ∨ ∃ q, c q ∧ e.1 ∈ R.rim q ∧ e.2 ∈ R.rim q

theorem realizes_ordinary : R.Realizes X c es :=
  fun _ he _ _ hn => .inl ⟨hn,.inl he⟩

theorem demand {x y : V} {D : Finset V}
    (h : Billed es ds D) (hx : x ∈ D) (hy : y ∈ D) (hn : x ≠ y) :
    (ordinaryGraph es).Adj x y ∨ ∃ q, R.rim q = D := by
  rcases R.supports D h with ⟨⟨a,b⟩,he,rfl⟩ | h
  · left
    refine ⟨hn,?_⟩
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (hn rfl).elim
    · exact .inl he
    · exact .inr he
    · exact (hn rfl).elim
  · exact .inr h

variable [Fintype V]

/-- Include all billed faces allowed by a given pair of outside shores. -/
def centers (X U O : Finset V) (q : Q) :=
  Billed es ds (R.rim q) ∧ ¬ Disjoint (R.rim q) X ∧
    (Disjoint (R.rim q) U ∨ Disjoint (R.rim q) O)

theorem realizes_joins : R.Realizes X (R.centers X U O) (joins es ds U O) := by
  intro e he hx hy hn
  rcases mem_joins.mp he with he | ⟨D,hd,h₁,h₂,hh⟩
  · exact .inl ⟨hn,.inl he⟩
  rcases R.demand hd h₁ h₂ hn with h | ⟨q,rfl⟩
  · exact .inl h
  · exact .inr ⟨q,⟨hd,fun h => disjoint_left.mp h h₁ hx,hh⟩,h₁,h₂⟩

end RimDrawing

end Planar.Sweep
end

-- Planar.SweepDrawnNetworks
section
/-!
# Connectedness and the three-part count for networks with centers

Ordinary components and components of the graph of joins yield
connected networks in the same drawing. Distinct joined components
cannot share any of their permitted centers.
-/

namespace Planar.Sweep.RimDrawing

open Finset Demand

variable {V Q : Type} [DecidableEq V] {es js : Edges V} {ds : Charges V}
  (R : RimDrawing es ds Q) {X Y U O A : Finset V} {c : Q → Prop}

theorem connected (hs : Spans js X) (hn : X.Nonempty)
    (hc : ∀ q, c q → ¬ Disjoint (R.rim q) X) (hr : R.Realizes X c js) :
    (R.graph.induce (network X c)).Connected := by
  classical
  let H := R.graph.induce (network X c)
  let a : network X c := ⟨.inl hn.choose,hn.choose_spec⟩
  let B := X.filter fun x => ∃ hx : x ∈ X, H.Reachable a ⟨.inl x,hx⟩
  have hb (x : V) (hx : x ∈ X) :
      x ∈ B ↔ H.Reachable a ⟨.inl x,hx⟩ :=
    ⟨fun h => ((mem_filter.mp h).2).elim (fun _ hw => hw),
      fun h => mem_filter.mpr ⟨hx,hx,h⟩⟩
  have hsub : X ⊆ B := by
    by_contra hn'
    obtain ⟨e,he,hx,ht⟩ := hs B ⟨filter_subset _ _,hn'⟩
      ⟨hn.choose,(hb _ hn.choose_spec).mpr (.refl a)⟩
    have h₁ := hx (mem_insert_self ..)
    have h₂ := hx (mem_insert_of_mem (mem_singleton_self _))
    apply (split_pair ..).mp ht
    rw [hb _ h₁,hb _ h₂]
    have hpath : H.Reachable ⟨.inl e.1,h₁⟩ ⟨.inl e.2,h₂⟩ := by
      have h : e.1 ≠ e.2 := by
        intro heq
        exact (split_pair ..).mp ht (by rw [heq])
      rcases hr e he h₁ h₂ h with h' | ⟨q,hq,hx,hy⟩
      · exact (show H.Adj ⟨.inl e.1,h₁⟩ ⟨.inl e.2,h₂⟩ from R.ordinary _ _ h').reachable
      have ha : H.Adj ⟨.inl e.1,h₁⟩ ⟨.inr q,hq⟩ := R.spoke q _ hx
      have hb : H.Adj ⟨.inl e.2,h₂⟩ ⟨.inr q,hq⟩ := R.spoke q _ hy
      exact ha.reachable.trans hb.symm.reachable
    exact ⟨fun h => h.trans hpath,fun h => h.trans hpath.symm⟩
  have ha (z : network X c) : H.Reachable a z := by
    rcases z with ⟨x|q,hz⟩
    · exact (hb x hz).mp (hsub hz)
    · obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (hc q hz)
      have he : H.Adj ⟨.inl x,hx'⟩ ⟨.inr q,hz⟩ := R.spoke q _ hx
      exact ((hb x hx').mp (hsub hx')).trans he.reachable
  have : Nonempty (network X c) := ⟨a⟩
  exact ⟨fun x y => (ha x).symm.trans (ha y)⟩

theorem connected_ordinary (hs : Spans es X) (hn : X.Nonempty)
    (hc : ∀ q, c q → ¬ Disjoint (R.rim q) X) :
    (R.graph.induce (network X c)).Connected :=
  R.connected hs hn hc R.realizes_ordinary

variable [Fintype V]

theorem connected_joins (hs : Spans (joins es ds U O) X) (hn : X.Nonempty) :
    (R.graph.induce (network X (R.centers X U O))).Connected :=
  R.connected hs hn (fun _ h => h.2.1) R.realizes_joins

theorem separate_joins (hx : Component (joins es ds U O) X A)
    (hy : Component (joins es ds U O) Y A) (hn : X ≠ Y) :
    Disjoint (network X (R.centers X U O)) (network Y (R.centers Y U O)) := by
  have hd := hx.disjoint hy hn
  apply separate hd
  intro q h₁ h₂
  have ht := Contact.link (es := es) (ds := ds) (U := U) (T := O)
    (C := X) (G := Y) ⟨R.rim q,h₁.1,h₁.2.1,h₂.2.1,h₁.2.2⟩
  exact hx.closed (ht.mono Subset.rfl (subset_sdiff.mpr ⟨hy.subset,hd.symm⟩))

end Planar.Sweep.RimDrawing
end

-- Planar.SweepDrawnTerminals
section
/-!
# Allocating terminal faces to ordinary components

A face that sees the old shore cannot be used by a central class when
it also sees a terminal. Assign every such face meeting just one
terminal to a single ordinary component of that terminal. Faces
missing the old shore remain available to the classes.
-/

namespace Planar.Sweep.RimDrawing

open Finset Demand

variable {V Q : Type} [DecidableEq V] {es : Edges V} {ds : Charges V}
  (R : RimDrawing es ds Q) {X Y U O A G T C D E : Finset V} {q : Q}

def root (G X : Finset V) (q : Q) (D : Finset V) :=
  ∃ h : ∃ D, Component es D X ∧ ¬ Disjoint (R.rim q) (D ∩ G), h.choose = D

theorem has_root (hxg : G ⊆ X) (h : ¬ Disjoint (R.rim q) G) : ∃ D, R.root G X q D := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp h
  obtain ⟨D,hd,hh⟩ := Component.covers es (hxg hx')
  have he : ∃ D, Component es D X ∧ ¬ Disjoint (R.rim q) (D ∩ G) :=
    ⟨D,hd,fun h => disjoint_left.mp h hx (mem_inter.mpr ⟨hh,hx'⟩)⟩
  exact ⟨he.choose,he,rfl⟩

theorem root_spec (h : R.root G X q D) : Component es D X ∧ ¬ Disjoint (R.rim q) (D ∩ G) := by
  obtain ⟨h,rfl⟩ := h
  exact h.choose_spec

theorem root_unique (h : R.root G X q D) (h' : R.root G X q E) : D = E := by
  obtain ⟨h,rfl⟩ := h
  obtain ⟨h',rfl⟩ := h'
  rfl

def terminal (U G T X D : Finset V) (q : Q) :=
  R.root G X q D ∧ ¬ Disjoint (R.rim q) U ∧ Disjoint (R.rim q) T

theorem connected_terminal (hd : Component es D X) :
    (R.graph.induce (network D (R.terminal U G T X D))).Connected :=
  R.connected_ordinary hd.connected hd.nonempty (fun _ h hd =>
    (R.root_spec h.1).2 (hd.mono_right inter_subset_left))

theorem disjoint_terminal (hd : Component es D X) (he : Component es E X) (hn : D ≠ E) :
    Disjoint (network D (R.terminal U G T X D)) (network E (R.terminal U G T X E)) :=
  separate (hd.disjoint he hn) (fun _ h h' => hn (R.root_unique h.1 h'.1))

theorem opposite_terminals (h : Disjoint X Y)
    (hd : Component es D X) (he : Component es E Y) :
    Disjoint (network D (R.terminal U G T X D)) (network E (R.terminal U T G Y E)) :=
  separate (h.mono hd.subset he.subset)
    (fun _ h₁ h₂ => (R.root_spec h₂.1).2 (h₁.2.2.mono_right inter_subset_right))

theorem separate_terminal (h : Disjoint C X) (hd : Component es D X) (hg : G ⊆ O) :
    Disjoint (network C (R.centers C U O)) (network D (R.terminal U G T X D)) :=
  separate (h.mono_right hd.subset) (fun _ hc ht => (R.root_spec ht.1).2
    ((hc.2.2.resolve_left ht.2.1).mono_right (inter_subset_right.trans hg)))

theorem reaches_terminal (h : Contact es ds U C G T) (hg : Disjoint C X) (hxg : G ⊆ X) :
    ∃ D, Component es D X ∧
      Touching R.graph (network C (R.centers C U O)) (network D (R.terminal U G T X D)) := by
  obtain ⟨B,hb,hc,ht,hu⟩ := h
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hc
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp ht
  have hn : x ≠ y := fun he => disjoint_left.mp hg hx' (he.symm ▸ hxg hy')
  rcases R.demand hb hx hy hn with ha | ⟨q,rfl⟩
  · obtain ⟨D,hd,hh⟩ := Component.covers es (hxg hy')
    exact ⟨D,hd,.inl x,hx',.inl y,hh,R.ordinary _ _ ha⟩
  · obtain ⟨D,hd⟩ := R.has_root hxg (not_disjoint_iff.mpr ⟨y,hy,hy'⟩)
    obtain ⟨hD,hm⟩ := R.root_spec hd
    refine ⟨D,hD,?_⟩
    by_cases h : Disjoint (R.rim q) U
    · exact R.touching_rim (q := q)
        ⟨hb,not_disjoint_iff.mpr ⟨x,hx,hx'⟩,.inl h⟩ (fun hd => hm (hd.mono_right inter_subset_left))
    · exact ⟨.inl x,hx',.inr q,⟨hd,h,hu.resolve_left h⟩,R.spoke q x hx⟩

end Planar.Sweep.RimDrawing
end

-- Planar.SweepDrawnTriple
section
/-!
# One common contact and two other parts

Each network in the first family touches a common connected set,
one network in the second family, and one in the third. The common
contact contributes one exterior vertex. The Euler correction leaves
twice the total size of the two remaining families minus two.
-/

namespace Planar.Sweep

open Equiv Rotation

variable {V D I J K : Type} {G : SimpleGraph V}

theorem three_touches {X Y : Set V} {Z : J → Set V} {W : K → Set V}
    (hy : Touching G X Y) (hz : ∃ j, Touching G X (Z j)) (hw : ∃ k, Touching G X (W k)) :
    ∃ f : Fin 3 → Unit ⊕ J ⊕ K, Function.Injective f ∧
      ∀ a, Touching G X (Sum.elim (fun _ => Y) (Sum.elim Z W) (f a)) := by
  obtain ⟨j,hj⟩ := hz
  obtain ⟨k,hk⟩ := hw
  let f : Fin 3 → Unit ⊕ J ⊕ K
    | 0 => .inl ()
    | 1 => .inr (.inl j)
    | _ => .inr (.inr k)
  have hc (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  refine ⟨f,?_,?_⟩
  · intro a b
    rcases hc a with rfl|rfl|rfl <;> rcases hc b with rfl|rfl|rfl <;> simp [f]
  · intro a
    rcases hc a with rfl|rfl|rfl
    · exact hy
    · exact hj
    · exact hk

theorem network_three [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {ρ τ : Perm D} {v : D → V} (hp : Presentation G ρ τ v)
    {X : I → Set V} {Y : Set V} {Z : J → Set V} {W : K → Set V}
    (hx : ∀ i, (G.induce (X i)).Connected) (hy : (G.induce Y).Connected)
    (hz : ∀ j, (G.induce (Z j)).Connected) (hw : ∀ k, (G.induce (W k)).Connected)
    (hxx : ∀ i i', i ≠ i' → Disjoint (X i) (X i'))
    (hzz : ∀ j j', j ≠ j' → Disjoint (Z j) (Z j'))
    (hww : ∀ k k', k ≠ k' → Disjoint (W k) (W k'))
    (hxy : ∀ i, Disjoint (X i) Y) (hxz : ∀ i j, Disjoint (X i) (Z j))
    (hxw : ∀ i k, Disjoint (X i) (W k)) (hyz : ∀ j, Disjoint Y (Z j))
    (hyw : ∀ k, Disjoint Y (W k)) (hzw : ∀ j k, Disjoint (Z j) (W k))
    (hty : ∀ i, Touching G (X i) Y) (htz : ∀ i, ∃ j, Touching G (X i) (Z j))
    (htw : ∀ i, ∃ k, Touching G (X i) (W k)) :
    Fintype.card I ≤ 2 * (Fintype.card J + Fintype.card K) - 2 := by
  let A : Unit ⊕ J ⊕ K → Set V := Sum.elim (fun _ => Y) (Sum.elim Z W)
  have ha : ∀ i, (G.induce (A i)).Connected := by
    rintro (u|j|k)
    · exact hy
    · exact hz j
    · exact hw k
  have haa : ∀ i i', i ≠ i' → Disjoint (A i) (A i') := by
    rintro (u|j|k) (u'|j'|k') h
    · exact (h (congrArg Sum.inl (Subsingleton.elim u u'))).elim
    · exact hyz j'
    · exact hyw k'
    · exact (hyz j).symm
    · exact hzz j j' (fun he => h (by rw [he]))
    · exact hzw j k'
    · exact (hyw k).symm
    · exact (hzw j' k).symm
    · exact hww k k' (fun he => h (by rw [he]))
  have hxa : ∀ i j, Disjoint (X i) (A j) := by
    rintro i (u|j|k)
    · exact hxy i
    · exact hxz i j
    · exact hxw i k
  have h := network_bound hp hx ha hxx haa hxa
    (fun i => three_touches (hty i) (htz i) (htw i))
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_unit] at h
  omega

end Planar.Sweep
end

-- Planar.SweepDrawnClasses
section
/-!
# A count of classes reaching a connected drawing

Use the joined class networks, the common drawing and the two families
of ordinary terminal components. A terminal component may include
centers of faces used for its contacts. These assignments respect
disjointness even when a face contains several class corners.
-/

namespace Planar.Sweep.RimDrawing

open Finset Demand

variable {V Q : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  (R : RimDrawing es ds Q) {U O A G T B F : Finset V} {t : Finset (Finset V)}

theorem class_bound {P : Set (V ⊕ Q)}
    (hp : (R.graph.induce P).Connected)
    (hab : Disjoint A B) (haf : Disjoint A F) (hg : Disjoint B F)
    (ho : G ⊆ O) (ho' : T ⊆ O) (hb : G ⊆ B) (hf : T ⊆ F)
    (hc : ∀ C ∈ t, Component (joins es ds U O) C A)
    (hc₁ : ∀ C ∈ t, Contact es ds U C G T) (hc₂ : ∀ C ∈ t, Contact es ds U C T G)
    (hd : ∀ C ∈ t, Disjoint (network C (R.centers C U O)) P)
    (h₁ : ∀ D, Component es D B → Disjoint P (network D (R.terminal U G T B D)))
    (h₂ : ∀ E, Component es E F → Disjoint P (network E (R.terminal U T G F E)))
    (ht : ∀ C ∈ t, Touching R.graph (network C (R.centers C U O)) P) :
    t.card ≤ 2 * ((components es B).card + (components es F).card) - 2 := by
  obtain ⟨_,_,_,_,_,hp'⟩ := R.plane
  let X := fun i : t => network i.val (R.centers i.val U O)
  let Z := fun j : components es B => network j.val (R.terminal U G T B j.val)
  let W := fun k : components es F => network k.val (R.terminal U T G F k.val)
  have hc' (i : t) := hc _ i.property
  have hz (j : components es B) := mem_components.mp j.property
  have hw (k : components es F) := mem_components.mp k.property
  have hag (i : t) := hab.mono_left (hc' i).subset
  have hat (i : t) := haf.mono_left (hc' i).subset
  rw [← Fintype.card_coe,← Fintype.card_coe,← Fintype.card_coe]
  apply network_three hp' (X := X) (Y := P) (Z := Z) (W := W)
    (fun i => R.connected_joins (hc' i).connected (hc' i).nonempty) hp
    (fun j => R.connected_terminal (hz j)) (fun k => R.connected_terminal (hw k))
  · exact fun i i' h => R.separate_joins (hc' i) (hc' i') (fun he => h (Subtype.ext he))
  · exact fun j j' h => R.disjoint_terminal (hz j) (hz j') (fun he => h (Subtype.ext he))
  · exact fun k k' h => R.disjoint_terminal (hw k) (hw k') (fun he => h (Subtype.ext he))
  · exact fun i => hd _ i.property
  · exact fun i j => R.separate_terminal (hag i) (hz j) ho
  · exact fun i k => R.separate_terminal (hat i) (hw k) ho'
  · exact fun j => h₁ _ (hz j)
  · exact fun k => h₂ _ (hw k)
  · exact fun j k => R.opposite_terminals hg (hz j) (hw k)
  · exact fun i => ht _ i.property
  · intro i
    obtain ⟨D,hD,hh⟩ := R.reaches_terminal (O := O) (hc₁ _ i.property) (hag i) hb
    exact ⟨⟨D,mem_components.mpr hD⟩,hh⟩
  · intro i
    obtain ⟨E,hE,hh⟩ := R.reaches_terminal (O := O) (hc₂ _ i.property) (hat i) hf
    exact ⟨⟨E,mem_components.mpr hE⟩,hh⟩

end Planar.Sweep.RimDrawing
end

-- Planar.SweepRimRoots
section
/-!
# The two older terminal families

K lies in the exterior C of a change of reference. Its joined classes
have two families of ordinary roots B and F, also in C, that are
disjoint from the held group. An exceptional class needs no contact.
For a full predecessor both root families can be empty, with all
joined classes exceptional.
-/

namespace Planar.Sweep

open Finset Demand RimDrawing

variable {V Q : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {K U O B F T Y G A X : Finset V}

omit [Fintype V] in
def Paired (es : Edges V) (ds : Charges V) (U B F X : Finset V) :=
  Contact es ds U X B F ∧ Contact es ds U X F B

structure Rooted (es : Edges V) (ds : Charges V) (K U O B F T Z : Finset V) : Prop where
  inside : K ⊆ Z
  left : B ⊆ Z
  right : T ⊆ Z
  anchor : F ⊆ T
  away : Disjoint K B
  away' : Disjoint K T
  apart : Disjoint B T
  onshore : B ⊆ O
  onshore' : F ⊆ O
  roots : (components es B).card + (components es T).card ≤ 6
  exceptions : Few (joins es ds U O) K (fun X => ¬ Paired es ds U B F X) 7

variable {Z : Finset V}

theorem Rooted.one (h : Rooted es ds K U O B F T Z)
    (R : RimDrawing es ds Q)
    (hd : Disjoint A Z) (ha : Spans es A) (hn : A.Nonempty) :
    Few (joins es ds U O) K (fun X => Paired es ds U B F X ∧ Links es X A) 10 := by
  intro t ht
  have hp := R.connected_ordinary (c := fun _ => False) ha hn (fun _ h => h.elim)
  have hc := R.class_bound hp h.away h.away' h.apart h.onshore h.onshore'
    Subset.rfl h.anchor (fun X hX => (ht X hX).1) (fun X hX => (ht X hX).2.1.1)
    (fun X hX => (ht X hX).2.1.2)
    (fun X hX => separate (hd.symm.mono_left ((ht X hX).1.subset.trans h.inside))
      (fun _ _ => id))
    (fun _ he => separate (hd.mono_right (he.subset.trans h.left)) (fun _ h => h.elim))
    (fun _ he => separate (hd.mono_right (he.subset.trans h.right)) (fun _ h => h.elim))
    (fun X hX => R.touching (ht X hX).2.2 (hd.symm.mono_left ((ht X hX).1.subset.trans h.inside)))
  have := h.roots
  omega

end Planar.Sweep
end

-- Planar.SweepRimMatching
section
/-!
# A matching from the older classes to the new shore

Suppose distinct ordinary components in the new shore are each
paired with a distinct older class by an ordinary edge. Whenever
each component has an ordinary exit to G, join the matched pairs
and count three exits to the old roots and G.
-/

namespace Planar.Sweep

open Finset Demand RimDrawing

variable {V Q I : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {K U O B F T Y G A X Z : Finset V}

theorem Rooted.matching [Fintype I] (h : Rooted es ds K U O B F T Z)
    (R : RimDrawing es ds Q)
    (hg : Spans es G) (hn : G.Nonempty) (hg₁ : Disjoint G Z)
    (hy : Disjoint Y Z) (hg₂ : Disjoint G Y)
    {f g : I → Finset V} (hf : Function.Injective f) (hg' : Function.Injective g)
    (h₁ : ∀ i, Component (joins es ds U O) (f i) K) (h₂ : ∀ i, Component es (g i) Y)
    (h₃ : ∀ i, Paired es ds U B F (f i)) (he : ∀ i, Links es (f i) (g i))
    (he' : ∀ i, Links es (g i) G) : Fintype.card I ≤ 10 := by
  obtain ⟨_,_,_,_,_,hp⟩ := R.plane
  let X := fun i => network (f i) (R.centers (f i) U O)
  let A := fun i => network (g i) (fun _ : Q => False)
  let P := network G (fun _ : Q => False)
  let L := fun j : components es B => network j.val (R.terminal U B F B j.val)
  let M := fun k : components es T => network k.val (R.terminal U F B T k.val)
  have hl (j : components es B) := mem_components.mp j.property
  have hm (k : components es T) := mem_components.mp k.property
  have hxy (i j : I) := hy.symm.mono ((h₁ i).subset.trans h.inside) (h₂ j).subset
  have hxa (i j : I) : Disjoint (X i) (A j) := separate (hxy i j) (fun _ _ => id)
  have hx (i : I) : (R.graph.induce (X i ∪ A i)).Connected := by
    obtain ⟨x,hx,y,hy,he⟩ := R.touching (c := R.centers (f i) U O)
      (d := fun _ => False) (he i) (hxy i i)
    exact SimpleGraph.connected_induce_union
      (R.connected_joins (h₁ i).connected (h₁ i).nonempty).preconnected
      (R.connected_ordinary (c := fun _ => False) (h₂ i).connected (h₂ i).nonempty
        (fun _ h => h.elim)).preconnected hx hy he
  have hpp : (R.graph.induce P).Connected :=
    R.connected_ordinary hg hn (fun _ h => h.elim)
  have hc : Fintype.card I ≤ 2 * (Fintype.card (components es B) +
      Fintype.card (components es T)) - 2 := by
    apply network_three hp (X := fun i => X i ∪ A i) (Y := P) (Z := L) (W := M)
      hx hpp (fun j => R.connected_terminal (hl j)) (fun k => R.connected_terminal (hm k))
    · intro i j hij
      exact Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_right.mpr ⟨R.separate_joins (h₁ i) (h₁ j) (hf.ne hij),hxa i j⟩,
          Set.disjoint_union_right.mpr ⟨(hxa j i).symm,separate
            ((h₂ i).disjoint (h₂ j) (hg'.ne hij)) (fun _ h => h.elim)⟩⟩
    · exact fun j j' h => R.disjoint_terminal (hl j) (hl j') (fun he => h (Subtype.ext he))
    · exact fun k k' h => R.disjoint_terminal (hm k) (hm k') (fun he => h (Subtype.ext he))
    · exact fun i => Set.disjoint_union_left.mpr
        ⟨separate (hg₁.symm.mono_left ((h₁ i).subset.trans h.inside)) (fun _ _ => id),
          separate (hg₂.symm.mono_left (h₂ i).subset) (fun _ h => h.elim)⟩
    · exact fun i j => Set.disjoint_union_left.mpr
        ⟨R.separate_terminal (h.away.mono_left (h₁ i).subset) (hl j) h.onshore,
          separate (hy.mono (h₂ i).subset ((hl j).subset.trans h.left)) (fun _ h => h.elim)⟩
    · exact fun i k => Set.disjoint_union_left.mpr
        ⟨R.separate_terminal (h.away'.mono_left (h₁ i).subset) (hm k) h.onshore',
          separate (hy.mono (h₂ i).subset ((hm k).subset.trans h.right)) (fun _ h => h.elim)⟩
    · exact fun j => separate (hg₁.mono_right ((hl j).subset.trans h.left)) (fun _ h => h.elim)
    · exact fun k => separate (hg₁.mono_right ((hm k).subset.trans h.right)) (fun _ h => h.elim)
    · exact fun j k => R.opposite_terminals h.apart (hl j) (hm k)
    · intro i
      obtain ⟨x,hx,he⟩ := R.touching (c := fun _ => False) (d := fun _ => False)
        (he' i) (hg₂.symm.mono_left (h₂ i).subset)
      exact ⟨x,.inr hx,he⟩
    · intro i
      obtain ⟨D,hD,x,hx,he⟩ := R.reaches_terminal (O := O) (h₃ i).1
        (h.away.mono_left (h₁ i).subset) Subset.rfl
      exact ⟨⟨D,mem_components.mpr hD⟩,x,.inl hx,he⟩
    · intro i
      obtain ⟨E,hE,x,hx,he⟩ := R.reaches_terminal (O := O) (h₃ i).2
        (h.away'.mono_left (h₁ i).subset) h.anchor
      exact ⟨⟨E,mem_components.mpr hE⟩,x,.inl hx,he⟩
  have := h.roots
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  omega

end Planar.Sweep
end

-- Planar.SweepCentralBounds
section
/-!
# Contacts with both terminals of a crossing

Every ordinary component of the proper initialSegment has an exit to the
remaining shore. Every central class contacts the last group. A class
that misses the future would lower the last group's price if added to
it, so the disjoint packing theorem limits these exceptions to three.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm masks : Finset α → Prop} {c Λ : ℤ} {w : α → ℕ}
  {X Y S O D A B C W U V E H P Q L N T Z G : Finset α}

theorem Component.exit_at_min (h : Component es D (H \ U))
    (hd : ∀ d ∈ ds, Spans es d.1)
    (hm : (refined ds es perm).MinOn U H U) (hs : (refined ds es perm).Separates U H) :
    Links es D Hᶜ := by
  by_contra hn
  have hh : Component es D (Uᶜ \ Hᶜ) := by rwa [rev_movement]
  have hD := hh.extend hn
  have hu : U ⊂ U ∪ D := by
    obtain ⟨a,ha⟩ := h.nonempty
    exact ⟨subset_union_left,fun hh => (mem_sdiff.mp (h.subset ha)).2 (hh (mem_union_right _ ha))⟩
  have hlt := hm.lt_of_ssuperset hs hu (union_subset hm.upper (h.subset.trans sdiff_subset))
  exact hlt.not_ge ((refined_ends ds es _ hu.1).2.trans_eq (hD.initial_price hd))

theorem Central.missing_addition (h : Central es ds U H C)
    (hm : (refined ds es perm).MinOn U H U) (hs : (refined ds es perm).Separates U H)
    (hg : Disjoint H G) (hf : H \ U ⊆ A)
    (hn : ¬ Contact es ds U C (H ∪ G)ᶜ G) :
    Addition es ds A G C :=
  ⟨h.nonempty,subset_sdiff.mpr ⟨h.subset.trans hf,hg.mono_left (h.subset.trans sdiff_subset)⟩,
    (h.missing_future hm hs hg hn).le⟩

theorem MinimalGroup.central_exceptions (h : MinimalGroup es ds masks c A G)
    (hc : Connects es) (hd : ∀ d ∈ ds, Spans es d.1)
    (ho : OrderRule es ds c Λ) (hp : Priority es ds)
    (ha : Attachment es ds masks c Λ) (hsmall : SmallDirect es ds masks c Λ w)
    (hm : (refined ds es perm).MinOn U H U) (hs : (refined ds es perm).Separates U H)
    (hg : Disjoint H G) (hf : H \ U ⊆ A) :
    Few (joins es ds U Hᶜ) (H \ U) (fun C => ¬ Contact es ds U C (H ∪ G)ᶜ G) 3 := by
  intro t ht
  have hh : ∀ C ∈ t, Addition es ds A G C := fun C hC =>
    (ht C hC).1.central.missing_addition hm hs hg hf (ht C hC).2
  have hpair : (t : Set (Finset α)).PairwiseDisjoint id :=
    fun C hC D hD hn => (ht C hC).1.disjoint (ht D hD).1 hn
  exact h.additions_le_three hc hd ho hp ha hsmall hh hpair

structure Contacts (es : Edges α) (ds : Charges α) (U H G : Finset α) : Prop where
  exit : ∀ ⦃D⦄, Component es D (H \ U) → Links es D Hᶜ
  last : ∀ ⦃C⦄, Component (joins es ds U Hᶜ) C (H \ U) → Contact es ds U C G (H ∪ G)ᶜ
  exceptions : Few (joins es ds U Hᶜ) (H \ U) (fun C => ¬ Contact es ds U C (H ∪ G)ᶜ G) 3

theorem MinimalGroup.contacts (h : MinimalGroup es ds masks c A G)
    (hc : Connects es) (hd : ∀ d ∈ ds, Spans es d.1)
    (ho : OrderRule es ds c Λ) (hp : Priority es ds)
    (ha : Attachment es ds masks c Λ) (hsmall : SmallDirect es ds masks c Λ w)
    (hm : (refined ds es perm).MinOn U H U) (hs : (refined ds es perm).Separates U H)
    (hy : (refined ds es perm).MinOn U (H ∪ G) (H ∪ G))
    (hg : Disjoint H G) (hf : H \ U ⊆ A) : Contacts es ds U H G :=
  ⟨fun _ h => h.exit_at_min hd hm hs,
    fun _ h => h.central.contact_last hm hs hy,
    h.central_exceptions hc hd ho hp ha hsmall hm hs hg hf⟩

end Planar.Sweep
end

-- Planar.SweepDrawnContactCount
section
/-!
# Classes meeting a common connected set

For a held transition, the anchor can be included with the future
terminal before counting components. Every central class touches the
last group, and at most three lack a contact to the other terminal.
The number of classes touching the common drawing is therefore at
most twice the enlarged terminal component count plus three.
-/

namespace Planar.Sweep

open Finset Demand RimDrawing

variable {V Q : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {U H G T F A : Finset V} {n : ℕ}

omit [Fintype V] in
theorem connected_count (hg : Spans es G) : (components es G).card ≤ 1 := by
  apply Few.all.mp
  apply (Few.meeting hg Subset.rfl).of_imp
  intro D hd _ h
  obtain ⟨x,hx⟩ := hd.nonempty
  exact disjoint_left.mp h hx (hd.subset hx)

theorem Contacts.classes (h : Contacts es ds U H G)
    (R : RimDrawing es ds Q) {P : Set (V ⊕ Q)}
    (hp : (R.graph.induce P).Connected) (hg : Disjoint H G) (hg' : Spans es G)
    (hf : (H ∪ G)ᶜ ⊆ F) (hgf : Disjoint G F) (haf : Disjoint (H \ U) F)
    (hd : ∀ C, Component (joins es ds U Hᶜ) C (H \ U) →
      Disjoint (network C (R.centers C U Hᶜ)) P)
    (h₁ : ∀ D, Component es D G →
      Disjoint P (network D (R.terminal U G (H ∪ G)ᶜ G D)))
    (h₂ : ∀ E, Component es E F →
      Disjoint P (network E (R.terminal U (H ∪ G)ᶜ G F E))) :
    Few (joins es ds U Hᶜ) (H \ U)
      (fun C => Touching R.graph (network C (R.centers C U Hᶜ)) P)
      (2 * (components es F).card + 3) := by
  have hh : Few (joins es ds U Hᶜ) (H \ U)
      (fun C => Touching R.graph (network C (R.centers C U Hᶜ)) P ∧
        Contact es ds U C (H ∪ G)ᶜ G) (2 * (components es F).card) := by
    intro t ht
    have hg₁ : G ⊆ Hᶜ :=
      fun x hx => mem_compl.mpr (fun hh => disjoint_left.mp hg hh hx)
    have hg₂ : (H ∪ G)ᶜ ⊆ Hᶜ := compl_subset_compl.mpr subset_union_left
    have hc := R.class_bound hp (hg.mono_left sdiff_subset) haf hgf hg₁ hg₂
      Subset.rfl hf (fun C hc => (ht C hc).1) (fun C hc => h.last (ht C hc).1)
      (fun C hc => (ht C hc).2.2) (fun C hc => hd C (ht C hc).1) h₁ h₂
      (fun C hc => (ht C hc).2.1)
    have := connected_count hg'
    omega
  apply hh.combine h.exceptions
  intro C _ hc
  by_cases he : Contact es ds U C (H ∪ G)ᶜ G
  · exact .inl ⟨hc,he⟩
  · exact .inr he

theorem Contacts.classes_ordinary (h : Contacts es ds U H G) (R : RimDrawing es ds Q)
    (hg : Disjoint H G) (hg' : Spans es G)
    (hf : (H ∪ G)ᶜ ⊆ F) (hgf : Disjoint G F) (haf : Disjoint (H \ U) F)
    (hA : A.Nonempty) (ha : Spans es A) (ho : Disjoint (H \ U) A)
    (ha₁ : Disjoint A G) (ha₂ : Disjoint A F) :
    Few (joins es ds U Hᶜ) (H \ U) (fun C => Links es C A)
      (2 * (components es F).card + 3) := by
  have hp := R.connected_ordinary (c := fun _ => False) ha hA
    (fun _ h => h.elim)
  apply (h.classes R hp hg hg' hf hgf haf
    (fun _ hc => separate (ho.mono_left hc.subset) (fun _ _ => id))
    (fun _ hd => separate (ha₁.mono_right hd.subset) (fun _ h => h.elim))
    (fun _ he => separate (ha₂.mono_right he.subset) (fun _ h => h.elim))).of_imp
  exact fun _ hc h => R.touching h (ho.mono_left hc.subset)

end Planar.Sweep
end

-- Planar.SweepRetainedClasses
section
/-!
# Classes meeting retained terminal components

A common ordinary component on the old side can serve as one part
of the three-part count. The other parts are the last group and
the retained future components, with their assigned face centers.
A union over the old components gives a bound involving only the
two retained component counts and the three possible exceptions.
-/

namespace Planar.Sweep

open Finset Demand RimDrawing

variable {V Q J : Type} [DecidableEq V] {es : Edges V} {ds : Charges V}
  {I A B C D E U H G T X : Finset V} {n : ℕ}

theorem Few.indexed {t : Finset J} {p : J → Finset V → Prop}
    (h : ∀ i ∈ t, Few es X (p i) n) :
    Few es X (fun D => ∃ i ∈ t, p i D) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Few.zero (by simp)
  | @insert i t hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul]
    apply (ih (fun j hj => h j (mem_insert_of_mem hj))).combine (h i (mem_insert_self ..))
    rintro D _ ⟨j,hj,hp⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact .inr hp
    · exact .inl ⟨j,hj,hp⟩

variable [Fintype V]

theorem Contacts.retained_component (h : Contacts es ds U H G)
    (R : RimDrawing es ds Q)
    (hg : Disjoint H G) (hg' : Spans es G) (hu : U ⊆ H)
    (hb : Retained es ds (H \ U) (H ∪ G)ᶜ B)
    (hd : Component es D A) (ha : A ⊆ U) :
    Few (joins es ds U Hᶜ) (H \ U)
      (fun C => Links es C D ∧ Contact es ds U C (H ∪ G)ᶜ G)
      (2 * (components es B).card) := by
  intro t ht
  have hg₁ : G ⊆ Hᶜ :=
    fun x hx => mem_compl.mpr (fun hh => disjoint_left.mp hg hh hx)
  have hg₂ : B ⊆ Hᶜ := hb.subset.trans (compl_subset_compl.mpr subset_union_left)
  have hbg : Disjoint G B :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp (hb.subset h') (mem_union_right _ h)
  have hbh : Disjoint H B := disjoint_left.mpr fun _ h h' => mem_compl.mp (hg₂ h') h
  have hda : D ⊆ H := hd.subset.trans (ha.trans hu)
  have hdc : Disjoint (H \ U) D :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (ha (hd.subset h'))
  have hp := R.connected_ordinary (c := fun _ => False) hd.connected hd.nonempty
    (fun _ h => h.elim)
  have hc := R.class_bound hp (hg.mono_left sdiff_subset) (hbh.mono_left sdiff_subset)
    hbg hg₁ hg₂ Subset.rfl Subset.rfl
    (fun C hc => (ht C hc).1) (fun C hc => hb.last (h.last (ht C hc).1))
    (fun C hc => hb.contact (ht C hc).1.subset (ht C hc).2.2)
    (fun C hc => separate (hdc.mono_left (ht C hc).1.subset) (fun _ _ => id))
    (fun _ he => separate (hg.mono hda he.subset) (fun _ h => h.elim))
    (fun _ he => separate (hbh.mono hda he.subset) (fun _ h => h.elim))
    (fun C hc => R.touching (ht C hc).2.1 (hdc.mono_left (ht C hc).1.subset))
  have := connected_count hg'
  omega

theorem Contacts.retained_classes (h : Contacts es ds U H G)
    (R : RimDrawing es ds Q)
    (hg : Disjoint H G) (hg' : Spans es G) (hu : U ⊆ H)
    (ha : Retained es ds (H \ U) U A)
    (hb : Retained es ds (H \ U) (H ∪ G)ᶜ B) :
    Few (joins es ds U Hᶜ) (H \ U) (fun C => Links es C U)
      ((components es A).card * (2 * (components es B).card) + 3) := by
  have hh := Few.indexed (t := components es A) (fun D hd =>
    h.retained_component R hg hg' hu hb (mem_components.mp hd) ha.subset)
  apply hh.combine h.exceptions
  intro C hc he
  by_cases ht : Contact es ds U C (H ∪ G)ᶜ G
  · obtain ⟨D,hd,hD⟩ := (ha.link hc.subset he).component
    exact .inl ⟨D,mem_components.mpr hd,hD,ht⟩
  · exact .inr ht

end Planar.Sweep
end
