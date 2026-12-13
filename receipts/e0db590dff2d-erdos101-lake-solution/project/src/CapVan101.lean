import CapCub101

noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 900000

variable {W Z : Space} {s t : Finset Pt} {p q l : Form} {x y : Pt}

def van (W : Space) (s : Finset Pt) : Space where
  carrier := {p | p ∈ W ∧ ∀ x ∈ s, p x = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨W.add_mem hf hg, fun x hx => by simp [hf' x hx,hg' x hx]⟩
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    exact ⟨W.smul_mem c hf, fun x hx => by simp [hf' x hx]⟩

theorem mem_van : p ∈ van W s ↔ p ∈ W ∧ ∀ x ∈ s, p x = 0 := Iff.rfl

theorem van_le : van W s ≤ W := fun _ h => h.1

instance finiteVan [FiniteDimensional ℝ W] : FiniteDimensional ℝ (van W s) :=
  .of_injective _ (Submodule.inclusion_injective (van_le (W:=W) (s:=s)))

theorem van_anti (h : s ⊆ t) : van W t ≤ van W s := fun _ hh =>
  ⟨hh.1,fun _ hx => hh.2 _ (h hx)⟩

def eva (W : Space) (s : Finset Pt) : W →ₗ[ℝ] (s → ℝ) where
  toFun p x := p.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem nullity (W : Space) [FiniteDimensional ℝ W] (s : Finset Pt) :
    finrank ℝ W ≤ s.card + finrank ℝ (van W s) := by
  have h : (eva W s).ker.map W.subtype = van W s := by
    ext p
    constructor
    · rintro ⟨⟨q,hq⟩,hq',rfl⟩
      have he := LinearMap.mem_ker.mp hq'
      exact ⟨hq, fun x hx => congrFun he ⟨x,hx⟩⟩
    · rintro ⟨hp,h⟩
      exact ⟨⟨p,hp⟩, LinearMap.mem_ker.mpr (funext fun x => h x x.property), rfl⟩
  rw [←h, Submodule.finrank_map_subtype_eq, ← (eva W s).finrank_range_add_finrank_ker]
  apply Nat.add_le_add_right
  simpa [finrank_pi] using (eva W s).range.finrank_le

theorem through (W : Space) [FiniteDimensional ℝ W] (s : Finset Pt)
    (h : s.card < finrank ℝ W) : ∃ p ∈ van W s, p ≠ 0 := by
  by_contra! hp
  have hz : van W s = ⊥ := bot_unique fun p h => by simp [hp p h]
  have hv := nullity W s
  rw [hz,finrank_bot] at hv
  omega

def separates (W : Space) (s : Finset Pt) : Prop :=
  ∀ x ∈ s, ∃ p ∈ W, p x ≠ 0 ∧ ∀ y ∈ s, y ≠ x → p y = 0

theorem sep_sub (h : separates W s) (hsub : t ⊆ s) : separates W t := by
  intro x hx
  obtain ⟨p,hp,hn,he⟩ := h _ (hsub hx)
  exact ⟨p,hp,hn,fun _ hy => he _ (hsub hy)⟩

theorem sep_dim [FiniteDimensional ℝ W] (h : separates W s) :
    s.card + finrank ℝ (van W s) ≤ finrank ℝ W := by
  induction s using Finset.induction_on with
  | empty => simpa using (Submodule.finrank_mono (van_le (s:=∅) (W:=W)))
  | @insert x s hx ih =>
    have h' := ih (sep_sub h (Finset.subset_insert _ _))
    obtain ⟨p,hp,hn,he⟩ := h x (Finset.mem_insert_self _ _)
    have lt : van W (insert x s) < van W s := by
      refine lt_of_le_not_ge (van_anti (Finset.subset_insert _ _)) ?_
      intro H
      have hz : p ∈ van W s := ⟨hp,fun y hy => he _ (Finset.mem_insert_of_mem hy)
        (fun e => hx (e ▸ hy))⟩
      exact hn ((H hz).2 x (Finset.mem_insert_self _ _))
    have hf := Submodule.finrank_lt_finrank_of_lt lt
    rw [Finset.card_insert_of_notMem hx]
    omega

theorem dictated [FiniteDimensional ℝ W] (hW : finrank ℝ W ≤ 1)
    (hp : p ∈ W) (hn : p ≠ 0) (hq : q ∈ W) : ∃ c : ℝ, c • p = q := by
  have le : Submodule.span ℝ ({p} : Set Form) ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp)
  have he := Submodule.eq_of_le_of_finrank_le le (by rw [finrank_span_singleton hn]; exact hW)
  exact Submodule.mem_span_singleton.mp (he.symm ▸ hq)

def times (q : Form) (W : Space) : W →ₗ[ℝ] Form where
  toFun p := q * p.val
  map_add' p p' := mul_add q p.val p'.val
  map_smul' c p := by ext x; simp; ring

def mixed (q : Form) (W : Space) : Space := (times q W).range

instance finiteMix [FiniteDimensional ℝ W] : FiniteDimensional ℝ (mixed q W) :=
  Module.Finite.range _

theorem mem_mixed : p ∈ mixed q W ↔ ∃ g ∈ W, q * g = p := by
  constructor
  · rintro ⟨⟨g,hg⟩,he⟩
    exact ⟨g,hg,he⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨⟨g,hg⟩,he⟩

theorem dim_mix (h : ∀ g ∈ W, g ≠ 0 → q * g ≠ 0) :
    finrank ℝ (mixed q W) = finrank ℝ W := by
  apply LinearMap.finrank_range_of_inj (f:=times q W)
  rw [←LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨g,hg⟩ hz
  apply Subtype.ext
  exact by_contra fun hn => h g hg hn hz

theorem saturated {U V : Space} [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (hu : U ≤ W) (hv : V ≤ W) (hn : U ⊓ V = ⊥)
    (hd : finrank ℝ W ≤ finrank ℝ U + finrank ℝ V) : W = U ⊔ V := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hn,finrank_bot,add_zero] at h
  exact (Submodule.eq_of_le_of_finrank_le (sup_le hu hv) (h.symm ▸ hd)).symm

theorem minimal (W : Space) [FiniteDimensional ℝ W] (s : Finset Pt)
    (h : van W s = ⊥) : ∃ t ⊆ s, t.card = finrank ℝ W ∧ separates W t := by
  let P := s.powerset.filter fun t => van W t = ⊥
  have hs : s ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),h⟩
  obtain ⟨t,ht,hmin⟩ := P.exists_min_image Finset.card ⟨s,hs⟩
  obtain ⟨ht',hz⟩ := Finset.mem_filter.mp ht
  have hts := Finset.mem_powerset.mp ht'
  have hsep : separates W t := by
    intro x hx
    have hn : van W (t.erase x) ≠ ⊥ := by
      intro he
      have le := hmin _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hts),he⟩)
      exact (Finset.card_erase_lt_of_mem hx).not_ge le
    obtain ⟨q,hq,hne⟩ := (Submodule.ne_bot_iff _).mp hn
    refine ⟨q,hq.1,?_,fun y hy hyx => hq.2 _ (Finset.mem_erase.mpr ⟨hyx,hy⟩)⟩
    intro he
    apply hne
    apply (Submodule.mem_bot ℝ).mp
    rw [←hz]
    refine ⟨hq.1,fun y hy => ?_⟩
    by_cases e : y = x
    · exact e ▸ he
    exact hq.2 _ (Finset.mem_erase.mpr ⟨e,hy⟩)
  refine ⟨t,hts,?_,hsep⟩
  have h1 := nullity W t
  have h2 := sep_dim hsep
  rw [hz,finrank_bot] at h1 h2
  omega

def Geo (s : Finset Pt) : Prop :=
  (∀ x ∈ s, ∃ l ∈ L, l x ≠ 0) ∧
  (∀ x ∈ s, ∀ y ∈ s, y ≠ x → ∃ l ∈ L, l x ≠ 0 ∧ l y = 0)

def Few (W : Space) (s : Finset Pt) (n : ℕ) : Prop :=
  ∀ t ⊆ s, ∀ p ∈ van W t, p ≠ 0 → t.card ≤ n

theorem Geo.sub (h : Geo s) (hsub : t ⊆ s) : Geo t :=
  ⟨fun x hx => h.1 x (hsub hx),fun x hx y hy => h.2 x (hsub hx) y (hsub hy)⟩

theorem Few.sub {n : ℕ} (h : Few W s n) (hsub : t ⊆ s) : Few W t n :=
  fun _ hu => h _ (hu.trans hsub)

theorem Few.large {n : ℕ} (h : Few W s n) (hsub : t ⊆ s) (hc : n < t.card) :
    van W t = ⊥ := by
  by_contra hn
  obtain ⟨_,hp,hn'⟩ := (Submodule.ne_bot_iff _).mp hn
  exact hc.not_ge (h _ hsub _ hp hn')

theorem Few.avoid {n : ℕ} (h : Few W s n) (hp : p ∈ W) (hn : p ≠ 0) :
    s.card ≤ n + (s.filter fun x => p x ≠ 0).card := by
  have hh := h (s.filter fun x => p x = 0) (Finset.filter_subset _ _) p
    ⟨hp,fun _ hx => (Finset.mem_filter.mp hx).2⟩ hn
  exact (Finset.card_filter_add_card_filter_not (s:=s) (fun x => p x = 0)).symm.le.trans
    (Nat.add_le_add_right hh _)

theorem Few.product {m n : ℕ} (h : Few W s m) (h' : Few Z s n)
    (hp : p ∈ W) (hn : p ≠ 0) (hq : q ∈ Z) (hq' : q ≠ 0)
    (hz : ∀ x ∈ s, (p*q) x = 0) : s.card ≤ m + n := by
  apply (h.avoid hp hn).trans
  apply Nat.add_le_add_left
  refine h' _ (Finset.filter_subset _ _) q ⟨hq,?_⟩ hq'
  intro x hx
  obtain ⟨hx',hnx⟩ := Finset.mem_filter.mp hx
  exact (mul_eq_zero.mp (hz x hx')).resolve_left hnx

theorem two (h : Geo s) (hc : s.card = 2) : separates L s := by
  intro x hx
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp
    (show (s.erase x).card = 1 by rw [Finset.card_erase_of_mem hx,hc])
  have hbx := Finset.mem_erase.mp (show b ∈ s.erase x by simp [hb])
  obtain ⟨l,hl,hn,hz⟩ := h.2 _ hx _ hbx.2 hbx.1
  refine ⟨l,hl,hn,fun y hy hyx => ?_⟩
  have h' := Finset.mem_erase.mpr ⟨hyx,hy⟩
  rw [hb,Finset.mem_singleton] at h'
  exact h' ▸ hz

theorem three (h : Geo s) (hc : s.card = 3) : separates Q s := by
  intro x hx
  obtain ⟨b,c,_,hbc⟩ := Finset.card_eq_two.mp
    (show (s.erase x).card = 2 by rw [Finset.card_erase_of_mem hx,hc])
  have hbx := Finset.mem_erase.mp (show b ∈ s.erase x by simp [hbc])
  have hcx := Finset.mem_erase.mp (show c ∈ s.erase x by simp [hbc])
  obtain ⟨l,hl,hn,hz⟩ := h.2 _ hx _ hbx.2 hbx.1
  obtain ⟨l',hl',hn',hz'⟩ := h.2 _ hx _ hcx.2 hcx.1
  refine ⟨l*l',mulL hl hl',mul_ne_zero hn hn',fun y hy hyx => ?_⟩
  have h' := Finset.mem_erase.mpr ⟨hyx,hy⟩
  rw [hbc,Finset.mem_insert,Finset.mem_singleton] at h'
  rcases h' with rfl|rfl <;> simp [hz,hz']

theorem four (h : Geo s) (hc : s.card = 4) : separates C s := by
  intro x hx
  obtain ⟨b,hb⟩ := Finset.card_pos.mp
    (show 0 < (s.erase x).card by rw [Finset.card_erase_of_mem hx,hc]; decide)
  have hbx := Finset.mem_erase.mp hb
  obtain ⟨l,hl,hn,hz⟩ := h.2 _ hx _ hbx.2 hbx.1
  obtain ⟨p,hp,hp',he⟩ := three (h.sub (Finset.erase_subset b s))
    (by rw [Finset.card_erase_of_mem hbx.2,hc]) x (Finset.mem_erase.mpr ⟨hbx.1.symm,hx⟩)
  refine ⟨p*l,mulQ hp hl,mul_ne_zero hp' hn,fun y hy hyx => ?_⟩
  by_cases e : y = b
  · simp [e,hz]
  simp [he y (Finset.mem_erase.mpr ⟨e,hy⟩) hyx]

end CapCub101

