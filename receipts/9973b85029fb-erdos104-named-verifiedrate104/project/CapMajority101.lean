import CapQuad101
/-!
# A giant monochromatic class and a seed-supported complement bound

There is no bound on the number of labels and no measurability assumption
on either the labeling or its unions. These are purely finite lemmas.
-/
namespace CapMajority101
open CapAD101 CapVal101 CapBits101 CapRef101 CapEntry101 CapCluster101
  CapChart101 CapQuad101 CapDensity101 Filter
noncomputable section
open Classical
variable {α:Type} {ι:Type*} {s t:List α} {P Q:α→Prop} {e D k:ℕ}
  {ν:Code} {L M χ:Ref→Prop} {q d n:ℕ} {a b p u:Ref}

theorem pop_mono (h:∀x∈s,P x → Q x) : pop s P ≤ pop s Q := by
  apply mass_mono
  intro x hx
  by_cases hs:P x
  · simp [hs,h x hx hs]
  simp [hs]

theorem pop_congr (h:∀x∈s,P x ↔ Q x) : pop s P=pop s Q :=
  le_antisymm (pop_mono fun x hx => (h x hx).mp)
    (pop_mono fun x hx => (h x hx).mpr)

theorem counts (s:List α) (P:α→Prop) : pop s P + pop s (fun x => ¬P x)=s.length := by
  rw [pop,pop,←mass_add]
  rw [show s.length=mass s (fun _=>1) by simp [mass_const]]
  apply mass_congr
  intro x _
  by_cases h:P x <;> simp [h]

theorem pop_all (h:∀x∈s,P x) : pop s P=s.length := by
  rw [show s.length=mass s (fun _=>1) by simp [mass_const]]
  apply mass_congr
  exact fun x hx => tick_true (h x hx)

theorem pop_none (h:∀x∈s,¬P x) : pop s P=0 := by
  apply mass_zero
  exact fun x hx => tick_false (h x hx)

theorem pop_or (s:List α) (P Q:α→Prop) :
    pop s (fun x => P x ∨ Q x) ≤ pop s P + pop s Q := by
  rw [pop,pop,pop,←mass_add]
  apply mass_mono
  intro x _
  by_cases h:P x <;> by_cases h':Q x <;> simp [h,h']

theorem majority {f:α→ι} (hd:0<D) (hs:3*D≤e*s.length)
    (unbalanced:∀P:ι→Prop, e*pop s (fun x => P (f x)) < D ∨
       e*pop s (fun x => ¬P (f x)) < D) :
    ∃i:ι,e*pop s (fun x => f x≠i)<D := by
  by_contra! h
  have aux : ∀t:List ι,e*pop s (fun x => f x∈t)<D := by
    intro t
    induction t with
    | nil => rw [pop_none (by simp),mul_zero];exact hd
    | cons i t ih =>
      have ha := (unbalanced (fun j => j=i)).resolve_right (not_lt.mpr (h i))
      rcases unbalanced (fun j => j∈i::t) with h₁|h₂
      · exact h₁
      have hle : pop s (fun x => f x∈i::t) ≤ pop s (fun x => f x=i) + pop s (fun x => f x∈t) := by
        simpa only [List.mem_cons] using pop_or s (fun x => f x=i) (fun x => f x∈t)
      have hsum := Nat.mul_le_mul_left e hle
      rw [Nat.mul_add] at hsum
      have ht := congrArg (e*·) (counts s (fun x => f x∈i::t))
      rw [Nat.mul_add] at ht
      omega
  have ht := aux (s.map f)
  rw [pop_all (fun x hx => List.mem_map.mpr ⟨x,hx,rfl⟩)] at ht
  omega

def agrees (f:Ref→ι) (g:Quad Ref) :=
  ∀x y, attends g x → attends g y → f x=f y

theorem mixed_bad {f:Ref→ι} (P:ι→Prop) (g:Quad Ref)
    (h:mixed g (fun x => P (f x))) : ¬agrees f g := by
  obtain ⟨x,y,hx,hy,h,h'⟩ := h
  intro hg
  apply h'
  rw [←hg x y hx hy]
  exact h

theorem finite_majority {s:List Ref} {T:List (Quad Ref)} {f:Ref→ι}
    (hd:0<D) (hs:3*D≤e*s.length)
    (cut:∀χ:Ref→Prop,D≤e*pop s χ → D≤e*pop s (fun x => ¬χ x) →
      D^2≤k*pop T (fun g => mixed g χ))
    (few:k*pop T (fun g => ¬agrees f g)<D^2) :
    ∃i:ι,e*pop s (fun x => f x≠i)<D := by
  apply majority hd hs
  intro P
  by_contra! h
  have hm := cut (fun x => P (f x)) h.1 h.2
  exact not_le_of_gt few (hm.trans (Nat.mul_le_mul_left k
    (pop_mono fun g _ hh => mixed_bad P g hh)))

/-- A preserved test cannot fail at exactly one of a mark's vertices.
This holds for membership in a linear subspace as soon as the four
vectors have a dependence with every relevant coefficient nonzero. -/
def Propagates (ν:Code) (M χ:Ref→Prop) :=
  ∀p,M p → ∀a,attends (E ν p) a → ¬χ a →
    ∃b,attends (E ν p) b ∧ b≠a ∧ ¬χ b

def Actual (ν:Code) (L M χ:Ref→Prop) :=
  Propagates ν M χ ∧ ∃a,L a ∧ col a=0 ∧ ¬χ a

theorem missed_seed (C:Core ν L M q) (hχ:Propagates ν M χ)
    {seed:List Ref} (hb:CapSeed101.Built (Inc ν L M) seed n a) (ha:¬χ a) :
    ∃u∈seed,¬χ u := by
  induction n generalizing a with
  | zero => exact ⟨a,hb,ha⟩
  | succ n ih =>
    rw [CapSeed101.Built] at hb
    rcases hb with hb|⟨p,r,_,hp,_,hh⟩
    · exact ih hb ha
    have hm := hp.2.2.1
    obtain ⟨b,hf,hne,hb⟩ := hχ p hm a ((inc_iff C hm).mpr hp) ha
    exact ih (hh b hne (.inl ((inc_iff C hm).mp hf))) hb

theorem companions (C:Core ν L M q) (hχ:Propagates ν M χ) (ha:¬χ a) (D:ℕ) :
    ((CapCluster101.inner ν L M D).filter (Inc ν L M a)).card ≤
      ((carriers ν L D).filter (fun b => ¬χ b)).card := by
  let H := (CapCluster101.inner ν L M D).filter (Inc ν L M a)
  have pick : ∀p∈H,∃b,Inc ν L M b p ∧ b≠a ∧ ¬χ b ∧ b∈carriers ν L D := by
    intro p hp
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hp
    have hm := h.2.2.1
    obtain ⟨b,hb,hne,hb'⟩ := hχ p hm a ((inc_iff C hm).mpr h) ha
    obtain ⟨i,rfl⟩ := attends_corner.mp hb
    exact ⟨_,C.edge hm i,hne,hb',(C.mem_inner.mp hi).2.2 i⟩
  choose! f hf hn hχ' hw using pick
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    exact Finset.mem_filter.mpr ⟨hw p hp,hχ' p hp⟩
  intro p hp r hr he
  have h := hf r hr
  rw [←he] at h
  exact CapEntry101.unique C.lim (hn p hp) (Finset.mem_filter.mp hp).2 (hf p hp)
    (Finset.mem_filter.mp hr).2 h

theorem outside (C:Core ν L M q) (hd:1024≤d)
    {seed:List Ref} (hs:∀a∈seed,L a ∧ col a=0)
    (hg:∀a,L a → col a=0 → ∃n, CapSeed101.Built (Inc ν L M) seed n a) :
    ∀ᶠ D:ℕ in atTop, ∀χ,Actual ν L M χ →
      D≤2*d*q*pop (carriers ν L D).toList (fun x => ¬χ x) := by
  have h : ∀ᶠ D:ℕ in atTop, ∀a∈seed.toFinset,
      D≤2*d*q*((CapCluster101.inner ν L M D).filter (Inc ν L M a)).card := by
    apply (eventually_all_finset _).mpr
    intro a ha
    have h' := hs a (List.mem_toFinset.mp ha)
    exact C.rate hd h'.1 h'.2
  filter_upwards [h] with D hD χ hχ
  obtain ⟨hp,a,ha,hc,hout⟩ := hχ
  obtain ⟨n,hn⟩ := hg a ha hc
  obtain ⟨u,hu,hu'⟩ := missed_seed C hp hn hout
  rw [CapQuad101.pop_eq]
  exact (hD u (List.mem_toFinset.mpr hu)).trans
    (Nat.mul_le_mul_left _ (companions C hp hu' D))

section Linear

variable {F W:Type*} [Field F] [AddCommGroup W] [Module F W] {X:Ref→W}

/-- The weak algebraic input required from a projective lift: at each
marked tuple, each vector lies in the span of the others. -/
def Supported (F:Type*) [Field F] [Module F W]
    (ν:Code) (M:Ref→Prop) (X:Ref→W) :=
  ∀p,M p → ∀a,attends (E ν p) a →
    X a ∈ Submodule.span F (X '' {b | attends (E ν p) b ∧ b≠a})

theorem propagated (h:Supported F ν M X) (U:Submodule F W) :
    Propagates ν M (fun x => X x ∈ U) := by
  intro p hp a ha hout
  by_contra! hn
  have sub : Submodule.span F (X '' {b | attends (E ν p) b ∧ b≠a}) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,⟨hb,hne⟩,rfl⟩
    exact hn b hb hne
  exact hout (sub (h p hp a ha))

theorem actual_submodule (h:Supported F ν M X)
    (hs:Submodule.span F (X '' {a | L a ∧ col a=0})=⊤)
    {U:Submodule F W} (hu:U≠⊤) :
    Actual ν L M (fun x => X x ∈ U) := by
  refine ⟨propagated h U,?_⟩
  by_contra! hn
  apply hu
  apply top_unique
  rw [←hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,⟨ha,hc⟩,rfl⟩
  exact hn a ha hc

theorem supported_of_two (h:∀p,M p → ∀a,attends (E ν p) a →
    ∃b c,attends (E ν p) b ∧ b≠a ∧ attends (E ν p) c ∧ c≠a ∧
      ∃r s:F,X a=r • X b+s • X c) : Supported F ν M X := by
  intro p hp a ha
  obtain ⟨b,c,hb,hb',hc,hc',r,s,hx⟩ := h p hp a ha
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ r (Submodule.subset_span ⟨b,⟨hb,hb'⟩,rfl⟩))
    (Submodule.smul_mem _ s (Submodule.subset_span ⟨c,⟨hc,hc'⟩,rfl⟩))

end Linear
end
end CapMajority101

