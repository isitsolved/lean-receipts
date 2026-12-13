import CapLift101
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

namespace CapSeedField101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapBits101 CapDefects101 CapCanvas101 CapCluster101
  CapEntry101 CapDensity101 CapLift101 CapChart101 Classical
variable {ν : Code} {V I : Type} {F : Series V I ℝ} {tests : ℕ → Tests I}
  {a b p r : Ref} {L M : Ref → Prop} {q d : ℕ}

theorem companions (C : Core ν L M q) (hp : M p) (a : Ref) :
    ∃ u v, u≠a ∧ v≠a ∧ u≠v ∧ Inc ν L M u p ∧ Inc ν L M v p := by
  have hi := corner_inj C.lim (C.mark p hp)
  have h₁ : corner ν p .A ≠ corner ν p .B := fun he => by cases hi he
  have h₂ : corner ν p .A ≠ corner ν p .C := fun he => by cases hi he
  have h₃ : corner ν p .B ≠ corner ν p .C := fun he => by cases hi he
  by_cases h : corner ν p .A=a
  · subst a
    exact ⟨_,_,h₁.symm,h₂.symm,h₃,C.edge hp .B,C.edge hp .C⟩
  by_cases h' : corner ν p .B=a
  · subst a
    exact ⟨_,_,h,h₃.symm,h₂,C.edge hp .A,C.edge hp .C⟩
  exact ⟨_,_,h,h',h₁,C.edge hp .A,C.edge hp .B⟩

variable (A : Atlas F tests ν) {K : IntermediateField ℚ G}

def known (K : IntermediateField ℚ G) (A : Atlas F tests ν) (a : Ref) :=
  A.X a∈K ∧ A.Y a∈K

theorem through (C : Core ν L M q) (h : Inc ν L M a p) :
    A.Y a=A.slope p*A.X a+A.offset p :=
  (A.touch (C.tick a h.1) (C.mark p h.2.2.1)).mpr h.2.2.2

theorem retrieve_line (C : Core ν L M q) (hp : M p) (a : Ref)
    (hk : ∀ u, u≠a → Inc ν L M u p → known K A u) :
    A.slope p∈K ∧ A.offset p∈K := by
  obtain ⟨u,v,hu,hv,hn,h₁,h₂⟩ := companions C hp a
  have ha := through A C h₁
  have hb := through A C h₂
  obtain ⟨hx,hy⟩ := hk u hu h₁
  obtain ⟨hx',hy'⟩ := hk v hv h₂
  have hne : A.X u≠A.X v := by
    intro he
    apply hn
    exact A.distinct (C.tick u h₁.1) (C.tick v h₂.1) (h₁.2.1.trans h₂.2.1.symm) he
      (by rw [ha,hb,he])
  have he : A.slope p=(A.Y u-A.Y v)/(A.X u-A.X v) := by
    apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
    rw [ha,hb]
    ring
  have hm : A.slope p∈K := he.symm ▸ K.div_mem (K.sub_mem hy hy') (K.sub_mem hx hx')
  have hg : A.offset p=A.Y u-A.slope p*A.X u := by rw [ha];ring
  exact ⟨hm,hg.symm ▸ K.sub_mem hy (K.mul_mem hm hx)⟩

theorem retrieve_point (C : Core ν L M q) (hp : Inc ν L M a p)
    (hr : Inc ν L M a r) (hn : p≠r)
    (hk : ∀ u, u≠a → (Inc ν L M u p ∨ Inc ν L M u r) → known K A u) :
    known K A a := by
  have ha := through A C hp
  have hb := through A C hr
  obtain ⟨hm,hb₁⟩ := retrieve_line A C hp.2.2.1 a (fun u hu h => hk u hu (.inl h))
  obtain ⟨hm',hb₂⟩ := retrieve_line A C hr.2.2.1 a (fun u hu h => hk u hu (.inr h))
  have hne : A.slope p≠A.slope r := by
    intro he
    apply hn
    apply A.distinguish (C.mark _ hp.2.2.1) (C.mark _ hr.2.2.1) he
    rw [he] at ha
    exact add_left_cancel (ha.symm.trans hb)
  have he : A.X a=(A.offset r-A.offset p)/(A.slope p-A.slope r) := by
    apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
    linear_combination hb - ha
  have hx : A.X a∈K := he.symm ▸ K.div_mem (K.sub_mem hb₂ hb₁) (K.sub_mem hm hm')
  exact ⟨hx,ha.symm ▸ K.add_mem (K.mul_mem hm hx) hb₁⟩

theorem built_known (C : Core ν L M q) {seed : List Ref}
    (hk : ∀ a∈seed, known K A a) {n : ℕ} (h : CapSeed101.Built (Inc ν L M) seed n a) :
    known K A a := by
  induction n generalizing a with
  | zero => exact hk _ h
  | succ n ih =>
    rw [CapSeed101.Built] at h
    rcases h with ha|⟨p,r,hne,hp,hr,hx⟩
    · exact ih ha
    exact retrieve_point A C hp hr hne (fun u hu hm => ih (hx u hu hm))

theorem fg (C : Core ν L M q) (hg : Generated ν L M) :
    ∃ K : IntermediateField ℚ G, K.FG ∧
      (∀ a, L a → col a=0 → known K A a) ∧
      (∀ p, M p → A.slope p∈K ∧ A.offset p∈K) := by
  obtain ⟨seed,_,_,hs⟩ := hg
  let B := seed.toFinset.image A.X ∪ seed.toFinset.image A.Y
  let K := IntermediateField.adjoin ℚ (↑B:Set G)
  have h₀ : ∀ a∈seed, known K A a := by
    intro a ha
    have hh := List.mem_toFinset.mpr ha
    exact ⟨IntermediateField.subset_adjoin ℚ (↑B:Set G)
      (show A.X a∈B from Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh)),
      IntermediateField.subset_adjoin ℚ (↑B:Set G)
      (show A.Y a∈B from Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh))⟩
  have h₁ : ∀ a, L a → col a=0 → known K A a := by
    intro a ha hc
    obtain ⟨n,hn⟩ := hs a ha hc
    exact built_known A C h₀ hn
  exact ⟨K,IntermediateField.fg_adjoin_finset B,h₁,fun p hp =>
    retrieve_line A C hp p (fun _ _ h => h₁ _ h.1 h.2.1)⟩

structure Model (F : Series V I ℝ) (tests : ℕ → Tests I) (ν : Code) (L M : Ref → Prop) where
  atlas : Atlas F tests ν
  K : IntermediateField ℚ G
  finite : K.FG
  X : Ref → K
  Y : Ref → K
  slope : Ref → K
  offset : Ref → K
  x_eq : ∀ a, L a → col a=0 → (X a : G) = atlas.X a
  y_eq : ∀ a, L a → col a=0 → (Y a : G) = atlas.Y a
  slope_eq : ∀ p, M p → (slope p : G) = atlas.slope p
  offset_eq : ∀ p, M p → (offset p : G) = atlas.offset p

def narrow (K : IntermediateField ℚ G) (f : Ref → G) (a : Ref) : K :=
  if h : f a∈K then ⟨f a,h⟩ else 0

theorem narrow_eq {f : Ref → G} (ha : f a∈K) : (narrow K f a:G)=f a := by
  rw [narrow,dif_pos ha]

theorem model {t : ℕ} (h : Snapshot F tests ν d q) (C : Core ν L M t) (hg : Generated ν L M) :
    Nonempty (Model F tests ν L M) := by
  obtain ⟨A⟩ := realize h
  obtain ⟨K,hf,h₁,h₂⟩ := fg A C hg
  exact ⟨⟨A,K,hf,narrow K A.X,narrow K A.Y,narrow K A.slope,narrow K A.offset,
    fun a ha hc => narrow_eq (h₁ a ha hc).1,fun a ha hc => narrow_eq (h₁ a ha hc).2,
    fun p hp => narrow_eq (h₂ p hp).1,fun p hp => narrow_eq (h₂ p hp).2⟩⟩

theorem core (h : Snapshot F tests ν d q) :
    Core ν (Lines q ν) (Marks q ν) (cost q) :=
  ⟨h.limit,fun _ ha => ha.1,fun _ hp => hp.1,h.closed,h.owners,h.rate⟩

theorem global_model (h : Snapshot F tests ν d q) :
    Nonempty (Model F tests ν (Lines q ν) (Marks q ν)) :=
  model h (core h) h.generated

namespace Model
variable (T : Model F tests ν L M) {W : List Ref} {t : ℕ}

def domain (L : Ref → Prop) (W : List Ref) := ∀ a∈W, L a ∧ col a=0

theorem valid (C : Core ν L M t) (hw : domain L W) :
    ∀ a∈W, Atlas.ValidPoint ν a := fun a ha => ⟨C.tick a (hw a ha).1,(hw a ha).2⟩

theorem points (C : Core ν L M t) (hw : domain L W) :
    CapRecords101.Points W T.X T.Y := by
  intro a ha b hb hx hy
  apply T.atlas.germ_points W (valid C hw) _ ha _ hb
  · rw [←T.x_eq _ (hw _ ha).1 (hw _ ha).2,←T.x_eq _ (hw _ hb).1 (hw _ hb).2,hx]
  rw [←T.y_eq _ (hw _ ha).1 (hw _ ha).2,←T.y_eq _ (hw _ hb).1 (hw _ hb).2,hy]

theorem touch (C : Core ν L M t) (ha : L a) (hc : col a=0) (hp : M p) :
    T.Y a = T.slope p*T.X a+T.offset p ↔ owns ν a p := by
  rw [←T.atlas.touch (C.tick a ha) (C.mark p hp),←T.y_eq a ha hc,←T.x_eq a ha hc,
    ←T.slope_eq _ hp,←T.offset_eq _ hp]
  exact Subtype.val_injective.eq_iff.symm

theorem cap (C : Core ν L M t) (hn : W.Nodup) (hw : domain L W) :
    CapPlane101.NoFive W T.X T.Y := by
  intro w hsub hw' ℓ ho
  have he : (ℓ.A:G) ≠ 0 ∨ (ℓ.B:G) ≠ 0 := by
    rcases ℓ.proper with h|h
    · exact .inl (fun hx => h (Subtype.ext hx))
    exact .inr (fun hx => h (Subtype.ext hx))
  apply T.atlas.germ_cap W hn (valid C hw) w hsub hw' ⟨ℓ.A,ℓ.B,ℓ.K,he⟩
  intro a ha
  obtain ⟨h₁,h₂⟩ := hw a (hsub.subset ha)
  unfold CapPlane101.On
  rw [←T.x_eq a h₁ h₂,←T.y_eq a h₁ h₂]
  exact congrArg (fun z : T.K => (z:G)) (ho a ha)

end Model

end
end CapSeedField101

#print axioms CapSeedField101.retrieve_line
#print axioms CapSeedField101.retrieve_point
#print axioms CapSeedField101.built_known
#print axioms CapSeedField101.fg
#print axioms CapSeedField101.model
#print axioms CapSeedField101.global_model
#print axioms CapSeedField101.Model.points
#print axioms CapSeedField101.Model.touch
#print axioms CapSeedField101.Model.cap
