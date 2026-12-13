import CapGlobalGauge101

namespace CapGaugedRows101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101 CapWord101
  CapGermAlg101 CapChart101 CapDefects101 CapRoutes101 CapReturn101
  CapVal101 CapQuad101 CapViewAD101 CapChosen101 CapCircuit101 CapGlobalGauge101
  CapEntry101 CapMajority101 Classical
variable {ν : Code} {a b c d p u : Ref} {L M : Ref → Prop} {q k : ℕ}
  {V I : Type} {F : Series V I ℝ} {tests : ℕ → Tests I}
  {w v : Word} {t s : List Ref} {i j l : Role}

def IDs (L : Ref → Prop) := {a | ID L a}

def pairs {W : Type} [AddCommGroup W] (K : Type) [Field K] [Module K W]
    (ν : Code) (M : Ref → Prop) (X : Ref → W) :=
  ∀ p,M p → ∀ a b c,attends (E ν p) a → attends (E ν p) b → attends (E ν p) c →
      a ≠ b → ∃ r s : K,X c=r • X a + s • X b

def separate {W : Type} [AddCommGroup W] (K : Type) [Field K] [Module K W]
    (L : Ref → Prop) (X : Ref → W) :=
  ∀ a,ID L a → ∀ b,ID L b → a≠b → ∀ r : K, X a≠r • X b

theorem supported {W : Type} [AddCommGroup W] {K : Type} [Field K] [Module K W]
    {X : Ref → W} (C : Core ν L M q) (hp : pairs K ν M X) :
    CapMajority101.Supported K ν M X := by
  intro p hm a ha
  obtain ⟨b,c,hb,hc,hn,h₁,h₂⟩ := companions C hm a
  have he := (inc_iff C hm).2 h₁
  have hf := (inc_iff C hm).2 h₂
  obtain ⟨r,s,h⟩ := hp p hm b c a he hf ha hn
  rw [h]
  exact Submodule.add_mem _ (Submodule.smul_mem _ r (Submodule.subset_span ⟨b,⟨he,hb⟩,rfl⟩))
    (Submodule.smul_mem _ s (Submodule.subset_span ⟨c,⟨hf,hc⟩,rfl⟩))

theorem cornerID (C : Core ν L M q) (hp : M p) (i : Role) : ID L (corner ν p i) :=
  ⟨(C.edge hp i).1,(C.edge hp i).2.1⟩

theorem simple (C : Core ν L M q) (hp : M p) (hi : i≠l) (hj : j≠l) :
    Path ν M (corner ν p i) (corner ν p j) [(i,j,l)] [p] :=
  ⟨hp,(corner_spec C.lim (C.mark p hp) i).2,hi,hj,_,(corner_spec C.lim (C.mark p hp) j).2,rfl⟩

variable (T : Model F tests ν L M) (H : Paths ν L M)
  (C : Core ν L M q) (h : Loops T) (hc : ∀ a b,L a → L b → Route ν M a b)
include C

theorem separated : separate (scalars T) L (row T H) := by
  intro a ha b hb hn r he
  change scale T H a • positions T a = (r:T.K) • scale T H b • positions T b at he
  rw [smul_smul] at he
  have eq : scale T H a = (r:T.K)*scale T H b := by
    simpa [positions,CapViewAD101.point] using congrFun he 2
  rw [←eq] at he
  have sn := nonzero T C (H.path _ ha)
  have hh : positions T a=positions T b := by
    funext i
    exact mul_left_cancel₀ sn (congrFun he i)
  have hw : Model.domain L [a,b] := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    rw [List.mem_singleton] at hx
    subst x
    exact hb
  exact hn (T.points C hw _ (by simp) _ (by simp)
    (by simpa [positions,CapViewAD101.point] using congrFun hh 0)
    (by simpa [positions,CapViewAD101.point] using congrFun hh 1))

include h hc
theorem direction (hp : M p) (hi : i≠l) (hj : j≠l) :
    ∃ z : scalars T,z≠0 ∧
      scale T H (corner ν p j) •
        (ratio (sequence T.X ν p) (i,j,l) • positions T (corner ν p i)) =
      z • row T H (corner ν p i) := by
  obtain ⟨z,hz,he⟩ := CapGlobalGauge101.compare T H C h hc (cornerID C hp i)
    (cornerID C hp j) (simple C hp hi hj)
  exact ⟨z,hz,by simpa [CapGlobalGauge101.charge,value] using he⟩

theorem span : pairs (scalars T) ν M (row T H) := by
  intro p hp a b c ha hb hz hn
  by_cases hc₁ : c=a
  · exact ⟨1,0,by simp [hc₁]⟩
  by_cases hc₂ : c=b
  · exact ⟨0,1,by simp [hc₂]⟩
  obtain ⟨i,rfl⟩ := attends_corner.mp ha
  obtain ⟨l,rfl⟩ := attends_corner.mp hb
  obtain ⟨j,rfl⟩ := attends_corner.mp hz
  have hi : i≠l := fun hd => hn (congrArg _ hd)
  have hj : j≠l := fun hd => hc₂ (congrArg _ hd)
  have hj' : j≠i := fun hd => hc₁ (congrArg _ hd)
  obtain ⟨r,_,hr⟩ := direction T H C h hc hp hi hj
  obtain ⟨s,_,hs⟩ := direction T H C h hc hp hi.symm hj'
  obtain ⟨u,hu⟩ := link T C hp hi j
  have he := factor T C hp hi.symm j (r:=u)
    (s:=ratio (sequence T.X ν p) (i,j,l)) (fun z => (hu z).trans (add_comm _ _))
  refine ⟨r,s,?_⟩
  rw [←hr,←hs,←smul_add,←he]
  apply congrArg (scale T H (corner ν p j) • ·)
  funext z
  exact hu z

omit h hc in
theorem built {W : Type} [AddCommGroup W] {K : Type} [Field K] [Module K W]
    {X : Ref → W} (hp : CapMajority101.Supported K ν M X)
    (U : Submodule K W) {seed : List Ref} (hs : ∀ a∈seed,X a∈U)
    {n : ℕ} (hb : CapSeed101.Built (Inc ν L M) seed n a) :
    X a∈U := by
  induction n generalizing a with
  | zero => exact hs _ hb
  | succ n ih =>
    rw [CapSeed101.Built] at hb
    rcases hb with ha|⟨p,_,_,hm,_,hh⟩
    · exact ih ha
    have hpt := hm.2.2.1
    have h := hp p hpt a ((inc_iff C hpt).mpr hm)
    refine (Submodule.span_le.mpr ?_ : Submodule.span K
        (X '' {b | attends (E ν p) b ∧ b≠a}) ≤ U) h
    rintro _ ⟨b,⟨ha,hn⟩,rfl⟩
    exact ih (hh b hn (.inl ((inc_iff C hpt).mp ha)))

omit h hc in
theorem finite_span {W : Type} [AddCommGroup W] {K : Type} [Field K] [Module K W]
    {X : Ref → W} (hp : CapMajority101.Supported K ν M X)
    (hg : Generated ν L M) :
    Module.Finite K (Submodule.span K (X '' IDs L)) := by
  obtain ⟨seed,_,hs,hb⟩ := hg
  have he : Submodule.span K (X '' IDs L)=Submodule.span K (X '' {a | a∈seed}) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      obtain ⟨n,hn⟩ := hb a ha.1 ha.2
      exact built C hp _ (fun b h => Submodule.subset_span ⟨b,h,rfl⟩) hn
    exact Submodule.span_mono (Set.image_mono (fun a ha => hs a ha))
  rw [he]
  exact Module.Finite.span_of_finite _ ((List.finite_toSet seed).image X)

def outside {W : Type} [AddCommGroup W] (K : Type) [Field K] [Module K W]
    (ν : Code) (M : Ref → Prop) (X : Ref → W) :=
  ∀ (e f : Ref), M e → M f → e≠f → ∀ a b, attends (E ν e) a → attends (E ν e) b → a≠b →
    ∃ c, attends (E ν f) c ∧ ¬∃ r s : K, X c=r • X a+s • X b

omit h hc in
theorem exact_line {e : Ref} (he : M e) (ha : ID L a) :
    row T H a 1=T.slope e*row T H a 0+T.offset e*row T H a 2 ↔ attends (E ν e) a := by
  have hh : attends (E ν e) a ↔ T.Y a=T.slope e*T.X a+T.offset e := by
    rw [T.touch C ha.1 ha.2 he,attends_iff C.lim (C.mark e he)]
    exact ⟨fun hh => hh.2,fun hh => ⟨ha.2,hh⟩⟩
  rw [hh]
  have hn : scale T H a≠0 := nonzero T C (H.path _ ha)
  simp only [CapGlobalGauge101.row,positions,Pi.smul_apply,smul_eq_mul]
  simp [CapViewAD101.point]
  rw [show T.slope e*(scale T H a*T.X a)+T.offset e*scale T H a =
      scale T H a*(T.slope e*T.X a+T.offset e) by ring]
  exact mul_right_inj' hn

omit h hc in
theorem outsider : outside (scalars T) ν M (row T H) := by
  intro e f he hf hn a b ha hb _
  have he' := C.mark e he
  have hf' := C.mark f hf
  have hm : ∃ c,attends (E ν f) c ∧ ¬attends (E ν e) c := by
    by_contra! hh
    have h₁ : attends (E ν f) (corner ν f .A) := attends_corner.mpr ⟨_,rfl⟩
    have h₂ : attends (E ν f) (corner ν f .B) := attends_corner.mpr ⟨_,rfl⟩
    exact hn (CapQuad101.unique C.lim he' hf'
      ((corner_inj C.lim hf').ne (show Role.A ≠ Role.B by intro h;cases h))
      (hh _ h₁) (hh _ h₂) h₁ h₂)
  obtain ⟨c,hf₁,hf₂⟩ := hm
  refine ⟨c,hf₁,?_⟩
  rintro ⟨r,s,heq⟩
  obtain ⟨i,rfl⟩ := attends_corner.mp ha
  obtain ⟨j,rfl⟩ := attends_corner.mp hb
  obtain ⟨l,rfl⟩ := attends_corner.mp hf₁
  apply hf₂
  apply (exact_line T H C he (cornerID C hf l)).mp
  have h₁ := (exact_line T H C he (cornerID C he i)).mpr ha
  have h₂ := (exact_line T H C he (cornerID C he j)).mpr hb
  rw [heq]
  change (r:T.K)*row T H (corner ν e i) 1 + (s:T.K)*row T H (corner ν e j) 1 =
    T.slope e*((r:T.K)*row T H (corner ν e i) 0 + (s:T.K)*row T H (corner ν e j) 0)+
    T.offset e*((r:T.K)*row T H (corner ν e i) 2 + (s:T.K)*row T H (corner ν e j) 2)
  rw [h₁,h₂]
  ring

end
end CapGaugedRows101

#print axioms CapGaugedRows101.supported
#print axioms CapGaugedRows101.separated
#print axioms CapGaugedRows101.direction
#print axioms CapGaugedRows101.span
#print axioms CapGaugedRows101.finite_span
#print axioms CapGaugedRows101.exact_line
#print axioms CapGaugedRows101.outsider
