import CapGaugedRows101
import CapFiniteConstants101

namespace CapCoordinates101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101 CapWord101
  CapGermAlg101 CapChart101 CapDefects101 CapRoutes101 CapReturn101
  CapVal101 CapQuad101 CapViewAD101 CapChosen101 CapCircuit101 CapGlobalGauge101
  CapEntry101 CapGaugedRows101 Classical

variable {ν : Code} {a b c d p u : Ref} {L M : Ref → Prop} {q k r : ℕ}
  {V I : Type} {F : Series V I ℝ} {tests : ℕ → Tests I}
  {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

structure Frame (K : Type) [Field K] (ν : Code) (L M : Ref → Prop) (r : ℕ) where
  X : Ref → Fin r → K
  positive : 0 < r
  nonzero : ∀ a,ID L a → X a ≠ 0
  sep : separate K L X
  pairs : CapGaugedRows101.pairs K ν M X
  outside : CapGaugedRows101.outside K ν M X
  full : Submodule.span K (X '' IDs L)=⊤

structure Chart (K : Type) [Field K] {W : Type} [AddCommGroup W] [Module K W]
    (L : Ref → Prop) (Y : Ref → W) (r : ℕ) where
  basis : Fin r → Ref
  member : ∀ i, ID L (basis i)
  lin : (Fin r → K) →ₗ[K] W
  faithful : Function.Injective lin
  source : ∀ x,lin x=∑ i,x i • Y (basis i)
  covers : lin.range=Submodule.span K (Y '' IDs L)

theorem exists_chart {Y : Ref → W} (hf : Module.Finite K (Submodule.span K (Y '' IDs L))) :
    ∃ r, Nonempty (Chart K L Y r) := by
  obtain ⟨s,hs,he,hb⟩ := exists_linearIndependent K (Y '' IDs L)
  let V := Submodule.span K (Set.range ((↑) : s → W))
  have hv : V=Submodule.span K (Y '' IDs L) := by
    rw [←he]
    simp [V]
  have hv' : Module.Finite K V := hv.symm ▸ hf
  let b := Module.Basis.span hb
  have hfin : Finite s := b.linearIndependent.finite
  let _ := Fintype.ofFinite s
  let r := Fintype.card s
  let e := b.reindex (Fintype.equivFin s)
  let f : (Fin r → K) →ₗ[K] W := V.subtype.comp e.equivFun.symm.toLinearMap
  have hm (i : Fin r) : (e i:W)∈Y '' IDs L := by
    dsimp only [e]
    rw [Module.Basis.reindex_apply]
    apply hs
    simp only [b,Module.Basis.span_apply]
    exact ((Fintype.equivFin s).symm i).2
  choose u hu hy using hm
  refine ⟨r,⟨⟨u,hu,f,V.subtype_injective.comp e.equivFun.symm.injective,?_,?_⟩⟩⟩
  · intro x
    change V.subtype (e.equivFun.symm x) = _
    rw [Module.Basis.equivFun_symm_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,hy]
    rfl
  unfold f
  rw [LinearMap.range_comp_of_range_eq_top V.subtype
    (LinearMap.range_eq_top.mpr e.equivFun.symm.surjective),Submodule.range_subtype,hv]

theorem covers {Y : Ref → W} (B : Chart K L Y r) :
    ∃ X : Ref → Fin r → K, (∀ a,ID L a → B.lin (X a)=Y a) ∧
      Submodule.span K (X '' IDs L)=⊤ := by
  have h (a : Ref) : ∃ x,ID L a → B.lin x=Y a := by
    by_cases ha : ID L a
    · have he : Y a∈B.lin.range := by
        rw [B.covers]
        exact Submodule.subset_span ⟨a,ha,rfl⟩
      obtain ⟨x,hx⟩ := he
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun hh => (ha hh).elim⟩
  choose X hx using h
  refine ⟨X,hx,?_⟩
  apply LinearMap.map_injective (LinearMap.ker_eq_bot.mpr B.faithful)
  rw [Submodule.map_span,Submodule.map_top,B.covers,Set.image_image,
    Set.image_congr (show ∀ a∈IDs L,B.lin (X a)=Y a from hx)]

theorem lift {Y : Ref → W} (B : Chart K L Y r) (C : Core ν L M q)
    (hn : ∃ a,ID L a) (h₀ : ∀ a,ID L a → Y a ≠ 0)
    (hs : separate K L Y) (hp : pairs K ν M Y) (ho : outside K ν M Y) :
    ∃ R : Frame K ν L M r,∀ a,ID L a → B.lin (R.X a)=Y a := by
  obtain ⟨X,hx,hf⟩ := covers B
  have hn' (a : Ref) (ha : ID L a) : X a ≠ 0 := fun he =>
    h₀ _ ha ((hx _ ha).symm.trans ((congrArg _ he).trans (map_zero B.lin)))
  have hpos : 0<r := by
    obtain ⟨a,ha⟩ := hn
    by_contra! h
    exact hn' _ ha (funext fun i => by have := i.isLt; omega)
  have hv {p a} (h : M p) (ha : attends (E ν p) a) : ID L a :=
    ⟨((inc_iff C h).mp ha).1,((inc_iff C h).mp ha).2.1⟩
  refine ⟨⟨X,hpos,hn',?_,?_,?_,hf⟩,hx⟩
  · intro a ha b hb he r hr
    exact hs _ ha _ hb he r (by rw [←hx _ ha,←hx _ hb,hr,map_smul])
  · intro p hm a b c ha hb hc hn
    obtain ⟨r,s,he⟩ := hp _ hm a b c ha hb hc hn
    exact ⟨r,s,B.faithful (by rw [map_add,map_smul,map_smul,hx _ (hv hm ha),
      hx _ (hv hm hb),hx _ (hv hm hc),he])⟩
  intro p e hm he hne a b ha hb hn
  obtain ⟨c,hc,hh⟩ := ho _ _ hm he hne _ _ ha hb hn
  refine ⟨c,hc,?_⟩
  rintro ⟨r,s,h⟩
  exact hh ⟨r,s,by rw [←hx _ (hv hm ha),←hx _ (hv hm hb),←hx _ (hv he hc),h,
    map_add,map_smul,map_smul]⟩

variable (T : Model F tests ν L M) (H : Paths ν L M)
structure Lifted (T : Model F tests ν L M) (H : Paths ν L M) (r : ℕ) where
  frame : Frame (scalars T) ν L M r
  basis : Chart (scalars T) L (CapGlobalGauge101.row T H) r
  equal : ∀ a,ID L a → basis.lin (frame.X a)=CapGlobalGauge101.row T H a

theorem for_model {b : ℕ} (S : Sample ν L M q k b) (h : Loops T) :
    ∃ r,Nonempty (Lifted T H r) := by
  have hp := CapGaugedRows101.span T H S.core h S.connected
  have hs := CapGaugedRows101.supported S.core hp
  obtain ⟨r,⟨B⟩⟩ := exists_chart (finite_span S.core hs S.generated)
  obtain ⟨R,he⟩ := lift B S.core ⟨_,H.source⟩ (fun _ => row_ne T H S.core)
    (separated T H S.core) hp (outsider T H S.core)
  exact ⟨r,⟨⟨R,B,he⟩⟩⟩

theorem Frame.support (R : Frame K ν L M r) (C : Core ν L M q) :
    CapMajority101.Supported K ν M R.X := CapGaugedRows101.supported C R.pairs

theorem Lifted.test (R : Lifted T H r) (ha : ID L a) (x : Fin r → scalars T) :
    R.frame.X a=x ↔ CapGlobalGauge101.row T H a =
      ∑ i,x i • CapGlobalGauge101.row T H (R.basis.basis i) := by
  rw [←R.equal _ ha,←R.basis.source]
  exact R.basis.faithful.eq_iff.symm

open CapEvery101 CapWide101 CapFieldSupply101

theorem full {ι : Type} [Countable ι] {d : ℕ} (h : Supply F d q)
    (P : ι → Code → Prop) (hm : ∀ i,Measurable (P i)) :
    ∃ ν, Snapshot F (scan F) ν d q ∧ Clean ν q ∧ (∀ i,P i ν → Returns (P i) ν) ∧
    ∃ (L M : Ref → Prop) (k r : ℕ) (T : Model F (scan F) ν L M) (H : Paths ν L M),
      Sample ν L M d (CapDefects101.cost q) k ∧ (∀ a,L a → Lines q ν a) ∧
      (∀ p,M p → Marks q ν p) ∧ (∃ i : ℕ, M (CapRef101.point i)) ∧
      Loops T ∧ NumberField (scalars T) ∧ Nonempty (Lifted T H r) := by
  obtain ⟨ν,hS,hc,hr⟩ := h P hm
  obtain ⟨L,M,k,T,S,hL,hM,⟨i,hi⟩,_,_,hT⟩ := connected hS hc
  obtain ⟨H,_⟩ := paths S.core (cornerID S.core hi .A) S.connected
  obtain ⟨r,hf⟩ := for_model T H S hT
  exact ⟨ν,hS,hc,hr,L,M,k,r,T,H,S,hL,hM,⟨i,hi⟩,hT,CapFiniteConstants101.number T,hf⟩

end
end CapCoordinates101

#print axioms CapCoordinates101.exists_chart
#print axioms CapCoordinates101.covers
#print axioms CapCoordinates101.lift
#print axioms CapCoordinates101.for_model
#print axioms CapCoordinates101.Frame.support
#print axioms CapCoordinates101.Lifted.test
#print axioms CapCoordinates101.full
