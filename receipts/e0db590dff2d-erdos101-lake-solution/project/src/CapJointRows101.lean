import CapBoundedResidue101
import CapFramePlace101

namespace CapJointRows101
open CapAD101 CapVal101 CapBoundedResidue101 CapAnchorForms101
open CapProject101 CapBits101 CapRef101 CapCluster101 CapChosen101
open CapQuad101 CapCoordinates101 CapLattice101 Filter Matrix
noncomputable section
open Classical
set_option autoImplicit false
variable {k V I : Type} [Field k] {ν : Code} {L M : Ref → Prop} {d D q K r : ℕ}
    {s : List V} {E₀ : List (Quad V)} {X : V → I → k} {a b c : V}
theorem span_iff : Span X a b c ↔ X c∈Submodule.span k {X a,X b} := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨u,w,h⟩
    exact ⟨u,w,(funext h).symm⟩
  rintro ⟨u,w,h⟩
  exact ⟨u,w,fun i => congrFun h.symm i⟩

theorem exchange [Fintype I] {m n : V} (nz : X n≠0) (ne : ∀ z : k, X m≠z • X n)
    (hm : Span X a b m) (hn : Span X a b n) (hc : Span X a b c) :
    Span X m n c := by
  have li : LinearIndependent k ![X m,X n] :=
    linearIndependent_fin2.mpr ⟨nz,fun x hx => ne x hx.symm⟩
  have eq (u w : I→k) : Set.range ![u,w] = {u,w} := by
    simp [Matrix.range_cons,Matrix.range_empty,Set.pair_comm]
  have le : Submodule.span k {X m,X n} ≤ Submodule.span k {X a,X b} :=
    Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨span_iff.mp hm,span_iff.mp hn⟩)
  have h₁ := finrank_span_eq_card li
  have h₂ := finrank_range_le_card (R:=k) ![X a,X b]
  rw [eq] at h₁ h₂
  have hh := Submodule.eq_of_le_of_finrank_le le (h₂.trans h₁.ge)
  rw [span_iff,hh]
  exact span_iff.mp hc

theorem collinear (h : Rows s E₀ X k) (hp : ∀ e∈E₀, proper e) : Collinear X E₀ := by
  intro e he z hz
  obtain ⟨r,t,eq⟩ := h.line e he e.a e.b z (.inl rfl) (.inr (.inl rfl)) hz
    (CapBall101.convert_distinct (hp e he)).1
  exact ⟨r,t,congrFun eq⟩

theorem transfer [Fintype I] [DecidableEq I] {R : Matrix I I k}
    (hR : R.det≠0) (h : Rows s E₀ X k) : Rows s E₀ (act R X) k := by
  have hi := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hR))
  refine ⟨fun _ ha => mulVec_nz hR (h.nz _ ha),?_,?_⟩
  · intro a ha b hb ne c e
    apply h.apart _ ha _ hb ne c
    apply hi
    rw [Matrix.mulVec_smul]
    exact e
  intro e he a b c ha hb hc ne
  obtain ⟨u,w,eq⟩ := h.line e he a b c ha hb hc ne
  refine ⟨u,w,?_⟩
  unfold act
  rw [eq,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
theorem noflat (H : Sample ν L M d q K) (Z : Frame k ν L M r) (D : ℕ) :
    NoFlat Z.X (quads ν L M d D) := by
  have rows := CapActualEscape101.rows H Z.sep Z.pairs D
  intro U hu hne a b _ all
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil U hne
  have m := quad_props H.core (hu he)
  have ne : e.a≠e.b := (CapBall101.convert_distinct m.1).1
  refine ⟨e.a,?_⟩
  intro f hf
  by_cases same : e=f
  · rw [same];exact .inl rfl
  have out : ∃ c, attends f c ∧ ¬∃ u w : k, Z.X c=u • Z.X e.a+w • Z.X e.b := by
    obtain ⟨p,hp,ep⟩ := List.mem_map.mp (hu he)
    obtain ⟨t,ht,ft⟩ := List.mem_map.mp (hu hf)
    apply Z.outside p t (T_mem H.core hp) (T_mem H.core ht) _ _ _
      (by rw [ep];exact .inl rfl) (by rw [ep];exact .inr (.inl rfl)) ne |>.imp
    · intro c h
      rw [ft] at h
      exact h
    intro bad
    exact same (ep.symm.trans ((congrArg (CapQuad101.E ν) bad).trans ft))
  obtain ⟨c,hc,no⟩ := out
  obtain ⟨u,w,eq⟩ := exchange (rows.nz _ m.2.2.1)
    (rows.apart _ m.2.1 _ m.2.2.1 ne) (all e he _ (.inl rfl)) (all e he _ (.inr (.inl rfl)))
    (all f hf c hc)
  exact False.elim (no ⟨u,w,funext eq⟩)

theorem noflat_act [Fintype I] [DecidableEq I] {R : Matrix I I k}
    (hR : R.det≠0) (h : NoFlat X E₀) : NoFlat (act R X) E₀ := by
  have hi := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hR))
  intro U hu hne a b ne all
  apply h U hu hne a b ne
  intro e he z hz
  obtain ⟨u,w,eq⟩ := all e he z hz
  have hx : X z=u • X a+w • X b := by
    apply hi
    rw [mulVec_add,mulVec_smul,mulVec_smul]
    exact funext eq
  exact ⟨u,w,congrFun hx⟩
open CapCanvas101 CapSeedField101 CapEntry101 CapAtlasAD101

theorem real_graphs {F : Series V I ℝ} {tests : ℕ → Tests I}
    (H : Sample ν L M d q K) (A : Model F tests ν L M) (D : ℕ) :
    ∃ Y : Ref → XYZ → ℝ, FrameGraph (B ν L d D) (quads ν L M d D) Y ∧
      ThinLines (B ν L d D) Y ∧ Graphs (B ν L d D) (quads ν L M d D) := by
  let W := B ν L d D
  let R := T ν L M d D
  have dom : Model.domain L W := fun _ ha => B_mem H.core.lim ha
  have live := Model.valid H.core dom
  have hm : ∀ p∈R, hasMark ν p := fun p hp => H.core.mark p (T_mem H.core hp)
  have patch : Patches ν W R := by
    intro p hp i
    obtain ⟨a,b,c,d⟩ := endpoints H.core hp
    cases i <;> assumption
  have nW : W.Nodup := B_nodup
  have nR : R.Nodup := T_nodup
  obtain ⟨l,⟨hc,hp⟩,ht⟩ := (((A.atlas.raw_cap W nW live).and
    (A.atlas.raw_points W live)).and (A.atlas.raw_rows W R live hm)).exists
  have hg := data H.core.lim nW nR live hm patch hc hp
    (m:=fun p => (A.atlas.rawPoint p l).1) (c:=fun p => (A.atlas.rawPoint p l).2) ht
  have hr := physical H.core.lim nW nR live hm patch hc hp
    (m:=fun p => (A.atlas.rawPoint p l).1) (c:=fun p => (A.atlas.rawPoint p l).2) ht
  let x : Ref → ℝ := fun a => A.atlas.rawX a l
  let y : Ref → ℝ := fun a => A.atlas.rawY a l
  have ex (e : Quad Ref) : ∃ z : ℝ × ℝ, e∈quads ν L M d D →
      ∀ a, attends e a → y a=z.1*x a+z.2 := by
    by_cases h : e∈quads ν L M d D
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      obtain ⟨m,b,inc⟩ := hg.inc p hp
      exact ⟨(m,b),fun _ => inc⟩
    exact ⟨(0,0),fun h' => (h h').elim⟩
  choose Z hz using ex
  exact ⟨_,hr.1,hr.2,x,y,Z,hg.cap,hz⟩
end
end CapJointRows101
#print axioms CapJointRows101.exchange
#print axioms CapJointRows101.noflat
#print axioms CapJointRows101.noflat_act
#print axioms CapJointRows101.real_graphs
