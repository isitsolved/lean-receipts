import CapSeedField101
import CapQuad101
import CapViewAD101
import CapGermRank101

namespace CapAtlasAD101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapBits101 CapDefects101 CapCanvas101 CapCluster101
  CapEntry101 CapDensity101 CapLift101 CapChart101 CapPlane101 CapSeedField101
  CapViewAD101 CapVal101 CapProtect101 Classical

variable {ν : Code} {V I : Type} {F : Series V I ℝ} {tests : ℕ → Tests I}
  {a b p r : Ref} {L M : Ref → Prop} {q d : ℕ} {W R : List Ref}
  {K : Type} [Field K] {x y m c : Ref → K}

def Q (ν : Code) (p : Ref) : CapRoles101.Quad Ref :=
  ⟨corner ν p .A,corner ν p .B,corner ν p .C,corner ν p .D⟩

def Patches (ν : Code) (W R : List Ref) :=
  ∀ p∈R, ∀ i : Role, corner ν p i∈W

theorem all_points (h : Patches ν W R) (hp : p∈R) (ha : (Q ν p).Uses a) : a∈W := by
  obtain ⟨i,rfl⟩ := CapQuad101.attends_corner.mp
    (show attends (CapQuad101.E ν p) a from ha)
  exact h _ hp i

theorem data (hν : Limit ν) (nd : W.Nodup) (ne : R.Nodup)
    (_hw : ∀ a∈W, Atlas.ValidPoint ν a) (hm : ∀ p∈R, hasMark ν p)
    (hpatch : Patches ν W R) (hc : NoFive W x y) (hp : CapRecords101.Points W x y)
    (ht : ∀ p∈R, ∀ a∈W, y a=m p*x a+c p ↔ owns ν a p) :
    CapProjection101.Data W R (Q ν) x y := by
  have he (p : Ref) (h : p∈R) (a : Ref) (ha : (Q ν p).Uses a) :
      y a=m p*x a+c p := by
    apply (ht _ h a (all_points hpatch h ha)).mpr
    exact ((CapQuad101.attends_iff hν (hm p h)).mp ha).2
  refine ⟨?_,nd,ne,?_,?_,?_,?_,?_⟩
  · intro u v
    let ℓ : Equation K := ⟨-u,1,v,Or.inr one_ne_zero⟩
    refine ⟨incidents W x y ℓ,hc.bound ℓ,?_⟩
    intro a ha ht
    apply mem_incidents.mpr
    refine ⟨ha,?_⟩
    dsimp only [On,ℓ]
    rw [ht]
    ring
  · exact fun p h => ⟨hpatch p h .A,hpatch p h .B,hpatch p h .C,hpatch p h .D⟩
  · intro p h
    have hi := corner_inj hν (hm p h)
    exact ⟨hi.ne (show Role.A ≠ Role.B by intro h; cases h),
      hi.ne (show Role.A ≠ Role.C by intro h; cases h),
      hi.ne (show Role.A ≠ Role.D by intro h; cases h),
      hi.ne (show Role.B ≠ Role.C by intro h; cases h),
      hi.ne (show Role.B ≠ Role.D by intro h; cases h),
      hi.ne (show Role.C ≠ Role.D by intro h; cases h)⟩
  · exact fun p hp r hr a b hn ha hb ha' hb' =>
      CapQuad101.unique hν (hm p hp) (hm r hr) hn ha hb ha' hb'
  · intro p h a b ha hb hx
    exact hp a (all_points hpatch h ha) b (all_points hpatch h hb) hx
      (by rw [he p h a ha,he p h b hb,hx])
  exact fun p h => ⟨m p,c p,he p h⟩

theorem vertical (nd : W.Nodup) (hc : NoFive W x y) (a : Ref) :
    CapAD101.pop W (fun z => x z=x a) ≤ 4 := by
  let ℓ : Equation K := ⟨1,0,x a,Or.inl one_ne_zero⟩
  rw [pop_filter]
  apply le_trans _ (hc.bound ℓ)
  apply List.Nodup.length_le_of_subset (List.filter_sublist.nodup nd)
  intro b hb
  obtain ⟨hb',he⟩ := List.mem_filter.mp hb
  apply mem_incidents.mpr
  refine ⟨hb',?_⟩
  simpa only [On,ℓ,one_mul,zero_mul,add_zero] using (of_decide_eq_true he)

theorem physical (hν : Limit ν) (nd : W.Nodup) (ne : R.Nodup)
    (hw : ∀ a∈W, Atlas.ValidPoint ν a) (hm : ∀ p∈R, hasMark ν p)
    (hpatch : Patches ν W R) (hc : NoFive W x y) (hp : CapRecords101.Points W x y)
    (ht : ∀ p∈R, ∀ a∈W, y a=m p*x a+c p ↔ owns ν a p) :
    FrameGraph W (R.map (CapQuad101.E ν)) (CapViewAD101.point x y) ∧
    ThinLines W (CapViewAD101.point x y) := by
  have hg := data hν nd ne hw hm hpatch hc hp ht
  exact ⟨record_frame hg hp,no_five hg hp (fun a _ => vertical nd hc a)⟩

theorem supported (T : Model F tests ν L M) (C : Core ν L M q)
    (nd : W.Nodup) (ne : R.Nodup)
    (hw : Model.domain L W) (hm : ∀ p∈R, M p)
    (hpatch : Patches ν W R) (P : ℕ) :
    FrameGraph W (R.map (CapQuad101.E ν)) (CapViewAD101.point T.X T.Y) ∧
    ThinLines W (CapViewAD101.point T.X T.Y) ∧
    ∀ᶠ l in (U:Filter Key),
      let Y := CapViewAD101.point (fun a => T.atlas.rawX a l) (fun a => T.atlas.rawY a l)
      FrameGraph W (R.map (CapQuad101.E ν)) Y ∧ ThinLines W Y ∧
      Keeps P W Y (CapViewAD101.point T.X T.Y) := by
  have h₁ := Model.valid C hw
  have h₂ := fun p hp => C.mark p (hm p hp)
  have hk := physical C.lim nd ne h₁ h₂ hpatch (T.cap C nd hw) (T.points C hw)
    (m:=T.slope) (c:=T.offset) (fun p hp a ha =>
      T.touch C (hw _ ha).1 (hw _ ha).2 (hm _ hp))
  refine ⟨hk.1,hk.2,?_⟩
  have hg := CapGermRank101.atlas_keeps T.atlas T.K (s:=W) (X:=T.X) (Y:=T.Y)
    (fun a ha => T.x_eq a (hw a ha).1 (hw a ha).2)
    (fun a ha => T.y_eq a (hw a ha).1 (hw a ha).2) P
  filter_upwards [hg,T.atlas.raw_points W h₁,T.atlas.raw_cap W nd h₁,
    T.atlas.raw_rows W R h₁ h₂] with l hkeep hpoint hcap hrow
  have hreal := physical C.lim nd ne h₁ h₂ hpatch hcap hpoint
    (m:=fun p => (T.atlas.rawPoint p l).1) (c:=fun p => (T.atlas.rawPoint p l).2) hrow
  exact ⟨hreal.1,hreal.2,hkeep⟩

def Backing (ν : Code) (L M : Ref → Prop) {K : Type} [Field K] (X : Ref → XYZ → K) :=
  ∀ W R : List Ref, W.Nodup → R.Nodup → Model.domain L W → (∀ p∈R, M p) →
    Patches ν W R → FrameGraph W (R.map (CapQuad101.E ν)) X ∧ ThinLines W X ∧
    ∀ P : ℕ, ∃ Y : Ref → XYZ → ℝ, FrameGraph W (R.map (CapQuad101.E ν)) Y ∧
      ThinLines W Y ∧ Keeps P W Y X

theorem backed (T : Model F tests ν L M) (C : Core ν L M q) :
    Backing ν L M (CapViewAD101.point T.X T.Y) := by
  intro W R nd ne hw hm hpatch
  have he := supported T C nd ne hw hm hpatch
  refine ⟨(he 0).1,(he 0).2.1,?_⟩
  intro P
  obtain ⟨l,h⟩ := (he P).2.2.exists
  exact ⟨_,h⟩

theorem window (T : Model F tests ν L M) (C : Core ν L M q) (D : ℕ) :
    let W := (carriers ν L D).toList
    let R := (CapCluster101.inner ν L M D).toList.map (CapQuad101.E ν)
    let X := CapViewAD101.point T.X T.Y
    FrameGraph W R X ∧ ThinLines W X ∧
      ∀ P : ℕ, ∃ Y : Ref → XYZ → ℝ, FrameGraph W R Y ∧ ThinLines W Y ∧ Keeps P W Y X := by
  apply backed T C _ _ (Finset.nodup_toList _) (Finset.nodup_toList _)
  · intro a ha
    obtain ⟨hl,hc,_⟩ := (mem_carriers C.lim).mp (Finset.mem_toList.mp ha)
    exact ⟨hl,hc⟩
  · exact fun p hp => (C.mem_inner.mp (Finset.mem_toList.mp hp)).1
  exact fun p hp i => Finset.mem_toList.mpr ((C.mem_inner.mp (Finset.mem_toList.mp hp)).2.2 i)

open CapWide101

theorem from_large (hn : CapRank101.PositiveRoots ℝ) (ha : Accumulates ℝ)
    (hc : CapOrder101.Complete ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : CapSupply101.Original V I ℝ, n ≤ o.s.length ∧
      δ*(cnt ℝ o.s.length*cnt ℝ o.s.length) ≤ cnt ℝ o.lines.length) :
    ∃ (F : Series V I ℝ) (d : ℕ), ∀ tests : ℕ → Tests I, ∃ (q : ℕ) (ν : Code),
      Snapshot F tests ν d q ∧ ∃ T : Model F tests ν (Lines q ν) (Marks q ν),
        Backing ν (Lines q ν) (Marks q ν) (CapViewAD101.point T.X T.Y) := by
  obtain ⟨F,d,hs⟩ := CapDefects101.from_large hn ha hc hδ hδ' large
  refine ⟨F,d,?_⟩
  intro tests
  obtain ⟨q,ν,h,-⟩ := hs tests
  obtain ⟨T⟩ := global_model h
  exact ⟨q,ν,h,T,backed T (core h)⟩

end
end CapAtlasAD101

#print axioms CapAtlasAD101.data
#print axioms CapAtlasAD101.physical
#print axioms CapAtlasAD101.supported
#print axioms CapAtlasAD101.backed
#print axioms CapAtlasAD101.window
#print axioms CapAtlasAD101.from_large
