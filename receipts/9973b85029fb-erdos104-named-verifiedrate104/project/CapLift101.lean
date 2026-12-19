import CapDefects101
import CapCluster101
import Mathlib.Order.Filter.FilterProduct

namespace CapLift101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapBits101 CapOccurrence101 CapDefects101 CapCanvas101 CapCluster101
  CapPlane101 CapGeometry101 CapSite101 CapChart101 CapEntry101 CapDensity101 Classical
variable {ν : Code} {V I : Type} {F : Series V I ℝ} {tests : ℕ → Tests I}
  {d q : ℕ} {a b p r : Ref} {s : Site}

abbrev Key := Finset Query
def U : Ultrafilter Key := Ultrafilter.of atTop
abbrev G := Germ (U : Filter Key) ℝ

structure Atlas (F : Series V I ℝ) (tests : ℕ → Tests I) (ν : Code) where
  row : Key → ℕ
  whereAt : Key → Site
  match_query : ∀ l, ∀ q∈l, yes ν q ↔
    yes (shift (whereAt l) (encode (F.B (row l)) (tests (row l)))) q

theorem realize (S : Snapshot F tests ν d q) : Nonempty (Atlas F tests ν) := by
  choose row _ loc hm using fun l => S.exact_window.base l 0
  exact ⟨⟨row,loc,hm⟩⟩

theorem coe_iff {f g : Key → ℝ} : (f : G)=g ↔ ∀ᶠ l in (U:Filter Key), f l=g l :=
  Germ.coe_eq

theorem neq_iff {f g : Key → ℝ} : (f : G)≠g ↔ ∀ᶠ l in (U:Filter Key), f l≠g l := by
  rw [Ne,coe_iff]
  exact Ultrafilter.eventually_not.symm

namespace Atlas

variable (A : Atlas F tests ν)

def board (A : Atlas F tests ν) (l : Key) := F.B (A.row l)
def label (A : Atlas F tests ν) (l : Key) := tests (A.row l)
def actual (A : Atlas F tests ν) (l : Key) :=
  shift (A.whereAt l) (encode (A.board l) (A.label l))
def vertex (A : Atlas F tests ν) (a : Ref) (l : Key) :=
  tick (A.board l) (A.whereAt l) a
def edge (A : Atlas F tests ν) (p : Ref) (l : Key) :=
  mark (A.board l) (A.whereAt l) p

def rawX (A : Atlas F tests ν) (a : Ref) (l : Key) : ℝ :=
  ((A.vertex a l).map (F.X (A.row l))).getD 0
def rawY (A : Atlas F tests ν) (a : Ref) (l : Key) : ℝ :=
  ((A.vertex a l).map (F.Y (A.row l))).getD 0
def rawPoint (A : Atlas F tests ν) (p : Ref) (l : Key) : ℝ×ℝ :=
  ((A.edge p l).map (F.W (A.row l))).getD (0,0)
def X (A : Atlas F tests ν) (a : Ref) : G := A.rawX a
def Y (A : Atlas F tests ν) (a : Ref) : G := A.rawY a
def slope (A : Atlas F tests ν) (p : Ref) : G := fun l => (A.rawPoint p l).1
def offset (A : Atlas F tests ν) (p : Ref) : G := fun l => (A.rawPoint p l).2

theorem valid (l : Key) : (A.board l).Valid := (F.finite _).valid
theorem faith (l : Key) : Faithful F.η (A.board l) (F.X (A.row l))
    (F.Y (A.row l)) (F.W (A.row l)) := F.realized _

theorem query (z : Query) :
    ∀ᶠ l in (U:Filter Key), yes ν z ↔ yes (A.actual l) z := by
  apply Eventually.filter_mono (Ultrafilter.of_le (atTop : Filter Key))
  filter_upwards [eventually_ge_atTop ({z}:Key)] with l hl
  exact A.match_query l z (hl (by simp))

theorem present (ha : hasTick ν a) :
    ∀ᶠ l in (U:Filter Key), ∃ v, A.vertex a l=some v := by
  filter_upwards [A.query (0,[a])] with l hl
  exact tick_here (hl.mp ha)

theorem tagged (hp : hasMark ν p) :
    ∀ᶠ l in (U:Filter Key), ∃ e, A.edge p l=some e := by
  filter_upwards [A.query (1,[p])] with l hl
  exact mark_here (hl.mp hp)

theorem distinct (ha : hasTick ν a) (hb : hasTick ν b) (hc : col a=col b)
    (hx : A.X a=A.X b) (hy : A.Y a=A.Y b) : a=b := by
  obtain ⟨l,⟨v,hv⟩,⟨w,hw⟩,he,hf⟩ :=
    ((A.present ha).and ((A.present hb).and
      ((coe_iff.mp hx).and (coe_iff.mp hy)))).exists
  simp only [rawX,rawY,hv,hw,Option.map_some,Option.getD_some] at he hf
  have h := (A.faith l).points v (tick_info hv).1 w (tick_info hw).1 he hf
  subst w
  exact tick_unique (A.valid l) hv hw hc

theorem distinguish (hp : hasMark ν p) (hr : hasMark ν r)
    (hm : A.slope p=A.slope r) (hb : A.offset p=A.offset r) : p=r := by
  obtain ⟨l,⟨e,he⟩,⟨f,hf⟩,hx,hy⟩ :=
    ((A.tagged hp).and ((A.tagged hr).and
      ((coe_iff.mp hm).and (coe_iff.mp hb)))).exists
  have h : A.rawPoint p l=A.rawPoint r l := Prod.ext hx hy
  simp only [rawPoint,he,hf,Option.map_some,Option.getD_some] at h
  have h' := (A.faith l).mark_ids e (mark_info he).1 f (mark_info hf).1 h
  subst f
  exact mark_unique (A.valid l) he hf

theorem raw_touch (ha : hasTick ν a) (hp : hasMark ν p) :
    ∀ᶠ l in (U:Filter Key),
      A.rawY a l=(A.rawPoint p l).1*A.rawX a l+(A.rawPoint p l).2 ↔ owns ν a p := by
    filter_upwards [A.present ha,A.tagged hp,A.query (4,[a,p])] with l hl ht he
    obtain ⟨v,hv⟩ := hl
    obtain ⟨e,hp'⟩ := ht
    have hc := (A.faith l).exactHits e (mark_info hp').1 v (tick_info hv).1
    have hr : owns ν a p ↔ ((A.board l).quad e).Uses v := by
      refine he.trans ((owns_eq _ _ _ _ _).trans ?_)
      constructor
      · rintro ⟨w,f,hw,hf,hu⟩
        have hw' := Option.some.inj (hw.symm.trans hv)
        have hf' := Option.some.inj (hf.symm.trans hp')
        subst w;subst f
        exact hu
      exact fun hu => ⟨v,e,hv,hp',hu⟩
    rw [hr]
    simp only [rawPoint,rawX,rawY,hv,hp',Option.map_some,Option.getD_some]
    exact hc

theorem touch (ha : hasTick ν a) (hp : hasMark ν p) :
    A.Y a=A.slope p*A.X a+A.offset p ↔ owns ν a p := by
  have h := A.raw_touch ha hp
  change (A.rawY a : G)=(↑(fun l =>
    (A.rawPoint p l).1*A.rawX a l+(A.rawPoint p l).2) : G) ↔ _
  rw [coe_iff]
  exact ⟨fun he => ((h.and he).exists.elim fun _ hx => hx.1.mp hx.2),
    fun ho => h.mono (fun _ ht => ht.mpr ho)⟩

def ValidPoint (ν : Code) (a : Ref) := hasTick ν a ∧ col a=0

theorem present_all (W : List Ref) (h : ∀ a∈W, ValidPoint ν a) :
    ∀ᶠ l in (U:Filter Key), ∀ a∈W, ∃ v, A.vertex a l=some v := by
  have he : ∀ᶠ l in (U:Filter Key), ∀ a∈W.toFinset, ∃ v, A.vertex a l=some v :=
    (eventually_all_finset _).mpr (fun a ha =>
      A.present (h a (List.mem_toFinset.mp ha)).1)
  exact he.mono (fun _ hl a ha => hl a (List.mem_toFinset.mpr ha))

theorem raw_cap (W : List Ref) (nd : W.Nodup)
    (h : ∀ a∈W, ValidPoint ν a) :
    ∀ᶠ l in (U:Filter Key), NoFive W (fun a => A.rawX a l) (fun a => A.rawY a l) := by
  filter_upwards [A.present_all W h] with l hl
  intro w hw hn eq ho
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil w (List.ne_nil_of_length_pos (by omega))
  obtain ⟨v,_⟩ := hl a (hw.subset ha)
  let R := fun a => (A.vertex a l).getD v
  have hr (a : Ref) (ha : a∈w) : A.vertex a l=some (R a) := by
    obtain ⟨v,hv⟩ := hl a (hw.subset ha)
    simp [R,hv]
  have hs : (w.map R).Nodup := (hw.nodup nd).map_on (by
    intro a ha b hb heb
    have hx := hr a ha
    rw [heb] at hx
    exact tick_unique (A.valid l) hx (hr b hb)
      ((h a (hw.subset ha)).2.trans (h b (hw.subset hb)).2.symm))
  have ht : w.map R ⊆ incidents (A.board l).lines (F.X (A.row l)) (F.Y (A.row l)) eq := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    apply mem_incidents.mpr
    have hu := ho a ha
    refine ⟨(tick_info (hr a ha)).1,?_⟩
    simpa only [On,rawX,rawY,hr a ha,Option.map_some,Option.getD_some] using hu
  have hh := (hs.length_le_of_subset ht).trans ((A.faith l).cap.bound eq)
  rw [List.length_map,hn] at hh
  omega

theorem raw_points (W : List Ref) (h : ∀ a∈W, ValidPoint ν a) :
    ∀ᶠ l in (U:Filter Key), CapRecords101.Points W
      (fun a => A.rawX a l) (fun a => A.rawY a l) := by
  filter_upwards [A.present_all W h] with l hl
  intro a ha b hb hx hy
  obtain ⟨v,hv⟩ := hl a ha
  obtain ⟨w,hw⟩ := hl b hb
  simp only [rawX,rawY,hv,hw,Option.map_some,Option.getD_some] at hx hy
  have he := (A.faith l).points v (tick_info hv).1 w (tick_info hw).1 hx hy
  subst w
  exact tick_unique (A.valid l) hv hw ((h a ha).2.trans (h b hb).2.symm)

theorem germ_cap (W : List Ref) (nd : W.Nodup)
    (h : ∀ a∈W, ValidPoint ν a) : NoFive W A.X A.Y := by
  intro w hw hn eq ho
  obtain ⟨α,β,γ,hp⟩ := eq
  change ∀ a∈w, α*A.X a+β*A.Y a=γ at ho
  induction α using Germ.inductionOn with
  | _ α =>
    induction β using Germ.inductionOn with
    | _ β =>
      induction γ using Germ.inductionOn with
      | _ γ =>
        have h₁ : ∀ᶠ l in (U:Filter Key), α l≠0 ∨ β l≠0 := by
          rcases hp with hl|hr
          · have he : ∀ᶠ l in (U:Filter Key), α l≠0 :=
              (neq_iff (f:=α) (g:=fun _ => 0)).mp hl
            exact he.mono (fun _ hx => Or.inl hx)
          have he : ∀ᶠ l in (U:Filter Key), β l≠0 :=
            (neq_iff (f:=β) (g:=fun _ => 0)).mp hr
          exact he.mono (fun _ hx => Or.inr hx)
        have h₂ : ∀ᶠ l in (U:Filter Key), ∀ a∈w.toFinset,
            α l*A.rawX a l+β l*A.rawY a l=γ l := by
          apply (eventually_all_finset _).mpr
          intro a ha
          exact (coe_iff (f:=fun l => α l*A.rawX a l+β l*A.rawY a l) (g:=γ)).mp
            (ho a (List.mem_toFinset.mp ha))
        obtain ⟨l,hc,he,hl⟩ := ((A.raw_cap W nd h).and (h₁.and h₂)).exists
        exact hc w hw hn ⟨α l,β l,γ l,he⟩ (fun a ha => hl a (List.mem_toFinset.mpr ha))

theorem raw_rows (W R : List Ref) (hw : ∀ a∈W, ValidPoint ν a) (hr : ∀ p∈R, hasMark ν p) :
    ∀ᶠ l in (U:Filter Key), ∀ p∈R, ∀ a∈W,
      A.rawY a l=(A.rawPoint p l).1*A.rawX a l+(A.rawPoint p l).2 ↔ owns ν a p := by
  have he : ∀ᶠ l in (U:Filter Key), ∀ p∈R.toFinset, ∀ a∈W.toFinset,
      A.rawY a l=(A.rawPoint p l).1*A.rawX a l+(A.rawPoint p l).2 ↔ owns ν a p := by
    apply (eventually_all_finset _).mpr
    intro p hp
    apply (eventually_all_finset _).mpr
    intro a ha
    exact A.raw_touch (hw a (List.mem_toFinset.mp ha)).1 (hr p (List.mem_toFinset.mp hp))
  simpa only [List.mem_toFinset] using he

theorem germ_points (W : List Ref) (hw : ∀ a∈W, ValidPoint ν a) :
    CapRecords101.Points W A.X A.Y := by
  intro a ha b hb
  exact A.distinct (hw a ha).1 (hw b hb).1 ((hw a ha).2.trans (hw b hb).2.symm)

end Atlas

end
end CapLift101

#print axioms CapLift101.realize
#print axioms CapLift101.coe_iff
#print axioms CapLift101.Atlas.query
#print axioms CapLift101.Atlas.distinct
#print axioms CapLift101.Atlas.distinguish
#print axioms CapLift101.Atlas.raw_touch
#print axioms CapLift101.Atlas.touch
#print axioms CapLift101.Atlas.raw_cap
#print axioms CapLift101.Atlas.raw_points
#print axioms CapLift101.Atlas.raw_rows
#print axioms CapLift101.Atlas.germ_cap
#print axioms CapLift101.Atlas.germ_points
