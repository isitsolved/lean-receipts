import CapDiagonal101
import CapAtlasChosen101
/-!
# The auxiliary labeling in the same stationary component

An affine label can be assigned to a different color than that of the physical
chart. Work with column-zero identities and recover its own color on the fixed
ultrafilter of windows, using the real ticks only to identify the carriers.
-/
namespace CapAuxiliary101
open Classical Filter CapLift101 CapRef101 CapBits101 CapDefects101 CapCluster101
  CapEntry101 CapCanvas101 CapDiagonal101 CapPeriphery101 CapChart101 CapChosen101
open CapAD101 (Quad)
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type} {ν:Code} {F:Series V (Quad V) ℝ} {tests:ℕ→Tests (Quad V)}
  {L M:Ref→Prop} {d q:ℕ} {a b p:Ref} {i j:Role}
abbrev H := Germ (U:Filter Key) ℂ


def embed : ℂ →+* H where
  toFun x := ((fun _:Key=>x):H)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance charZeroH : CharZero H := RingHom.charZero_iff embed.injective |>.mp inferInstance

theorem coeff {f g:Key→ℂ} : (f:H)=g ↔ ∀ᶠl in (U:Filter Key), f l=g l :=
  Germ.coe_eq


theorem late (S:Snapshot F tests ν d q) :
    ∃ A:Atlas F tests ν,Tendsto A.row (U:Filter Key) atTop := by
  choose row hr loc hm using fun l:Key => S.exact_window.base l (l.sup Prod.fst)
  refine ⟨⟨row,loc,hm⟩,tendsto_atTop.2 ?_⟩
  intro n
  apply Eventually.filter_mono (Ultrafilter.of_le (atTop:Filter Key))
  let z:Query := (n,[])
  filter_upwards [eventually_ge_atTop ({z}:Key)] with l hl
  have hmem : z∈l := hl (by simp)
  exact le_trans (Finset.le_sup (f:=Prod.fst) hmem) (hr _)

theorem fixed (f:Key→Role) : ∃i,∀ᶠl in (U:Filter Key), f l=i := by
  have ho : ∀ᶠl in (U:Filter Key), f l=.A ∨ f l=.B ∨ f l=.C ∨ f l=.D :=
    Eventually.of_forall (fun l=>by cases f l <;> simp)
  rw [Ultrafilter.eventually_or,Ultrafilter.eventually_or,Ultrafilter.eventually_or] at ho
  rcases ho with h|h|h|h <;> exact ⟨_,h⟩

theorem same_slot {w:CapBall101.Four V} {r:V→Role} {u v:V}
    (h:w.Aligned r) (hu:w.Uses u) (hv:w.Uses v) (he:r u=r v) : u=v := by
  obtain ⟨A,B,C,D⟩ := h
  rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;> grind

structure Lifted (F:Series V (Quad V) ℝ) (tests:ℕ→Tests (Quad V)) (ν:Code) where
  A : Atlas F tests ν
  growing : Tendsto A.row (U:Filter Key) atTop
  forbidden : ℕ→Finset ℂ
  nested : Monotone forbidden
  exhaustive : ∀z:ℂ,IsAlgebraic ℚ z → ∃n,z∈forbidden n
  backing : ∀n,Attached (forbidden n) (F.B n)

namespace Lifted
variable (W:Lifted F tests ν)
def T (l:Key) := (W.backing (W.A.row l)).T
def hue (a:Ref) (l:Key) := ((W.A.vertex a l).map (W.T l).role).getD .A
def color (a:Ref) := (fixed (W.hue a)).choose
def rx (a:Ref) (l:Key) := ((W.A.vertex a l).map (W.T l).x).getD 0
def ry (a:Ref) (l:Key) := ((W.A.vertex a l).map (W.T l).y).getD 0
def X (a:Ref) : H := W.rx a
def Y (a:Ref) : H := W.ry a
def rr (p:Ref) (l:Key) := ((W.A.edge p l).map (ratio (W.T l))).getD 0
def R (p:Ref) : H := W.rr p

theorem present (ha:hasTick ν a) :
    ∀ᶠl in (U:Filter Key), ∃v∈(W.T l).ids, W.A.vertex a l=some v ∧
      (W.T l).role v=W.color a ∧ (W.T l).x v=W.rx a l ∧ (W.T l).y v=W.ry a l := by
  filter_upwards [W.A.present ha,(fixed (W.hue a)).choose_spec] with l h hf
  obtain ⟨v,hv⟩ := h
  refine ⟨v,(W.backing _).lines v (tick_info hv).1,hv,?_,?_,?_⟩
  · simpa only [color,hue,hv,Option.map_some,Option.getD_some] using hf
  · simp [rx,hv]
  · simp [ry,hv]

theorem incidence (h:Inc ν L M a p) (C:Core ν L M q) :
    ∀ᶠl in (U:Filter Key), ∀e, W.A.edge p l=some e →
      ∃v, W.A.vertex a l=some v ∧ ((W.T l).quad e).Uses v ∧
           (W.T l).role v=W.color a ∧ (W.T l).x v=W.rx a l ∧ (W.T l).y v=W.ry a l := by
  filter_upwards [W.present (C.tick _ h.1),W.A.query (4,[a,p])] with l hh he
  intro e he'
  obtain ⟨v,_,hv,hr,hx,hy⟩ := hh
  refine ⟨v,hv,(W.backing _).same e (mark_info he').1 v |>.mp ?_,hr,hx,hy⟩
  obtain ⟨u,f,hu,hf,uses⟩ := (owns_eq _ _ _ _ _).mp (he.mp h.2.2.2)
  have eq := Option.some.inj (hu.symm.trans hv)
  have eq' := Option.some.inj (hf.symm.trans he')
  subst u;subst f
  exact uses

theorem same_color (C:Core ν L M q) (ha:Inc ν L M a p) (hb:Inc ν L M b p)
    (he:W.color a=W.color b) : a=b := by
  obtain ⟨l,⟨e,hl⟩,h₁,h₂⟩ :=
    ((W.A.tagged (C.mark p ha.2.2.1)).and ((W.incidence ha C).and (W.incidence hb C))).exists
  obtain ⟨v,hv,hu,hr,_⟩ := h₁ e hl
  obtain ⟨w,hw,ht,hs,_⟩ := h₂ e hl
  have hm := (W.backing _).marks e (mark_info hl).1
  have eq := same_slot ((W.T l).aligned _ hm) hu ht (by rw [hr,hs,he])
  subst w
  exact tick_unique (W.A.valid _) hv hw (ha.2.1.trans hb.2.1.symm)

theorem exists_id (C:Core ν L M q) (hp:M p) (i:Role) :
    ∃a,Inc ν L M a p ∧ W.color a=i := by
  let g : Role→Role := fun j=>W.color (corner ν p j)
  have hin : Function.Injective g :=
    fun j k he => corner_inj C.lim (C.mark p hp) (W.same_color C (C.edge hp j) (C.edge hp k) he)
  have : Finite Role := by
    let n : Role→Fin 4 := fun j=>match j with
      | .A=>0 | .B=>1 | .C=>2 | .D=>3
    exact Finite.of_injective n (by intro i j;cases i <;> cases j <;> simp [n])
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hin i
  exact ⟨corner ν p j,C.edge hp j,hj⟩

def who (p:Ref) (i:Role) :=
  if h : ∃a,Inc ν L M a p ∧ W.color a=i then h.choose else p

theorem addr (C:Core ν L M q) (hp:M p) (i:Role) :
    Inc ν L M (W.who (L:=L) (M:=M) p i) p ∧ W.color (W.who (L:=L) (M:=M) p i)=i := by
  have h := W.exists_id C hp i
  rw [who,dif_pos h]
  exact h.choose_spec

def site (W:Lifted F tests ν) (L M:Ref→Prop) (p:Ref) : CapBall101.Four Ref :=
  ⟨W.who (L:=L) (M:=M) p .A,W.who (L:=L) (M:=M) p .B,
    W.who (L:=L) (M:=M) p .C,W.who (L:=L) (M:=M) p .D⟩

theorem aligned (C:Core ν L M q) (hp:M p) :
    (W.site L M p).Aligned W.color :=
  ⟨(W.addr C hp .A).2,(W.addr C hp .B).2,(W.addr C hp .C).2,(W.addr C hp .D).2⟩

theorem report (C:Core ν L M q) (hp:M p) (i:Role) :
    Inc ν L M (CapPairs101.slot i (W.site L M p)) p ∧
      W.color (CapPairs101.slot i (W.site L M p)) = i := by
  cases i <;> exact W.addr C hp _

theorem owner (C:Core ν L M q) (hp:M p) :
    (W.site L M p).Uses a ↔ Inc ν L M a p := by
  constructor
  · rintro (rfl|rfl|rfl|rfl) <;> exact (W.addr C hp _).1
  intro ha
  have hx := W.report C hp (W.color a)
  have eq := W.same_color C hx.1 ha hx.2
  generalize W.color a=i at eq
  rw [←eq]
  cases i <;> simp [CapPairs101.slot,CapRoles101.Quad.Uses]

theorem reorder (C:Core ν L M q) (hp:M p) :
    CapBall101.Reorder (CapBall101.convert (CapQuad101.E ν p)) (W.site L M p) := by
  refine ⟨?_,fun _ ha => (CapQuad101.inc_iff C hp).mpr ((W.owner C hp).mp ha)⟩
  obtain ⟨A,B,C,D⟩ := W.aligned C hp
  unfold CapRoles101.Quad.Distinct
  grind

theorem assigned (C:Core ν L M q) (hp:M p) (i:Role) :
    ∀ᶠl in (U:Filter Key), ∀e, W.A.edge p l=some e →
      (W.T l).x (CapPairs101.slot i ((W.T l).quad e)) =
        W.rx (CapPairs101.slot i (W.site L M p)) l ∧
      (W.T l).y (CapPairs101.slot i ((W.T l).quad e)) =
        W.ry (CapPairs101.slot i (W.site L M p)) l := by
  obtain ⟨ha,hi⟩ := W.report C hp i
  filter_upwards [W.incidence ha C] with l h
  intro e he
  obtain ⟨v,_,hv,hr,hx,hy⟩ := h _ he
  have hm := (W.backing _).marks e (mark_info he).1
  have ht := (W.T l).aligned _ hm
  have hs : ((W.T l).quad e).Uses (CapPairs101.slot i ((W.T l).quad e)) ∧
      (W.T l).role (CapPairs101.slot i ((W.T l).quad e)) = i := by
    obtain ⟨A,B,C,D⟩ := ht
    cases i <;> simp [CapPairs101.slot,CapRoles101.Quad.Uses,A,B,C,D]
  have eq := same_slot ht hv hs.1 (hr.trans (hi.trans hs.2.symm))
  rw [←eq]
  exact ⟨hx,hy⟩

theorem away (C:Core ν L M q) (ha:ID L a) (hb:ID L b)
    (na:W.color a≠.D) (nb:W.color b≠.D) (ne:W.color a≠W.color b) :
    W.X a ≠ W.X b := by
  intro he
  obtain ⟨l,⟨v,hv,_,hr,hx,_⟩,⟨w,hw,_,hs,hy,_⟩,he'⟩ :=
    ((W.present (C.tick a ha.1)).and ((W.present (C.tick b hb.1)).and (coeff.mp he))).exists
  exact (W.T l).away _ hv _ hw (hr.symm ▸ na) (hs.symm ▸ nb)
    (by rw [hr,hs];exact ne) (by rw [hx,hy,he'])

theorem inject (C:Core ν L M q) (ha:ID L a) (hb:ID L b)
    (na:W.color a≠.D) (nb:W.color b≠.D) (he:W.X a=W.X b) (hf:W.Y a=W.Y b) : a=b := by
  obtain ⟨l,⟨v,hv,hv',hr,hx,hx'⟩,⟨w,hw,hw',hs,hy,hy'⟩,he',hf'⟩ :=
    ((W.present (C.tick a ha.1)).and ((W.present (C.tick b hb.1)).and
      ((coeff.mp he).and (coeff.mp hf)))).exists
  have eq := (W.T l).inject _ hv _ hw (hr.symm ▸ na) (hs.symm ▸ nb)
    (by rw [hx,hy,he']) (by rw [hx',hy',hf'])
  subst w
  exact tick_unique (W.A.valid _) hv' hw' (ha.2.trans hb.2.symm)

theorem dirs (C:Core ν L M q) (ha:ID L a) (hb:ID L b)
    (na:W.color a=.D) (nb:W.color b=.D) (he:W.Y a=W.Y b) : a=b := by
  obtain ⟨l,⟨v,hv,hv',hr,_,hx⟩,⟨w,hw,hw',hs,_,hy⟩,he'⟩ :=
    ((W.present (C.tick a ha.1)).and ((W.present (C.tick b hb.1)).and (coeff.mp he))).exists
  have eq := (W.T l).dirs _ hv _ hw (hr.trans na) (hs.trans nb) (by rw [hx,hy,he'])
  subst w
  exact tick_unique (W.A.valid _) hv' hw' (ha.2.trans hb.2.symm)

theorem equations (C:Core ν L M q) (hp:M p) :
    let z := W.site L M p
    W.X z.c = (1-W.R p)*W.X z.a+W.R p*W.X z.b ∧
    W.Y z.c = (1-W.R p)*W.Y z.a+W.R p*W.Y z.b ∧
    W.Y z.b-W.Y z.a=W.Y z.d*(W.X z.b-W.X z.a) := by
  let z := W.site L M p
  have raw : ∀ᶠl in (U:Filter Key),
      W.rx z.c l = (1-W.rr p l)*W.rx z.a l+W.rr p l*W.rx z.b l ∧
      W.ry z.c l = (1-W.rr p l)*W.ry z.a l+W.rr p l*W.ry z.b l ∧
      W.ry z.b l-W.ry z.a l=W.ry z.d l*(W.rx z.b l-W.rx z.a l) := by
    filter_upwards [W.A.tagged (C.mark _ hp),W.assigned C hp .A,W.assigned C hp .B,
      W.assigned C hp .C,W.assigned C hp .D] with l tag h₁ h₂ h₃ h₄
    obtain ⟨e,he⟩ := tag
    have hm := (W.backing _).marks e (mark_info he).1
    obtain ⟨ax,ay⟩ := h₁ _ he
    obtain ⟨bx,by'⟩ := h₂ _ he
    obtain ⟨cx,cy⟩ := h₃ _ he
    obtain ⟨_,dy⟩ := h₄ _ he
    simp only [CapPairs101.slot] at ax ay bx by' cx cy dy
    unfold z rr
    rw [he,Option.map_some,Option.getD_some,←ax,←ay,←bx,←by',←cx,←cy,←dy]
    obtain ⟨_,_,hx,hy⟩ := ratio_equations (T:=W.T l) hm
    obtain ⟨s,h₁,h₂,_⟩ := (W.T l).inc e hm
    exact ⟨hx,hy,by rw [h₁,h₂];ring⟩
  exact ⟨coeff.mpr (raw.mono (fun _ h=>h.1)),coeff.mpr (raw.mono (fun _ h=>h.2.1)),
    coeff.mpr (raw.mono (fun _ h=>h.2.2))⟩

theorem inc (C:Core ν L M q) (hp:M p) :
    CapAffineSplit101.Incides W.X W.Y (W.site L M p) := by
  let z := W.site L M p
  obtain ⟨hx,hy,hb⟩ := W.equations C hp
  refine ⟨W.Y z.a-W.Y z.d*W.X z.a,by unfold z;ring,?_,?_⟩
  · unfold z
    linear_combination hb
  · unfold z
    rw [hx,hy]
    linear_combination W.R p * hb

open Polynomial

theorem evaluate (f:Key→ℂ) (P:ℚ[X]) :
    (aeval (f:H)) P = ((fun l => (aeval (f l)) P) : H) := by
  have lc (r:ℚ) : embed (algebraMap ℚ ℂ r) = algebraMap ℚ H r := map_ratCast embed r
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    rfl
  | monomial n a =>
    simp only [aeval_monomial,←lc]
    rw [←Germ.coe_pow]
    rfl

theorem avoidance (C:Core ν L M q) (hp:M p) (z:ℂ) (hz:IsAlgebraic ℚ z) :
    ∀ᶠ l in (U:Filter Key), W.rr p l≠z := by
  obtain ⟨n,hn⟩ := W.exhaustive z hz
  filter_upwards [W.A.tagged (C.mark p hp),W.growing.eventually (eventually_ge_atTop n)]
    with l hl hle
  obtain ⟨e,he⟩ := hl
  intro h
  simp only [rr,he,Option.map_some,Option.getD_some] at h
  exact (W.backing _).outside _ (mark_info he).1 (h.symm ▸ W.nested hle hn)

theorem transcendental (C:Core ν L M q) (hp:M p) : Transcendental ℚ (W.R p) := by
  rintro ⟨P,hP,h⟩
  unfold R at h
  rw [evaluate] at h
  have hf := coeff.mp (show ((fun l => (aeval (W.rr p l)) P) : H)=((fun _:Key => (0:ℂ)):H) from h)
  have ha : ∀ᶠ l in (U:Filter Key), ∀z∈(P.aroots ℂ).toFinset, W.rr p l≠z := by
    apply (eventually_all_finset _).mpr
    intro z hz
    exact W.avoidance C hp z ⟨P,mem_aroots.mp (Multiset.mem_toFinset.mp hz)⟩
  obtain ⟨l,he,hne⟩ := (hf.and ha).exists
  exact hne _ (Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hP,he⟩)) rfl

end Lifted
end
end CapAuxiliary101

