import CapGermAlg101
import CapReturn101

namespace CapWord101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101
  CapGermAlg101 CapChart101 CapPairs101 CapSite101 Classical

variable {V I : Type} {F : Series V I ℝ} {ν : Code} {p : Ref} {L M : Ref → Prop}
  {q : ℕ} {K : Type} [Field K]

instance : Countable Role := by
  apply Function.Injective.countable (f:=roleID)
  intro a b h
  cases a <;> cases b <;> simp [roleID] at *

abbrev Letter := Role × Role × Role
abbrev Word := List Letter

def ratio (x : Role → K) (a : Letter) : K :=
  (x a.2.1-x a.2.2)/(x a.1-x a.2.2)

def value {J : Type} (x : J → Role → K) : Word → List J → K
  | a::w, p::t => ratio (x p) a * value x w t
  | _,_ => 1

def ix : Word × Label → ℕ := (Countable.exists_injective_nat _).choose

theorem ix_inj : Function.Injective ix := (Countable.exists_injective_nat _).choose_spec

def reach (F : Series V I ℝ) (n : ℕ) (e : I) (i : Role) : ℝ :=
  F.X n (slot i ((F.B n).quad e))

def scan (F : Series V I ℝ) (n : ℕ) : Tests I :=
  fun j l => ∃ b : Word × Label, ix b=j ∧ value (reach F n) b.1 l=b.2.val

theorem scan_eq (F : Series V I ℝ) (n : ℕ) (w : Word) (a : Label) (t : List I) :
    scan F n (ix (w,a)) t ↔ value (reach F n) w t=a.val := by
  constructor
  · rintro ⟨b,h,hb⟩
    rw [ix_inj h] at hb
    exact hb
  exact fun h => ⟨(w,a),rfl,h⟩

def tagged (ν : Code) (w : Word) (t : List Ref) (a : Label) :=
  test ν (ix (w,a)) t

def recognized (ν : Code) (w : Word) (t : List Ref) :=
  ∃ a : Label, tagged ν w t a

theorem tagged_move (hc : Coherent ν) (w : Word) (t : List Ref) (a : Label) (s : Site) :
    tagged (shift s ν) w t a ↔ tagged ν w (t.map (moveRef s)) a := hc s _

theorem tagged_meas (w : Word) (t : List Ref) (a : Label) :
    Measurable (fun ν => tagged ν w t a) := measurableSet_setOfPred.mp (CapTransport101.meas_yes _)

theorem recognized_meas (w : Word) (t : List Ref) :
    Measurable (fun ν => recognized ν w t) := Measurable.exists (tagged_meas w t)

theorem identify {B : Board V I} (hv : B.Valid) {v : V} {e : I}
    (he : e∈B.marks) (hu : (B.quad e).Uses v) {i : Role} (hr : B.role v=i) :
    v=slot i (B.quad e) := by
  have h : ∃ j, v=slot j (B.quad e) := by
    rcases hu with h|h|h|h
    · exact ⟨.A,h⟩
    · exact ⟨.B,h⟩
    · exact ⟨.C,h⟩
    exact ⟨.D,h⟩
  obtain ⟨j,rfl⟩ := h
  rw [hv.roles _ he j] at hr
  rw [hr]

variable (A : Atlas F (scan F) ν)

theorem true_slot (hν : Limit ν) (hp : hasMark ν p) (i : Role) :
    ∀ᶠ l in (U:Filter Key),∀ e, A.edge p l=some e →
      A.rawX (corner ν p i) l=reach F (A.row l) e i := by
  let a := corner ν p i
  obtain ⟨_,ho,hr⟩ := corner_spec hν hp i
  filter_upwards [A.query (4,[a,p]),A.query (roleID i+6,[a])] with l h₁ h₂
  intro e he
  obtain ⟨v,f,hv,hf,hu⟩ := (owns_eq _ _ _ _ _).mp (h₁.mp ho)
  obtain ⟨w,hw,hw'⟩ := (role_eq _ _ _ _ i).mp (h₂.mp hr)
  have hfe := Option.some.inj (hf.symm.trans he)
  have hvw := Option.some.inj (hw.symm.trans hv)
  subst f w
  have hid := identify (A.valid l) (mark_info he).1 hu hw'
  change A.vertex (corner ν p i) l=some v at hv
  simp only [Atlas.rawX,hv,Option.map_some,Option.getD_some,hid]
  rfl

theorem true_raw (hν : Limit ν) (hp : hasMark ν p) :
    ∀ᶠ l in (U:Filter Key), ∃ e, A.edge p l=some e ∧
      (fun i => A.rawX (corner ν p i) l)=reach F (A.row l) e := by
  filter_upwards [A.tagged hp,true_slot A hν hp .A,true_slot A hν hp .B,
    true_slot A hν hp .C,true_slot A hν hp .D] with l h hA hB hC hD
  obtain ⟨e,he⟩ := h
  refine ⟨e,he,?_⟩
  funext i
  cases i
  · exact hA _ he
  · exact hB _ he
  · exact hC _ he
  · exact hD _ he

theorem true_list (hν : Limit ν) (w : Word) (t : List Ref)
    (ht : ∀ p∈t,hasMark ν p) :
    ∀ᶠ l in (U:Filter Key),∃ es,t.mapM (fun p => A.edge p l)=some es ∧
      value (fun p i => A.rawX (corner ν p i) l) w t =
        value (reach F (A.row l)) w es := by
  induction t generalizing w with
  | nil =>
    apply Eventually.of_forall
    intro l
    exact ⟨[],rfl,by cases w <;> rfl⟩
  | cons p t ih =>
    filter_upwards [true_raw A hν (ht p List.mem_cons_self),
      ih w.tail (fun r hr => ht r (List.mem_cons_of_mem _ hr))] with l h₁ h₂
    obtain ⟨e,he,hx⟩ := h₁
    obtain ⟨es,hes,hy⟩ := h₂
    refine ⟨e::es,?_,?_⟩
    · rw [List.mapM_cons]
      rw [he,hes]
      rfl
    cases w with
    | nil => rfl
    | cons b u =>
      rw [value,value,←hx]
      exact congrArg _ hy

def sequence (x : Ref → K) (ν : Code) : Ref → Role → K :=
  fun p i => x (corner ν p i)

theorem germ_value (w : Word) (t : List Ref) :
    value (sequence A.X ν) w t =
      ((fun l => value (fun p i => A.rawX (corner ν p i) l) w t) : G) := by
  induction w generalizing t with
  | nil => cases t <;> rfl
  | cons a w ih =>
    cases t with
    | nil => rfl
    | cons p t => rw [value,ih];rfl

theorem exact_label (hν : Limit ν) (w : Word) (t : List Ref)
    (ht : ∀ p∈t,hasMark ν p) (a : Label) :
    tagged ν w t a ↔ value (sequence A.X ν) w t=embed a := by
  rw [germ_value,constant]
  have he := (A.query (ix (w,a)+10,t)).and (true_list A hν w t ht)
  have hh : ∀ᶠ l in (U:Filter Key), tagged ν w t a ↔
      value (fun p i => A.rawX (corner ν p i) l) w t=a.val := by
    filter_upwards [he] with l h
    obtain ⟨hq,es,hm,hv⟩ := h
    rw [hv]
    refine hq.trans ((test_eq _ _ _ _ _).trans ?_)
    constructor
    · rintro ⟨fs,hfs,hf⟩
      have hx := Option.some.inj (hfs.symm.trans hm)
      subst fs
      exact (scan_eq _ _ _ _ _).mp hf
    exact fun h' => ⟨es,hm,(scan_eq _ _ _ _ _).mpr h'⟩
  constructor
  · exact fun ht => hh.mono (fun _ hl => hl.mp ht)
  intro he
  obtain ⟨l,hl,h'⟩ := (hh.and he).exists
  exact hl.mpr h'

theorem map_value {K' : Type} [Field K'] {J : Type}
    (φ : K →+* K') {x : J → Role → K} {y : J → Role → K'}
    (w : Word) (t : List J) (h : ∀ p∈t,∀ i,φ (x p i)=y p i) :
    φ (value x w t)=value y w t := by
  induction w generalizing t with
  | nil => cases t <;> simp [value]
  | cons a w ih =>
    cases t with
    | nil => simp [value]
    | cons p t =>
      rw [value,value,map_mul,ih t (fun r hr => h r (List.mem_cons_of_mem _ hr))]
      unfold ratio
      simp only [map_div₀,map_sub,h p List.mem_cons_self]

theorem model_label (T : Model F (scan F) ν L M) (C : Core ν L M q)
    (w : Word) (t : List Ref) (ht : ∀ p∈t,M p) (a : Label) :
    tagged ν w t a ↔ ((value (sequence T.X ν) w t:T.K):G)=embed a := by
  have he : ((value (sequence T.X ν) w t:T.K):G)=value (sequence T.atlas.X ν) w t := by
    apply map_value T.K.val.toRingHom
    intro p hp i
    obtain ⟨h,hc,_⟩ := C.edge (ht p hp) i
    exact T.x_eq _ h hc
  rw [he]
  exact exact_label T.atlas C.lim w t (fun _ hp => C.mark _ (ht _ hp)) a

theorem algebraic (T : Model F (scan F) ν L M) (C : Core ν L M q)
    (w : Word) (t : List Ref) (ht : ∀ p∈t,M p) :
    IsAlgebraic ℚ (value (sequence T.X ν) w t) ↔ recognized ν w t := by
  rw [visible_K,recognized]
  exact exists_congr fun a => (model_label T C w t ht a).symm

end
end CapWord101

#print axioms CapWord101.tagged_meas
#print axioms CapWord101.recognized_meas
#print axioms CapWord101.true_slot
#print axioms CapWord101.true_list
#print axioms CapWord101.exact_label
#print axioms CapWord101.model_label
#print axioms CapWord101.algebraic
