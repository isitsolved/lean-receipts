import CapLinked101

namespace CapLinearTape101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101
  CapGermAlg101 CapChart101 CapPairs101 CapSite101 CapWord101 CapVal101
  CapTape101 CapCircuit101 CapGlobalGauge101 Classical

variable {V I : Type} {F : Series V I ℝ} {ν : Code} {p : Ref} {L M : Ref → Prop}
  {q : ℕ} {K : Type} [Field K]

abbrev Address := Ref × Role × Word × List Ref
abbrev Term := Label × Address
abbrev Node := Label × Role × Word × ℕ

def source (u : Address) := u.1 :: u.2.2.2
def names (l : List Term) := l.flatMap (fun b => source b.2)
def head (u : Address) := u.2.1
def desc (l : List Term) : List Node :=
  l.map (fun b => (b.1,head b.2,b.2.2.2.1,b.2.2.2.2.length))
def send (s : Site) (u : Address) : Address :=
  (moveRef s u.1,head u,u.2.2.1,u.2.2.2.map (moveRef s))
def push (s : Site) (l : List Term) : List Term :=
  l.map (fun b => (b.1,send s b.2))

def index : List Node → ℕ := (Countable.exists_injective_nat _).choose
theorem inject_index : Function.Injective index := (Countable.exists_injective_nat _).choose_spec

def raw {J : Type} (x y : J → Role → ℝ) : List Node → List J → XYZ → ℝ
  | (b,i,w,n)::l,p::t => b.val • value x w (t.take n) •
      CapViewAD101.point (fun a => x a i) (fun a => y a i) p + raw x y l (t.drop n)
  | _,_ => 0

def height (F : Series V I ℝ) (n : ℕ) (e : I) (i : Role) :=
  F.Y n (slot i ((F.B n).quad e))

def extra (F : Series V I ℝ) (n : ℕ) : Tests I :=
  fun j t => ∃ l : List Node,index l=j ∧ raw (reach F n) (height F n) l t = 0

theorem extra_eq (F : Series V I ℝ) (n : ℕ) (l : List Node) (t : List I) :
    dual F (extra F) n (2*index l+1) t ↔ raw (reach F n) (height F n) l t=0 := by
  rw [dual_odd]
  constructor
  · rintro ⟨b,h,hb⟩
    rw [inject_index h] at hb
    exact hb
  exact fun h => ⟨l,rfl,h⟩

def vanishes (ν : Code) (l : List Term) := test ν (2*index (desc l)+1) (names l)
theorem measurable (l : List Term) : Measurable (fun ν => vanishes ν l) :=
  measurableSet_setOfPred.mp (CapTransport101.meas_yes _)

theorem push_names (s : Site) (l : List Term) :
    names (push s l)=(names l).map (moveRef s) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [push,List.map_cons,names,List.flatMap_cons,List.map_append] at ih ⊢
    rw [ih]
    rfl

theorem push_desc (s : Site) (l : List Term) : desc (push s l)=desc l := by
  simp [desc,push,send,head,Function.comp_def]

theorem moves (hc : Coherent ν) (s : Site) (l : List Term) :
    vanishes (shift s ν) l ↔ vanishes ν (push s l) := by
  unfold vanishes
  rw [push_desc,push_names]
  exact hc s _

theorem mapped_length {J A : Type} {f : J → Option A} {t : List J} {r : List A}
    (h : t.mapM f=some r) : t.length=r.length := by
  induction t generalizing r with
  | nil => simp at h; simp [h]
  | cons p t ih =>
    rw [List.mapM_cons] at h
    cases hp : f p with
    | none => simp [hp] at h
    | some a =>
      cases ht : t.mapM f with
      | none => simp [hp,ht] at h
      | some b =>
        simp [hp,ht] at h
        rw [←h]
        exact congrArg Nat.succ (ih ht)

abbrev observer (F : Series V I ℝ) := dual F (extra F)

variable (A : Atlas F (observer F) ν)

def read (u : Address) (l : Key) : XYZ → ℝ :=
  value (fun p i => A.rawX (corner ν p i) l) u.2.2.1 u.2.2.2 •
    CapViewAD101.point (fun a => A.rawX a l) (fun a => A.rawY a l) (corner ν u.1 (head u))

def reading (t : List Term) (l : Key) :=
  (t.map (fun b => b.1.val • read A b.2 l)).sum

theorem read_exact (hν : Limit ν) (t : List Term) (ht : ∀ p∈names t,hasMark ν p) :
    ∀ᶠ l in (U:Filter Key), ∃ es, (names t).mapM (fun p => A.edge p l)=some es ∧
      raw (reach F (A.row l)) (height F (A.row l)) (desc t) es=reading A t l := by
  induction t with
  | nil =>
    apply Eventually.of_forall
    intro l
    exact ⟨[],rfl,by simp [desc,raw,reading]⟩
  | cons b v ih =>
    rcases b with ⟨z,p,i,w,t⟩
    change ∀ x∈p::(t++names v),hasMark ν x at ht
    have hp := ht p List.mem_cons_self
    have ht' (r) (hr : r∈t) := ht r (by simp [hr])
    have hv (r) (hr : r∈names v) := ht r (by simp [hr])
    filter_upwards [ih hv,A.tagged hp,true_vertex A hν hp i,CapTape101.edge_list A hν w t ht']
      with l hx hy hz hu
    obtain ⟨vs,hvs,hvs'⟩ := hx
    obtain ⟨e,he⟩ := hy
    obtain ⟨es,hes,hes'⟩ := hu
    refine ⟨e::(es++vs),?_,?_⟩
    · change (p::(t++names v)).mapM (fun p => A.edge p l)=_
      rw [List.mapM_cons,List.mapM_append,he,hes,hvs]
      rfl
    change raw _ _ ((z,i,w,t.length)::desc v) _ = _
    rw [raw,mapped_length hes,List.take_left,List.drop_left,hvs',←hes']
    simp only [reading,List.map_cons,List.sum_cons,read,head]
    refine congrArg (fun x : XYZ → ℝ => z.val • value (fun p i => A.rawX (corner ν p i) l) w t • x + _) ?_
    funext j
    simp only [CapViewAD101.point,Atlas.rawX,Atlas.rawY,hz e he,Option.map_some,Option.getD_some]
    rfl

theorem vanishes_iff (hν : Limit ν) (t : List Term) (ht : ∀ p∈names t,hasMark ν p) :
    vanishes ν t ↔ ∀ᶠ l in (U:Filter Key), reading A t l=0 := by
  have hh : ∀ᶠ l in (U:Filter Key),vanishes ν t ↔ reading A t l=0 := by
    filter_upwards [A.query (2*index (desc t)+1+10,names t),read_exact A hν t ht] with l h h'
    obtain ⟨es,he,hr⟩ := h'
    rw [←hr]
    refine h.trans ((test_eq _ _ _ _ _).trans ?_)
    constructor
    · rintro ⟨fs,hfs,hf⟩
      have hx := Option.some.inj (hfs.symm.trans he)
      subst fs
      exact (extra_eq _ _ _ _).mp hf
    exact fun h' => ⟨es,he,(extra_eq _ _ _ _).mpr h'⟩
  constructor
  · exact fun hv => hh.mono (fun _ h => h.mp hv)
  intro he
  obtain ⟨l,hl,h'⟩ := (hh.and he).exists
  exact hl.mpr h'

variable (T : Model F (observer F) ν L M)

def vector (u : Address) : XYZ → T.K :=
  charge T u.2.2.1 u.2.2.2 • positions T (corner ν u.1 (head u))

def over (u : Address) : XYZ → G := fun i => vector T u i

def eval (t : List Term) : XYZ → G :=
  (t.map (fun b => embed b.1.val • over T b.2)).sum

theorem vector_at (C : Core ν L M q) (u : Address) (h : ∀ p∈source u,M p) (i : XYZ) :
    over T u i=((fun l => read T.atlas u l i):G) := by
  rcases u with ⟨p,j,w,t⟩
  have hp := h p List.mem_cons_self
  have he : ((charge T w t:T.K):G)=value (sequence T.atlas.X ν) w t := by
    apply map_value T.K.val.toRingHom
    intro a ha i
    obtain ⟨hl,hc,_⟩ := C.edge (h a (List.mem_cons_of_mem _ ha)) i
    exact T.x_eq _ hl hc
  rw [CapTape101.edge_value] at he
  obtain ⟨hl,hc,_⟩ := C.edge hp j
  change ((charge T w t * positions T (corner ν p j) i : T.K):G) = _
  have hx := T.x_eq _ hl hc
  have hy := T.y_eq _ hl hc
  have hj : ((positions T (corner ν p j) i:T.K):G) =
      ((fun l => CapViewAD101.point (fun a => T.atlas.rawX a l) (fun a => T.atlas.rawY a l)
        (corner ν p j) i):G) := by
    by_cases hi : i=0
    · simp only [positions,CapViewAD101.point,if_pos hi]
      exact hx
    by_cases hi' : i=1
    · simp only [positions,CapViewAD101.point,if_neg hi,if_pos hi']
      exact hy
    simp only [positions,CapViewAD101.point,if_neg hi,if_neg hi']
    rfl
  rw [IntermediateField.coe_mul,he,hj]
  rfl

theorem eval_at (C : Core ν L M q) (t : List Term) (h : ∀ p∈names t,M p) (i : XYZ) :
    eval T t i=((fun l => reading T.atlas t l i):G) := by
  induction t with
  | nil => simp only [eval,reading,List.map_nil,List.sum_nil]; rfl
  | cons b t ih =>
    change ∀ p∈source b.2++names t,M p at h
    have hb := vector_at T C b.2 (fun p hp => h p (List.mem_append_left _ hp)) i
    have ht := ih (fun p hp => h p (List.mem_append_right _ hp))
    simp only [eval,reading,List.map_cons,List.sum_cons,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ht ⊢
    rw [hb,ht]
    rfl

theorem oracle (C : Core ν L M q) (t : List Term) (h : ∀ p∈names t,M p) :
    vanishes ν t ↔ eval T t=0 := by
  rw [vanishes_iff T.atlas C.lim t (fun p hp => C.mark _ (h p hp))]
  rw [show (∀ᶠ l in (U:Filter Key),reading T.atlas t l=0) ↔
        ∀ i : XYZ,∀ᶠ l in (U:Filter Key),reading T.atlas t l i=0 by
      rw [←eventually_all]; exact eventually_congr (Eventually.of_forall fun _ => funext_iff)]
  rw [funext_iff]
  exact forall_congr' fun i => by rw [eval_at T C t h i];exact coe_iff.symm

end
end CapLinearTape101

#print axioms CapLinearTape101.extra_eq
#print axioms CapLinearTape101.measurable
#print axioms CapLinearTape101.moves
#print axioms CapLinearTape101.read_exact
#print axioms CapLinearTape101.vanishes_iff
#print axioms CapLinearTape101.vector_at
#print axioms CapLinearTape101.eval_at
#print axioms CapLinearTape101.oracle
