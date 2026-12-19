import CapFieldSupply101
import CapMajority101

namespace CapGlobalGauge101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101 CapWord101
  CapGermAlg101 CapChart101 CapDefects101 CapRoutes101 CapReturn101
  CapVal101 CapQuad101 CapViewAD101 CapChosen101 CapCircuit101 CapProtect101
  CapDetector101 CapAtlasAD101 CapWide101 CapEvery101 Classical

variable {ν : Code} {a b c d p u : Ref} {L M : Ref → Prop} {q k : ℕ}
  {V I : Type} {F : Series V I ℝ} {tests : ℕ → Tests I}
  {w v : Word} {t s : List Ref} {i j l : Role}

def Loops (T : Model F tests ν L M) :=
  ∀ S : List (CapAD101.Quad Ref), (∀ e∈S,∃ p,M p ∧ E ν p=e) → Quiet T S

theorem join (ha : Path ν M a b w t) (hb : Path ν M b c v s) :
    Path ν M a c (w++v) (t++s) := by
  induction w generalizing a t with
  | nil =>
    cases t with
    | cons => exact False.elim ha
    | nil => change a=b at ha;subst b;exact hb
  | cons f w ih =>
    cases t with
    | nil => exact False.elim ha
    | cons p t =>
      obtain ⟨hp,hx,hi,hj,d,hd,hh⟩ := ha
      exact ⟨hp,hx,hi,hj,d,hd,ih hh⟩

theorem product {K : Type} [Field K] (x : Ref → Role → K)
    (ha : Path ν M a b w t) (v : Word) (s : List Ref) :
    value x (w++v) (t++s) = value x w t * value x v s := by
  induction w generalizing a t with
  | nil =>
    cases t with
    | cons => exact False.elim ha
    | nil => simp [value]
  | cons f w ih =>
    cases t with
    | nil => exact False.elim ha
    | cons p t =>
      obtain ⟨_,_,_,_,d,_,hh⟩ := ha
      simp only [List.cons_append,value,ih hh,mul_assoc]

theorem common (i j : Role) : ∃ l : Role,i≠l ∧ j≠l := by
  by_cases hi : i=.A
  · by_cases hj : j=.B
    · exact ⟨.C,by simp [hi,hj]⟩
    exact ⟨.B,by simp [hi,hj]⟩
  by_cases hj : j=.A
  · by_cases hi' : i=.B
    · exact ⟨.C,by simp [hi',hj]⟩
    exact ⟨.B,by simp [hi',hj]⟩
  exact ⟨.A,hi,hj⟩

theorem base_info (hν : Limit ν) (ha : hasTick ν a) : same ν a (base ν a) ∧ col (base ν a)=0 := by
  have he := CapDensity101.reach hν ha 0
  rw [base,dif_pos he]
  exact he.choose_spec

theorem base_id (hν : Limit ν) (ha : hasTick ν a) (hc : col a=0) : base ν a=a :=
  (hν.same_column (base_info hν ha).1 (hc.trans (base_info hν ha).2.symm)).symm

theorem at_base (hν : Limit ν) (ha : Here ν a p i) : Here ν (base ν a) p i := by
  rw [base_eq hν ha]
  exact (corner_spec hν (role_own hν ha.1).2 i).2

theorem trace (hν : Limit ν) (hr : Route ν M a b) : ∃ w t,Path ν M (base ν a) (base ν b) w t := by
  induction hr with
  | @stay a b hh =>
    obtain ⟨ha,hb,_⟩ := hν.same_two hh
    obtain ⟨ha,hc⟩ := base_info hν ha
    obtain ⟨hb,hd⟩ := base_info hν hb
    exact ⟨[],[],hν.same_column (hν.same_trans (hν.same_two ha).2.2
      (hν.same_trans hh hb)) (hc.trans hd.symm)⟩
  | @step a b p hp ha hb =>
    obtain ⟨i,hi⟩ := hν.role_exists (role_own hν ha).1
    obtain ⟨j,hj⟩ := hν.role_exists (role_own hν hb).1
    obtain ⟨l,h₁,h₂⟩ := common i j
    exact ⟨[(i,j,l)],[p],hp,at_base hν ⟨ha,hi⟩,h₁,h₂,_,at_base hν ⟨hb,hj⟩,rfl⟩
  | join _ _ ih ih' =>
    obtain ⟨w,t,hh⟩ := ih
    obtain ⟨v,s,hh'⟩ := ih'
    exact ⟨_,_,join hh hh'⟩

theorem travel (C : Core ν L M q) (ha : ID L a) (hb : ID L b) (hr : Route ν M a b) :
    ∃ w t,Path ν M a b w t := by
  have h := trace C.lim hr
  rw [base_id C.lim (C.tick _ ha.1) ha.2,base_id C.lim (C.tick _ hb.1) hb.2] at h
  exact h

abbrev scalars (T : Model F tests ν L M) := algebraicClosure ℚ T.K

def charge (T : Model F tests ν L M) (w : Word) (t : List Ref) :=
  value (sequence T.X ν) w t

theorem decompose (T : Model F tests ν L M) (ha : Path ν M a b w t)
    (v : Word) (s : List Ref) :
    charge T (w++v) (t++s)=charge T w t * charge T v s :=
  product _ ha v s

theorem nonzero (T : Model F tests ν L M) (C : Core ν L M q)
    (ha : Path ν M a b w t) : charge T w t ≠ 0 := by
  unfold charge
  induction w generalizing a t with
  | nil => cases t <;> simp [value]
  | cons f w ih =>
    cases t with
    | nil => simp [value]
    | cons p t =>
      obtain ⟨hp,_,hi,hj,_,_,hh⟩ := ha
      rw [value]
      exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr (distinct_x T C hp hj))
        (sub_ne_zero.mpr (distinct_x T C hp hi))) (ih hh)

theorem closed (T : Model F tests ν L M) (C : Core ν L M q) (h : Loops T)
    (ha : Path ν M a a w t) : charge T w t∈scalars T := by
  rw [scalars,mem_algebraicClosure_iff]
  let S := t.map (E ν)
  have hs : ∀ e∈S,∃ p,M p ∧ E ν p=e := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact ⟨_,marked ha _ hp,rfl⟩
  exact h S hs (path_walk T C ha (fun _ hp => List.mem_map_of_mem hp))

structure Paths (ν : Code) (L M : Ref → Prop) where
  root : Ref
  source : ID L root
  w : Ref → Word
  t : Ref → List Ref
  path : ∀ a,ID L a → Path ν M a root (w a) (t a)

theorem paths (C : Core ν L M q) (hr : ID L u) (hc : ∀ a b,L a → L b → Route ν M a b) :
    ∃ H : Paths ν L M,H.root=u := by
  have hh (a : Ref) : ∃ w t, ID L a → Path ν M a u w t := by
    by_cases ha : ID L a
    · obtain ⟨w,t,h⟩ := travel C ha hr (hc _ _ ha.1 hr.1)
      exact ⟨w,t,fun _ => h⟩
    exact ⟨[],[],fun h => (ha h).elim⟩
  choose w t h using hh
  exact ⟨⟨u,hr,w,t,h⟩,rfl⟩

def scale (T : Model F tests ν L M) (H : Paths ν L M) (a : Ref) :=
  charge T (H.w a) (H.t a)

def row (T : Model F tests ν L M) (H : Paths ν L M) (a : Ref) :=
  scale T H a • positions T a

theorem row_ne (T : Model F tests ν L M) (H : Paths ν L M) (C : Core ν L M q)
    (ha : ID L a) : row T H a ≠ 0 := by
  intro he
  have hh := congrFun he 2
  simp only [row,Pi.smul_apply,smul_eq_mul,positions,CapViewAD101.point,Pi.zero_apply] at hh
  exact nonzero T C (H.path _ ha) (by simpa [scale] using hh)

theorem corrected (T : Model F tests ν L M) (H : Paths ν L M) (C : Core ν L M q)
    (h : Loops T) (hc : ∀ a b,L a → L b → Route ν M a b)
    (ha : ID L a) (hb : ID L b) (hp : Path ν M a b w t) :
    (charge T w t * scale T H b / scale T H a) ∈ scalars T := by
  obtain ⟨v,s,hr⟩ := travel C H.source ha (hc _ _ H.source.1 ha.1)
  have hh := closed T C h (join (join hp (H.path _ hb)) hr)
  have hg := closed T C h (join (H.path _ ha) hr)
  rw [decompose T (join hp (H.path _ hb)),decompose T hp] at hh
  rw [decompose T (H.path _ ha)] at hg
  unfold scale
  rw [←mul_div_mul_right _ _ (nonzero T C hr)]
  exact (scalars T).div_mem hh hg

theorem compare (T : Model F tests ν L M) (H : Paths ν L M) (C : Core ν L M q)
    (h : Loops T) (hc : ∀ a b,L a → L b → Route ν M a b)
    (ha : ID L a) (hb : ID L b) (hp : Path ν M a b w t) :
    ∃ z : scalars T,z≠0 ∧
      scale T H b • (charge T w t • positions T a) = z • row T H a := by
  let x : scalars T := ⟨_,corrected T H C h hc ha hb hp⟩
  have hn : scale T H a ≠ 0 := nonzero T C (H.path _ ha)
  refine ⟨x,fun hz => ?_,?_⟩
  · have hx := congrArg (fun y : scalars T => (y:T.K)) hz
    exact div_ne_zero (mul_ne_zero (nonzero T C hp) (nonzero T C (H.path _ hb))) hn hx
  change _ = (x:T.K) • row T H a
  rw [row,smul_smul,smul_smul]
  change (scale T H b * charge T w t) • positions T a =
    (charge T w t * scale T H b / scale T H a * scale T H a) • positions T a
  rw [div_mul_cancel₀ _ hn,mul_comm]

end
end CapGlobalGauge101

#print axioms CapGlobalGauge101.join
#print axioms CapGlobalGauge101.trace
#print axioms CapGlobalGauge101.travel
#print axioms CapGlobalGauge101.closed
#print axioms CapGlobalGauge101.paths
#print axioms CapGlobalGauge101.row_ne
#print axioms CapGlobalGauge101.corrected
#print axioms CapGlobalGauge101.compare
