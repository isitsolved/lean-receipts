import CapAtlasChosen101
import CapWord101

namespace CapCircuit101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101 CapWord101
  CapGermAlg101 CapChart101 CapDefects101 CapRoutes101 CapReturn101
  CapVal101 CapQuad101 CapViewAD101 Classical

variable {ν : Code} {a b c d p : Ref} {L M : Ref → Prop} {q h : ℕ}
  {V I : Type} {F : Series V I ℝ} {w : Word} {t : List Ref}
  {i j k : Role} {S : List (CapAD101.Quad Ref)}

def Here (ν : Code) (x p : Ref) (i : Role) := owns ν x p ∧ role ν x i

def Path (ν : Code) (M : Ref → Prop) : Ref → Ref → Word → List Ref → Prop
  | a,d,[],[] => a=d
  | a,d,u::w,p::t => M p ∧ Here ν a p u.1 ∧ u.1≠u.2.2 ∧ u.2.1≠u.2.2 ∧
      ∃ b, Here ν b p u.2.1 ∧ Path ν M b d w t
  | _,_,_,_ => False

def Bad (q : ℕ) (f : Word × List Ref) (ν : Code) :=
  (∃ a, Path ν (Marks q ν) a a f.1 f.2) ∧ ¬recognized ν f.1 f.2

theorem here_meas (a p : Ref) (i : Role) : Measurable (fun ν => Here ν a p i) :=
  (query_meas (4,[a,p])).and (query_meas (roleID i+6,[a]))

theorem path_meas (q : ℕ) (a d : Ref) (w : Word) (t : List Ref) :
    Measurable (fun ν => Path ν (Marks q ν) a d w t) := by
  induction w generalizing a t with
  | nil => cases t <;> exact measurable_const
  | cons u w ih =>
    cases t with
    | nil => exact measurable_const
    | cons p t =>
      exact (mark_meas q p).and ((here_meas a p u.1).and
        (Measurable.and measurable_const (Measurable.and measurable_const
          (Measurable.exists (fun b => (here_meas b p u.2.1).and (ih b t))))))

theorem bad_meas (q : ℕ) (f : Word × List Ref) : Measurable (Bad q f) :=
  (Measurable.exists (fun a => path_meas q a a f.1 f.2)).and (recognized_meas _ _).not

theorem here_move (hν : Limit ν) (s : Site) (hh : Here (shift s ν) a p i) :
    Here ν (moveRef s a) (moveRef s p) i :=
  ⟨(hν.coherent s (4,[a,p])).mp hh.1,(hν.coherent s (roleID i+6,[a])).mp hh.2⟩

theorem path_move (hν : Limit ν) (s : Site)
    (hp : Path (shift s ν) (Marks q (shift s ν)) a d w t) :
    Path ν (Marks q ν) (moveRef s a) (moveRef s d) w (t.map (moveRef s)) := by
  induction w generalizing a t with
  | nil =>
    cases t with
    | cons => exact False.elim hp
    | nil => exact congrArg (moveRef s) hp
  | cons u w ih =>
    cases t with
    | nil => exact False.elim hp
    | cons p t =>
      obtain ⟨hm,ha,hi,hj,b,hb,hs⟩ := hp
      exact ⟨(mark_shift hν q s p).mp hm,here_move hν s ha,hi,hj,_,here_move hν s hb,ih hs⟩

theorem bad_move (hν : Limit ν) (s : Site) (hb : Bad q (w,t) (shift s ν)) :
    Bad q (w,t.map (moveRef s)) ν := by
  obtain ⟨⟨a,ha⟩,hn⟩ := hb
  refine ⟨⟨_,path_move hν s ha⟩,?_⟩
  exact fun ⟨b,h⟩ => hn ⟨b,(tagged_move hν.coherent w t b s).mpr h⟩

theorem marked (hp : Path ν M a d w t) : ∀ p∈t,M p := by
  induction w generalizing a t with
  | nil => cases t <;> simp_all [Path]
  | cons u w ih =>
    cases t with
    | nil => simp
    | cons p t =>
      obtain ⟨hm,_,_,_,b,_,hs⟩ := hp
      exact List.forall_mem_cons.mpr ⟨hm,ih hs⟩

theorem path_mono {N : Ref → Prop} (hm : ∀ p,M p → N p) (hp : Path ν M a d w t) :
    Path ν N a d w t := by
  induction w generalizing a t with
  | nil => cases t <;> exact hp
  | cons u w ih =>
    cases t with
    | nil => exact False.elim hp
    | cons p t =>
      obtain ⟨h,ha,hi,hj,b,hb,ht⟩ := hp
      exact ⟨hm p h,ha,hi,hj,b,hb,ih ht⟩

def base (ν : Code) (a : Ref) : Ref :=
  if h : ∃ b,same ν a b ∧ col b=0 then h.choose else a

theorem base_eq (hν : Limit ν) (h : Here ν a p i) : base ν a=corner ν p i := by
  have hh := role_own hν h.1
  have he := CapDensity101.reach hν hh.1 0
  rw [base,dif_pos he]
  obtain ⟨hb,hc⟩ := he.choose_spec
  exact vertex_unique hν ⟨hc,hν.same_owns hb h.1,hν.same_role hb h.2⟩
    (corner_spec hν hh.2 i)

theorem inner_pair (hν : Limit ν) (hp : hasMark ν p) (hi : i≠k) :
    CapVal101.inner (E ν p) (corner ν p i) (corner ν p k) :=
  inner_of_attends (attends_corner.mpr ⟨_,rfl⟩) (attends_corner.mpr ⟨_,rfl⟩)
    ((corner_inj hν hp).ne hi)

def positions {tests : ℕ → Tests I} (T : Model F tests ν L M) :=
  CapViewAD101.point T.X T.Y

variable {tests : ℕ → Tests I} (T : Model F tests ν L M) (C : Core ν L M h)
include C

theorem on_line (hp : M p) (i : Role) :
    T.Y (corner ν p i)=T.slope p*T.X (corner ν p i)+T.offset p := by
  obtain ⟨hl,hc,_,ho⟩ := C.edge hp i
  exact (T.touch C hl hc hp).mpr ho

theorem distinct_x (hp : M p) (hi : i≠k) :
    T.X (corner ν p i)≠T.X (corner ν p k) := by
  intro hx
  have hy : T.Y (corner ν p i)=T.Y (corner ν p k) := by
    rw [on_line T C hp,on_line T C hp,hx]
  have ha := C.edge hp i
  have hb := C.edge hp k
  have hh : Model.domain L [corner ν p i,corner ν p k] := by
    simp only [Model.domain,List.forall_mem_cons,List.not_mem_nil]
    exact ⟨⟨ha.1,ha.2.1⟩,⟨hb.1,hb.2.1⟩,fun a h => False.elim h⟩
  exact (corner_inj C.lim (C.mark p hp)).ne hi (T.points C hh _ (by simp) _ (by simp) hx hy)

theorem factor (hp : M p) (hi : i≠k) (j : Role) {r s : T.K}
    (he : ∀ z,positions T (corner ν p j) z =
      r*positions T (corner ν p i) z+s*positions T (corner ν p k) z) :
    r=ratio (sequence T.X ν p) (i,j,k) := by
  have hx := he 0
  have ho := he 2
  simp [positions,CapViewAD101.point] at hx ho
  change r=(T.X (corner ν p j)-T.X (corner ν p k))/
      (T.X (corner ν p i)-T.X (corner ν p k))
  apply (eq_div_iff (sub_ne_zero.mpr (distinct_x T C hp hi))).mpr
  rw [hx]
  linear_combination (T.X (corner ν p k)) * ho

theorem link (hp : M p) (hi : i≠k) (j : Role) :
    ∃ s : T.K, ∀ z,positions T (corner ν p j) z =
      ratio (sequence T.X ν p) (i,j,k)*positions T (corner ν p i) z+
        s*positions T (corner ν p k) z := by
  obtain ⟨r,s,he⟩ := graph_line (on_line T C hp i) (on_line T C hp k)
    (on_line T C hp j) (distinct_x T C hp hi)
  rw [←factor T C hp hi j he]
  exact ⟨s,he⟩

theorem path_walk (hp : Path ν M a d w t) (hs : ∀ p∈t,E ν p∈S) :
    Walk (positions T) S (base ν a) (base ν d)
      (value (sequence T.X ν) w t) (t.map (E ν)) := by
  induction w generalizing a t with
  | nil =>
    cases t with
    | cons => exact False.elim hp
    | nil =>
      change a=d at hp
      subst d
      exact .nil _
  | cons u w ih =>
    cases t with
    | nil => exact False.elim hp
    | cons p t =>
      obtain ⟨hm,ha,hi,hj,b,hb,hp'⟩ := hp
      have ht := ih hp' (fun r hr => hs r (List.mem_cons_of_mem _ hr))
      obtain ⟨s,he⟩ := link T C hm hi u.2.1
      rw [base_eq C.lim ha]
      rw [base_eq C.lim hb] at ht
      exact .cons (hs _ List.mem_cons_self) (inner_pair C.lim (C.mark p hm) hi)
        (inner_pair C.lim (C.mark p hm) hj) he ht

theorem walk_path (hs : ∀ e∈S,∃ p,M p ∧ E ν p=e)
    {z : T.K} {r : List (CapAD101.Quad Ref)}
    (hw : Walk (positions T) S a d z r) :
    ∃ w t, Path ν M a d w t ∧ z=value (sequence T.X ν) w t ∧ r=t.map (E ν) := by
  induction hw with
  | nil a => exact ⟨[],[],rfl,rfl,rfl⟩
  | @cons a b c d r s z e t hm ha hb he _ ih =>
    obtain ⟨p,hp,rfl⟩ := hs _ hm
    obtain ⟨i,rfl⟩ := attends_corner.mp (inner_attends ha).1
    obtain ⟨j,rfl⟩ := attends_corner.mp (inner_attends hb).1
    obtain ⟨k,rfl⟩ := attends_corner.mp (inner_attends ha).2
    have hv := C.mark p hp
    have hu {x y : Role} (hxy : CapVal101.inner (E ν p) (corner ν p x) (corner ν p y)) :
        x≠y := by
      have hd := inner_data (proper_edge C.lim hv)
        (V:=[(E ν p).a,(E ν p).b,(E ν p).c,(E ν p).d]) (by simp) hxy
      exact fun he => hd.2.2 (congrArg _ he)
    have hh (i : Role) : Here ν (corner ν p i) p i := (corner_spec C.lim hv i).2
    obtain ⟨w,l,hpath,hz,ht⟩ := ih
    exact ⟨(i,j,k)::w,p::l,⟨hp,hh i,hu ha,hu hb,_,hh j,hpath⟩,
      by rw [value,←hz,←factor T C hp (hu ha) j he],by rw [List.map_cons,ht]⟩

def Quiet {F : Series V I ℝ} {ν : Code} {L M : Ref → Prop} {tests : ℕ → Tests I}
    (T : Model F tests ν L M) (S : List (CapAD101.Quad Ref)) :=
  ∀ {a : Ref} {z : T.K} {s}, Walk (positions T) S a a z s → IsAlgebraic ℚ z

omit C in
theorem quiet_of_no_bad (T : Model F (scan F) ν L M) (C : Core ν L M h)
    (hm : ∀ p,M p → Marks q ν p)
    (hn : ∀ f,¬Bad q f ν) (hs : ∀ e∈S,∃ p,M p ∧ E ν p=e) :
    Quiet T S := by
  intro a z s hw
  obtain ⟨w,t,hp,hz,-⟩ := walk_path T C hs hw
  rw [hz,algebraic T C _ _ (marked hp)]
  by_contra ht
  apply hn (w,t)
  exact ⟨⟨a,path_mono hm hp⟩,ht⟩

omit C in
theorem deletion_hits (T : Model F (scan F) ν L M) (C : Core ν L M h)
    (hM : ∀ p, Marks q ν p → M p)
    (hq : Quiet T S) (hb : Bad q (w,t) ν) :
    ∃ p∈t,E ν p∉S := by
  by_contra! hx
  obtain ⟨⟨a,hp⟩,hn⟩ := hb
  have h := path_mono hM hp
  exact hn ((algebraic T C _ _ (marked h)).mp (hq (path_walk T C h hx)))

end
end CapCircuit101

#print axioms CapCircuit101.bad_meas
#print axioms CapCircuit101.bad_move
#print axioms CapCircuit101.factor
#print axioms CapCircuit101.link
#print axioms CapCircuit101.path_walk
#print axioms CapCircuit101.walk_path
#print axioms CapCircuit101.quiet_of_no_bad
#print axioms CapCircuit101.deletion_hits
