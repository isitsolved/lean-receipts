import CapCoordinates101

namespace CapTape101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101
  CapGermAlg101 CapChart101 CapPairs101 CapSite101 CapWord101 Classical

variable {V I : Type} {F : Series V I ℝ} {ν : Code} {p : Ref} {L M : Ref → Prop}
  {q : ℕ} {K : Type} [Field K] {extra : ℕ → Tests I}

/-- An independent second countable test stream on the very same marks. -/
def dual (F : Series V I ℝ) (extra : ℕ → Tests I) (n : ℕ) : Tests I :=
  fun j => if j%2=0 then scan F n (j/2) else extra n (j/2)

theorem dual_even (j : ℕ) (F : Series V I ℝ) (extra : ℕ → Tests I) (n : ℕ) :
    dual F extra n (2*j)=scan F n j := by
  unfold dual
  rw [if_pos (by omega),show 2*j/2=j by omega]

theorem dual_odd (j : ℕ) (F : Series V I ℝ) (extra : ℕ → Tests I) (n : ℕ) :
    dual F extra n (2*j+1)=extra n j := by
  unfold dual
  rw [if_neg (by omega),show (2*j+1)/2=j by omega]

theorem even_label (F : Series V I ℝ) (n : ℕ) (w : Word) (a : Label) (t : List I) :
    dual F extra n (2*ix (w,a)) t ↔ value (reach F n) w t=a.val := by
  rw [dual_even,scan_eq]

def flag (ν : Code) (w : Word) (t : List Ref) (a : Label) :=
  test ν (2*ix (w,a)) t

def seen (ν : Code) (w : Word) (t : List Ref) :=
  ∃ a : Label, flag ν w t a

theorem flag_move (hc : Coherent ν) (w : Word) (t : List Ref) (a : Label) (s : Site) :
    flag (shift s ν) w t a ↔ flag ν w (t.map (moveRef s)) a := hc s _

theorem flag_meas (w : Word) (t : List Ref) (a : Label) :
    Measurable (fun ν => flag ν w t a) := measurableSet_setOfPred.mp (CapTransport101.meas_yes _)

theorem seen_meas (w : Word) (t : List Ref) :
    Measurable (fun ν => seen ν w t) := Measurable.exists (flag_meas w t)

variable (A : Atlas F (dual F extra) ν)

theorem true_vertex (hν : Limit ν) (hp : hasMark ν p) (i : Role) :
    ∀ᶠ l in (U:Filter Key),∀ e, A.edge p l=some e →
      A.vertex (corner ν p i) l=some (slot i ((A.board l).quad e)) := by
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
  rw [hv,hid]


theorem slot_x (hν : Limit ν) (hp : hasMark ν p) (i : Role) :
    ∀ᶠ l in (U:Filter Key),∀ e, A.edge p l=some e →
      A.rawX (corner ν p i) l=reach F (A.row l) e i := by
  filter_upwards [true_vertex A hν hp i] with l hl e he
  simp only [Atlas.rawX,hl _ he,Option.map_some,Option.getD_some]
  rfl

theorem edge_raw (hν : Limit ν) (hp : hasMark ν p) :
    ∀ᶠ l in (U:Filter Key), ∃ e, A.edge p l=some e ∧
      (fun i => A.rawX (corner ν p i) l)=reach F (A.row l) e := by
  filter_upwards [A.tagged hp,slot_x A hν hp .A,slot_x A hν hp .B,
    slot_x A hν hp .C,slot_x A hν hp .D] with l h hA hB hC hD
  obtain ⟨e,he⟩ := h
  refine ⟨e,he,?_⟩
  funext i
  cases i
  · exact hA _ he
  · exact hB _ he
  · exact hC _ he
  · exact hD _ he

theorem edge_list (hν : Limit ν) (w : Word) (t : List Ref)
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
    filter_upwards [edge_raw A hν (ht p List.mem_cons_self),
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

theorem edge_value (w : Word) (t : List Ref) :
    value (sequence A.X ν) w t =
      ((fun l => value (fun p i => A.rawX (corner ν p i) l) w t) : G) := by
  induction w generalizing t with
  | nil => cases t <;> rfl
  | cons a w ih =>
    cases t with
    | nil => rfl
    | cons p t => rw [value,ih];rfl

theorem label_at (hν : Limit ν) (w : Word) (t : List Ref)
    (ht : ∀ p∈t,hasMark ν p) (a : Label) :
    flag ν w t a ↔ value (sequence A.X ν) w t=embed a := by
  rw [edge_value,constant]
  have he := (A.query (2*ix (w,a)+10,t)).and (edge_list A hν w t ht)
  have hh : ∀ᶠ l in (U:Filter Key), flag ν w t a ↔
      value (fun p i => A.rawX (corner ν p i) l) w t=a.val := by
    filter_upwards [he] with l h
    obtain ⟨hq,es,hm,hv⟩ := h
    rw [hv]
    refine hq.trans ((test_eq _ _ _ _ _).trans ?_)
    constructor
    · rintro ⟨fs,hfs,hf⟩
      have hx := Option.some.inj (hfs.symm.trans hm)
      subst fs
      exact (even_label (extra:=extra) _ _ _ _ _).mp hf
    exact fun h' => ⟨es,hm,(even_label (extra:=extra) _ _ _ _ _).mpr h'⟩
  constructor
  · exact fun ht => hh.mono (fun _ hl => hl.mp ht)
  intro he
  obtain ⟨l,hl,h'⟩ := (hh.and he).exists
  exact hl.mpr h'

theorem exact_model (T : Model F (dual F extra) ν L M) (C : Core ν L M q)
    (w : Word) (t : List Ref) (ht : ∀ p∈t,M p) (a : Label) :
    flag ν w t a ↔ ((value (sequence T.X ν) w t:T.K):G)=embed a := by
  have he : ((value (sequence T.X ν) w t:T.K):G)=value (sequence T.atlas.X ν) w t := by
    apply map_value T.K.val.toRingHom
    intro p hp i
    obtain ⟨h,hc,_⟩ := C.edge (ht p hp) i
    exact T.x_eq _ h hc
  rw [he]
  exact label_at T.atlas C.lim w t (fun _ hp => C.mark _ (ht _ hp)) a

theorem read_alg (T : Model F (dual F extra) ν L M) (C : Core ν L M q)
    (w : Word) (t : List Ref) (ht : ∀ p∈t,M p) :
    IsAlgebraic ℚ (value (sequence T.X ν) w t) ↔ seen ν w t := by
  rw [visible_K,seen]
  exact exists_congr fun a => (exact_model T C w t ht a).symm

end
end CapTape101

#print axioms CapTape101.dual_even
#print axioms CapTape101.dual_odd
#print axioms CapTape101.true_vertex
#print axioms CapTape101.edge_list
#print axioms CapTape101.label_at
#print axioms CapTape101.exact_model
#print axioms CapTape101.read_alg
