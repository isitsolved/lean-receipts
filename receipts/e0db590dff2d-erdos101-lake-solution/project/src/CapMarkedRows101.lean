import CapShadow101
import CapDiagonal101

noncomputable section
namespace CapNoAdd101
open Classical CapCub101 CapVal101 CapChart101 CapDiagonal101 CapNet101
open CapAD101 (Quad pop proper doubleZero)
open CapBall101 (Four Reorder convert)
set_option maxHeartbeats 1400000
variable {V : Type} {S : List V} {E : List (Quad V)} {Y : V → Pt}
  {q : Quad V → Four V} {role : V → Role} {label : V → ℂ × ℂ}
  {e f : Quad V} {i j : V}

def points (S : List V) (Y : V → Pt) := S.toFinset.image Y

theorem in_points (hi : i ∈ S) : Y i ∈ points S Y :=
  Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr hi,rfl⟩

theorem coord (i : Fin 3) : (fun z : Pt => z i) ∈ L := by
  fin_cases i
  · exact ⟨![1,0,0],by ext z; change line _ z = _; simp [line,vec2]⟩
  · exact ⟨![0,1,0],by ext z; change line _ z = _; simp [line,vec2]⟩
  · exact ⟨![0,0,1],by ext z; change line _ z = _; simp [line,vec2]⟩

theorem bracket (x y : Pt) : (fun z : Pt => orient3 z x y) ∈ L := by
  refine ⟨![wedge x y 1 2,-wedge x y 0 2,wedge x y 0 1],?_⟩
  ext z
  change line _ z = _
  simp [line,orient3,vec2]
  ring

theorem inj (h : DistinctPoints S Y) (hi : i ∈ S) (hj : j ∈ S) (he : Y i = Y j) :
    i = j := by
  by_contra hn
  obtain ⟨x,y,hxy⟩ := h.distinct _ hi _ hj hn
  apply hxy
  rw [he]
  unfold wedge
  ring

theorem geo (h : DistinctPoints S Y) : Geo (points S Y) := by
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu⟩ := h.nz i (List.mem_toFinset.mp hi)
    exact ⟨_,coord u,hu⟩
  intro x hx y hy hne
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨u,v,hn⟩ := h.distinct i (List.mem_toFinset.mp hi) j
    (List.mem_toFinset.mp hj) (fun he => hne (congrArg Y he.symm))
  refine ⟨_,L.sub_mem (L.smul_mem (Y j v) (coord u)) (L.smul_mem (Y j u) (coord v)),?_,?_⟩
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    unfold wedge at hn
    exact fun he => hn (by linarith)
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem few (h : DistinctPoints S Y) (thin : ThinLines S Y) : Few L (points S Y) 4 := by
  intro t ht l hl nl
  by_contra! large
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (ht hx)
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (ht hy)
  have hi' := List.mem_toFinset.mp hi
  have hj' := List.mem_toFinset.mp hj
  have hq := thin i hi' j hj' (fun e => hne (congrArg Y e))
  rw [pop_filter] at hq
  let A := S.filter fun z => decide (orient3 (Y z) (Y i) (Y j) = 0)
  have hsub : t ⊆ A.toFinset.image Y := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (ht hz)
    refine Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp hv,decide_eq_true ?_⟩),rfl⟩
    have hset := Finset.insert_subset (ht hx) (Finset.singleton_subset_iff.mpr (ht hy))
    exact linethird (p:=fun z => orient3 z (Y i) (Y j)) ((geo h).sub hset) (Finset.card_eq_two.mpr ⟨_,_,hne,rfl⟩)
      ⟨hl.1,by simp [hl.2 _ hx,hl.2 _ hy]⟩ nl (hl.2 _ hz)
      ⟨bracket (Y i) (Y j),by simp [orient3,wedge]; constructor <;> ring⟩
  exact large.not_ge ((Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (A.toFinset_card_le.trans hq)))

structure Data (S : List V) (E : List (Quad V)) (Y : V → Pt) (q : Quad V → Four V)
    (role : V → Role) : Prop where
  h : FrameGraph S E Y
  thin : ThinLines S Y
  ord : ∀ e ∈ E, Reorder (convert e) (q e)
  roles : ∀ e ∈ E, (q e).Aligned role

theorem Data.mem (H : Data S E Y q role) (he : e ∈ E) : (q e).InList S := by
  have mem' (i) (hi : (q e).Uses i) : i ∈ S := by
    have hv := H.h.g.vertices _ he
    rcases (H.ord _ he).2 i hi with rfl|rfl|rfl|rfl <;> simp [convert] <;> tauto
  exact ⟨mem' _ (.inl rfl),mem' _ (.inr (.inl rfl)),mem' _ (.inr (.inr (.inl rfl))),
    mem' _ (.inr (.inr (.inr rfl)))⟩

theorem Data.same (H : Data S E Y q role) (he : e ∈ E) (hf : f ∈ E)
    (ha : (q e).a = (q f).a) (hb : (q e).b = (q f).b) : e = f := by
  by_contra ne
  have h1 : attends e (q e).a := (H.ord _ he).2 _ (.inl rfl)
  have h2 : attends e (q e).b := (H.ord _ he).2 _ (.inr (.inl rfl))
  have h3 : attends f (q e).a := ha.symm ▸ ((H.ord _ hf).2 _ (.inl rfl) : attends f (q f).a)
  have h4 : attends f (q e).b := hb.symm ▸ ((H.ord _ hf).2 _ (.inr (.inl rfl)) : attends f (q f).b)
  have hab := (H.ord _ he).1.1
  obtain ⟨_,hv,_,hn⟩ := off_survivor H.h he hf ne h3 (inner_of_attends h3 h4 hab)
  obtain ⟨_,_,hc⟩ := collinear_span H.h.g H.h.col he (inner_of_attends h1 h2 hab) hv
  exact hn (span_orient_zero hc)

theorem Data.family (H : Data S E Y q role) : Family E.toFinset S.toFinset
    (fun e => (q e).a) (fun e => (q e).b) (fun e => (q e).c) :=
  ⟨fun _ he => List.mem_toFinset.mpr (H.mem (List.mem_toFinset.mp he)).1,
   fun _ he => List.mem_toFinset.mpr (H.mem (List.mem_toFinset.mp he)).2.1,
   fun _ he => List.mem_toFinset.mpr (H.mem (List.mem_toFinset.mp he)).2.2.1,
   fun _ he _ hf => H.same (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf)⟩

theorem Data.labels (H : Data S E Y q role) (add : Additive S E q role label) :
    Labels E.toFinset (fun e => (q e).a) (fun e => (q e).b) (fun e => (q e).c) label := by
  refine ⟨?_,?_,?_,fun _ he => add.2 _ (List.mem_toFinset.mp he)⟩
  · intro e he f hf
    have he' := List.mem_toFinset.mp he
    have hf' := List.mem_toFinset.mp hf
    exact add.1 _ (H.mem he').1 _ (H.mem hf').1 (by rw [(H.roles _ he').1]; decide)
      ((H.roles _ he').1.trans (H.roles _ hf').1.symm)
  · intro e he f hf
    have he' := List.mem_toFinset.mp he
    have hf' := List.mem_toFinset.mp hf
    exact add.1 _ (H.mem he').2.1 _ (H.mem hf').2.1 (by rw [(H.roles _ he').2.1]; decide)
      ((H.roles _ he').2.1.trans (H.roles _ hf').2.1.symm)
  intro e he f hf
  have he' := List.mem_toFinset.mp he
  have hf' := List.mem_toFinset.mp hf
  exact add.1 _ (H.mem he').2.2.1 _ (H.mem hf').2.2.1 (by rw [(H.roles _ he').2.2.1]; decide)
    ((H.roles _ he').2.2.1.trans (H.roles _ hf').2.2.1.symm)

theorem promote {I : Type} {G : Finset I} {A : Finset V} {a b c : I → V}
    {t n : ℕ} (P : Patches G a b c t n) (H : Family G A a b c)
    (hy : ∀ i ∈ A, ∀ j ∈ A, Y i = Y j → i = j) :
    ∃ R : Patches G (fun e => Y (a e)) (fun e => Y (b e)) (fun e => Y (c e)) t n,
      R.anchors = P.anchors := by
  have eq (f : I → V) (hf : ∀ e ∈ G, f e ∈ A)
      {x y} (hx : x ∈ P.nodes) (hy' : y ∈ P.nodes) :
      Y (f (P.edge x)) = Y (f (P.edge y)) ↔ f (P.edge x) = f (P.edge y) :=
    ⟨hy _ (hf _ (P.mem _ hx)) _ (hf _ (P.mem _ hy')),congrArg Y⟩
  exact ⟨⟨⟨P.nodes,P.edge,P.mem,
    fun _ hx _ hy' => (eq _ H.va hx hy').trans (P.ra _ hx _ hy'),
    fun _ hx _ hy' => (eq _ H.vb hx hy').trans (P.rb _ hx _ hy'),
    fun _ hx _ hy' => (eq _ H.vc hx hy').trans (P.rc _ hx _ hy')⟩,
    P.anchors,P.k,P.pos,P.nowrap,P.valid⟩,rfl⟩

end CapNoAdd101

