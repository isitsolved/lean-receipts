import CapAnchors101

/-!
# One projective chart with uniformly separated opposite pairs

A common affine map is obtained from two anchors. A reciprocal projection
with a single pole avoids every vertex and bounds a positive-density
subfamily, with a numerical lower bound on both opposite pair gaps.
-/

namespace CapProjection101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101 CapAnchors101

variable {R V I : Type} [Field R]

/-- One scalar fractional-linear map lifted to the full plane. -/
def Change (s : List V) (x y X Y : V → R) :=
  ∃ a b c d h : R, a*d-b*c ≠ 0 ∧ h ≠ 0 ∧
    ∀ v ∈ s, c*x v+d ≠ 0 ∧ X v*(c*x v+d)=a*x v+b ∧ Y v*(c*x v+d)=h*y v

variable {s : List V} {l : List I} {q q' : I → Quad V}
  {x y X Y U W : V → R}

theorem Change.refl (s : List V) (x y : V → R) : Change s x y x y := by
  refine ⟨1,0,0,1,1,?_,?_,?_⟩ <;> grind

theorem Change.neg (s : List V) (x y : V → R) : Change s x y (fun v => -x v) y := by
  refine ⟨-1,0,0,1,1,?_,?_,?_⟩ <;> grind

theorem Change.affine (s : List V) (x y : V → R) (z w : V) (h : x w-x z ≠ 0) :
    Change s x y (CapAnchors101.affine x z w) y := by
  refine ⟨1,-x z,0,x w-x z,x w-x z,by grind,h,?_⟩
  intro v _
  have he : CapAnchors101.affine x z w v*(x w-x z)=x v-x z := Field.div_mul_cancel h
  grind

def poleX (x : V → R) (p : R) (v : V) := 1/(x v-p)
def poleY (x y : V → R) (p : R) (v : V) := y v/(x v-p)

theorem Change.pole (s : List V) (x y : V → R) (p : R) (h : ∀ v ∈ s, x v-p ≠ 0) :
    Change s x y (poleX x p) (poleY x y p) := by
  refine ⟨0,1,1,-p,1,by grind,by grind,?_⟩
  intro v hv
  have hp := h v hv
  have he : poleX x p v*(x v-p)=1 := Field.div_mul_cancel hp
  have hf : poleY x y p v*(x v-p)=y v := Field.div_mul_cancel hp
  grind

private theorem cancel_ne {a b c : R} (hc : c ≠ 0) (he : a*c=b*c) : a=b := by
  have hinv := Field.mul_inv_cancel hc
  have h := congrArg (fun y => y * c⁻¹) he
  grind

private theorem mul_ne {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  exact ha (cancel_ne hb (by grind))

theorem Change.trans (h : Change s x y X Y) (h' : Change s X Y U W) :
    Change s x y U W := by
  obtain ⟨a,b,c,d,k,hD,hk,hv⟩ := h
  obtain ⟨A,B,C,D,K,hD',hK,hw⟩ := h'
  refine ⟨A*a+B*c,A*b+B*d,C*a+D*c,C*b+D*d,K*k,?_,mul_ne hK hk,?_⟩
  · have h := mul_ne hD' hD
    grind
  intro v he
  obtain ⟨h₁,h₂,h₃⟩ := hv v he
  obtain ⟨h₄,h₅,h₆⟩ := hw v he
  have h₇ := mul_ne h₄ h₁
  have hid (e f : R) :
      (e*X v+f)*(c*x v+d)=(e*a+f*c)*x v+(e*b+f*d) := by
    have := congrArg (fun z => e*z) h₂
    grind
  have h₈ := hid C D
  rw [← h₈]
  refine ⟨h₇,?_,?_⟩
  · rw [← hid A B]
    have := congrArg (fun z => z*(c*x v+d)) h₅
    grind
  · have := congrArg (fun z => z*(c*x v+d)) h₆
    have := congrArg (fun z => K*z) h₃
    grind

theorem Change.injective (h : Change s x y X Y)
    {v w : V} (hv : v ∈ s) (hw : w ∈ s) (he : X v=X w) : x v=x w := by
  obtain ⟨a,b,c,d,k,hD,_,hh⟩ := h
  have h₁ := (hh v hv).2.1
  have h₂ := (hh w hw).2.1
  rw [he] at h₁
  have h₃ := congrArg (fun z => z*(c*x w+d)) h₁
  have h₄ := congrArg (fun z => z*(c*x v+d)) h₂
  apply cancel_ne hD
  grind

theorem Change.cap (h : Change s x y X Y) (hc : Cap s x y) : Cap s X Y := by
  obtain ⟨a,b,c,d,k,_,hk,hh⟩ := h
  intro m b'
  let A := (m*a+b'*c)/k
  let B := (m*b+b'*d)/k
  have hA : A*k=m*a+b'*c := Field.div_mul_cancel hk
  have hB : B*k=m*b+b'*d := Field.div_mul_cancel hk
  obtain ⟨l,hl,he⟩ := hc A B
  refine ⟨l,hl,?_⟩
  intro v hv hy
  obtain ⟨_,hx,hy'⟩ := hh v hv
  apply he v hv
  apply cancel_ne hk
  have := congrArg (fun z => z*(c*x v+d)) hy
  have := congrArg (fun z => m*z) hx
  have := congrArg (fun z => z*x v) hA
  grind

theorem Change.graph (h : Change s x y X Y) (m b : R) :
    ∃ M B, ∀ v ∈ s, y v=m*x v+b → Y v=M*X v+B := by
  obtain ⟨a,b',c,d,k,hD,_,hh⟩ := h
  let M := (k*m*d-k*b*c)/(a*d-b'*c)
  let B := (k*b*a-k*m*b')/(a*d-b'*c)
  have hM : M*(a*d-b'*c)=k*m*d-k*b*c := Field.div_mul_cancel hD
  have hB : B*(a*d-b'*c)=k*b*a-k*m*b' := Field.div_mul_cancel hD
  have h₁ : M*a+B*c=k*m := by
    apply cancel_ne hD
    have := congrArg (fun z => z*a) hM
    have := congrArg (fun z => z*c) hB
    grind
  have h₂ : M*b'+B*d=k*b := by
    apply cancel_ne hD
    have := congrArg (fun z => z*b') hM
    have := congrArg (fun z => z*d) hB
    grind
  refine ⟨M,B,?_⟩
  intro v hv hy
  obtain ⟨h₃,h₄,h₅⟩ := hh v hv
  apply cancel_ne h₃
  rw [hy] at h₅
  have := congrArg (fun z => M*z) h₄
  have := congrArg (fun z => z*x v) h₁
  grind

def SameSet (u v : Quad V) : Prop := ∀ z, u.Uses z ↔ v.Uses z

def Equivalent (l : List I) (q q' : I → Quad V) := ∀ e ∈ l, SameSet (q e) (q' e)

structure Data (s : List V) (l : List I) (q : I → Quad V) (x y : V → R) : Prop where
  cap : Cap s x y
  vertices : s.Nodup
  edges : l.Nodup
  members : ∀ e ∈ l, (q e).InList s
  dist : ∀ e ∈ l, (q e).Distinct
  uniq : PairUnique l q
  inj : ∀ e ∈ l, ∀ a b, (q e).Uses a → (q e).Uses b → x a=x b → a=b
  inc : ∀ e ∈ l, ∃ m b, ∀ v, (q e).Uses v → y v=m*x v+b

theorem Data.sub (h : Data s l q x y) {l' : List I} (hl : l'.Sublist l) :
    Data s l' q x y :=
  ⟨h.cap,h.vertices,h.edges.sublist hl,fun e he => h.members e (hl.subset he),
    fun e he => h.dist e (hl.subset he),
    fun e he f hf => h.uniq e (hl.subset he) f (hl.subset hf),
    fun e he => h.inj e (hl.subset he),fun e he => h.inc e (hl.subset he)⟩

theorem Data.mem (h : Data s l q x y) {e : I} (he : e ∈ l) {v : V} (hv : (q e).Uses v) :
    v ∈ s := by
  have hm := h.members e he
  unfold Quad.InList at hm
  unfold Quad.Uses at hv
  grind

theorem Data.image (h : Data s l q x y) (hp : Change s x y X Y) : Data s l q X Y := by
  refine ⟨hp.cap h.cap,h.vertices,h.edges,h.members,h.dist,h.uniq,?_,?_⟩
  · intro e he a b ha hb hx
    exact h.inj e he a b ha hb (hp.injective (h.mem he ha) (h.mem he hb) hx)
  · intro e he
    obtain ⟨m,b,h₁⟩ := h.inc e he
    obtain ⟨M,B,h₂⟩ := hp.graph m b
    exact ⟨M,B,fun v hv => h₂ v (h.mem he hv) (h₁ v hv)⟩

omit [Field R] in
theorem SameSet.trans {a b c : Quad V} (h : SameSet a b) (h' : SameSet b c) : SameSet a c :=
  fun z => Iff.trans (h z) (h' z)

theorem Data.rename (h : Data s l q x y) (hp : Equivalent l q q')
    (hd : ∀ e ∈ l, (q' e).Distinct) : Data s l q' x y := by
  refine ⟨h.cap,h.vertices,h.edges,?_,hd,?_,?_,?_⟩
  · intro e he
    have hm (v : V) (hv : (q' e).Uses v) : v ∈ s := h.mem he ((hp e he v).mpr hv)
    exact ⟨hm _ (.inl rfl),hm _ (.inr (.inl rfl)),hm _ (.inr (.inr (.inl rfl))),
      hm _ (.inr (.inr (.inr rfl)))⟩
  · intro e he f hf a b hne ha hb ha' hb'
    exact h.uniq e he f hf a b hne ((hp e he a).mpr ha) ((hp e he b).mpr hb)
      ((hp f hf a).mpr ha') ((hp f hf b).mpr hb')
  · intro e he a b ha hb
    exact h.inj e he a b ((hp e he a).mpr ha) ((hp e he b).mpr hb)
  · intro e he
    obtain ⟨m,b,h'⟩ := h.inc e he
    exact ⟨m,b,fun v hv => h' v ((hp e he v).mpr hv)⟩

theorem Data.simple (h : Data s l q x y) {A B : I → V}
    (ha : ∀ e ∈ l, (q e).Uses (A e)) (hb : ∀ e ∈ l, (q e).Uses (B e))
    (hne : ∀ e ∈ l, A e ≠ B e) : Simple s l A B := by
  refine ⟨h.edges,fun e he => ⟨h.mem he (ha e he),h.mem he (hb e he)⟩,?_⟩
  intro e he f hf hA hB
  exact h.uniq e he f hf _ _ (hne e he) (ha e he) (hb e he) (hA.symm ▸ ha f hf)
    (hB.symm ▸ hb f hf)

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

def Orient (x : V → R) (u : Quad V) := Oriented x u.a u.b u.c u.d

def Sorted (x : V → R) (u : Quad V) := x u.a < x u.b ∧ x u.b < x u.c ∧ x u.c < x u.d

theorem Orient.distinct {u : Quad V} (h : Orient x u) : u.Distinct := by
  unfold Orient Oriented at h
  unfold Quad.Distinct
  grind

theorem Sorted.orient {u : Quad V} (h : Sorted x u) :
    ∃ v, SameSet u v ∧ (Orient x v ∨ Orient (fun z => -x z) v) := by
  unfold Sorted at h
  by_cases h₁ : x u.c-x u.a ≤ x u.d-x u.b
  · by_cases h₂ : x u.b-x u.a ≤ x u.c-x u.b
    · exact ⟨u,fun _ => Iff.rfl,.inl ⟨h.1,h₂,.inl h₁⟩⟩
    · refine ⟨⟨u.c,u.b,u.a,u.d⟩,?_,.inr ?_⟩
      · intro v; unfold Quad.Uses; simp only; grind
      · unfold Orient Oriented; simp only; grind
  · by_cases h₂ : x u.c-x u.b ≤ x u.d-x u.c
    · refine ⟨⟨u.b,u.c,u.d,u.a⟩,?_,.inl ?_⟩
      · intro v; unfold Quad.Uses; simp only; grind
      · unfold Orient Oriented; simp only; grind
    · refine ⟨⟨u.d,u.c,u.b,u.a⟩,?_,.inr ?_⟩
      · intro v; unfold Quad.Uses; simp only; grind
      · unfold Orient Oriented; simp only; grind

private theorem pair_ordered {a b c d : V} (hab : x a < x b) (hcd : x c < x d)
    (hac : x a < x c) (hbc : x b ≠ x c) (hbd : x b ≠ x d) :
    ∃ u, SameSet ⟨a,b,c,d⟩ u ∧ Sorted x u := by
  by_cases h : x b < x c
  · exact ⟨⟨a,b,c,d⟩,fun _ => Iff.rfl,hab,h,hcd⟩
  · by_cases h' : x b < x d
    · refine ⟨⟨a,c,b,d⟩,?_,hac,by simp only; grind,h'⟩
      intro v; unfold Quad.Uses; simp only; grind
    · refine ⟨⟨a,c,d,b⟩,?_,hac,hcd,by simp only; grind⟩
      intro v; unfold Quad.Uses; simp only; grind

private theorem merge_pairs {u : Quad V} (h : u.Distinct)
    (hi : ∀ a b, u.Uses a → u.Uses b → x a=x b → a=b)
    (ha : x u.a < x u.b) (hb : x u.c < x u.d) :
    ∃ w, SameSet u w ∧ Sorted x w := by
  have h₁ : x u.a ≠ x u.c :=
    fun h' => h.2.1 (hi _ _ (.inl rfl) (.inr (.inr (.inl rfl))) h')
  have h₂ : x u.a ≠ x u.d :=
    fun h' => h.2.2.1 (hi _ _ (.inl rfl) (.inr (.inr (.inr rfl))) h')
  have h₃ : x u.b ≠ x u.c :=
    fun h' => h.2.2.2.1 (hi _ _ (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) h')
  have h₄ : x u.b ≠ x u.d :=
    fun h' => h.2.2.2.2.1 (hi _ _ (.inr (.inl rfl)) (.inr (.inr (.inr rfl))) h')
  by_cases h₅ : x u.a < x u.c
  · exact pair_ordered ha hb h₅ h₃ h₄
  · obtain ⟨w,hw,hs⟩ := pair_ordered hb ha (by grind) (by grind) (by grind)
    refine ⟨w,SameSet.trans ?_ hw,hs⟩
    intro v; unfold Quad.Uses; simp only; grind

theorem sort_four (u : Quad V) (h : u.Distinct)
    (hi : ∀ a b, u.Uses a → u.Uses b → x a=x b → a=b) :
    ∃ w, SameSet u w ∧ Sorted x w := by
  have h₁ : x u.a ≠ x u.b :=
    fun h' => h.1 (hi _ _ (.inl rfl) (.inr (.inl rfl)) h')
  have h₂ : x u.c ≠ x u.d :=
    fun h' => h.2.2.2.2.2 (hi _ _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl))) h')
  have go (v : Quad V) (h' : SameSet u v) (hd : v.Distinct)
      (ha : x v.a < x v.b) (hb : x v.c < x v.d) :
      ∃ w, SameSet u w ∧ Sorted x w := by
    obtain ⟨w,hw,hs⟩ := merge_pairs hd
      (fun a b hv hw => hi a b ((h' a).mpr hv) ((h' b).mpr hw)) ha hb
    exact ⟨w,h'.trans hw,hs⟩
  unfold Quad.Distinct at h
  by_cases ha : x u.a < x u.b <;> by_cases hb : x u.c < x u.d
  · exact go u (fun _ => Iff.rfl) h ha hb
  · apply go ⟨u.a,u.b,u.d,u.c⟩
    · intro v; unfold Quad.Uses; simp only; grind
    · unfold Quad.Distinct; simp only; grind
    · exact ha
    · simp only; grind
  · apply go ⟨u.b,u.a,u.c,u.d⟩
    · intro v; unfold Quad.Uses; simp only; grind
    · unfold Quad.Distinct; simp only; grind
    · simp only; grind
    · exact hb
  · apply go ⟨u.b,u.a,u.d,u.c⟩
    · intro v; unfold Quad.Uses; simp only; grind
    · unfold Quad.Distinct; simp only; grind
    · simp only; grind
    · simp only; grind

theorem oriented_subfamily (h : Data s l q x y) :
    ∃ (X : V → R) (l' : List I) (q' : I → Quad V),
      Change s x y X y ∧ l'.Sublist l ∧ cnt R l.length ≤ 2*cnt R l'.length ∧
      Data s l' q' X y ∧ Equivalent l' q q' ∧ ∀ e ∈ l', Orient X (q' e) := by
  classical
  have aux (e : I) (he : e ∈ l) :
      ∃ v, SameSet (q e) v ∧ (Orient x v ∨ Orient (fun z => -x z) v) := by
    obtain ⟨u,hu,hu'⟩ := sort_four (q e) (h.dist e he) (h.inj e he)
    obtain ⟨v,hv,hv'⟩ := hu'.orient
    exact ⟨v,hu.trans hv,hv'⟩
  let Q := fun e => if he : e ∈ l then Classical.choose (aux e he) else q e
  have heq (e : I) (he : e ∈ l) :
      SameSet (q e) (Q e) ∧ (Orient x (Q e) ∨ Orient (fun z => -x z) (Q e)) := by
    simp only [Q,dif_pos he]
    exact Classical.choose_spec (aux e he)
  let P := fun e => Orient x (Q e)
  have hh := tally_parts (R := R) l P
  rw [tally_cnt,tally_cnt] at hh
  have h₁ (L : List I) (hs : L.Sublist l) : Equivalent L q Q :=
    fun e he => (heq e (hs.subset he)).1
  by_cases hp : cnt R l.length ≤ 2*cnt R (choose l P).length
  · have hs := sub_choose l P
    have ho (e : I) (he : e ∈ choose l P) : Orient x (Q e) := ((mem_choose _ _).mp he).2
    exact ⟨x,_,Q,Change.refl _ _ _,hs,hp,(h.sub hs).rename (h₁ _ hs)
      (fun e he => (ho e he).distinct),h₁ _ hs,ho⟩
  · let L := choose l (fun e => ¬P e)
    have hs : L.Sublist l := sub_choose _ _
    have ho (e : I) (he : e ∈ L) : Orient (fun v => -x v) (Q e) :=
      (heq e (hs.subset he)).2.resolve_left ((mem_choose _ _).mp he).2
    have hC := Change.neg s x y
    exact ⟨_,L,Q,hC,hs,by unfold L; grind,((h.sub hs).image hC).rename (h₁ _ hs)
      (fun e he => (ho e he).distinct),h₁ _ hs,ho⟩

theorem common_affine (h : Data s l q x y) {k : R} (hk : 0 < k)
    (hs : 0 < s.length) (hd : 8*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length) :
    ∃ (X : V → R) (l' : List I) (w : I → Quad V),
      Change s x y X y ∧ l'.Sublist l ∧
      k*k*k*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length ∧
      Data s l' w X y ∧ Equivalent l' q w ∧
      ∀ e ∈ l', Opposites X (w e).a (w e).b (w e).c (w e).d := by
  obtain ⟨U,L,w,hU,hL,hM,h',heq,ho⟩ := oriented_subfamily h
  have ha (e : I) (_ : e ∈ L) : (w e).Uses (w e).a := .inl rfl
  have hb (e : I) (_ : e ∈ L) : (w e).Uses (w e).b := .inr (.inl rfl)
  have hc (e : I) (_ : e ∈ L) : (w e).Uses (w e).c := .inr (.inr (.inl rfl))
  have h₁ := h'.simple ha hb (fun e he => (h'.dist e he).1)
  have h₂ := h'.simple hb hc (fun e he => (h'.dist e he).2.2.2.1)
  have h₃ := h'.simple ha hc (fun e he => (h'.dist e he).2.1)
  obtain ⟨z,v,hz,l',hl',hd',he⟩ :=
    anchors h₁ h₂ h₃ hk hs (by grind) (x := U) (D := fun e => (w e).d) ho
  have hC := Change.affine s U y z v (by grind)
  exact ⟨_,l',w,hU.trans hC,hl'.trans hL,hd',(h'.sub hl').image hC,
    fun e hm => heq e (hl'.subset hm),
    fun e hm => affine_opposites (ho e (hl'.subset hm)) (he e hm)⟩

/-- A finite averaging lemma over a list of predicates. -/
theorem frequent (l : List I) (P : V → I → Prop)
    (hs : 0 < s.length) (h : ∀ e ∈ l, ∃ v ∈ s, P v e) :
    ∃ v ∈ s, cnt R l.length ≤ cnt R s.length*tally R l (P v) := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos hs
  obtain ⟨v,hv,_,hmax⟩ := last_of_list s (fun z => tally R l (P z)) (fun _ => True)
    ⟨z,hz,True.intro⟩
  have h₁ := mass_le s (f := fun z => tally R l (P z)) (g := fun _ => tally R l (P v))
    (fun i hi => hmax i hi True.intro)
  rw [mass_const] at h₁
  unfold tally at h₁
  rw [swap_mass] at h₁
  refine ⟨v,hv,?_⟩
  have h₂ : cnt R l.length ≤ mass l (fun e => tally R s (fun z => P z e)) := by
    have ha : cnt R l.length=mass l (fun _ => (1:R)) := by rw [mass_const]; grind
    rw [ha]
    apply mass_le
    intro e he
    obtain ⟨z,hz,hp⟩ := h e he
    rw [tally_cnt]
    have hm : z ∈ choose s (fun v => P v e) := (mem_choose _ _).mpr ⟨hz,hp⟩
    have ht := cnt_mono (R := R) (List.length_pos_of_mem hm)
    rw [cnt_succ,cnt_zero] at ht
    grind
  exact Std.IsPreorder.le_trans _ _ _ h₂ h₁

def Away (p x : R) := 1 ≤ x-p ∨ 1 ≤ p-x

structure Poles (s : List V) (x : V → R) (ps : List R) : Prop where
  size : ps.length=5
  nodup : ps.Nodup
  bounded : ∀ p ∈ ps, Box 7 p
  avoids : ∀ p ∈ ps, ∀ v ∈ s, x v-p ≠ 0
  only : ∀ a p r, p ∈ ps → r ∈ ps → ¬Away p a → ¬Away r a → p=r

private theorem avoid_list (s : List R) {a b : R} (h : a < b) :
    ∃ t, a < t ∧ t < b ∧ t ∉ s := by
  induction s generalizing b with
  | nil =>
    let t := (a+b)/2
    have hid : t*2=a+b := Field.div_mul_cancel (by grind)
    exact ⟨t,by grind,by grind,by simp⟩
  | cons x s ih =>
    by_cases hx : a < x ∧ x < b
    · obtain ⟨t,ha,hb,hn⟩ := ih hx.1
      exact ⟨t,ha,by grind,by simp; grind⟩
    · obtain ⟨t,ha,hb,hn⟩ := ih h
      exact ⟨t,ha,hb,by simp; grind⟩


theorem poles_exist (s : List V) (x : V → R) : ∃ ps, Poles s x ps := by
  obtain ⟨a,ha,hA,ha'⟩ := avoid_list (s.map x) (by grind : (-7:R) < -6)
  obtain ⟨b,hb,hB,hb'⟩ := avoid_list (s.map x) (by grind : (-4:R) < -3)
  obtain ⟨c,hc,hC,hc'⟩ := avoid_list (s.map x) (by grind : (-1:R) < 0)
  obtain ⟨d,hd,hD,hd'⟩ := avoid_list (s.map x) (by grind : (2:R) < 3)
  obtain ⟨e,he,hE,he'⟩ := avoid_list (s.map x) (by grind : (5:R) < 6)
  refine ⟨[a,b,c,d,e],rfl,?_,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  · intro p hp
    unfold Box
    simp only [List.mem_cons,List.not_mem_nil] at hp
    grind
  · intro p hp v hv hzero
    have hmem : p ∈ s.map x := List.mem_map.mpr ⟨v,hv,by grind⟩
    simp only [List.mem_cons,List.not_mem_nil] at hp
    grind
  · intro y p r hp hr hy hy'
    simp only [List.mem_cons,List.not_mem_nil] at hp hr
    unfold Away at hy hy'
    grind

def Safe (p : R) (x : V → R) (u : Quad V) :=
  Away p (x u.a) ∧ Away p (x u.b) ∧ Away p (x u.c) ∧ Away p (x u.d)

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Poles.safe {ps : List R} (h : Poles s x ps) (u : Quad V) :
    ∃ p ∈ ps, Safe p x u := by
  have aux (a : R) : ∃ q, ∀ p ∈ ps, ¬Away p a → p=q := by
    by_cases hs : ∃ p ∈ ps, ¬Away p a
    · obtain ⟨q,hq,hh⟩ := hs
      exact ⟨q,fun p hp hn => h.only a p q hp hq hn hh⟩
    · exact ⟨0,fun p hp hn => False.elim (hs ⟨p,hp,hn⟩)⟩
  obtain ⟨a,ha⟩ := aux (x u.a)
  obtain ⟨b,hb⟩ := aux (x u.b)
  obtain ⟨c,hc⟩ := aux (x u.c)
  obtain ⟨d,hd⟩ := aux (x u.d)
  apply Classical.byContradiction
  intro hn
  have hs : ps ⊆ [a,b,c,d] := by
    intro p hp
    have hh : ¬Safe p x u := fun h' => hn ⟨p,hp,h'⟩
    unfold Safe at hh
    simp only [List.mem_cons,List.not_mem_nil]
    have := ha p hp
    have := hb p hp
    have := hc p hp
    have := hd p hp
    grind
  have hi := h.nodup.length_le_of_subset hs
  have he := h.size
  simp only [List.length_cons,List.length_nil] at hi
  omega

theorem box_mul {a b r t : R} (h : Box r a) (h' : Box t b) : Box (r*t) (a*b) := by
  unfold Box at *
  have h₁ := OrderedRing.mul_nonneg (by grind : 0 ≤ r-a) (by grind : 0 ≤ t+b)
  have h₂ := OrderedRing.mul_nonneg (by grind : 0 ≤ r+a) (by grind : 0 ≤ t-b)
  have h₃ := OrderedRing.mul_nonneg (by grind : 0 ≤ r+a) (by grind : 0 ≤ t+b)
  have h₄ := OrderedRing.mul_nonneg (by grind : 0 ≤ r-a) (by grind : 0 ≤ t-b)
  grind

theorem unbox {a b r : R} (h : Box r (a*b)) (hb : 1 ≤ b ∨ 1 ≤ -b) : Box r a := by
  unfold Box at *
  by_cases hp : 0 ≤ a
  · rcases hb with ht|ht <;> have := OrderedRing.mul_le_mul_of_nonneg_left ht hp <;> grind
  · have h₁ : 0 ≤ -a := by grind
    rcases hb with ht|ht <;> have := OrderedRing.mul_le_mul_of_nonneg_left ht h₁ <;> grind

theorem pole_bound {p : R} {v : V} (he : Away p (x v)) : Box 1 (poleX x p v) := by
  unfold Away at he
  have hp : x v-p ≠ 0 := by grind
  have hid : poleX x p v * (x v-p)=1 := Field.div_mul_cancel hp
  apply unbox (b := x v-p)
  · rw [hid]; unfold Box; grind
  · grind

def Far (a b : R) := ¬Box 1 (256*(a-b))

theorem pole_gap {p : R} {a b : V} (hp : Box 7 p) (ha : Box 4 (x a))
    (hd : 1 ≤ x b-x a ∨ 1 ≤ x a-x b) (he : Away p (x a)) (hf : Away p (x b)) :
    Far (poleX x p a) (poleX x p b) := by
  unfold Away at he hf
  have h₁ : poleX x p a*(x a-p)=1 := Field.div_mul_cancel (by grind)
  have h₂ : poleX x p b*(x b-p)=1 := Field.div_mul_cancel (by grind)
  have hx : Box 11 (x a-p) := by unfold Box at *; grind
  intro h
  have h₃ := box_mul h hx
  have h₄ : Box 11 (256*poleX x p b*(x b-x a)) := by
    unfold Box at h₃ ⊢
    grind
  have h₅ := unbox h₄ (by grind)
  have h₆ := box_mul h₅ hx
  unfold Box at h₃ h₆
  grind

structure Bounded (x : V → R) (u : Quad V) : Prop where
  a : Box 1 (x u.a)
  b : Box 1 (x u.b)
  c : Box 1 (x u.c)
  d : Box 1 (x u.d)
  ac : Far (x u.a) (x u.c)
  bd : Far (x u.b) (x u.d)

theorem Bounded.of_pole {p : R} {u : Quad V} (hp : Box 7 p) (hs : Safe p x u)
    (ho : Opposites x u.a u.b u.c u.d) : Bounded (poleX x p) u := by
  obtain ⟨ha,hb,hc,hd⟩ := hs
  exact ⟨pole_bound ha,pole_bound hb,pole_bound hc,pole_bound hd,
    pole_gap hp ho.1 (.inl ho.2.2.1) ha hc,pole_gap hp ho.2.1 ho.2.2.2 hb hd⟩

/-- One bounded projective chart on a quantitative subfamily. All original
vertices avoid the pole. No regularity of scalar spacings is assumed. -/
theorem common_projection (h : Data s l q x y) {k : R} (hk : 0 < k)
    (hs : 0 < s.length) (hd : 8*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length) :
    ∃ (X Y : V → R) (l' : List I) (w : I → Quad V),
      Change s x y X Y ∧ l'.Sublist l ∧
      k*k*k*(cnt R s.length*cnt R s.length) ≤ 5*cnt R l'.length ∧
      Data s l' w X Y ∧ Equivalent l' q w ∧ ∀ e ∈ l', Bounded X (w e) := by
  obtain ⟨U,L,w,hU,hL,hM,h',heq,ho⟩ := common_affine h hk hs hd
  obtain ⟨ps,hp⟩ := poles_exist s U
  let P := fun p e => Safe p U (w e)
  obtain ⟨p,hp',hcnt⟩ := frequent (R := R) (s := ps) L P
    (by rw [hp.size]; omega) (fun e _ => hp.safe (w e))
  rw [hp.size,tally_cnt] at hcnt
  have hfive : cnt R 5=5 := by
    rw [cnt_succ,cnt_succ,cnt_succ,cnt_succ,cnt_succ,cnt_zero]
    grind
  rw [hfive] at hcnt
  have hsub := sub_choose L (P p)
  have hC := Change.pole s U y p (hp.avoids _ hp')
  refine ⟨_,_,_,w,hU.trans hC,hsub.trans hL,by grind,(h'.sub hsub).image hC,
    fun e he => heq e (hsub.subset he),?_⟩
  intro e he
  exact Bounded.of_pole (hp.bounded p hp') ((mem_choose _ _).mp he).2 (ho e (hsub.subset he))

end CapProjection101

#print axioms CapProjection101.Change.trans
#print axioms CapProjection101.Change.injective
#print axioms CapProjection101.Change.cap
#print axioms CapProjection101.Change.graph
#print axioms CapProjection101.Data.image
#print axioms CapProjection101.sort_four
#print axioms CapProjection101.oriented_subfamily
#print axioms CapProjection101.common_affine
#print axioms CapProjection101.frequent
#print axioms CapProjection101.poles_exist
#print axioms CapProjection101.Poles.safe
#print axioms CapProjection101.pole_gap
#print axioms CapProjection101.common_projection
