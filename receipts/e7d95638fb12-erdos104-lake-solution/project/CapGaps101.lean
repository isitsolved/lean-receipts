import CapProjection101

/-!
# From bounded opposite pairs to a common all-gap chart

The first obstruction uniform_wide is applied with one vertex as center,
selected by a rank pivot from many close pairs. Vertex roles can be kept
in their original order throughout the final selection.
-/

namespace CapGaps101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101

variable {R V I : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {s : List V} {l : List I} {q : I → Quad V} {x y : V → R}
  {κ ε H c k : R} {n : Nat}

def Sparse (R : Type) [Field R] [LE R] [LT R] (V I : Type)
    (n : Nat) (c δ : R) : Prop :=
  ∀ (L : List V) (marks : List I), n ≤ L.length →
    ∀ (x y : V → R) (z H : R) (w : I → Quad V),
    Cap L x y → 0 < H →
    (∀ e ∈ marks, Wide L x y z H (H*c) (w e).a (w e).b (w e).c (w e).d) →
    PairUnique marks w → marks.Nodup → L.Nodup →
    cnt R marks.length < δ*(cnt R L.length*cnt R L.length)

def Separation (ε : R) (x : V → R) (u : Quad V) :=
  (∀ v, u.Uses v → Box 1 (x v)) ∧
  ∀ v w, u.Uses v → u.Uses w → v ≠ w → ¬Box ε (x v-x w)

private theorem far_from {a b z : R} (h : Far a b) (hz : Box ε (a-z))
    (hε : ε ≤ H) (hH : 1024*H=1) : b-z ≤ -H ∨ H ≤ b-z := by
  unfold Far Box at *
  grind

private theorem at_pivot {a b z : R} (hne : Box ε (a-b))
    (hz : (a ≤ z ∧ z ≤ b) ∨ (b ≤ z ∧ z ≤ a)) :
    Box ε (a-z) ∧ Box ε (b-z) := by
  unfold Box at *
  grind

/-- The order may depend on the record. No common endpoint orientation
or projected-coordinate injectivity between unrelated edges is required. -/
theorem unordered_pivot (h : Data s l q x y) (hk : 0 < κ)
    (hs : 0 < s.length) (hd : 2*κ*(cnt R s.length*cnt R s.length) ≤ cnt R l.length) :
    ∃ z ∈ s, ∃ l' : List I, l'.Sublist l ∧
      κ*κ*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length ∧
      ∀ e ∈ l', Between x (q e).a (q e).b z ∨ Between x (q e).b (q e).a z := by
  classical
  let P := fun e => x (q e).a ≤ x (q e).b
  let A := fun e => if P e then (q e).a else (q e).b
  let B := fun e => if P e then (q e).b else (q e).a
  have ha (e : I) (_ : e ∈ l) : (q e).Uses (A e) := by unfold A Quad.Uses; split <;> grind
  have hb (e : I) (_ : e ∈ l) : (q e).Uses (B e) := by unfold B Quad.Uses; split <;> grind
  have hd' (e : I) (he : e ∈ l) : A e ≠ B e := by
    have := (h.dist e he).1
    unfold A B
    split <;> grind
  have hle (e : I) (_ : e ∈ l) : x (A e) ≤ x (B e) := by
    unfold A B P
    split <;> grind
  obtain ⟨z,hz,l',hl',hh,hv⟩ := pivot (h.simple ha hb hd') hk hs hd hle
  refine ⟨z,hz,l',hl',hh,?_⟩
  intro e he
  have ht := hv e he
  unfold A B at ht
  split at ht <;> grind

theorem close_pair (h : Data s l q x y) (hk : 0 < κ) (hs : 0 < s.length)
    (hn : n ≤ s.length) (hu : Sparse R V I n c (κ*κ))
    (hε : ε ≤ H) (hH : 1024*H=1) (hc : ε ≤ H*c)
    (hfar : ∀ e ∈ l, Far (x (q e).a) (x (q e).c) ∧ Far (x (q e).b) (x (q e).d)) :
    tally R l (fun e => Box ε (x (q e).a-x (q e).b)) <
      2*κ*(cnt R s.length*cnt R s.length) := by
  let P := fun e => Box ε (x (q e).a-x (q e).b)
  apply Classical.byContradiction
  intro hno
  change ¬tally R l P < _ at hno
  rw [tally_cnt] at hno
  have hs' := sub_choose l P
  obtain ⟨z,hz,l',hl',hh,hv⟩ := unordered_pivot (h.sub hs') hk hs (by grind)
  have hl := hl'.trans hs'
  have hd := h.sub hl
  have hwide (e : I) (he : e ∈ l') :
      Wide s x y (x z) H (H*c) (q e).a (q e).b (q e).c (q e).d := by
    have hp : Box ε (x (q e).a-x (q e).b) := ((mem_choose l P).mp (hl'.subset he)).2
    have ht := hv e he
    unfold Between at ht
    obtain ⟨ha,hb⟩ := at_pivot hp ht
    obtain ⟨h₁,h₂⟩ := hfar e (hl.subset he)
    obtain ⟨hA,hB,hC,hD⟩ := hd.members e he
    obtain ⟨m,b,hi⟩ := hd.inc e he
    refine ⟨hA,hB,hC,hD,by unfold Box at *; grind,by unfold Box at *; grind,
      far_from h₁ ha hε hH,far_from h₂ hb hε hH,?_,?_,m,b,hi _ (.inl rfl),
      hi _ (.inr (.inl rfl)),hi _ (.inr (.inr (.inl rfl))),
      hi _ (.inr (.inr (.inr rfl)))⟩
    · intro hf
      exact (hd.dist e he).1 (hd.inj e he _ _ (.inl rfl) (.inr (.inl rfl)) hf)
    · intro hf
      exact (hd.dist e he).2.2.2.2.2 (hd.inj e he _ _
        (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl))) hf)
  have he := hu s l' hn x y (x z) H q h.cap (by grind) hwide hd.uniq hd.edges hd.vertices
  grind

theorem Far.symm {a b : R} (h : Far a b) : Far b a := by
  unfold Far Box at *
  grind

theorem Far.not_box {a b : R} (h : Far a b) (hε : 1024*ε ≤ 1) : ¬Box ε (a-b) := by
  unfold Far Box at *
  grind

private theorem good_four {u : Quad V} (h : Bounded x u) (hε : 1024*ε ≤ 1)
    (hab : ¬ Box ε (x u.a-x u.b)) (had : ¬ Box ε (x u.a-x u.d))
    (hcb : ¬ Box ε (x u.c-x u.b)) (hcd : ¬ Box ε (x u.c-x u.d)) :
    Separation ε x u := by
  have ha := h.a
  have hb := h.b
  have hc := h.c
  have hd := h.d
  have hac := Far.not_box h.ac hε
  have hbd := Far.not_box h.bd hε
  constructor
  · intro v hv
    rcases hv with rfl|rfl|rfl|rfl <;> assumption
  · intro v w hv hw hne
    unfold Box at *
    rcases hv with rfl|rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl|rfl <;> grind

theorem most_separated (h : Data s l q x y) (hk : 0 < κ) (hs : 0 < s.length)
    (hn : n ≤ s.length) (hu : Sparse R V I n c (κ*κ))
    (hε : ε ≤ H) (hH : 1024*H=1) (hc : ε ≤ H*c)
    (hfar : ∀ e ∈ l, Bounded x (q e)) :
    cnt R l.length ≤ tally R l (fun e => Separation ε x (q e))+
      8*κ*(cnt R s.length*cnt R s.length) := by
  let N := cnt R s.length
  let S := fun e => Separation ε x (q e)
  let P0 := fun e => Box ε (x (q e).a-x (q e).b)
  have h0 : tally R l P0 < 2*κ*(N*N) := by
    let Q := fun e => (⟨(q e).a,(q e).b,(q e).c,(q e).d⟩ : Quad V)
    have he : Equivalent l q Q := by
      intro e _ v
      unfold Q Quad.Uses
      simp only
    have hd (e : I) (hl : e ∈ l) : (Q e).Distinct := by
      have hh := h.dist e hl
      unfold Quad.Distinct at *
      simp only [Q]
      grind
    exact close_pair (h.rename he hd) hk hs hn hu hε hH hc
      (fun e hl => ⟨(hfar e hl).ac,(hfar e hl).bd⟩)
  let P1 := fun e => Box ε (x (q e).a-x (q e).d)
  have h1 : tally R l P1 < 2*κ*(N*N) := by
    let Q := fun e => (⟨(q e).a,(q e).d,(q e).c,(q e).b⟩ : Quad V)
    have he : Equivalent l q Q := by
      intro e _ v
      unfold Q Quad.Uses
      simp only
      grind
    have hd (e : I) (hl : e ∈ l) : (Q e).Distinct := by
      have hh := h.dist e hl
      unfold Quad.Distinct at *
      simp only [Q]
      grind
    exact close_pair (h.rename he hd) hk hs hn hu hε hH hc
      (fun e hl => ⟨(hfar e hl).ac,Far.symm (hfar e hl).bd⟩)
  let P2 := fun e => Box ε (x (q e).c-x (q e).b)
  have h2 : tally R l P2 < 2*κ*(N*N) := by
    let Q := fun e => (⟨(q e).c,(q e).b,(q e).a,(q e).d⟩ : Quad V)
    have he : Equivalent l q Q := by
      intro e _ v
      unfold Q Quad.Uses
      simp only
      grind
    have hd (e : I) (hl : e ∈ l) : (Q e).Distinct := by
      have hh := h.dist e hl
      unfold Quad.Distinct at *
      simp only [Q]
      grind
    exact close_pair (h.rename he hd) hk hs hn hu hε hH hc
      (fun e hl => ⟨Far.symm (hfar e hl).ac,(hfar e hl).bd⟩)
  let P3 := fun e => Box ε (x (q e).c-x (q e).d)
  have h3 : tally R l P3 < 2*κ*(N*N) := by
    let Q := fun e => (⟨(q e).c,(q e).d,(q e).a,(q e).b⟩ : Quad V)
    have he : Equivalent l q Q := by
      intro e _ v
      unfold Q Quad.Uses
      simp only
      grind
    have hd (e : I) (hl : e ∈ l) : (Q e).Distinct := by
      have hh := h.dist e hl
      unfold Quad.Distinct at *
      simp only [Q]
      grind
    exact close_pair (h.rename he hd) hk hs hn hu hε hH hc
      (fun e hl => ⟨Far.symm (hfar e hl).ac,Far.symm (hfar e hl).bd⟩)
  have h₁ := tally_union (R := R) l (A := P0) (B := P1) (D := fun e => P0 e ∨ P1 e)
    (fun _ _ h => h)
  have h₂ := tally_union (R := R) l (A := P2) (B := P3) (D := fun e => P2 e ∨ P3 e)
    (fun _ _ h => h)
  have h₃ := tally_union (R := R) l (A := fun e => P0 e ∨ P1 e) (B := fun e => P2 e ∨ P3 e)
    (D := fun e => ¬S e) (by
      intro e he hno
      apply Classical.byContradiction
      intro hp
      exact hno (good_four (hfar e he) (by grind)
        (fun h => hp (.inl (.inl h))) (fun h => hp (.inl (.inr h)))
        (fun h => hp (.inr (.inl h))) (fun h => hp (.inr (.inr h)))))
  have h₄ := tally_parts (R := R) l S
  change cnt R l.length ≤ tally R l S + 8*κ*(N*N)
  grind

theorem fixed_gap (h : Data s l q x y) (hk : 0 < k) (hs : 0 < s.length)
    (hd : 8*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length)
    (hκ : 0 < κ) (hkκ : 50*κ=k*k*k)
    (hn : n ≤ s.length) (hu : Sparse R V I n c (κ*κ))
    (hε : ε ≤ H) (hH : 1024*H=1) (hc : ε ≤ H*c) :
    ∃ (X Y : V → R) (l' : List I), Change s x y X Y ∧ l'.Sublist l ∧
      κ*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length ∧
      Data s l' q X Y ∧ ∀ e ∈ l', Separation ε X (q e) := by
  obtain ⟨X,Y,L,w,hC,hL,hM,h',heq,ho⟩ := common_projection h hk hs hd
  have hh := most_separated h' hκ hs hn hu hε hH hc ho
  let P := fun e => Separation ε X (w e)
  let l' := choose L P
  have hsub : l'.Sublist L := sub_choose _ _
  have he : κ*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length := by
    rw [tally_cnt] at hh
    rw [← hkκ] at hM
    have h₁ := OrderedRing.mul_nonneg (by grind : 0 ≤ κ) (sq_nonneg (cnt R s.length))
    unfold l' P
    grind
  refine ⟨X,Y,l',hC,hsub.trans hL,he,(h.image hC).sub (hsub.trans hL),?_⟩
  intro e he
  have hv : Separation ε X (w e) := ((mem_choose L P).mp he).2
  have he' := heq e (hsub.subset he)
  exact ⟨fun v hv' => hv.1 v ((he' v).mp hv'),
    fun v u hv' hu' => hv.2 v u ((he' v).mp hv') ((he' u).mp hu')⟩

/-- No auxiliary split, bins, chambers or projection parameters as inputs:
one chart on the entire original vertex set, uniform constants independent
of all coordinates, and a dense sublist of the original records with their
original endpoint names and pairwise gaps across all four slots. -/
theorem uniform_gap (hn : PositiveRoots R) (ha : Accumulates R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (m : Nat) (κ ε : R), 16 ≤ m ∧ 0 < κ ∧ 0 < ε ∧ 25600*κ=δ*δ*δ ∧
      ∀ (s : List V) (l : List I) (q : I → Quad V) (x y : V → R),
        Data s l q x y → m ≤ s.length →
        δ*(cnt R s.length*cnt R s.length) ≤ cnt R l.length →
        ∃ (X Y : V → R) (l' : List I), Change s x y X Y ∧ l'.Sublist l ∧
          κ*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length ∧
          Data s l' q X Y ∧ ∀ e ∈ l', Separation ε X (q e) := by
  let k := δ/8
  let κ := k*k*k/50
  let H := (1:R)/1024
  have hk : k*8=δ := Field.div_mul_cancel (by grind)
  have hκ : κ*50=k*k*k := Field.div_mul_cancel (by grind)
  have hH : H*1024=1 := Field.div_mul_cancel (by grind)
  have hp : 0 < k := by grind
  have h₁ := OrderedRing.mul_pos (OrderedRing.mul_pos hp hp) hp
  have hp' : 0 < κ := by grind
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : k ≤ 1) (by grind : 0 ≤ k)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : k*k ≤ 1) (by grind : 0 ≤ k)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : κ ≤ 1) (by grind : 0 ≤ κ)
  obtain ⟨m,c,hm,hc,hu⟩ := uniform_wide (V := V) (I := I) hn ha
    (OrderedRing.mul_pos hp' hp') (by grind)
  have hsmall : ∃ ε, 0 < ε ∧ ε ≤ H ∧ ε ≤ H*c := by
    have h₅ := OrderedRing.mul_pos (by grind : 0 < H) hc
    by_cases he : H ≤ H*c
    · exact ⟨H,by grind,by grind,he⟩
    · exact ⟨H*c,h₅,by grind,by grind⟩
  obtain ⟨ε,hε,he,hh⟩ := hsmall
  refine ⟨m,κ,ε,hm,hp',hε,?_,?_⟩
  · rw [← hk]
    grind
  intro s l q x y h hs hd
  have h₅ : 8*k=δ := by grind
  exact fixed_gap h hp (by omega) (by rw [h₅]; exact hd) hp' (by grind)
    hs hu he (by grind) hh

open CapLabels101 in
noncomputable def centers (η : R) : Nat → List R
  | 0 => [-1]
  | a+1 => (-1+slack η (a+1)) :: centers η a

open CapLabels101 in
theorem center_mem {η : R} (hη : 0 < η) (a : Nat) :
    ∀ u : R, -1 ≤ u → u ≤ -1+slack η a → ∃ z ∈ centers η a, Box η (u-z) := by
  induction a with
  | zero =>
    intro u hu hv
    rw [slack] at hv
    exact ⟨-1,List.mem_cons_self,by unfold Box; grind⟩
  | succ a ih =>
    intro u hu hv
    by_cases h : u ≤ -1+slack η a
    · obtain ⟨z,hz,hh⟩ := ih u hu h
      exact ⟨z,List.mem_cons_of_mem _ hz,hh⟩
    · refine ⟨-1+slack η (a+1),List.mem_cons_self,?_⟩
      rw [slack] at hv
      unfold Box
      rw [slack]; grind

open CapLabels101 in
theorem grid_cover (ha : Accumulates R) {η : R} (hη : 0 < η) :
    ∃ Z : List R, 0 < Z.length ∧ ∀ a, Box 1 a → ∃ z ∈ Z, Box η (a-z) := by
  obtain ⟨j,hj⟩ := ha η hη
  have hs : 2 ≤ slack η (j+j) := by
    rw [← mul_cnt] at hj
    rw [← mul_cnt,cnt_add]
    grind
  have h₁ (a : R) (h : Box 1 a) : ∃ z ∈ centers η (j+j), Box η (a-z) :=
    center_mem hη _ a h.1 (by have := h.2; grind)
  obtain ⟨_,hz,_⟩ := h₁ 0 (by unfold Box; grind)
  exact ⟨_,List.length_pos_of_mem hz,h₁⟩

def Around (η : R) (x : V → R) (z : Quad R) (u : Quad V) :=
  Box η (x u.a-z.a) ∧ Box η (x u.b-z.b) ∧ Box η (x u.c-z.c) ∧ Box η (x u.d-z.d)

def separated (η a b : R) := ¬Box (6*η) (a-b)

def Apart (η : R) (z : Quad R) :=
  separated η z.a z.b ∧ separated η z.a z.c ∧ separated η z.a z.d ∧
  separated η z.b z.c ∧ separated η z.b z.d ∧ separated η z.c z.d

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem qmem (Z : List R) {u : Quad R} (h : u.InList Z) :
    ((u.a,u.b),(u.c,u.d)) ∈ cart (cart Z Z) (cart Z Z) :=
  cart_mem (cart_mem h.1 h.2.1) (cart_mem h.2.2.1 h.2.2.2)

def quadOf (z : (R×R)×(R×R)) : Quad R := ⟨z.1.1,z.1.2,z.2.1,z.2.2⟩

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem cart_pair {a b : R} {Z : List R} (h : (a,b) ∈ cart Z Z) : a ∈ Z ∧ b ∈ Z := by
  obtain ⟨v,hv,hh⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hh
  cases he
  exact ⟨hw,hv⟩

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem quad_mem {Z : List R} {z : (R×R)×(R×R)} (h : z ∈ cart (cart Z Z) (cart Z Z)) :
    (quadOf z).InList Z := by
  obtain ⟨v,hv,hh⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hh
  cases he
  exact ⟨(cart_pair hw).1,(cart_pair hw).2,(cart_pair hv).1,(cart_pair hv).2⟩

variable {η : R} {Z : List R}

theorem separation_apart {z : Quad R} {u : Quad V}
    (hs : Separation (8*η) x u) (hd : u.Distinct) (ha : Around η x z u) : Apart η z := by
  have h₁ := hs.2 u.a u.b (.inl rfl) (.inr (.inl rfl)) hd.1
  have h₂ := hs.2 u.a u.c (.inl rfl) (.inr (.inr (.inl rfl))) hd.2.1
  have h₃ := hs.2 u.a u.d (.inl rfl) (.inr (.inr (.inr rfl))) hd.2.2.1
  have h₄ := hs.2 u.b u.c (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) hd.2.2.2.1
  have h₅ := hs.2 u.b u.d (.inr (.inl rfl)) (.inr (.inr (.inr rfl))) hd.2.2.2.2.1
  have h₆ := hs.2 u.c u.d (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl))) hd.2.2.2.2.2
  unfold Around Box at ha
  unfold Apart separated
  unfold Box at *
  grind

theorem common_ports (h : Data s l q x y) (hl : 0 < l.length)
    (hZ : 0 < Z.length) (hc : ∀ u, Box 1 u → ∃ z ∈ Z, Box η (u-z))
    (he : ∀ e ∈ l, Separation (8*η) x (q e)) :
    ∃ (z : Quad R) (l' : List I), z.InList Z ∧ Apart η z ∧ l'.Sublist l ∧
      cnt R l.length ≤ Fourth (cnt R Z.length)*cnt R l'.length ∧
      ∀ e ∈ l', Around η x z (q e) := by
  let ps := cart (cart Z Z) (cart Z Z)
  let P := fun z e => Around η x (quadOf z) (q e)
  have hp (e : I) (h₁ : e ∈ l) : ∃ z ∈ ps, P z e := by
    have hv := (he e h₁).1
    obtain ⟨a,ha,ha'⟩ := hc _ (hv (q e).a (.inl rfl))
    obtain ⟨b,hb,hb'⟩ := hc _ (hv (q e).b (.inr (.inl rfl)))
    obtain ⟨c,hcc,hc'⟩ := hc _ (hv (q e).c (.inr (.inr (.inl rfl))))
    obtain ⟨d,hd,hd'⟩ := hc _ (hv (q e).d (.inr (.inr (.inr rfl))))
    exact ⟨((a,b),(c,d)),cart_mem (cart_mem ha hb) (cart_mem hcc hd),ha',hb',hc',hd'⟩
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos hZ
  have hps : 0 < ps.length :=
    List.length_pos_of_mem (cart_mem (cart_mem hv hv) (cart_mem hv hv))
  obtain ⟨z,hz,hh⟩ := frequent (R := R) (s := ps) l P hps hp
  rw [tally_cnt] at hh
  have hid : cnt R ps.length = Fourth (cnt R Z.length) := by
    unfold ps Fourth
    rw [cart_cnt,cart_cnt]
  rw [hid] at hh
  have hn : choose l (P z) ≠ [] := by
    intro h'
    rw [h',List.length_nil,cnt_zero] at hh
    have := cnt_pos (R := R) hl
    grind
  obtain ⟨e,hmem⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨h₁,h₂⟩ := (mem_choose l (P z)).mp hmem
  exact ⟨quadOf z,_,quad_mem hz,separation_apart (he e h₁) (h.dist e h₁) h₂,sub_choose _ _,hh,
    fun e h' => ((mem_choose l (P z)).mp h').2⟩

theorem scale_y (s : List V) (x y : V → R) (hs : 0 < s.length) :
    ∃ Y, Change s x y x Y ∧ ∀ v ∈ s, Box 1 (Y v) := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos hs
  obtain ⟨v',_,_,hm⟩ := last_of_list s (fun w => y w*y w) (fun _ => True) ⟨v,hv,True.intro⟩
  let T := 1+y v'*y v'
  have hp : 0 < T := by have := sq_nonneg (y v'); unfold T; grind
  let Y := fun w => y w / T
  have hid (w : V) : Y w*T=y w := Field.div_mul_cancel (by grind)
  refine ⟨Y,⟨T,0,0,T,1,?_,by grind,?_⟩,?_⟩
  · have := OrderedRing.mul_pos hp hp; grind
  · intro w _
    have := hid w
    grind
  intro w hw
  have h₁ := hm w hw True.intro
  have h₂ := sq_nonneg (y w-1)
  have h₃ := sq_nonneg (y w+1)
  have h₄ := hid w
  have h₅ : -T ≤ y w ∧ y w ≤ T := by unfold T; have := sq_nonneg (y w); grind
  constructor <;> apply le_mul_cancel hp <;> grind

/-- The separated chart theorem. Constants and the finite list of possible
port centers are chosen before the configuration. The same projectivity
is finite at *every* input vertex. The surviving edge IDs and endpoint
order are unchanged. -/
theorem uniform_chart (hn : PositiveRoots R) (ha : Accumulates R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (m : Nat) (ρ η : R) (Z : List R), 16 ≤ m ∧ 0 < ρ ∧ 0 < η ∧
      ∀ (s : List V) (l : List I) (q : I → Quad V) (x y : V → R),
        Data s l q x y → m ≤ s.length →
        δ*(cnt R s.length*cnt R s.length) ≤ cnt R l.length →
        ∃ (X Y : V → R) (l' : List I) (z : Quad R), Change s x y X Y ∧ l'.Sublist l ∧
          ρ*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length ∧
          Data s l' q X Y ∧ z.InList Z ∧ Apart η z ∧ (∀ v ∈ s, Box 1 (Y v)) ∧
          ∀ e ∈ l', Around η X z (q e) ∧ Separation (8*η) X (q e) := by
  obtain ⟨m,κ,ε,hm,hk,hp,_,hu⟩ := uniform_gap (V := V) (I := I) hn ha hδ hδ'
  let η := ε/8
  have he : η*8=ε := Field.div_mul_cancel (by grind)
  have hη : 0 < η := by grind
  have hη' : 8*η=ε := by grind
  obtain ⟨Z,hZ,hc⟩ := grid_cover ha hη
  let F := Fourth (cnt R Z.length)
  let ρ := κ/F
  have h₁ := cnt_pos (R := R) hZ
  have h₂ := OrderedRing.mul_pos h₁ h₁
  have hF : 0 < F := OrderedRing.mul_pos h₂ h₂
  have hρ : ρ*F=κ := Field.div_mul_cancel (by grind)
  have hρ' : 0 < ρ := by
    apply Classical.byContradiction
    intro hh
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : ρ ≤ 0) (by grind : 0 ≤ F)
    grind
  refine ⟨m,ρ,η,Z,hm,hρ',hη,?_⟩
  intro s l q x y h hs hd
  obtain ⟨X,Y,L,hC,hL,hM,h',ho⟩ := hu s l q x y h hs hd
  have h₃ := cnt_pos (R := R) (by omega : 0 < s.length)
  have h₄ := OrderedRing.mul_pos hk (OrderedRing.mul_pos h₃ h₃)
  have h₅ : 0 < L.length := by
    by_cases hh : L.length=0
    · rw [hh,cnt_zero] at hM; grind
    · omega
  rw [← hη'] at ho
  obtain ⟨z,l',hz,hz',hl',hs',hv⟩ := common_ports h' h₅ hZ hc ho
  obtain ⟨Y',hc',hb⟩ := scale_y s X Y (by omega)
  refine ⟨X,Y',l',z,hC.trans hc',hl'.trans hL,?_,(h'.sub hl').image hc',hz,hz',hb,
    fun e he => ⟨hv e he,ho e (hl'.subset he)⟩⟩
  change cnt R L.length ≤ F*cnt R l'.length at hs'
  rw [← hρ] at hM
  apply le_mul_cancel hF
  grind

end CapGaps101

#print axioms CapGaps101.unordered_pivot
#print axioms CapGaps101.close_pair
#print axioms CapGaps101.most_separated
#print axioms CapGaps101.fixed_gap
#print axioms CapGaps101.uniform_gap
#print axioms CapGaps101.grid_cover
#print axioms CapGaps101.separation_apart
#print axioms CapGaps101.common_ports
#print axioms CapGaps101.scale_y
#print axioms CapGaps101.uniform_chart
