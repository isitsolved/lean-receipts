import CapInterior101

/-!
# Simultaneous rich-cell capture at a fixed cutting scale

All weights are lengths of original mark lists. Distinct names force
disjointness on the whole physical plane, not just on the finite samples.
-/
namespace CapRich101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapInterior101

variable {A I V : Type} {l : List I} {names : List A} {key : I → A} {D m : Nat}

theorem trim (names : List A) :
    ∃ p : List A, p.Nodup ∧ p.Sublist names ∧ names ⊆ p := by
  induction names with
  | nil => exact ⟨[],by simp,List.Sublist.refl _,List.Subset.refl _⟩
  | cons x names ih =>
    obtain ⟨p,hp,hs,ht⟩ := ih
    by_cases hx : x ∈ p
    · refine ⟨p,hp,hs.cons x,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with he | he
      · exact he.symm ▸ hx
      · exact ht he
    · refine ⟨x::p,List.nodup_cons.mpr ⟨hx,hp⟩,hs.cons_cons _,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with he | he
      · exact List.mem_cons.mpr (.inl he)
      · exact List.mem_cons_of_mem _ (ht he)

noncomputable def batch (l : List I) (key : I → A) (a : A) : List I :=
  choose l (fun e => key e=a)

theorem batch_mem {e : I} {a : A} :
    e ∈ batch l key a ↔ e ∈ l ∧ key e=a := mem_choose _ _

def total (names : List A) (f : A → Nat) : Nat := (names.map f).sum

theorem total_cons (a : A) (names : List A) (f : A → Nat) :
    total (a::names) f=f a+total names f := by simp [total]

theorem increase (names : List A) (e : I) :
    total names (fun a => (batch l key a).length) ≤
      total names (fun a => (batch (e::l) key a).length) ∧
    (key e ∈ names → total names (fun a => (batch l key a).length) <
      total names (fun a => (batch (e::l) key a).length)) := by
  classical
  induction names with
  | nil => simp [total]
  | cons a names ih =>
    rw [total_cons,total_cons]
    by_cases h : key e=a
    · have h₁ : (batch (e::l) key a).length=(batch l key a).length+1 := by
        simp [batch,choose,h]
      omega
    · have h₁ : batch (e::l) key a=batch l key a := by simp [batch,choose,h]
      rw [h₁,List.mem_cons]
      grind

theorem cover_count (h : ∀ e ∈ l, key e ∈ names) :
    l.length ≤ total names (fun a => (batch l key a).length) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨he,hh⟩ := List.forall_mem_cons.mp h
    exact Nat.lt_of_le_of_lt (ih hh) ((increase (l := l) names e).2 he)

theorem popular_sum (f : A → Nat) (names : List A) (p q : Nat) :
    p*total names f ≤ p*total (choose names (fun a => q ≤ p*f a)) f + names.length*q := by
  classical
  induction names with
  | nil => simp [choose,total]
  | cons a names ih =>
    by_cases h : q ≤ p*f a
    · have he : choose (a::names) (fun a => q ≤ p*f a)=
          a::choose names (fun a => q ≤ p*f a) := by simp [choose,h]
      rw [he,total_cons,total_cons,List.length_cons,Nat.succ_mul]
      grind
    · have he : choose (a::names) (fun a => q ≤ p*f a)=
          choose names (fun a => q ≤ p*f a) := by simp [choose,h]
      rw [he,total_cons,List.length_cons,Nat.succ_mul]
      grind

theorem rich_names {n p : Nat} (hD : 0 < D)
    (hq : n*n ≤ D*p) (hsize : p ≤ 2*l.length)
    (hcount : names.length*m*m ≤ 3*n*n) (hcover : ∀ e ∈ l, key e ∈ names) :
    ∃ ripe : List A, ripe.Nodup ∧ ripe.Sublist names ∧
      (∀ a ∈ ripe, m*m ≤ 12*D*(batch l key a).length) ∧
      p ≤ 4*total ripe (fun a => (batch l key a).length) := by
  obtain ⟨q,hq',hsub,hinc⟩ := trim names
  let f := fun a => (batch l key a).length
  let P := fun a => m*m ≤ 12*D*f a
  have h₁ : l.length ≤ total q f := cover_count (fun e he => hinc (hcover e he))
  have h₂ := popular_sum f q (12*D) (m*m)
  have h₃ := Nat.le_trans (Nat.mul_le_mul_right m
    (Nat.mul_le_mul_right m hsub.length_le)) hcount
  have h₄ := Nat.mul_le_mul_left 3 hq
  have h₅ := Nat.mul_le_mul_left (6*D) hsize
  have h₆ := Nat.mul_le_mul_left (12*D) h₁
  have h₇ : p ≤ 4*total (choose q P) f := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*D by omega)
    unfold P
    grind
  have hs := sub_choose q P
  exact ⟨_,hq'.sublist hs,hs.trans hsub,fun a ha => ((mem_choose q P).mp ha).2,h₇⟩

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem nat_le {i j : Nat} (h : cnt R i ≤ cnt R j) : i ≤ j := by
  by_cases ht : j < i
  · have h₁ := cnt_mono (R := R) (show j+1 ≤ i from ht)
    rw [cnt_succ] at h₁
    grind
  · omega

theorem nrate (ha : Accumulates R) {δ : R} (hδ : 0 < δ) :
    ∃ d : Nat, 0 < d ∧ ∀ i j : Nat, δ*cnt R i ≤ cnt R j → i ≤ d*j := by
  obtain ⟨d,hd⟩ := ha _ hδ
  rw [← mul_cnt] at hd
  have h₀ : 0 < d := by
    by_cases h : d=0
    · rw [h,cnt_zero] at hd
      grind
    · omega
  refine ⟨d,h₀,?_⟩
  intro i j h
  apply nat_le (R := R)
  rw [cnt_mul]
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left h (cnt_nonneg (R := R) d)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hd (cnt_nonneg (R := R) i)
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem count_const : cnt R 12=12 := by
  have h₂ : cnt R 2=2 := by rw [cnt_succ,cnt_succ,cnt_zero]; grind
  have h₃ : cnt R 3=3 := by rw [cnt_succ,h₂]; grind
  rw [show 12=3*(2*2) by decide,cnt_mul,cnt_mul,h₂,h₃]
  grind

theorem cell_constant (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (hD : 0 < D) :
    ∃ k : R, 0 < k ∧ k ≤ 1 ∧ ∀ i j m : Nat, i ≤ 16*m → m*m ≤ 12*D*j →
      32*k*(cnt R i*cnt R i) ≤ cnt R j := by
  let c := cnt R D
  let k := 1/(98304*c)
  have hd := cnt_mono (R := R) (show 1 ≤ D from hD)
  rw [cnt_succ,cnt_zero] at hd
  have hc : 1 ≤ c := by unfold c; grind
  have he : k*(98304*c)=1 := Field.div_mul_cancel (by grind)
  have hk : 0 < k := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : k ≤ 0) (by grind : 0 ≤ c)
    grind
  have hk' : k ≤ 1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hc (by grind : 0 ≤ k)
    grind
  refine ⟨k,hk,hk',?_⟩
  intro i j m hi hj
  have h₁ := cnt_mono (R := R) (Nat.mul_self_le_mul_self hi)
  have h₂ := cnt_mono (R := R) hj
  simp only [cnt_mul,(cnt_constants (R := R)).1] at h₁
  simp only [cnt_mul,count_const] at h₂
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left h₁ (by grind : 0 ≤ k)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left h₂ (by grind : 0 ≤ k)
  have h₅ := congrArg (fun x => x*cnt R j) he
  unfold c at h₅
  grind

structure Packet (V I R : Type) where
  room : R×R → Prop
  lines : List V
  slice : List I
  inner : List I
  outer : List I
  center : I
  radius : R

structure Ready (L : List V) (l : List I) (X Y : V → R) (w : I → R×R)
    (F : R) (D d m : Nat) (P : Packet V I R) : Prop where
  carriers : P.lines.Sublist L
  conflict : P.lines.length ≤ 16*m
  meets : ∀ u, P.room u → ∀ v ∈ L, Touch X Y u v → v ∈ P.lines
  records : P.slice.Sublist l
  inside : ∀ e ∈ P.slice, P.room (w e)
  rich : m*m ≤ 12*D*P.slice.length
  upper : P.slice.length ≤ P.lines.length*P.lines.length
  data : Populations P.slice w P.center P.inner P.outer P.radius
  nearMass : P.slice.length ≤ d*P.inner.length
  farMass : P.slice.length ≤ d*P.outer.length
  safe : ∀ u, square (F*P.radius) u (w P.center) → P.room u

def ApartRooms (P Q : Packet V I R) : Prop := ∀ u, P.room u → Q.room u → False

def Boxed (w : I → R×R) (F : R) (P : Packet V I R) (u : R×R) : Prop :=
  square (F*P.radius) u (w P.center)

def ApartBoxes (w : I → R×R) (F : R) (P Q : Packet V I R) : Prop :=
  ∀ u, Boxed w F P u → Boxed w F Q u → False

structure Pool (L : List V) (l : List I) (X Y : V → R) (w : I → R×R)
    (F : R) (D d m : Nat) (pool : List (Packet V I R)) : Prop where
  ready : ∀ P ∈ pool, Ready L l X Y w F D d m P
  mass : l.length ≤ 4*total pool (fun P => P.slice.length)
  enough : L.length*L.length ≤ 4*D*total pool (fun P => P.slice.length)
  disjoint : pool.Pairwise ApartRooms
  boxes : pool.Pairwise (ApartBoxes w F)

variable {L : List V} {q : I → Quad V} {X Y : V → R} {w : I → R×R}
  {F η : R} {d : Nat} {good : List I} {C : R×R → Prop}
  {keys : List (R×R → Prop)} {code : I → R×R → Prop}

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem attach_packets {p : Packet V I R → Prop}
    (h : ∀ C ∈ keys, ∃ P : Packet V I R, p P ∧ P.room=C ∧ P.slice=batch good code C) :
    ∃ pool : List (Packet V I R), pool.map Packet.room=keys ∧ (∀ P ∈ pool, p P) ∧
      total pool (fun P => P.slice.length) = total keys (fun C => (batch good code C).length) := by
  induction keys with
  | nil => exact ⟨[],rfl,by simp,rfl⟩
  | cons C keys ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp h
    obtain ⟨P,hp,hr,hs⟩ := h₁
    obtain ⟨pool,hm,hh,ht⟩ := ih h₂
    refine ⟨P::pool,by rw [List.map_cons,hr,hm],List.forall_mem_cons.mpr ⟨hp,hh⟩,?_⟩
    rw [total_cons,total_cons,hs,ht]

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem pairwise_of_names {pool : List (Packet V I R)}
    (h : (pool.map Packet.room).Nodup)
    (he : ∀ P ∈ pool, ∀ Q ∈ pool, P.room ≠ Q.room → ApartRooms P Q) :
    pool.Pairwise ApartRooms := by
  induction pool with
  | nil => simp
  | cons P pool ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [List.pairwise_cons]
    refine ⟨?_,ih h.2 (fun a ha b hb => he a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb))⟩
    intro Q hQ
    exact he P List.mem_cons_self Q (List.mem_cons_of_mem _ hQ)
      (fun h₀ => h.1 (List.mem_map.mpr ⟨Q,hQ,h₀.symm⟩))

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem pairwise_boxes {pool : List (Packet V I R)} (h : pool.Pairwise ApartRooms)
    (hr : ∀ P ∈ pool, Ready L l X Y w F D d m P) :
    pool.Pairwise (ApartBoxes w F) := by
  induction pool with
  | nil => simp
  | cons P pool ih =>
    rw [List.pairwise_cons] at h ⊢
    rw [List.forall_mem_cons] at hr
    exact ⟨fun Q hQ u hp hq => h.1 Q hQ u (hr.1.safe u hp) ((hr.2 Q hQ).safe u hq),
      ih h.2 hr.2⟩

def Rule (V I : Type) (η F : R) (D d m₀ : Nat) : Prop :=
  ∀ (s : List V) (r : List I) (q : I → Quad V) (X Y : V → R) (w : I → R×R)
    (walls : List (Wall R)) (m : Nat),
    Patch s r q X Y w η → m₀ ≤ m → s.length ≤ 16*m → m*m ≤ 12*D*r.length →
    0 < walls.length → walls.length ≤ 4 → (∀ e ∈ r, ∀ g ∈ walls, 0 < g.depth (w e)) →
    ∃ x a b ρ, Populations r w x a b ρ ∧ r.length ≤ d*a.length ∧ r.length ≤ d*b.length ∧
      ∀ u, square (F*ρ) u (w x) → ∀ g ∈ walls, 0 < g.depth u

theorem choose_rule (V I : Type) (ha : Accumulates R) (hη : 0 < η) (hF : 0 < F) (hD : 0 < D) :
    ∃ d m₀ : Nat, 0 < d ∧ 16 ≤ m₀ ∧ (4*η ≤ 1 → Rule V I η F D d m₀) := by
  by_cases hs : 4*η ≤ 1
  · obtain ⟨k,hk,hk',hcount⟩ := cell_constant R hD
    obtain ⟨δ,n,hδ,_,_,hc⟩ := uniform_cell ha hη hs hF hk hk'
    obtain ⟨d,hd,hrate⟩ := nrate ha hδ
    refine ⟨d,12*D*n+16,hd,by omega,?_⟩
    intro _ s r q X Y w walls m hp hm hlines hrich h₁ h₂ hpos
    have h₃ : n ≤ r.length := by
      have h₄ := Nat.mul_le_mul_left m (by omega : 1 ≤ m)
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 12*D)
      omega
    obtain ⟨x,a,b,ρ,h⟩ :=
      hc hp (hcount _ _ _ hlines hrich) h₃ h₁ h₂ hpos
    exact ⟨x,a,b,ρ,h.toPopulations,hrate _ _ h.massA,hrate _ _ h.massB,h.safe⟩
  · exact ⟨1,16,by omega,by omega,fun h => False.elim (hs h)⟩

theorem gap_small {u : Quad V} (hd : u.Distinct) (h : Separation (8*η) X u) :
    4*η ≤ 1 := by
  have h₁ := h.1 u.a (.inl rfl)
  have h₂ := h.1 u.b (.inr (.inl rfl))
  have h₃ := h.2 u.a u.b (.inl rfl) (.inr (.inl rfl)) hd.1
  unfold Box at *
  grind

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem batch_pos (hm : 0 < m) (hrich : m*m ≤ 12*D*(batch good code C).length) :
    0 < (batch good code C).length := by
  by_cases h : (batch good code C).length=0
  · rw [h,Nat.mul_zero] at hrich
    have := Nat.mul_pos hm hm
    omega
  · omega

theorem one_region {m₀ : Nat} (h : Data L l q X Y) (hw : Physical L l q X Y w η)
    (hsep : ∀ e ∈ l, Separation (8*η) X (q e))
    (rule : Rule V I η F D d m₀) (hm : m₀ ≤ m) (hm' : 0 < m)
    (hr : Regions L l X Y w m good keys code)
    (hrich : m*m ≤ 12*D*(batch good code C).length) :
    ∃ P : Packet V I R, Ready L l X Y w F D d m P ∧ P.room=C ∧ P.slice=batch good code C := by
  let r := batch good code C
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos (batch_pos hm' hrich)
  obtain ⟨he',heq⟩ := batch_mem.mp he
  obtain ⟨p,h₁,h₂,hp⟩ := hr.walls e he'
  obtain ⟨U,hsub,hsize,hU⟩ := hr.small e he'
  rw [heq] at hp hU
  have inside (f : I) (hf : f ∈ r) : C (w f) := by
    obtain ⟨hf',hfq⟩ := batch_mem.mp hf
    rw [← hfq]
    exact hr.inside f hf'
  have hl : r.Sublist l := (sub_choose good (fun e => code e=C)).trans hr.sub
  have hx := Patch.of_cell h hw hsep hl (fun f hf => hU _ (inside f hf))
  obtain ⟨x,a,b,ρ,hpop,ha,hb,hsafe⟩ :=
    rule U r q X Y w p m hx hm hsize hrich h₁ h₂ (fun f hf => (hp _).mpr (inside f hf))
  have hu : r.length ≤ U.length*U.length := by
    apply nat_le (R := R)
    rw [cnt_mul]
    exact patch_count hx
  exact ⟨⟨C,U,r,a,b,x,ρ⟩,⟨hsub,hsize,hU,hl,inside,hrich,hu,hpop,ha,hb,
    fun u hu => (hp _).mp (hsafe u hu)⟩,rfl,rfl⟩

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem room_disjoint {pool : List (Packet V I R)}
    (hr : Regions L l X Y w m good keys code)
    (hnd : (pool.map Packet.room).Nodup)
    (ht : ∀ P ∈ pool, 0 < (batch good code P.room).length) : pool.Pairwise ApartRooms := by
  apply pairwise_of_names hnd
  intro P hP Q hQ hne u hp hq
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos (ht P hP)
  obtain ⟨f,hf⟩ := List.exists_mem_of_length_pos (ht Q hQ)
  obtain ⟨he',heq⟩ := batch_mem.mp he
  obtain ⟨hf',hfq⟩ := batch_mem.mp hf
  rw [← heq] at hp
  rw [← hfq] at hq
  exact hne (heq.symm.trans ((hr.overlap e he' f hf' u hp hq).trans hfq))

theorem rich_pool {m₀ : Nat} (h : Data L l q X Y) (hw : Physical L l q X Y w η)
    (hsep : ∀ e ∈ l, Separation (8*η) X (q e))
    (hD : 0 < D) (hden : L.length*L.length ≤ D*l.length)
    (rule : 4*η ≤ 1 → Rule V I η F D d m₀) (h₀ : 16 ≤ m₀) (hm : m₀ ≤ m)
    (hL : m ≤ L.length) :
    ∃ pool, Pool L l X Y w F D d m pool := by
  have hsize : 0 < L.length*L.length := Nat.mul_pos (by omega) (by omega)
  have hl : 0 < l.length := by
    by_cases hh : l.length=0
    · rw [hh,Nat.mul_zero] at hden
      omega
    · omega
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos hl
  have hs := gap_small (h.dist e he) (hsep e he)
  obtain ⟨good,keys,code,hr⟩ := CapInterior101.cut L X Y l w h.cap h.vertices m (by omega) hL
  obtain ⟨ripe,hnd,_,hrich,hcnt⟩ := rich_names hD hden hr.retained hr.count hr.cover
  have hpos : 0 < m := by omega
  obtain ⟨pool,hkeys,hready,ht⟩ := attach_packets (keys := ripe) (good := good) (code := code)
    (p := Ready L l X Y w F D d m)
    (fun C hC => one_region h hw hsep (rule hs) hm hpos hr (hrich C hC))
  rw [← ht] at hcnt
  rw [← hkeys] at hnd hrich
  have hdis := room_disjoint hr hnd (fun P hP =>
    batch_pos hpos (hrich P.room (List.mem_map.mpr ⟨P,hP,rfl⟩)))
  have hen := Nat.le_trans hden (Nat.mul_le_mul_left D hcnt)
  refine ⟨pool,⟨hready,hcnt,?_,hdis,pairwise_boxes hdis hready⟩⟩
  rw [Nat.mul_comm 4 D,Nat.mul_assoc]
  exact hen

open CapPlane101

/-- Starting from the unsorted geometric input, one chart and one
family of actual marks serve every allowed cutting scale. Buffer F is
chosen after the uniform chart gap, before the packet constants. -/
theorem parametric_pools (hn : PositiveRoots R) (ha : Accumulates R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (n D : Nat) (η : R) (Z : List R), 16 ≤ n ∧ 0 < D ∧ 0 < η ∧
      ∀ F : R, 0 < F → ∃ d m₀ : Nat, 0 < d ∧ 16 ≤ m₀ ∧
      ∀ (s : List V) (l : List I) (L : I → ParamLine R) (x y : V → R),
        Raw s l L x y → n ≤ s.length →
        δ*(cnt R s.length*cnt R s.length) ≤ cnt R l.length →
        ∃ (t : R) (X Y : V → R) (l' : List I) (q : I → Quad V) (z : Quad R)
          (w : I → R×R),
          ArrayOf s l L x y q ∧ Change s (shear x y t) y X Y ∧
          Physical s l' q X Y w η ∧ l'.Sublist l ∧ s.length*s.length ≤ D*l'.length ∧
          Data s l' q X Y ∧ z.InList Z ∧ Apart η z ∧ (∀ v ∈ s, Box 1 (Y v)) ∧
          (∀ e ∈ l', Around η X z (q e) ∧ Separation (8*η) X (q e)) ∧
          ∀ m : Nat, m₀ ≤ m → m ≤ s.length → ∃ pool, Pool s l' X Y w F D d m pool := by
  obtain ⟨n,ρ,η,Z,h₀,hρ,hη,hp⟩ := parametric_physical (V := V) (I := I) hn ha hδ hδ'
  obtain ⟨D,hD,hrate⟩ := nrate ha hρ
  refine ⟨n,D,η,Z,h₀,hD,hη,?_⟩
  intro F hF
  obtain ⟨d,m₀,hd,hm,rule⟩ := choose_rule V I ha hη hF hD
  refine ⟨d,m₀,hd,hm,?_⟩
  intro s l L x y raw hsize hden
  obtain ⟨t,X,Y,l',q,z,w,hq,hC,hw,hL,hM,hD',hz,hz',hY,hA⟩ := hp s l L x y raw hsize hden
  have hcnt : s.length*s.length ≤ D*l'.length := hrate _ _ (by rw [cnt_mul]; exact hM)
  refine ⟨t,X,Y,l',q,z,w,hq,hC,hw,hL,hcnt,hD',hz,hz',hY,hA,?_⟩
  intro m hml hm'
  exact rich_pool hD' hw (fun e he => (hA e he).2) hD hcnt rule hm hml hm'

end CapRich101

#print axioms CapRich101.rich_names
#print axioms CapRich101.nrate
#print axioms CapRich101.cell_constant
#print axioms CapRich101.choose_rule
#print axioms CapRich101.pairwise_boxes
#print axioms CapRich101.one_region
#print axioms CapRich101.room_disjoint
#print axioms CapRich101.rich_pool
#print axioms CapRich101.parametric_pools
