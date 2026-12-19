import CapFieldAD101

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000

variable {F α ι ω : Type} [Field F]
  {C : List Nat} {V : List α} {X : α → ι → F} {P : List ω} {v : ω → Place F}
  {h : ω → α → Int} {G : ω → α → α → Nat} {H d D k : Nat}

/-- A linear functional depending only on the displayed coordinates. -/
structure Covec (F : Type) [Field F] (C : List Nat) where
  val : Row F → F
  sub : ∀ x y c, val (replaceRow x y c) = val x - c * val y
  zero : ∀ x, (∀ i ∈ C, x i = 0) → val x = 0

def pivotProj (l : Covec F C) (i : Nat) (x : Row F) :=
  replaceRow x (basisRow F i) (l.val x / l.val (basisRow F i))

def projectCov (f l : Covec F C) (i : Nat) : Covec F C where
  val := fun x => f.val (pivotProj l i x)
  sub := by
    intro x y c
    unfold pivotProj
    rw [f.sub,f.sub,f.sub,f.sub,l.sub]
    grind
  zero := by
    intro x hx
    rw [pivotProj,f.sub,l.zero x hx,f.zero x hx]
    grind

theorem cov_basis (f : Covec F C) {x : Row F} (hx : f.val x ≠ 0) :
    ∃ i ∈ C, f.val (basisRow F i) ≠ 0 := by
  suffices ∀ s : List Nat, ∀ y : Row F, f.val y ≠ 0 → (∀ i ∈ C, i ∉ s → y i = 0) →
      ∃ i ∈ s, f.val (basisRow F i) ≠ 0 from this C x hx (fun _ hi hn => False.elim (hn hi))
  intro s
  induction s with
  | nil =>
    intro y hy hs
    exact False.elim (hy (f.zero y (fun i hi => hs i hi (by simp))))
  | cons j s ih =>
    intro y hy hs
    by_cases hj : f.val (basisRow F j) = 0
    · have he : f.val (replaceRow y (basisRow F j) (y j)) ≠ 0 := by
        rw [f.sub,hj]; grind
      have hz : ∀ i ∈ C, i ∉ s → replaceRow y (basisRow F j) (y j) i = 0 := by
        intro i hi hn
        by_cases hji : j=i
        · subst i; simp only [replaceRow,basisRow,if_true]; grind
        · have hzero := hs i hi (by simp [hn,Ne.symm hji])
          simp only [replaceRow,basisRow,if_neg hji,hzero]
          grind
      obtain ⟨i,hi,hn⟩ := ih _ he hz
      exact ⟨i,by simp [hi],hn⟩
    · exact ⟨j,by simp,hj⟩

theorem cov_ker (f l : Covec F C) {x : Row F} (hx : f.val x ≠ 0)
    (hz : l.val x = 0) {i : Nat} (hi : l.val (basisRow F i) ≠ 0) :
    ∃ j ∈ C.erase i, f.val (pivotProj l i (basisRow F j)) ≠ 0 := by
  have h : (projectCov f l i).val x ≠ 0 := by
    change f.val (replaceRow x _ _) ≠ 0
    rw [f.sub,hz]
    grind
  obtain ⟨j,hj,hn⟩ := cov_basis _ h
  have hne : j ≠ i := by
    intro he
    subst j
    change f.val (replaceRow (basisRow F i) _ _) ≠ 0 at hn
    rw [f.sub] at hn
    grind
  exact ⟨j,(List.mem_erase_of_ne hne).mpr hj,hn⟩

theorem detW_vanish (C : List Nat) (s t : List (Row F)) (u x : Row F)
    (hx : ∀ i ∈ C, x i = 0) : detW C (s ++ x::t) u = 0 := by
  induction s generalizing u with
  | nil =>
    rw [List.nil_append,detW]
    apply fs_vanish
    intro i hi
    rw [hx _ hi]
    grind
  | cons y s ih =>
    rw [List.cons_append,detW]
    apply fs_vanish
    intro i _
    rw [ih]
    grind

def detCov (C : List Nat) (s t : List (Row F)) : Covec F C where
  val := fun x => det C (s ++ x::t)
  sub := det_linear C s t
  zero := fun x hx => detW_vanish C s t _ x hx

/-- Replace suffix rows, one at a time, by a member of a controlled list. -/
theorem move_suffix (C I : List Nat) (R : Nat → Row F) (ok : Row F → Prop)
    (move : ∀ f : Covec F C, ∀ x, f.val x ≠ 0 → ok x → ∃ i ∈ I, f.val (R i) ≠ 0)
    (s t : List (Row F)) (ht : ∀ x ∈ t, ok x) (hn : det C (s++t) ≠ 0) :
    ∃ L : List Nat, L.length = t.length ∧ (∀ i ∈ L, i ∈ I) ∧ det C (s ++ L.map R) ≠ 0 := by
  induction t generalizing s with
  | nil => exact ⟨[],rfl,by simp,hn⟩
  | cons x t ih =>
    obtain ⟨i,hi,hf⟩ := move (detCov C s t) x hn (ht x (by simp))
    change det C (s ++ R i :: t) ≠ 0 at hf
    obtain ⟨L,hl,hm,hd⟩ := ih (s++[R i]) (fun y hy => ht y (by simp [hy])) (by simpa using hf)
    refine ⟨i::L,by simp [hl],?_,by simpa using hd⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hi
    · exact hm _ hj

theorem basis_completion {s : List α} {R : α → Row F} (hs : independent C R s) :
    ∃ L : List Nat, s.length + L.length = C.length ∧
      det C (s.map R ++ L.map (basisRow F)) ≠ 0 := by
  obtain ⟨t,ht,hd⟩ := hs
  obtain ⟨L,hl,_,hn⟩ := move_suffix C C (basisRow F) (fun _ => True)
    (fun f _ hx _ => cov_basis f hx) (s.map R) t (by simp) hd
  exact ⟨L,by omega,hn⟩

variable [IsCharP F 0]

theorem annihilator_zero (l : Covec F C) {b : Row F} (hb : l.val b ≠ 0)
    (t : List (Row F)) (hl : t.length = C.length) (ht : ∀ x ∈ t, l.val x = 0) : det C t = 0 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,hi,hp⟩ := cov_basis _ hb
  obtain ⟨L,he,hs,hd⟩ := move_suffix C (C.erase i) (fun j => pivotProj l i (basisRow F j))
    (fun x => l.val x = 0) (fun f _ hx hz => cov_ker f l hx hz hp) [] t ht hn
  have nd := det_nodup (C:=C) (s:=L) (R:=fun j => pivotProj l i (basisRow F j)) hd
  have hlen := length_sub nd hs
  rw [List.length_erase_of_mem hi] at hlen
  have hpos := List.length_pos_of_mem hi
  omega


/-- If extending s by b is impossible, shift every remaining completion
row into ker l along b; the alternate determinant is always zero. -/
theorem maximal_zero (l : Covec F C) {b : Row F} (hb : l.val b ≠ 0)
    (s : List (Row F)) (hs : ∀ x ∈ s, l.val x = 0)
    (hsat : ∀ u : List (Row F), (b::s).length+u.length=C.length → det C (b::s ++ u) = 0)
    (t : List (Row F)) (ht : s.length+t.length=C.length) : det C (s++t) = 0 := by
  suffices ∀ u z : List (Row F), (∀ x ∈ u, l.val x = 0) →
      s.length+u.length+z.length=C.length → det C ((s++u)++z) = 0 by
    simpa using this [] t (by simp) (by simpa using ht)
  intro u z
  induction z generalizing u with
  | nil =>
    intro hu hl
    apply annihilator_zero l hb
    · simp only [List.length_append,List.length_nil] at hl ⊢
      exact hl
    · simp only [List.append_nil,List.mem_append]
      exact fun x hx => hx.elim (hs x) (hu x)
  | cons y z ih =>
    intro hu hl
    let c := l.val y / l.val b
    let x := replaceRow y b c
    have hx : l.val x = 0 := by
      unfold x c
      rw [l.sub]; grind
    have h' := ih (u++[x]) (by
      intro w hw
      rcases List.mem_append.mp hw with hw|hw
      · exact hu _ hw
      · have he : w = x := by simpa using hw
        rw [he]; exact hx)
      (by simp only [List.length_append,List.length_cons,List.length_nil] at hl ⊢; omega)
    rw [←List.append_assoc s u [x],List.append_assoc (s++u) [x],List.singleton_append] at h'
    unfold x at h'
    rw [det_linear] at h'
    have ha : det C ((s++u)++b::z) = 0 := by
      have he := perm_zero C (List.perm_middle (l₁:=s++u) (l₂:=z) (a:=b)) [] []
      simp only [List.nil_append,List.append_nil,List.append_assoc] at he
      rw [List.append_assoc]
      apply he.mpr
      have h0 := hsat (u++z) (by rw [List.length_cons,List.length_append]; rw [List.length_cons] at hl; omega)
      simpa using h0
    rw [ha] at h'
    grind

omit [IsCharP F 0] in
theorem maximal_rows (C : List Nat) (R : α → Row F) (A : α → Prop)
    (b : α) (s : List α) (hs : ∀ x ∈ s, A x) (hi : independent C R (b::s)) :
    ∃ t : List α, (∀ x ∈ t, A x) ∧ independent C R (b::t) ∧
       ∀ a, A a → ¬independent C R (b::a::t) := by
  by_cases h : ∃ a, A a ∧ independent C R (b::a::s)
  · obtain ⟨a,ha,h'⟩ := h
    have hm : s.length+2 ≤ C.length := by
      obtain ⟨u,hu,_⟩ := h'
      simp only [List.length_cons] at hu
      omega
    exact maximal_rows C R A b (a::s) (by
      intro y hy; rcases List.mem_cons.mp hy with rfl|hy
      · exact ha
      · exact hs y hy) h'
  · exact ⟨s,hs,hi,fun a ha hi' => h ⟨a,ha,hi'⟩⟩
termination_by C.length - s.length
decreasing_by simp only [List.length_cons]; omega

/-- A low-coefficient separating determinant.  U need not be an irreducible
hypersurface and need not have more than D² points. The certificate can
depend on the outside point b. -/
theorem interpolate_rows (l : Covec F C) (R : α → Row F) (A : α → Prop)
    {b : α} (hb : l.val (R b) ≠ 0) (ha : ∀ a, A a → l.val (R a)=0)
    (hpair : ∃ a, A a ∧ independent C R [b,a]) :
    ∃ (t : List α) (u : List Nat), (∀ x ∈ t, A x) ∧
      (t.length+1) + u.length = C.length ∧
      det C (R b :: (t.map R ++ u.map (basisRow F))) ≠ 0 ∧
      ∀ a, A a → det C (R a :: (t.map R ++ u.map (basisRow F))) = 0 := by
  obtain ⟨a,ha',hi⟩ := hpair
  obtain ⟨t,ht,hind,hmax⟩ := maximal_rows C R A b [a] (by simpa using ha') hi
  obtain ⟨u,hl,hn⟩ := basis_completion hind
  refine ⟨t,u,ht,hl,hn,?_⟩
  intro x hx
  have hzero : ∀ y ∈ (x::t).map R, l.val y = 0 := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ha y hx
    · exact ha y (ht _ hy)
  apply maximal_zero l hb ((x::t).map R) hzero
  · intro z hz
    apply Classical.byContradiction
    intro hne
    exact hmax x hx ⟨z,by simp only [List.length_cons,List.length_map] at hz ⊢; exact hz,hne⟩
  · simp only [List.length_map,List.length_cons] at hl ⊢
    exact hl

section
omit [IsCharP F 0]

theorem basis_at (v : Place F) (j i : Nat) : At v (basisRow F j i) 0 := by
  unfold basisRow; split
  · exact At.one _
  · exact At.zero _ _

theorem padded_at (p : Points V X P v h G H) (M : Table ι d) {s : List α}
    (hs : ∀ a ∈ s, a ∈ V) {w : ω} (hw : w ∈ P) (u : List Nat)
    (z : Row F) (hz : ∀ i ∈ M.cols, At (v w) (z i) 0) :
    At (v w) (detW M.cols (s.map (ev M X) ++ u.map (basisRow F)) z)
      ((d:Int)*zsum s (h w)) := by
  induction s generalizing z with
  | nil =>
    rw [List.map_nil,List.nil_append,zsum_nil,Int.mul_zero,←zsum_zero u]
    exact detW_at _ _ _ _ hz (fun _ _ _ _ => basis_at _ _ _)
  | cons a s ih =>
    rw [List.map_cons,List.cons_append,detW,zsum_cons,Int.mul_add]
    apply At.sum
    intro i hi
    have h1 := lift_at M _ _ (p.coord w hw a (hs _ (by simp))) i hi
    have h2 := ih (fun b hb => hs _ (by simp [hb])) (afterCol z i)
      (fun j hj => (hz j hj).mul (sign_at _ i j))
    exact (((hz i hi).mul h1).mul h2).lower (by omega)

def padded (M : Table ι d) (X : α → ι → F) (s : List α) (u : List Nat) :=
  det M.cols (s.map (ev M X) ++ u.map (basisRow F))

theorem padded_reg (p : Points V X P v h G H) (M : Table ι d) {s : List α}
    (hs : ∀ a ∈ s, a ∈ V) (u : List Nat) : p.reg.ok (padded M X s u) := by
  let rows := s.map (ev M X) ++ u.map (basisRow F)
  have hr : ∀ r ∈ rows, ∀ i ∈ M.cols, p.reg.ok (r i) := by
    intro r hrow i _
    rcases List.mem_append.mp hrow with hrow|hrow
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hrow
      exact p.reg.word _ _ (p.coords a (hs a ha))
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hrow
      unfold basisRow; split
      · exact p.reg.one
      · exact p.reg.zero
  have hh := p.reg.det (C:=M.cols) rows id hr
  rw [List.map_id] at hh
  exact hh

def padCost (M : Table ι d) (X : α → ι → F) (v : ω → Place F) (h : ω → α → Int)
    (s : List α) (u : List Nat) (w : ω) :=
  ((v w).ord (padded M X s u) - (d:Int) * zsum s (h w)).toNat

theorem pad_exact (p : Points V X P v h G H) (M : Table ι d) {s : List α} {u : List Nat}
    (hs : ∀ a ∈ s, a ∈ V) (hn : padded M X s u ≠ 0) {w : ω} (hw : w ∈ P) :
    (padCost M X v h s u w : Int) = (v w).ord (padded M X s u) - (d:Int) * zsum s (h w) := by
  exact Int.toNat_of_nonneg (Int.sub_nonneg.mpr
    ((padded_at p M hs hw u (fun _ => 1) (fun _ _ => At.one _)).resolve_left hn))

theorem pad_sum (p : Points V X P v h G H) (M : Table ι d) {s : List α} {u : List Nat}
    (hs : ∀ a ∈ s, a ∈ V) (hn : padded M X s u ≠ 0) :
    mass P (padCost M X v h s u) ≤ s.length*d*H := by
  have hsum := p.formula _ (padded_reg p M hs u) hn
  have he := zsum_mono (s:=s) (fun a ha => p.height a (hs a ha))
  rw [zconst,zcomm] at he
  have hmul := Int.mul_le_mul_of_nonneg_left he (Int.natCast_nonneg d)
  change (d:Int) * ((s.length:Int) * (-(H:Int))) ≤ (d:Int) * zsum P (fun w => zsum s (h w)) at hmul
  apply Int.ofNat_le.mp
  rw [mass_cast,zcongr (fun _ hw => pad_exact p M hs hn hw),zsum_sub,zsum_mul]
  rw [Int.natCast_mul,Int.natCast_mul]
  have heq : (s.length:Int) * d * H = -((d:Int)*((s.length:Int)*(-(H:Int)))) := by grind
  rw [heq]
  omega

theorem pad_local (p : Points V X P v h G H) (M : Table ι d) {s : List α} {u : List Nat}
    (hs : ∀ x ∈ s, x ∈ V) {a b : α} (ha : a ∈ V) (hb : b ∈ V)
    (ha0 : padded M X (a::s) u = 0) (hbn : padded M X (b::s) u ≠ 0)
    {w : ω} (hw : w ∈ P) :
    G w a b ≤ padCost M X v h (b::s) u w := by
  have hs' : ∀ x ∈ b::s, x ∈ V := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact hs _ hx
  obtain ⟨c,hc⟩ := lift_replace M (v w) (X b) (X a) (p.coord w hw b hb)
    (p.coord w hw a ha) (p.lower w hw b hb a ha) (p.pivot w hw a ha)
  let row := replaceRow (ev M X b) (ev M X a) c
  let rest := s.map (ev M X) ++ u.map (basisRow F)
  have hswap : det M.cols (row::rest) = padded M X (b::s) u := by
    have he := det_linear M.cols [] rest (ev M X b) (ev M X a) c
    change det M.cols (row::rest) = padded M X (b::s) u - c * padded M X (a::s) u at he
    rw [ha0] at he
    rw [he]
    grind
  have hdet : At (v w) (det M.cols (row::rest))
      ((G w b a:Int)+(d:Int)*h w b+(d:Int)*zsum s (h w)) := by
    rw [det,detW]
    apply At.sum
    intro i hi
    have ht := padded_at p M hs hw u (afterCol (fun _ => 1) i)
      (fun j _ => (At.one _).mul (sign_at _ i j))
    exact (((At.one _).mul (hc i hi)).mul ht).lower (by omega)
  rw [hswap] at hdet
  have hlow := hdet.resolve_left hbn
  apply Int.ofNat_le.mp
  rw [pad_exact p M hs' hbn hw,zsum_cons,Int.mul_add,(p.close w hw).sym a ha b hb]
  omega
end

abbrev Tower (ι : Type) := (d : Nat) → Table ι d

structure Eqn (F ι : Type) [Field F] (T : Tower ι) (D : Nat) where
  deg : Nat
  pos : 0 < deg
  cap : deg ≤ D
  form : Covec F (T deg).cols
  nz : ∃ y, form.val y ≠ 0

variable {T : Tower ι}

def zeros (X : α → ι → F) (f : Eqn F ι T D) (x : α) :=
  f.form.val (ev (T f.deg) X x) = 0

def splits (V : List α) (X : α → ι → F) (f : Eqn F ι T D) :=
  ∃ g h : Eqn F ι T D, g.deg+h.deg ≤ f.deg ∧
    ∀ x ∈ V, zeros X f x → zeros X g x ∨ zeros X h x

/-- A finite atom is a single degree-weighted zero trace not covered by two
strictly cheaper positive-degree traces whose total degree is no larger.
For a full monomial table every absolutely reducible equation splits:
project the two factors independently to nonzero base-field polynomials. -/
abbrev Atom (V : List α) (X : α → ι → F) (T : Tower ι) (D : Nat) :=
  { f : Eqn F ι T D // ¬splits V X f }

def atomZeros (V : List α) (X : α → ι → F) (T : Tower ι) (D : Nat)
    (j : Atom V X T D) := zeros X j.1

omit [IsCharP F 0] in
theorem atom_cover (V : List α) (X : α → ι → F) (f : Eqn F ι T D) :
    ∃ J : List (Atom V X T D), J.length ≤ f.deg ∧
      ∀ a ∈ V, zeros X f a → ∃ j ∈ J, atomZeros V X T D j a := by
  by_cases h : splits V X f
  · obtain ⟨g,r,hdeg,hcov⟩ := h
    have hg := g.pos
    have hr := r.pos
    obtain ⟨J,hj,hj'⟩ := atom_cover V X g
    obtain ⟨K,hk,hk'⟩ := atom_cover V X r
    refine ⟨J++K,by rw [List.length_append]; omega,?_⟩
    intro a ha hz
    rcases hcov a ha hz with h₁ | h₂
    · obtain ⟨j,hm,he⟩ := hj' _ ha h₁
      exact ⟨j,List.mem_append.mpr (Or.inl hm),he⟩
    · obtain ⟨j,hm,he⟩ := hk' _ ha h₂
      exact ⟨j,List.mem_append.mpr (Or.inr hm),he⟩
  · exact ⟨[⟨f,h⟩],f.pos,fun _ _ he => ⟨⟨f,h⟩,by simp,he⟩⟩
termination_by f.deg
decreasing_by all_goals omega

/-- The evaluation budget for one outside point. No rank assertion, no
Bézout, no shared interpolant, and no coefficient-height bound are inputs. -/
theorem cut_payment (p : Points V X P v h G H)
    (M : Table ι d) (hm : Rich M) (l : Covec F M.cols)
    (b : α) (hb : b ∈ V) :
    ∃ f : ω → Nat,
      (∀ w ∈ P, ∀ a ∈ V, l.val (ev M X a) = 0 → l.val (ev M X b) ≠ 0 → G w a b ≤ f w) ∧
      mass P f ≤ M.cols.length*d*H := by
  by_cases hnot : l.val (ev M X b) = 0
  · exact ⟨fun _ => 0,fun _ _ _ _ _ hn => False.elim (hn hnot),by simp [mass_const]⟩
  by_cases hz : ∃ a ∈ V, l.val (ev M X a) = 0
  · let A := fun a => a ∈ V ∧ l.val (ev M X a) = 0
    obtain ⟨a,ha,hz⟩ := hz
    have hne : b ≠ a := by intro he; subst a; exact hnot hz
    have hi : independent M.cols (ev M X) [b,a] :=
      lift_pair_independent hm (p.separate b hb a ha hne)
    obtain ⟨t,u,ht,hl,hn,ha0⟩ := interpolate_rows l (ev M X) A hnot (fun _ h' => h'.2)
      ⟨a,⟨ha,hz⟩,hi⟩
    have hs : ∀ x ∈ t, x ∈ V := fun x hx => (ht x hx).1
    have hs' : ∀ x ∈ b::t, x ∈ V := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hb
      · exact hs _ hx
    refine ⟨padCost M X v h (b::t) u,?_,?_⟩
    · intro w hw y hy he' _
      exact pad_local p M hs hy hb (ha0 y ⟨hy,he'⟩) hn hw
    · exact Nat.le_trans (pad_sum p M hs' hn) (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by rw [List.length_cons]; omega)))
  · exact ⟨fun _ => 0,fun _ _ a ha he _ => False.elim (hz ⟨a,ha,he⟩),by simp [mass_const]⟩

theorem eqn_interp (p : Points V X P v h G H) (f : Eqn F ι T D)
    (rich : ∀ d, 0 < d → d ≤ D → Rich (T d))
    (size : ∀ d, 0 < d → d ≤ D → (T d).cols.length ≤ k+2) :
    ∃ A : ω → α → Nat,
      (∀ w ∈ P, ∀ a ∈ V, ∀ b ∈ V, zeros X f a → ¬zeros X f b → G w a b ≤ A w b) ∧
      (∀ b ∈ V, mass P (fun w => A w b) ≤ (k+2+1)*D*H) := by
  have hpay : ∀ b, ∃ c : ω → Nat, b ∈ V →
      (∀ w ∈ P, ∀ a ∈ V, zeros X f a → ¬zeros X f b → G w a b ≤ c w) ∧
      mass P c ≤ (k+2+1)*D*H := by
    intro b
    by_cases hb : b ∈ V
    · obtain ⟨c,hc,hm⟩ := cut_payment p (T f.deg) (rich _ f.pos f.cap) f.form b hb
      refine ⟨c,fun _ => ⟨hc,Nat.le_trans hm ?_⟩⟩
      have hs := size _ f.pos f.cap
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) f.cap)
    · exact ⟨fun _ => 0,fun he => False.elim (hb he)⟩
  obtain ⟨C,hc⟩ := Classical.axiomOfChoice hpay
  exact ⟨fun w b => C b w,fun w hw a ha b hb => (hc b hb).1 w hw a ha,fun b hb => (hc b hb).2⟩

def atom_geometry (p : Points V X P v h G H) (T : Tower ι)
    (hD : 0 < D) (hm : (T D).cols.length = k+2)
    (rich : ∀ d, 0 < d → d ≤ D → Rich (T d))
    (size : ∀ d, 0 < d → d ≤ D → (T d).cols.length ≤ k+2) :
    Geometry V P G (atomZeros V X T D) k D H where
  key := fun x => V.idxOf x
  keyInj := idx_unique V
  close := p.close
  pairHeight := p.sumG
  indep := independent (T D).cols (ev (T D) X)
  perm := fun hp => independent_perm hp
  pair := fun a ha b hb hne => lift_pair_independent (rich D hD (Nat.le_refl _)) (p.separate a ha b hb hne)
  factor := by
    intro s _ hl hi
    obtain ⟨t,_,hy,hzero⟩ := completion_cut hi (by rw [hm]; exact hl)
    let f : Eqn F ι T D := ⟨D,hD,Nat.le_refl D,detCov (T D).cols [] t,hy⟩
    obtain ⟨J,hj,hcover⟩ := atom_cover V X f
    exact ⟨J,hj,fun a ha hnot => hcover a ha (hzero a hnot)⟩
  loss := loss (T D) X v h
  globalLoss := by
    intro s hs hl _
    have hsum := sum_loss p (T D) hs
    rw [hl] at hsum
    exact hsum
  rows := by
    intro s hs hl hi w hw _ hr
    have hn : determinant (T D) X s ≠ 0 := independent_full hi (by rw [hl,hm])
    exact matching_loss p (T D) hs hn hw hr
  interpolate := fun j _ => eqn_interp p j.1 rich size

/-- Finite AD without any Bézout or factorization hypothesis. The curve
test is on finite unsplittable traces, and is automatic from the usual
irreducible-curve estimate on a full homogeneous monomial table. -/
theorem atom_AD (p : Points V X P v h G H) (T : Tower ι)
    (htab : (T D).cols.length = k+2)
    (rich : ∀ d, 0 < d → d ≤ D → Rich (T d))
    (size : ∀ d, 0 < d → d ≤ D → (T d).cols.length ≤ k+2)
    {E : List (Quad α)} {mode : Mode}
    (M N : Nat) (hD : 2 ≤ D) (ht : 336*M*N ≤ D) (hm : 2*(k+2) = (D+1)*(D+2))
    (hn : D^10 ≤ V.length) (nv : V.Nodup) (ne : E.Nodup)
    (properE : ∀ e ∈ E, proper e)
    (vertices : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    (unique : ∀ e ∈ E, ∀ e' ∈ E, ∀ pair ∈ edges e, pair ∈ edges e' → e = e')
    (dense : V.length^2 ≤ M * E.length)
    (curve : ∀ j : Atom V X T D, pop E (doubleZero (zeros X j.1)) ≤ V.length^2 / D^5)
    (support : ∀ w ∈ P, pop E (fun e => 0 < cost mode (G w) e) ≤ V.length^2 / D^21) :
    N * totalCost mode P G E ≤ E.length * H :=
  quad_AD (atom_geometry p T (by omega) htab rich size) M N hD ht hm hn nv ne
    properE vertices unique dense curve support

end
end CapVal101
#print axioms CapVal101.atom_AD
#print axioms CapVal101.atom_geometry
#print axioms CapVal101.atom_cover
#print axioms CapVal101.cut_payment
#print axioms CapVal101.interpolate_rows
#print axioms CapVal101.annihilator_zero
