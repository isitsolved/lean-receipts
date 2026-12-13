import Std
/-!
 #101 finite valuation kernel. An actual alternating determinant over fields
 of characteristic zero, with a finite list of column indices. The expansion
 multiplies each ordered pair of chosen column indices by its comparison
 sign, so repeats cost zero and permutations have their usual signs.
-/
namespace CapVal101
open Lean.Grind Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {F α ι ω : Type} [Field F]

def fs (s : List α) (f : α → F) := (s.map f).sum

@[simp] theorem fs_nil (f : α → F) : fs [] f = 0 := rfl
@[simp] theorem fs_cons (a : α) (s : List α) (f : α → F) :
    fs (a::s) f = f a + fs s f := by simp [fs]

theorem fs_congr {s : List α} {f g : α → F} (h : ∀ a ∈ s, f a = g a) :
    fs s f = fs s g := by unfold fs; rw [List.map_congr_left h]

theorem fs_add (s : List α) (f g : α → F) :
    fs s (fun a => f a + g a) = fs s f + fs s g := by
  induction s with
  | nil => simp; grind
  | cons a s ih => simp only [fs_cons,ih]; grind

theorem fs_sub (s : List α) (f g : α → F) :
    fs s (fun a => f a - g a) = fs s f - fs s g := by
  induction s with
  | nil => simp; grind
  | cons a s ih => simp only [fs_cons,ih]; grind

theorem fs_mul (s : List α) (c : F) (f : α → F) :
    fs s (fun a => c * f a) = c * fs s f := by
  induction s with
  | nil => simp; grind
  | cons a s ih => simp only [fs_cons,ih]; grind

theorem fs_neg (s : List α) (f : α → F) :
    fs s (fun a => - f a) = -fs s f := by
  induction s with
  | nil => simp; grind
  | cons a s ih => simp only [fs_cons,ih]; grind

theorem fs_zero (s : List α) : fs s (fun _ => (0:F)) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [fs_cons,ih]; grind

theorem fs_comm (s : List α) (t : List ι) (f : α → ι → F) :
    fs s (fun x => fs t (fun y => f x y)) = fs t (fun y => fs s (fun x => f x y)) := by
  induction s with
  | nil => simp only [fs_nil,fs_zero]
  | cons x s ih => simp only [fs_cons,fs_add,ih]

abbrev Row (F : Type) := Nat → F

def sign (F : Type) [Field F] (i j : Nat) : F :=
  if i < j then 1 else if j < i then -1 else 0

theorem sign_skew (i j : Nat) : sign F i j = -sign F j i := by
  unfold sign; split <;> split <;> grind

def afterCol (u : Row F) (i : Nat) : Row F := fun j => u j * sign F i j
theorem after_swap (u : Row F) (i j : Nat) :
    afterCol (afterCol u i) j = afterCol (afterCol u j) i := by
  funext t
  simp only [afterCol]
  grind

def detW (cols : List Nat) : List (Row F) → Row F → F
  | [], _ => 1
  | x::t, u => fs cols (fun i => u i * x i * detW cols t (afterCol u i))

def det (cols : List Nat) (t : List (Row F)) : F := detW cols t (fun _ => 1)

def replaceRow (x y : Row F) (c : F) : Row F := fun i => x i - c*y i

theorem detW_linear (C : List Nat) (s t : List (Row F)) (x y : Row F) (c : F) (u : Row F) :
    detW C (s ++ replaceRow x y c :: t) u =
    detW C (s ++ x :: t) u - c * detW C (s ++ y :: t) u := by
  induction s generalizing u with
  | nil =>
    simp only [List.nil_append,detW,←fs_mul,←fs_sub]
    apply fs_congr
    intro i _
    simp only [replaceRow]
    grind
  | cons z s ih =>
    simp only [List.cons_append,detW,←fs_mul,←fs_sub]
    apply fs_congr
    intro i _
    rw [ih]
    grind

theorem det_linear (C : List Nat) (s t : List (Row F)) (x y : Row F) (c : F) :
    det C (s ++ replaceRow x y c :: t) =
    det C (s ++ x :: t) - c * det C (s ++ y :: t) := detW_linear C s t x y c _

theorem detW_flip (C : List Nat) (x y : Row F) (t : List (Row F)) (u : Row F) :
    detW C (x::y::t) u = -detW C (y::x::t) u := by
  simp only [detW,←fs_mul]
  rw [fs_comm C C (fun i j => u i * x i *
    (afterCol u i j * y j * detW C t (afterCol (afterCol u i) j)))]
  rw [←fs_neg]
  apply fs_congr
  intro j _
  rw [←fs_neg]
  apply fs_congr
  intro i _
  rw [after_swap u i j]
  simp only [afterCol]
  rw [sign_skew (F:=F) i j]
  grind

theorem detW_swap (C : List Nat) (s t : List (Row F)) (x y : Row F) (u : Row F) :
    detW C (s ++ x::y::t) u = -detW C (s ++ y::x::t) u := by
  induction s generalizing u with
  | nil => exact detW_flip C x y t u
  | cons z s ih =>
    simp only [List.cons_append,detW]
    rw [←fs_neg]
    apply fs_congr
    intro i _
    rw [ih]
    grind

theorem det_swap (C : List Nat) (s t : List (Row F)) (x y : Row F) :
    det C (s ++ x::y::t) = -det C (s ++ y::x::t) := detW_swap C s t x y _

theorem perm_zero (C : List Nat) {s t : List (Row F)} (hp : s.Perm t) (u v : List (Row F)) :
    det C (u ++ (s ++ v)) = 0 ↔ det C (u ++ (t ++ v)) = 0 := by
  induction hp generalizing u with
  | nil => simp
  | cons x _ ih =>
    simpa only [List.append_assoc,List.nil_append,List.cons_append] using ih (u ++ [x])
  | swap a b s =>
    simp only [List.cons_append]
    rw [det_swap C u]
    grind
  | trans _ _ h₁ h₂ => exact (h₁ u).trans (h₂ u)

variable [IsCharP F 0]

theorem det_repeat (C : List Nat) (s t : List (Row F)) (x : Row F) (h : x ∈ s ++ t) :
    det C (s ++ x :: t) = 0 := by
  have p : (s ++ x::t).Perm (x::(s++t)) := List.perm_middle
  obtain ⟨l,r,hl⟩ := List.mem_iff_append.mp h
  have p' : (s ++ t).Perm (x::(l++r)) := by rw [hl]; exact List.perm_middle
  have e := perm_zero C (p.trans (p'.cons x)) [] []
  simp only [List.nil_append,List.append_nil] at e
  apply e.mpr
  have h' := det_swap C [] (l++r) x x
  simp only [List.nil_append] at h'
  grind


section
omit [IsCharP F 0]

def zsum (s : List α) (f : α → Int) : Int := (s.map f).sum
@[simp] theorem zsum_nil (f : α → Int) : zsum [] f = 0 := rfl
@[simp] theorem zsum_cons (x : α) (s : List α) (f : α → Int) :
    zsum (x::s) f = f x + zsum s f := by simp [zsum]
theorem zsum_add (s : List α) (f g : α → Int) :
    zsum s (fun a => f a + g a) = zsum s f + zsum s g := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [zsum_cons,ih]; omega
theorem zsum_sub (s : List α) (f g : α → Int) :
    zsum s (fun a => f a - g a) = zsum s f - zsum s g := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [zsum_cons,ih]; omega
theorem zsum_mul (s : List α) (c : Int) (f : α → Int) :
    zsum s (fun a => c * f a) = c * zsum s f := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [zsum_cons,ih,Int.mul_add]
theorem zsum_mono {s : List α} {f g : α → Int} (h : ∀ a ∈ s, f a ≤ g a) :
    zsum s f ≤ zsum s g := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [zsum_cons,zsum_cons]
    exact Int.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem zsum_zero (s : List α) : zsum s (fun _ => 0) = 0 := by
  induction s <;> simp_all

/-- Zero is handled by 'At' rather than an artificial finite value. -/
structure Place (F : Type) [Field F] where
  ord : F → Int
  one : ord 1 = 0
  prod : ∀ x y, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  diff : ∀ x y t, (x=0 ∨ t ≤ ord x) → (y=0 ∨ t ≤ ord y) → x-y=0 ∨ t ≤ ord (x-y)

def At (v : Place F) (x : F) (t : Int) := x=0 ∨ t ≤ v.ord x
variable {v : Place F} {x y : F} {t u : Int}
theorem At.lower (hx : At v x t) (h : u ≤ t) : At v x u := by
  rcases hx with hx|hx
  · exact Or.inl hx
  · exact Or.inr (Int.le_trans h hx)
theorem At.zero (v : Place F) (t : Int) : At v 0 t := Or.inl rfl
theorem At.one (v : Place F) : At v 1 0 := Or.inr (by rw [v.one]; omega)
theorem At.sub (hx : At v x t) (hy : At v y t) : At v (x-y) t := v.diff x y t hx hy
theorem At.neg (hx : At v x t) : At v (-x) t := by
  rw [show -x = 0-x by grind]
  exact (At.zero _ _).sub hx
theorem At.add (hx : At v x t) (hy : At v y t) : At v (x+y) t := by
  rw [show x+y = x-(-y) by grind]
  exact hx.sub hy.neg
theorem At.mul (hx : At v x t) (hy : At v y u) : At v (x*y) (t+u) := by
  by_cases ha : x=0
  · exact Or.inl (by grind)
  by_cases hb : y=0
  · exact Or.inl (by grind)
  exact Or.inr (by rw [v.prod _ _ ha hb]; exact Int.add_le_add (hx.resolve_left ha) (hy.resolve_left hb))
theorem At.cancel (hx : At v (x*y) t) (hn : x ≠ 0) (he : v.ord x = u) :
    At v y (t-u) := by
  by_cases hz : y=0
  · exact Or.inl hz
  have h := hx.resolve_left (by grind)
  rw [v.prod _ _ hn hz,he] at h
  exact Or.inr (by omega)

theorem At.sum {s : List α} {f : α → F} (h : ∀ a ∈ s, At v (f a) t) :
    At v (fs s f) t := by
  induction s with
  | nil => exact At.zero _ _
  | cons a s ih =>
    rw [fs_cons]
    exact (h a (by simp)).add (ih fun x hx => h x (by simp [hx]))

theorem sign_at (v : Place F) (i j : Nat) : At v (sign F i j) 0 := by
  unfold sign; split
  · exact At.one _
  · split
    · exact (At.one _).neg
    · exact At.zero _ _

theorem detW_at {C : List Nat} (s : List α) (R : α → Row F) (b : α → Int)
    (z : Row F) (hz : ∀ i ∈ C, At v (z i) 0)
    (hr : ∀ a ∈ s, ∀ i ∈ C, At v (R a i) (b a)) :
    At v (detW C (s.map R) z) (zsum s b) := by
  induction s generalizing z with
  | nil => exact At.one _
  | cons a s ih =>
    rw [List.map_cons,detW,zsum_cons]
    apply At.sum
    intro i hi
    have hu : ∀ j ∈ C, At v (afterCol z i j) 0 := fun j hj => (hz j hj).mul (sign_at _ i j)
    have hs := ih _ hu (fun x hx => hr x (by simp [hx]))
    exact (((hz i hi).mul (hr a (by simp) i hi)).mul hs).lower (by omega)

theorem det_at {C : List Nat} (s : List α) (R : α → Row F) (b : α → Int)
    (hr : ∀ a ∈ s, ∀ i ∈ C, At v (R a i) (b a)) :
    At v (det C (s.map R)) (zsum s b) := detW_at s R b _ (fun _ _ => At.one _) hr

/-- Every expression integral outside the chosen support has nonpositive
sum of orders inside it. Only polynomial expressions in input coordinates
are requested below. -/
structure Regular (F : Type) [Field F] where
  ok : F → Prop
  zero : ok 0
  one : ok 1
  sub : ∀ {x y}, ok x → ok y → ok (x-y)
  mul : ∀ {x y}, ok x → ok y → ok (x*y)

theorem Regular.neg (r : Regular F) (h : r.ok x) : r.ok (-x) := by
  rw [show -x = 0-x by grind]
  exact r.sub r.zero h
theorem Regular.add (r : Regular F) (h : r.ok x) (h' : r.ok y) : r.ok (x+y) := by
  rw [show x+y = x-(-y) by grind]
  exact r.sub h (r.neg h')
theorem Regular.sum (r : Regular F) {s : List α} {f : α → F} (h : ∀ a ∈ s, r.ok (f a)) :
    r.ok (fs s f) := by
  induction s with
  | nil => exact r.zero
  | cons a s ih =>
    rw [fs_cons]
    exact r.add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem Regular.sign (r : Regular F) (i j : Nat) : r.ok (CapVal101.sign F i j) := by
  unfold CapVal101.sign; split
  · exact r.one
  · split
    · exact r.neg r.one
    · exact r.zero

theorem Regular.detW (r : Regular F) {C : List Nat} (s : List α) (R : α → Row F)
    (z : Row F) (hz : ∀ i ∈ C, r.ok (z i)) (hr : ∀ a ∈ s, ∀ i ∈ C, r.ok (R a i)) :
    r.ok (CapVal101.detW C (s.map R) z) := by
  induction s generalizing z with
  | nil => exact r.one
  | cons a s ih =>
    rw [List.map_cons,CapVal101.detW]
    apply r.sum
    intro i hi
    exact r.mul (r.mul (hz i hi) (hr a (by simp) i hi))
      (ih _ (fun j hj => r.mul (hz j hj) (r.sign i j)) (fun x hx => hr x (by simp [hx])))
theorem Regular.det (r : Regular F) {C : List Nat} (s : List α) (R : α → Row F)
    (hr : ∀ a ∈ s, ∀ i ∈ C, r.ok (R a i)) :
    r.ok (CapVal101.det C (s.map R)) := r.detW s R _ (fun _ _ => r.one) hr

end

section
omit [IsCharP F 0]

theorem fs_perm {s t : List α} (hp : s.Perm t) (f : α → F) : fs s f = fs t f := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp only [fs_cons,ih]
  | swap a b s => simp only [fs_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem fs_vanish {s : List α} {f : α → F} (h : ∀ a ∈ s, f a = 0) : fs s f = 0 := by
  rw [fs_congr h,fs_zero]

theorem fs_one {C : List Nat} (nd : C.Nodup) {i : Nat} (hi : i ∈ C)
    {f : Nat → F} (h : ∀ j ∈ C, j ≠ i → f j = 0) : fs C f = f i := by
  rw [fs_perm (List.perm_cons_erase hi),fs_cons]
  rw [fs_vanish (s:=C.erase i) (by
    intro j hj
    exact h j (List.mem_of_mem_erase hj) (by intro he; subst j; exact nd.not_mem_erase hj))]
  grind

theorem fs_two {C : List Nat} (nd : C.Nodup) {i j : Nat} (hi : i ∈ C) (hj : j ∈ C)
    (hne : i ≠ j) {f : Nat → F} (h : ∀ k ∈ C, k ≠ i → k ≠ j → f k = 0) :
    fs C f = f i + f j := by
  rw [fs_perm (List.perm_cons_erase hi),fs_cons]
  congr 1
  exact fs_one (nd.erase i) ((List.mem_erase_of_ne hne.symm).mpr hj)
    (fun k hk => h k (List.mem_of_mem_erase hk) (by intro he; subst k; exact nd.not_mem_erase hk))

theorem sign_ne {i j : Nat} (hne : i ≠ j) : sign F i j ≠ 0 := by
  unfold sign; split <;> grind

def wedge (x y : ι → F) (i j : ι) := x i * y j - x j * y i

theorem detW_two {C : List Nat} (nd : C.Nodup) {i j : Nat} (hi : i ∈ C) (hj : j ∈ C)
    (hne : i ≠ j) {u x y : Row F} (hu : ∀ k ∈ C, k ≠ i → k ≠ j → u k = 0) :
    detW C [x,y] u = u i * u j * sign F i j * wedge x y i j := by
  rw [detW,fs_two nd hi hj hne (by
    intro k hk hki hkj; rw [hu k hk hki hkj]; grind)]
  have h1 : detW C [y] (afterCol u i) = u j * sign F i j * y j := by
    rw [detW,fs_one nd hj (by
      intro k hk hkj
      by_cases he : k = i
      · subst k; simp only [afterCol,sign, Nat.lt_irrefl, if_false]; grind
      · simp only [afterCol,hu k hk he hkj]; grind)]
    simp only [afterCol,detW]
    grind
  have h2 : detW C [y] (afterCol u j) = u i * sign F j i * y i := by
    rw [detW,fs_one nd hi (by
      intro k hk hki
      by_cases he : k = j
      · subst k; simp only [afterCol,sign, Nat.lt_irrefl, if_false]; grind
      · simp only [afterCol,hu k hk hki he]; grind)]
    simp only [afterCol,detW]
    grind
  rw [h1,h2,sign_skew (F:=F) j i]
  unfold wedge
  grind

def basisRow (F : Type) [Field F] (i : Nat) : Row F := fun j => if i = j then 1 else 0

theorem detW_fill {C : List Nat} (nd : C.Nodup) {i j : Nat} (hi : i ∈ C) (hj : j ∈ C)
    {x y : Row F} (hw : wedge x y i j ≠ 0) (s : List Nat) (u : Row F)
    (hs : (i::j::s).Nodup) (sub : ∀ k ∈ s, k ∈ C)
    (hn : ∀ k ∈ i::j::s, u k ≠ 0) (hz : ∀ k ∈ C, k ∉ i::j::s → u k = 0) :
    detW C (s.map (basisRow F) ++ [x,y]) u ≠ 0 := by
  induction s generalizing u with
  | nil =>
    have hij : i ≠ j := by simpa using hs
    rw [List.map_nil,List.nil_append,detW_two nd hi hj hij (by
      intro k hk hki hkj; exact hz k hk (by simp [hki,hkj]))]
    have hu := hn i (by simp)
    have hv := hn j (by simp)
    have hsign : sign F i j ≠ 0 := sign_ne hij
    grind
  | cons a s ih =>
    have ha := sub a (by simp)
    have hm : a ∉ i::j::s := by simp at hs ⊢; grind
    have hs' : (i::j::s).Nodup := by simp at hs ⊢; grind
    have hp : ∀ k ∈ i::j::s, afterCol u a k ≠ 0 := by
      intro k hk
      have hne : a ≠ k := fun he => hm (he.symm ▸ hk)
      have hu := hn k (by simp at hk ⊢; grind)
      have hsign : sign F a k ≠ 0 := sign_ne hne
      unfold afterCol; grind
    have hq : ∀ k ∈ C, k ∉ i::j::s → afterCol u a k = 0 := by
      intro k hk hka
      by_cases he : k=a
      · subst k; simp only [afterCol,sign,Nat.lt_irrefl,if_false]; grind
      · have hu := hz k hk (by simp at hka ⊢; grind)
        unfold afterCol; grind
    have htail := ih _ hs' (fun k hk => sub k (by simp [hk])) hp hq
    rw [List.map_cons,List.cons_append,detW,fs_one nd ha (by
      intro k _ hka; simp only [basisRow,if_neg hka.symm]; grind)]
    have hu := hn a (by simp)
    simp only [basisRow,if_true]
    grind

def independent (C : List Nat) (R : α → Row F) (s : List α) :=
  ∃ t : List (Row F), s.length + t.length = C.length ∧ det C (s.map R ++ t) ≠ 0

theorem independent_perm {C : List Nat} {R : α → Row F} {s t : List α} (hp : s.Perm t) :
    independent C R s ↔ independent C R t := by
  unfold independent
  have hDET : ∀ u : List (Row F), det C (s.map R ++ u) = 0 ↔ det C (t.map R ++ u) = 0 :=
    fun u => perm_zero C (hp.map R) [] u
  simp only [hp.length_eq,ne_eq,hDET]

theorem independent_full {C : List Nat} {R : α → Row F} {s : List α} (hs : independent C R s)
    (hl : s.length = C.length) : det C (s.map R) ≠ 0 := by
  obtain ⟨t,ht,hd⟩ := hs
  have he : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [he] using hd

theorem independent_pair {C : List Nat} (nd : C.Nodup) {R : α → Row F} {a b : α}
    {i j : Nat} (hi : i ∈ C) (hj : j ∈ C) (hw : wedge (R a) (R b) i j ≠ 0) :
    independent C R [a,b] := by
  have hij : i ≠ j := by intro h; subst j; unfold wedge at hw; grind
  let s := (C.erase i).erase j
  have hp : C.Perm (i::j::s) := (List.perm_cons_erase hi).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne hij.symm).mpr hj)).cons i)
  have h := detW_fill nd hi hj hw s (fun _ => 1) (hp.nodup nd)
    (fun k hk => hp.mem_iff.mpr (by simp [hk])) (fun _ _ => by grind)
    (fun k hk hmem => False.elim (hmem (hp.mem_iff.mp hk)))
  refine ⟨s.map (basisRow F),?_,?_⟩
  · have hl := hp.length_eq
    simp only [List.length_cons,List.length_nil,List.length_map] at hl ⊢
    omega
  · have hm : ([a,b].map R ++ s.map (basisRow F)).Perm (s.map (basisRow F) ++ [R a,R b]) :=
      List.perm_append_comm
    have hne := perm_zero C hm [] []
    simp only [List.nil_append,List.append_nil] at hne
    exact fun hz => h (hne.mp hz)
end

theorem det_nodup {C : List Nat} {s : List α} {R : α → Row F} (h : det C (s.map R) ≠ 0) :
    s.Nodup := by
  suffices ∀ (u t : List α), det C ((u++t).map R) ≠ 0 → t.Nodup from this [] s h
  intro u t
  induction t generalizing u with
  | nil => simp
  | cons x t ih =>
    intro hd
    apply List.nodup_cons.mpr
    constructor
    · intro hx
      rw [List.map_append,List.map_cons] at hd
      exact hd (det_repeat C _ _ _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x,hx,rfl⟩))))
    · apply ih (u++[x])
      simpa using hd


/-- Targets are left unchanged. This permits all selected source rows to be
replaced simultaneously, even when the target already lies in the prefix. -/
theorem det_displace (C : List Nat) {s : List α} (R T : α → Row F)
    (h : ∀ a ∈ s, T a = R a ∨ ∃ b ∈ s, b ≠ a ∧ T b = R b ∧
        ∃ c, T a = replaceRow (R a) (R b) c) :
    det C (s.map T) = det C (s.map R) := by
  suffices ∀ u t, u ++ t = s → det C (s.map T) = det C (u.map T ++ t.map R) by
    exact this [] s rfl
  intro u t
  induction t generalizing u with
  | nil =>
    intro e
    simp only [List.append_nil] at e
    simp [e]
  | cons a t ih =>
    intro e
    have he : (u ++ [a]) ++ t = s := by simpa using e
    have h' := ih (u ++ [a]) he
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,
      List.nil_append] at h'
    rw [h',List.map_cons]
    rcases h a (by rw [←e]; simp) with ha | ⟨b,hb,hne,ht,c,hc⟩
    · rw [ha]
    · have hmem : R b ∈ u.map T ++ t.map R := by
        rw [←e,List.mem_append,List.mem_cons] at hb
        rcases hb with hu | heq | ht'
        · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b,hu,ht⟩))
        · exact False.elim (hne heq)
        · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b,ht',rfl⟩))
      rw [hc,det_linear,det_repeat C _ _ _ hmem]
      grind

section
omit [IsCharP F 0]

def word (x : ι → F) (s : List ι) := (s.map x).prod

@[simp] theorem word_nil (x : ι → F) : word x [] = 1 := rfl
@[simp] theorem word_cons (x : ι → F) (i : ι) (s : List ι) :
    word x (i::s) = x i * word x s := by simp [word]
theorem word_pure (x : ι → F) (i : ι) (d : Nat) :
    word x (List.replicate d i) = (x i)^d := by
  induction d with
  | zero => simp [word]; grind
  | succ d ih => rw [List.replicate_succ,word_cons,ih]; grind

theorem word_at (v : Place F) (x : ι → F) (s : List ι) {p : Int}
    (h : ∀ i, At v (x i) p) :
    At v (word x s) ((s.length : Int) * p) := by
  induction s with
  | nil => simpa using At.one v
  | cons a s ih =>
    rw [word_cons,List.length_cons,Int.natCast_add,Int.add_mul]
    exact ((h a).mul ih).lower (by simp; omega)

theorem Regular.word (r : Regular F) (x : ι → F) (s : List ι) (h : ∀ i, r.ok (x i)) :
    r.ok (CapVal101.word x s) := by
  induction s with
  | nil => exact r.one
  | cons a s ih => exact r.mul (h a) ih

theorem at_pow (v : Place F) (x : F) (d : Nat) {p : Int}
    (h : At v x p) : At v (x^d) ((d : Int)*p) := by
  have h' := word_at v (fun _ : Unit => x) (List.replicate d ()) (fun _ => h)
  rw [word_pure,List.length_replicate] at h'
  exact h'

theorem power_exact (v : Place F) (x : F) (d : Nat) (h : x ≠ 0) :
    x^d ≠ 0 ∧ v.ord (x^d) = (d:Int) * v.ord x := by
  induction d with
  | zero => rw [show x^0=1 by grind,v.one]; simp; grind
  | succ d ih =>
    rw [show x^(d+1)= x^d*x by grind,v.prod _ _ ih.1 h,ih.2,Int.natCast_add,Int.add_mul]
    exact ⟨by grind, by simp⟩

/-- Homogeneous coordinate differences inherit the wedge precision. -/
theorem scaled_word (v : Place F) (x y : ι → F) (s : List ι) (r : ι)
    {p q g : Int} (hx : ∀ i, At v (x i) p) (hy : ∀ i, At v (y i) q)
    (hw : ∀ i j, At v (wedge x y i j) (g+p+q)) :
    At v ((y r)^s.length * word x s - (x r)^s.length * word y s)
      (g + (s.length:Int) * (p+q)) := by
  induction s with
  | nil =>
    rw [word_nil,word_nil,List.length_nil,show (y r)^0*1 - (x r)^0*1 = 0 by grind]
    exact At.zero _ _
  | cons i s ih =>
    rw [List.length_cons,word_cons,word_cons]
    have h₁ := ((hy r).mul (hx i)).mul ih
    have h₂ := (hw i r).mul ((at_pow v (x r) s.length (hx r)).mul (word_at v y s hy))
    have he : (y r)^(s.length+1) * (x i * word x s) - (x r)^(s.length+1) * (y i * word y s) =
        (y r*x i)*((y r)^s.length * word x s - (x r)^s.length * word y s) +
        wedge x y i r * ((x r)^s.length * word y s) := by
      unfold wedge
      rw [show (y r)^(s.length+1)=(y r)^s.length*y r by grind,
        show (x r)^(s.length+1)=(x r)^s.length*x r by grind]
      grind
    rw [he, Int.natCast_add, Int.add_mul]
    apply At.add
    · exact h₁.lower (by simp; omega)
    · exact h₂.lower (by rw [Int.mul_add]; simp; omega)

structure Table (ι : Type) (d : Nat) where
  cols : List Nat
  nd : cols.Nodup
  mon : Nat → List ι
  degree : ∀ i ∈ cols, (mon i).length = d

variable {d : Nat}

def liftRow (M : Table ι d) (x : ι → F) : Row F := fun i => word x (M.mon i)

theorem lift_at (M : Table ι d) (v : Place F) (x : ι → F)
    {p : Int} (hx : ∀ i, At v (x i) p) :
    ∀ i ∈ M.cols, At v (liftRow M x i) ((d:Int) * p) := by
  intro i hi
  have h := word_at v x (M.mon i) hx
  rw [M.degree i hi] at h
  exact h

theorem lift_replace (M : Table ι d) (v : Place F) (x y : ι → F)
    {p q g : Int} (hx : ∀ i, At v (x i) p) (hy : ∀ i, At v (y i) q)
    (hw : ∀ i j, At v (wedge x y i j) (g+p+q))
    (hit : ∃ r, y r ≠ 0 ∧ v.ord (y r) = q) :
    ∃ c : F, ∀ i ∈ M.cols, At v (replaceRow (liftRow M x) (liftRow M y) c i)
       (g + (d:Int)*p) := by
  obtain ⟨r,hr,hq⟩ := hit
  obtain ⟨hn,hord⟩ := power_exact v (y r) d hr
  rw [hq] at hord
  refine ⟨(x r)^d / (y r)^d, ?_⟩
  intro i hi
  have hs := scaled_word v x y (M.mon i) r hx hy hw
  rw [M.degree i hi] at hs
  have he : (y r)^d * word x (M.mon i) - (x r)^d * word y (M.mon i) =
      (y r)^d * replaceRow (liftRow M x) (liftRow M y) ((x r)^d / (y r)^d) i := by
    unfold replaceRow liftRow
    have hdiv : (y r)^d * ((x r)^d / (y r)^d) = (x r)^d := by grind
    grind
  rw [he] at hs
  exact (hs.cancel hn hord).lower (by rw [Int.mul_add]; omega)

theorem wedge_triangle (v : Place F) (x y z : ι → F) {p q r g : Int}
    (hx : ∀ i, At v (x i) p) (hz : ∀ i, At v (z i) r)
    (hit : ∃ i, y i ≠ 0 ∧ v.ord (y i) = q)
    (hxy : ∀ i j, At v (wedge y x i j) (g+q+p))
    (hyz : ∀ i j, At v (wedge y z i j) (g+q+r)) :
    ∀ j k, At v (wedge x z j k) (g+p+r) := by
  obtain ⟨l,hl,hq⟩ := hit
  intro j k
  have he : y l * wedge x z j k =
      x j * wedge y z l k - x k * wedge y z l j - z l * wedge y x j k := by
    unfold wedge; grind
  have h : At v (y l * wedge x z j k) (g+p+q+r) := by
    rw [he]
    exact ((((hx j).mul (hyz l k)).sub ((hx k).mul (hyz l j))).lower (by omega)).sub
      (((hz l).mul (hxy j k)).lower (by omega))
  exact (h.cancel hl hq).lower (by omega)

end

section
omit [IsCharP F 0]

theorem word_perm (x : ι → F) {s t : List ι} (hp : s.Perm t) :
    word x s = word x t := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp only [word_cons,ih]
  | swap a b s => simp only [word_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

structure Rich {d : Nat} (M : Table ι d) : Prop where
  pos : 0 < d
  pure : ∀ i, ∃ p ∈ M.cols, M.mon p = List.replicate d i
  mixed : ∀ i j, ∃ q ∈ M.cols, (M.mon q).Perm (j :: List.replicate (d-1) i)

theorem pow_nonzero {x : F} (hx : x ≠ 0) (d : Nat) : x^d ≠ 0 := by
  induction d with
  | zero => rw [show x^0=1 by grind]; grind
  | succ d ih => rw [show x^(d+1)=x^d*x by grind]; grind

theorem pow_vanish (F : Type) [Field F] {d : Nat} (h : 0 < d) : (0:F)^d = 0 := by
  cases d with
  | zero => omega
  | succ d => grind

theorem mixed_wedge {d : Nat} {M : Table ι d} (hM : Rich M)
    {x y : ι → F} {i j : ι} (hw : wedge x y i j ≠ 0)
    (hx : x i ≠ 0) (hy : y i ≠ 0) :
    ∃ p ∈ M.cols, ∃ q ∈ M.cols, wedge (liftRow M x) (liftRow M y) p q ≠ 0 := by
  obtain ⟨p,hp,ep⟩ := hM.pure i
  obtain ⟨q,hq,eq⟩ := hM.mixed i j
  refine ⟨p,hp,q,hq,?_⟩
  have ex : x i ^ d = x i ^ (d-1) * x i := by
    have h := hM.pos
    calc
      _ = x i ^ (d-1+1) := by rw [Nat.sub_add_cancel h]
      _ = _ := by grind
  have ey : y i ^ d = y i ^ (d-1) * y i := by
    have h := hM.pos
    calc
      _ = y i ^ (d-1+1) := by rw [Nat.sub_add_cancel h]
      _ = _ := by grind
  have hxy := pow_nonzero hx (d-1)
  have hyx := pow_nonzero hy (d-1)
  have e : wedge (liftRow M x) (liftRow M y) p q =
      (x i^(d-1) * y i^(d-1))*wedge x y i j := by
    simp only [wedge,liftRow,ep,word_perm x eq,word_perm y eq,word_pure,word_cons,ex,ey]
    grind
  rw [e]
  grind

theorem lifted_pair {d : Nat} {M : Table ι d} (hM : Rich M)
    {x y : ι → F} {i j : ι} (hw : wedge x y i j ≠ 0) :
    ∃ p ∈ M.cols, ∃ q ∈ M.cols, wedge (liftRow M x) (liftRow M y) p q ≠ 0 := by
  by_cases hi : x i ≠ 0 ∧ y i ≠ 0
  · exact mixed_wedge hM hw hi.1 hi.2
  by_cases hj : x j ≠ 0 ∧ y j ≠ 0
  · have hw' : wedge x y j i ≠ 0 := by unfold wedge at *; grind
    exact mixed_wedge hM hw' hj.1 hj.2
  obtain ⟨p,hp,ep⟩ := hM.pure i
  obtain ⟨q,hq,eq⟩ := hM.pure j
  refine ⟨p,hp,q,hq,?_⟩
  simp only [wedge,liftRow,ep,eq,word_pure]
  have hz := pow_vanish F hM.pos
  unfold wedge at hw
  by_cases hxi : x i = 0
  · have hij : x j ≠ 0 := by grind
    have hyi : y i ≠ 0 := by grind
    have hn := pow_nonzero hij d
    have hm := pow_nonzero hyi d
    grind
  · have hyi : y i = 0 := by grind
    have hyj : y j ≠ 0 := by grind
    have hn := pow_nonzero hxi d
    have hm := pow_nonzero hyj d
    grind

theorem lift_pair_independent {d : Nat} {M : Table ι d} (hM : Rich M)
    {X : α → ι → F} {a b : α} (hw : ∃ i j, wedge (X a) (X b) i j ≠ 0) :
    independent M.cols (fun x => liftRow M (X x)) [a,b] := by
  obtain ⟨i,j,hij⟩ := hw
  obtain ⟨p,hp,q,hq,h⟩ := lifted_pair hM hij
  exact independent_pair M.nd hp hq h

theorem completion_cut {C : List Nat} {R : α → Row F} {s : List α}
    (hs : independent C R s) (hl : s.length < C.length) :
    ∃ t : List (Row F), t.length+1=C.length ∧ (∃ y, det C (y::t) ≠ 0) ∧
      ∀ a, ¬independent C R (a::s) → det C (R a :: t) = 0 := by
  obtain ⟨u,hu,hdet⟩ := hs
  cases u with
  | nil => simp at hu; omega
  | cons y u =>
    rw [List.length_cons] at hu
    refine ⟨s.map R ++ u,by rw [List.length_append,List.length_map]; omega,⟨y,?_⟩,?_⟩
    · have h := perm_zero C (List.perm_middle (l₁:=s.map R) (l₂:=u) (a:=y)) [] []
      simp only [List.nil_append,List.append_nil] at h
      exact fun hz => hdet (h.mpr hz)
    · intro a ha
      apply Classical.byContradiction
      intro hne
      exact ha ⟨u,by rw [List.length_cons]; omega,hne⟩
end

end
end CapVal101
#print axioms CapVal101.det_displace
#print axioms CapVal101.det_at
#print axioms CapVal101.det_nodup
#print axioms CapVal101.lift_replace
#print axioms CapVal101.wedge_triangle
#print axioms CapVal101.lift_pair_independent
#print axioms CapVal101.completion_cut

