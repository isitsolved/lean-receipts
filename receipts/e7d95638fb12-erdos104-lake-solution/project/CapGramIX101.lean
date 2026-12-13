import CapTraceIX101

/- Elementary ordered-field form of the projection trace bound. No
spectral theorem, compactness, square roots or complex operators. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101
open CapWide101 (cnt cnt_zero cnt_succ cnt_add cnt_mul cnt_nonneg cnt_pos cnt_mono)
noncomputable section
set_option maxHeartbeats 1800000
variable {R β γ δ : Type} [Field R] {s : List β} {t : List γ}
  {x y h : γ → R} {S B : List (γ → R)} {k a : R}


theorem fsR (s : List β) (k : R) (f : β → R) :
    fs s (fun i => f i * k) = fs s f * k :=
  CapRank101.mass_mul_right _ _ _

theorem fsK (s : List β) (k : R) : fs s (fun _ => k)=cnt R s.length*k :=
  CapWide101.mass_const _ _

theorem fsA (s t : List β) (f : β → R) :
    fs (s++t) f=fs s f+fs t f := CapRank101.mass_append _ _ _

theorem fsM (s : List β) (f : β → γ) (g : γ → R) :
    fs (s.map f) g = fs s (fun i => g (f i)) := by simp [fs,Function.comp_def]

theorem fsF (s : List β) (f : β → List γ) (g : γ → R) :
    fs (s.flatMap f) g = fs s (fun i => fs (f i) g) := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [List.flatMap_cons,fsA,fs_cons,ih]

def dot (t : List γ) (x y : γ → R) := fs t (fun i => x i*y i)

theorem dot_flip (t : List γ) (x y : γ → R) : dot t x y=dot t y x :=
  fs_congr (fun _ _ => by grind)

theorem dot_sub (t : List γ) (a : R) (x y h : γ → R) :
    dot t (fun i => x i-a*h i) y = dot t x y-a*dot t h y := by
  unfold dot
  rw [←fs_mul,←fs_sub]
  exact fs_congr (fun _ _ => by grind)

def slope (t : List γ) (h x : γ → R) := dot t x h / dot t h h

def dropDir (t : List γ) (h x : γ → R) := fun i => x i-slope t h x*h i

def InSpan (t : List γ) (B : List (γ → R)) (x : γ → R) :=
  ∀ f, (∀ y ∈ B, dot t f y=0) → dot t f x=0

def trace (t : List γ) (S : List (γ → R)) := fs S (fun x => dot t x x)
def cross (t : List γ) (S T : List (γ → R)) :=
  fs S (fun x => fs T (fun y => dot t x y * dot t x y))

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem fs_nonnegative {f : β → R} (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ fs s f :=
  CapRank101.mass_nonneg _ h

theorem fs_le {f g : β → R} (h : ∀ x ∈ s, f x ≤ g x) : fs s f ≤ fs s g :=
  CapRank101.mass_le _ h

theorem fs_each {f : β → R} (h : ∀ x ∈ s, 0 ≤ f x) {i : β} (hi : i ∈ s) : f i ≤ fs s f := by
  induction s with
  | nil => simp at hi
  | cons x s ih =>
    have h' : ∀ x ∈ s, 0 ≤ f x := fun _ hx => h _ (List.mem_cons_of_mem _ hx)
    rw [fs_cons]
    rcases List.mem_cons.mp hi with rfl|hm
    · have := fs_nonnegative h'; grind
    · have := h x (by simp); have := ih h' hm; grind

theorem sq_pos101 (a : R) : 0 ≤ a*a := by
  have := OrderedRing.sq_nonneg (a:=a)
  grind

theorem dot_pos (t : List γ) (x : γ → R) : 0 ≤ dot t x x :=
  fs_nonnegative (fun _ _ => sq_pos101 _)

theorem dot_vanish (hz : dot t h h=0) (x : γ → R) : dot t x h=0 := by
  apply fs_vanish
  intro i hi
  have hu := fs_each (s:=t) (f:=fun j => h j*h j) (fun _ _ => sq_pos101 _) hi
  have hl := sq_pos101 (h i)
  unfold dot at hz
  have he : h i * h i=0 := by grind
  have hi' : h i=0 := by grind
  rw [hi']
  grind

theorem slope_cancel (t : List γ) (h x : γ → R) :
    slope t h x*dot t h h=dot t x h := by
  by_cases hz : dot t h h=0
  · rw [hz,dot_vanish hz x]
    grind
  exact Field.div_mul_cancel hz

theorem drop_zero (t : List γ) (h x : γ → R) : dot t (dropDir t h x) h=0 := by
  unfold dropDir
  rw [dot_sub,slope_cancel]
  grind

theorem drop_adjoint (t : List γ) (h x y : γ → R) :
    dot t (dropDir t h x) y = dot t x (dropDir t h y) := by
  unfold dropDir
  rw [dot_sub,dot_flip t x (fun i => y i-slope t h y*h i),dot_sub,dot_flip t y x,dot_flip t h y,dot_flip t h x,
    ←slope_cancel t h x,←slope_cancel t h y]
  grind

theorem drop_gram (t : List γ) (h x y : γ → R) :
    dot t x y = dot t (dropDir t h x) (dropDir t h y)+
      slope t h x*slope t h y*dot t h h := by
  have hp := drop_zero t h y
  rw [show dropDir t h x = (fun i => x i-slope t h x*h i) from rfl,
    dot_sub,dot_flip t h (dropDir t h y),hp,
    show dot t x (dropDir t h y)=dot t (dropDir t h x) y from (drop_adjoint _ _ _ _).symm,
    show dropDir t h x = (fun i => x i-slope t h x*h i) from rfl,
    dot_sub,dot_flip t h y,←slope_cancel t h y]
  grind

theorem drop_span (hs : InSpan t (h::B) x) :
    InSpan t (B.map (dropDir t h)) (dropDir t h x) := by
  intro f hf
  rw [←drop_adjoint]
  apply hs
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hm
  · exact drop_zero _ _ _
  · rw [drop_adjoint]
    exact hf _ (List.mem_map.mpr ⟨_,hm,rfl⟩)


/-- A nonnegative weighted quadratic form, including repeated rows. -/
theorem gram_psd (S : List β) (t : List γ) (f : β → γ → R) (u : β → R) :
    0 ≤ fs S (fun x => fs S (fun y => u x*u y*dot t (f x) (f y))) := by
  let v := fun i => fs S (fun x => u x*f x i)
  have he : fs S (fun x => fs S (fun y => u x*u y*dot t (f x) (f y))) =
      fs t (fun i => v i*v i) := by
    calc
      _ = fs S (fun x => fs t (fun i => u x*f x i*v i)) := by
        apply fs_congr
        intro x _
        calc
          _ = fs S (fun y => fs t (fun i => u x*u y*(f x i*f y i))) := by
            simp only [dot,fs_mul]
          _ = _ := by
            rw [fs_comm S t (fun y i => u x*u y*(f x i*f y i))]
            apply fs_congr
            intro i _
            unfold v
            rw [←fs_mul]
            exact fs_congr (fun _ _ => by grind)
      _ = _ := by
        rw [fs_comm S t (fun x i => u x*f x i*v i)]
        apply fs_congr
        intro i _
        rw [fsR]
  rw [he]
  exact fs_nonnegative (fun _ _ => sq_pos101 _)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem gram_expand (S : List β) (g : β → β → R) (u : β → R) (L : R) :
    fs S (fun x => fs S (fun y =>
      (g x y+u x*u y*L)*(g x y+u x*u y*L))) =
    fs S (fun x => fs S (fun y => g x y*g x y))+
      (2*L)*(fs S (fun x => fs S (fun y => u x*u y*g x y)))+
      (L*fs S (fun x => u x*u x))*(L*fs S (fun x => u x*u x)) := by
  let r := fs S (fun x => u x*u x)
  have hf : (L*r)*(L*r) = fs S (fun x => fs S (fun y => L*L*(u x*u x)*(u y*u y))) := by
    simp only [fs_mul,fsR]
    unfold r
    grind
  rw [hf,←fs_mul,←fs_add,←fs_add]
  apply fs_congr
  intro x _
  rw [←fs_mul,←fs_add,←fs_add]
  exact fs_congr (fun _ _ => by grind)


theorem drop_cost (t : List γ) (S : List (γ → R)) (h : γ → R) :
    2*trace t S + cross t (S.map (dropDir t h)) (S.map (dropDir t h)) ≤
      2*trace t (S.map (dropDir t h)) + cross t S S + 1 := by
  let z := dropDir t h
  let u := slope t h
  let L := dot t h h
  let a := L*fs S (fun x => u x*u x)
  have tr : trace t S = trace t (S.map z)+a := by
    unfold trace a
    rw [fsM,←fs_mul,←fs_add]
    apply fs_congr
    intro x _
    rw [drop_gram t h x x]
    unfold z u L
    grind
  let q := fs S (fun x => fs S (fun y => u x*u y*dot t (z x) (z y)))
  have q0 : 0 ≤ q := gram_psd S t z u
  have pos : 0 ≤ 2*L*q :=
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (dot_pos _ _)) q0
  have gram : cross t S S =
      cross t (S.map z) (S.map z) + (2*L)*q + a*a := by
    unfold cross
    simp only [fsM]
    rw [←show fs S (fun x => fs S (fun y =>
         (dot t (z x) (z y)+u x*u y*L)*(dot t (z x) (z y)+u x*u y*L))) = _
        from gram_expand S (fun x y => dot t (z x) (z y)) u L]
    apply fs_congr
    intro x _
    apply fs_congr
    intro y _
    rw [drop_gram t h x y]
  have hs := sq_pos101 (a-1)
  change 2*trace t S+cross t (S.map z) (S.map z) ≤
    2*trace t (S.map z)+cross t S S+1
  rw [tr,gram]
  grind

/-- Rank control in Frobenius form, proved purely by dropping one
generator. Repeated copies of a vector in S are allowed. -/
theorem low_rank (hs : ∀ x ∈ S, InSpan t B x) :
    2*trace t S ≤ cnt R B.length + cross t S S := by
  suffices ∀ n : Nat, ∀ B : List (γ → R), B.length=n → ∀ S : List (γ → R),
      (∀ x ∈ S, InSpan t B x) → 2*trace t S ≤ cnt R n+cross t S S from
    this B.length B rfl S hs
  intro n
  induction n with
  | zero =>
    intro B hb S hs
    have empty := List.length_eq_zero_iff.mp hb
    subst B
    have hz (x) (hx : x ∈ S) := hs x hx x (by simp)
    have htr : trace t S=0 := fs_vanish hz
    have hq : 0 ≤ cross t S S :=
      fs_nonnegative (fun _ _ => fs_nonnegative (fun _ _ => sq_pos101 _))
    rw [cnt_zero,htr]
    grind
  | succ n ih =>
    intro B hb S hs
    cases B with
    | nil => simp at hb
    | cons h B =>
      have hd : ∀ y ∈ S.map (dropDir t h), InSpan t (B.map (dropDir t h)) y := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
        exact drop_span (hs x hx)
      have bound := ih (B.map (dropDir t h)) (by simpa using hb) _ hd
      have := drop_cost t S h
      rw [cnt_succ]
      grind

end
end CapProjectionIX101
#print axioms CapProjectionIX101.drop_cost
#print axioms CapProjectionIX101.low_rank
