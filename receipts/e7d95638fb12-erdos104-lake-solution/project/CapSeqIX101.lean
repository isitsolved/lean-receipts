import CapShearIX101
import CapSequential101

/- Sequential chart extraction and persistence of nonzero scalar pivots. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
open CapWide101 (cnt cnt_zero cnt_succ cnt_add cnt_mul cnt_nonneg cnt_pos cnt_mono)
noncomputable section
set_option maxHeartbeats 2200000
variable {R β γ α : Type} [Field R] {V : List α} {t : List γ}
  {x y u h : γ → R} {S B : List (γ → R)} {k a w b : R} {n m p : Nat} {L : (γ → R) → γ → R} {H : List (γ → R)} {Y : α → List (γ → R)}

variable {l J : List γ} {F : γ → γ → R} {q : γ → R}

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
open Lean.Grind.OrderedRing (mul_nonneg mul_pos mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right)

open CapJet101 (Tends tend_const)
open CapChart101 (Box)
open CapShift101 (halve width width_pos)
open CapWide101 (Accumulates)
open CapOrder101 (Complete)
open CapSequential101 (After reindex)
variable {f g : Nat → R}


theorem arch_size (ha : Accumulates R) : ArchSize R := by
  intro r y hy
  let x := 2+r*r
  have h : r<x ∧ 0<x := by
    have := sq_pos101 (r-1)
    have := sq_pos101 r
    unfold x
    grind
  have hq : y/x*x=y := Field.div_mul_cancel (by grind)
  have hp : 0<y/x := by
    apply Classical.byContradiction
    intro hn
    have := mul_le_mul_of_nonneg_right (by grind : y/x≤0) (by grind : 0≤x)
    grind
  obtain ⟨n,hn⟩ := ha _ hp
  rw [←CapWide101.mul_cnt] at hn
  have hh := mul_le_mul_of_nonneg_right hn (by grind : 0≤x)
  rw [show y/x*cnt R n*x=cnt R n*(y/x*x) by grind,hq] at hh
  exact ⟨n,by grind⟩

theorem tend_ne (hf : Tends f a) (ha : a≠0) :
    ∃ c : R, 0<c ∧ ∃ N, ∀ n, N≤n → f n≠0 ∧ c≤f n*f n := by
  have h0 : 0<a*a := by
    have := sq_pos101 a
    apply Classical.byContradiction
    intro hn
    have he : a*a=0 := by grind
    grind
  have := halve (a*a)
  have hp : 0<a*a/2 := by grind
  obtain ⟨N,hN⟩ := (hf.mul hf) _ hp
  refine ⟨_,hp,N,?_⟩
  intro n hn
  have := hN n hn
  unfold CapChart101.Box at this
  dsimp only at this
  constructor
  · intro hz
    rw [hz] at this
    grind
  · grind

theorem tend_div (hf : Tends f a) (hg : Tends g b) (hb : b≠0) :
    Tends (fun n => f n/g n) (a/b) := by
  have rem := (hf.sub ((tend_const (a/b)).mul hg)).mul hg
  rw [Field.div_mul_cancel hb,show (a-a)*b=0 by grind] at rem
  obtain ⟨c,hc,N,hN⟩ := tend_ne hg hb
  intro ε he
  obtain ⟨M,hM⟩ := rem _ (mul_pos hc he)
  refine ⟨N+M,?_⟩
  intro n hn
  obtain ⟨hn',hc'⟩ := hN n (by omega)
  have hm := hM n (by omega)
  unfold CapChart101.Box at *
  have eq : (f n-a/b*g n)*g n=g n*g n*(f n/g n-a/b) := by
    have heq := Field.div_mul_cancel (x:=f n) hn'
    grind
  have pos : 0<g n*g n := by grind
  have high := mul_le_mul_of_nonneg_right hc' (by grind : 0≤ε)
  dsimp only at hm ⊢
  rw [eq] at hm
  exact ⟨cancel_left pos (by grind),cancel_left pos (by grind)⟩

theorem tend_fs {s : List β} {X : Nat → β → R} {Y : β → R}
    (h : ∀ i∈s, Tends (fun n => X n i) (Y i)) :
    Tends (fun n => fs s (X n)) (fs s Y) := by
  induction s with
  | nil => exact tend_const _
  | cons i s ih =>
    have hs := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    exact ((h i (by simp)).add hs).congr (fun _ => (fs_cons _ _ _).symm)

def RowLimit (t : List γ) (X : Nat → γ → R) (x : γ → R) :=
  ∀ i∈t, Tends (fun n => X n i) (x i)

theorem RowLimit.dot {X Y : Nat → γ → R} {x y : γ → R}
    (hx : RowLimit t X x) (hy : RowLimit t Y y) :
    Tends (fun n => CapProjectionIX101.dot t (X n) (Y n)) (CapProjectionIX101.dot t x y) :=
  tend_fs (X:=fun n i => X n i*Y n i) (fun i hi => (hx i hi).mul (hy i hi))

theorem RowLimit.shear {X Y U : Nat → γ → R} {x y u : γ → R}
    (hu : RowLimit t U u) (hx : RowLimit t X x) (hy : RowLimit t Y y)
    (hne : CapProjectionIX101.dot t u x≠0) :
    RowLimit t (fun n => CapProjectionIX101.shear t (U n) (X n) (Y n))
      (CapProjectionIX101.shear t u x y) := by
  intro j hj
  exact (hy _ hj).sub ((tend_div (hu.dot hy) (hu.dot hx) hne).mul (hx _ hj))

theorem simultaneous {s : List β} {P : β → Nat → Prop}
    (h : ∀ i∈s, ∃ N, ∀ n, N≤n → P i n) : ∃ N, ∀ n, N≤n → ∀ i∈s, P i n := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons i s ih =>
    obtain ⟨N,hN⟩ := h i (by simp)
    obtain ⟨M,hM⟩ := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    refine ⟨N+M,?_⟩
    intro n hn j hj
    rcases List.mem_cons.mp hj with rfl|hm
    · exact hN n (by omega)
    · exact hM n (by omega) j hm


def allWords (t : List γ) : Nat → List (List γ)
  | 0 => [[]]
  | n+1 => t.flatMap (fun i => (allWords t n).map (fun w => i::w))

theorem word_mem (h : l ⊆ t) : l ∈ allWords t l.length := by
  induction l with
  | nil => simp [allWords]
  | cons a l ih =>
    rw [List.length_cons,allWords]
    exact List.mem_flatMap.mpr ⟨a,h (by simp),List.mem_map.mpr
      ⟨_, ih (fun _ hm => h (List.mem_cons_of_mem _ hm)),rfl⟩⟩

theorem fixed_value {s : List β} {f : Nat → β} (hf : ∀ n, f n∈s) :
    ∃ φ, After φ ∧ ∃ x, ∀ n, f (φ n)=x := by
  have hx : ∃ x∈s, ∀ N, ∃ n, N≤n ∧ f n=x := by
    apply Classical.byContradiction
    intro h
    have all : ∀ x ∈ s, ∃ N, ∀ n, N≤n → f n ≠ x := by
      intro x hx
      apply Classical.byContradiction
      intro hn
      refine h ⟨x,hx,?_⟩
      intro N
      apply Classical.byContradiction
      intro hk
      exact hn ⟨N,fun n hn' he => hk ⟨n,hn',he⟩⟩
    obtain ⟨N,hN⟩ := simultaneous (P:=fun x n => f n≠x) all
    exact hN N (Nat.le_refl _) _ (hf N) rfl
  obtain ⟨x,_,hx⟩ := hx
  exact ⟨fun n => Classical.choose (hx n),fun n => (Classical.choose_spec (hx n)).1,
    x,fun n => (Classical.choose_spec (hx n)).2⟩

theorem fixed_order {J : Nat → List γ} (h : ∀ n, (J n).Perm t) :
    ∃ φ, After φ ∧ ∃ l, ∀ n, J (φ n)=l := by
  apply fixed_value (s:=allWords t t.length)
  intro n
  have hm := word_mem (h n).subset
  rw [(h n).length_eq] at hm
  exact hm

theorem bounded_limit (hf : Tends f a) (h : ∀ n, -1≤f n ∧ f n≤1) :
    -1≤a ∧ a≤1 := by
  constructor
  · apply Classical.byContradiction
    intro hn
    have := halve (-1-a)
    obtain ⟨N,hN⟩ := hf ((-1-a)/2) (by grind)
    have := hN N (Nat.le_refl _)
    have := h N
    unfold CapChart101.Box at *
    grind
  · apply Classical.byContradiction
    intro hn
    have := halve (a-1)
    obtain ⟨N,hN⟩ := hf ((a-1)/2) (by grind)
    have := hN N (Nat.le_refl _)
    have := h N
    unfold CapChart101.Box at *
    grind

theorem triangular_limit {C : Nat → γ → γ → R} (hu : ∀ n, Triangular J (C n))
    (lim : ∀ i∈J, RowLimit J (fun n => C n i) (F i)) :
    Triangular J F := by
  constructor
  · intro i hi
    exact (lim i hi i hi).unique ((tend_const 1).congr (fun n => ((hu n).diag _ hi).symm))
  · rw [List.pairwise_iff_forall_sublist]
    intro i j hj
    have hi : i∈J := hj.subset (by simp)
    have hj' : j∈J := hj.subset (by simp)
    exact (lim j hj' i hi).unique ((tend_const 0).congr (fun n =>
      (List.pairwise_iff_forall_sublist.mp (hu n).below hj).symm))
  exact fun i hi j hj => bounded_limit (lim i hi j hj) (fun n => (hu n).small _ hi _ hj)

theorem extract_chart (ha : Accumulates R) (hc : Complete R)
    {C : Nat → γ → γ → R} (hu : ∀ n, Triangular J (C n)) :
    ∃ φ, After φ ∧ ∃ F, Triangular J F ∧
      ∀ i∈J, RowLimit J (fun n => C (φ n) i) (F i) := by
  let G := fun z : γ×γ => fun n => C n z.1 z.2
  have hb : ∀ z∈orderedPairs J, CapSequential101.Bounded (G z) := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := List.mem_flatMap.mp hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hzi
    exact ⟨1,0,fun n _ => (hu n).small i hi j hj⟩
  obtain ⟨φ,hφ,hall⟩ := CapSequential101.finite ha hc _ G hb
  have h : ∀ i j, ∃ x, i∈J → j∈J → Tends (fun n => C (φ n) i j) x := by
    intro i j
    by_cases hi : i∈J
    · by_cases hj : j∈J
      · have hm : (i,j)∈orderedPairs J :=
          List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
        obtain ⟨x,hx⟩ := hall _ hm
        exact ⟨x,fun _ _ => hx⟩
      · exact ⟨0,fun _ h' => False.elim (hj h')⟩
    · exact ⟨0,fun h' => False.elim (hi h')⟩
  let F := fun i j => Classical.choose (h i j)
  have lim : ∀ i∈J, RowLimit J (fun n => C (φ n) i) (F i) :=
    fun i hi j hj => Classical.choose_spec (h i j) hi hj
  exact ⟨φ,hφ,F,triangular_limit (C:=fun n => C (φ n)) (fun n => hu _) lim,lim⟩


structure BadSequence (t : List γ) (V : List α) (Y : α → List (γ → R)) (p : Nat)
    (J : List γ) (L : Nat → (γ → R) → γ → R) (Q : Nat → γ → R)
    (C : Nat → γ → γ → R) (F : γ → γ → R) : Prop where
  legal : ∀ n, Legal t V (axes R t) Y (L n)
  pivot : ∀ n, Pivot t t (L n) 1 J (Q n) (C n)
  tri : Triangular J F
  limit : ∀ i∈J, RowLimit t (fun n => C n i) (F i)
  small : ∀ ε : R, 0<ε → ∃ N, ∀ n, N≤n →
    top t V Y (L n) p < ε*base t V (axes R t) (L n)

theorem bad_sequence (ha : Accumulates R) (hc : Complete R) (nd : t.Nodup)
    (h : ¬Capacity t V (axes R t) Y p) :
    ∃ J L Q C F, BadSequence t V Y p J L Q C F := by
  let τ := width (1:R)
  have one : (0:R)<1 := by grind
  have hs : ∀ n, ∃ L, Legal t V (axes R t) Y L ∧
      top t V Y L p < τ n*base t V (axes R t) L := by
    intro n
    apply Classical.byContradiction
    intro hn
    refine h ⟨τ n,width_pos one n,?_⟩
    intro L hL
    apply Classical.byContradiction
    intro hlt
    exact hn ⟨L,hL,by grind⟩
  let L := fun n => Classical.choose (hs n)
  have legal : ∀ n, Legal t V (axes R t) Y (L n) :=
    fun n => (Classical.choose_spec (hs n)).1
  let J := fun n => Classical.choose ((legal n).pivot nd)
  let q' := fun n => Classical.choose_spec ((legal n).pivot nd)
  let Q := fun n => Classical.choose (q' n)
  let c' := fun n => Classical.choose_spec (q' n)
  let C := fun n => Classical.choose (c' n)
  have pivot : ∀ n, Pivot t t (L n) 1 (J n) (Q n) (C n) :=
    fun n => Classical.choose_spec (c' n)
  obtain ⟨φ,hφ,l,hl⟩ := fixed_order (J:=J) (fun n => (pivot n).order)
  have piv : ∀ n, Pivot t t (L (φ n)) 1 l (Q (φ n)) (C (φ n)) := by
    intro n; rw [←hl n]; exact pivot _
  obtain ⟨ψ,hψ,F,tri,lim⟩ := extract_chart ha hc (C:=fun n => C (φ n)) (fun n => (piv n).unit)
  let I := fun n => φ (ψ n)
  refine ⟨l,fun n => L (I n),fun n => Q (I n),fun n => C (I n),F,
    fun _ => legal _,fun _ => piv _,tri,?_,?_⟩
  · exact fun i hi j hj => lim i hi j ((piv 0).order.symm.subset hj)
  intro ε he
  have ht := CapSequential101.widths ha one
  obtain ⟨N,hN⟩ := ht ε he
  refine ⟨N,?_⟩
  intro n hn
  have small : τ (I n) ≤ ε := by
    have hu := hN (I n) (Nat.le_trans hn (hφ.comp hψ n))
    change CapChart101.Box ε (τ (I n)-0) at hu
    unfold CapChart101.Box at hu
    grind
  have pos : 0<base t V (axes R t) (L (I n)) := pow_pos (legal _).ambient _
  have step := mul_le_mul_of_nonneg_right small (by grind : 0≤base t V (axes R t) (L (I n)))
  have low : top t V Y (L (I n)) p < τ (I n)*base t V (axes R t) (L (I n)) :=
    (Classical.choose_spec (hs (I n))).2
  exact Std.lt_of_lt_of_le low step

end
end CapProjectionIX101
#print axioms CapProjectionIX101.tend_div
#print axioms CapProjectionIX101.extract_chart
#print axioms CapProjectionIX101.bad_sequence
