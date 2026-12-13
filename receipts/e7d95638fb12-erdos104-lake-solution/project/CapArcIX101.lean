import CapSeqIX101

/- Along a convergent bounded chart, perform exact elimination using
only pivots nonzero at the limit. The cost per such pivot is a fixed
positive factor times its ambient squared size. -/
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

structure Arc (γ R : Type) where
  target : γ → R
  atN : Nat → γ → R

def live (n : Nat) (x : Arc γ R) := x.atN n
def stepArc (t : List γ) (f : γ → R) (C : Nat → γ → R)
    (x y : Arc γ R) : Arc γ R :=
  ⟨shear t f x.target y.target,fun n => shear t (C n) (x.atN n) (y.atN n)⟩
def imageVol (t : List γ) (L : Nat → (γ → R) → γ → R) (n : Nat) (U : List (Arc γ R)) :=
  vol t ((U.map (live n)).map (L n))

structure Prepared (t : List γ) (S : List (γ → R)) (F : γ → γ → R) (l : List γ)
    (U : List (Arc γ R)) : Prop where
  positive : 0<vol t (U.map Arc.target)
  tracks : ∀ x ∈ U, RowLimit t x.atN x.target
  spans : ∀ x ∈ U, InSpan t S x.target
  vanishes : ∀ x ∈ U, ∀ j∈l, dot t (F j) x.target=0

variable {L' : Nat → (γ → R) → γ → R} {Q : Nat → γ → R} {C : Nat → γ → γ → R}
  {U U' : List (Arc γ R)} {j : γ}

structure Advance (t : List γ) (S : List (γ → R)) (F : γ → γ → R) (l : List γ)
    (j : γ) (L' : Nat → (γ → R) → γ → R) (Q : Nat → γ → R)
    (U U' : List (Arc γ R)) (c : R) : Prop where
  next : Prepared t S F (l++[j]) U'
  len : U'.length ≤ U.length
  pos : 0<c
  lower : ∃ N, ∀ n, N≤n →
    c*(Q n j)^(U.length-U'.length)*imageVol t L' n U' ≤ imageVol t L' n U


def beginArc (x : γ → R) : Arc γ R := ⟨x,fun _ => x⟩

theorem begin_ready (hv : 0<vol t S) (F : γ → γ → R) :
    Prepared t S F [] (S.map beginArc) := by
  constructor
  · rw [List.map_map,show Arc.target ∘ beginArc = id (α:=γ → R) by rfl,List.map_id]
    exact hv
  · exact fun x hx _ _ => by
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact tend_const _
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact InSpan.self _ hy
  · simp

theorem Prepared.no_pivot (h : Prepared t S F l U)
    (zero : ∀ x∈U, dot t (F j) x.target=0) :
    Advance t S F l j L' Q U U 1 := by
  refine ⟨⟨h.positive,h.tracks,h.spans,?_⟩,Nat.le_refl _,by grind,0,?_⟩
  · intro x hx y hy
    rcases List.mem_append.mp hy with hm|hm
    · exact h.vanishes x hx y hm
    · rw [List.mem_singleton.mp hm]; exact zero x hx
  intro n _
  rw [Nat.sub_self]; grind

theorem Prepared.pivoted (h : Prepared t S F l U)
    {z : Arc γ R} (hz : z∈U) (hne : dot t (F j) z.target≠0)
    (lim : RowLimit t (fun n => C n j) (F j)) :
    Prepared t S F (l++[j])
      ((U.erase z).map (stepArc t (F j) (fun n => C n j) z)) := by
  have perm := List.Perm.map Arc.target (List.perm_cons_erase hz)
  have hh := h.positive
  rw [vol_perm t perm,List.map_cons] at hh
  constructor
  · rw [List.map_map]
    have := shear_positive hh (F j)
    rw [List.map_map] at this
    exact this
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact lim.shear (h.tracks _ hz) (h.tracks _ (List.mem_of_mem_erase hy)) hne
  · intro x hx r hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    change dot t r (fun i => y.target i-(dot t (F j) y.target/dot t (F j) z.target)*z.target i)=0
    rw [dot_subR,h.spans _ hz r hr,h.spans _ (List.mem_of_mem_erase hy) r hr]
    grind
  intro x hx y hy
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hy with hm|hm
  · change dot t (F y) (fun i => w.target i-(dot t (F j) w.target/dot t (F j) z.target)*z.target i)=0
    rw [dot_subR,h.vanishes _ hz y hm,h.vanishes _ (List.mem_of_mem_erase hw) y hm]
    grind
  · rw [List.mem_singleton.mp hm]
    exact shear_dot _ hne _

theorem advance (bad : BadSequence t V Y p J L' Q C F) (hj : j∈J)
    (h : Prepared t S F l U) :
    ∃ U' c, Advance t S F l j L' Q U U' c := by
  by_cases zero : ∀ x∈U, dot t (F j) x.target=0
  · exact ⟨U,1,h.no_pivot zero⟩
  have existsZ : ∃ z∈U, dot t (F j) z.target≠0 := by
    apply Classical.byContradiction
    intro hh
    exact zero (fun z hz => Classical.byContradiction (fun hn => hh ⟨z,hz,hn⟩))
  obtain ⟨z,hz,hne⟩ := existsZ
  let W := U.erase z
  let U' := W.map (stepArc t (F j) (fun n => C n j) z)
  have len : U.length=U'.length+1 := by
    have hlen := (List.perm_cons_erase hz).length_eq
    unfold U' W
    rw [List.length_map,←List.length_cons (a:=z)]
    exact hlen
  have lim := bad.limit j hj
  obtain ⟨c,hc,N,hN⟩ := tend_ne (lim.dot (h.tracks _ hz)) hne
  refine ⟨U',c,h.pivoted hz hne lim,by omega,hc,N,?_⟩
  intro n hn
  obtain ⟨nz,less⟩ := hN n hn
  obtain ⟨r,_,hr,cf⟩ := (bad.pivot n).row _ hj
  have pos := ((bad.pivot n).positive j hj).1
  have eq : imageVol t L' n U' =
      vol t (((W.map (live n)).map (shear t (C n j) (z.atN n))).map (L' n)) := by
    unfold imageVol U'
    simp only [List.map_map]
    rfl
  have hz' : 0<dot t r r := by rw [hr]; exact pos
  have res := shear_volume (bad.legal n).map (C n j) hz' cf nz (W.map (live n))
  rw [hr,←eq] at res
  have eU : imageVol t L' n U =
      vol t ((z.atN n :: W.map (live n)).map (L' n)) :=
    vol_perm t (List.Perm.map (L' n) (List.Perm.map (live n) (List.perm_cons_erase hz)))
  rw [eU,show U.length-U'.length=1 by omega]
  have hh := mul_le_mul_of_nonneg_left less (by grind : 0≤Q n j)
  have hh' := mul_le_mul_of_nonneg_right hh (show 0≤imageVol t L' n U' from vol_nonneg _ _)
  exact Std.le_trans (by simpa only [Semiring.pow_one] using
    (show c*Q n j*imageVol t L' n U' ≤ _ from
     (by rw [show c*Q n j=Q n j*c by grind]; exact hh'))) res


abbrev ClusterRows (α γ R : Type) := α → List (Arc γ R)

def population (V : List α) (Z : ClusterRows α γ R) := mass V (fun i => (Z i).length)
def familyProduct (t : List γ) (V : List α) (L' : Nat → (γ → R) → γ → R)
    (n : Nat) (Z : ClusterRows α γ R) := fp V (fun i => imageVol t L' n (Z i))

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem fp_pow (V : List α) (x : R) (f : α → Nat) :
    fp V (fun i => x^(f i))=x^(mass V f) := by
  induction V with
  | nil => rw [fp_nil,show mass [] f=0 from rfl]; grind
  | cons a V ih => rw [fp_cons,mass_cons101,Semiring.pow_add,ih]

theorem advance_all (bad : BadSequence t V Y p J L' Q C F) (hj : j∈J)
    {Z : ClusterRows α γ R} (h : ∀ i∈V, Prepared t (Y i) F l (Z i)) :
    ∃ (Z' : ClusterRows α γ R) (c : R),
      (∀ i∈V, Prepared t (Y i) F (l++[j]) (Z' i)) ∧
      population V Z' ≤ population V Z ∧ 0<c ∧
      ∃ N, ∀ n, N≤n →
        c*(Q n j)^(population V Z-population V Z')*familyProduct t V L' n Z'
          ≤ familyProduct t V L' n Z := by
  have ex : ∀ i, ∃ U' c, i∈V → Advance t (Y i) F l j L' Q (Z i) U' c := by
    intro i
    by_cases hi : i∈V
    · obtain ⟨U',c,h'⟩ := advance bad hj (h i hi)
      exact ⟨U',c,fun _ => h'⟩
    exact ⟨[],1,fun hm => False.elim (hi hm)⟩
  let Z' := fun i => Classical.choose (ex i)
  let f := fun i => Classical.choose (Classical.choose_spec (ex i))
  have all : ∀ i∈V, Advance t (Y i) F l j L' Q (Z i) (Z' i) (f i) :=
    fun i => Classical.choose_spec (Classical.choose_spec (ex i))
  have le : population V Z' ≤ population V Z := mass_mono (fun i hi => (all _ hi).len)
  have he : mass V (fun i => (Z i).length-(Z' i).length)=population V Z-population V Z' := by
    have add : mass V (fun i => (Z i).length-(Z' i).length) + population V Z' = population V Z := by
      unfold population
      rw [←mass_add]
      exact mass_congr (fun i hi => Nat.sub_add_cancel (all i hi).len)
    omega
  have hc : 0<fp V f := fp_pos (fun i hi => (all i hi).pos)
  let P := fun i n => f i*(Q n j)^((Z i).length-(Z' i).length)*imageVol t L' n (Z' i)
    ≤ imageVol t L' n (Z i)
  obtain ⟨N,hN⟩ := simultaneous (P:=P) (s:=V) (fun i hi => (all i hi).lower)
  refine ⟨Z',fp V f,fun i hi => (all i hi).next,le,hc,N,?_⟩
  intro n hn
  have hq := ((bad.pivot n).positive j hj).1
  have hn' : ∀ i∈V, 0≤f i*(Q n j)^((Z i).length-(Z' i).length)*imageVol t L' n (Z' i) :=
    fun i hi => mul_nonneg (mul_nonneg (by have := (all i hi).pos; grind)
      (pow_nn (by grind) _)) (vol_nonneg _ _)
  have step := fp_le hn' (g:=fun i => imageVol t L' n (Z i)) (hN n hn)
  rw [fp_mul,fp_mul,fp_pow,he] at step
  exact step

end
end CapProjectionIX101
#print axioms CapProjectionIX101.advance
#print axioms CapProjectionIX101.advance_all
