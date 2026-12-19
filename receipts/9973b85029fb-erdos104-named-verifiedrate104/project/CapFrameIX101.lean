import CapGramIX101

/- Real frame trace-to-price step, allowing extension-of-scalars cost c.
The only inequalities needed of the frames are their normalized quadratic
bounds. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
open CapWide101 (cnt cnt_zero cnt_succ cnt_add cnt_mul cnt_nonneg cnt_pos cnt_mono)
noncomputable section
set_option maxHeartbeats 1800000
variable {R β γ α F ω ι : Type} [Field R] [Field F] {v : ω → Place F}
  {d : Divisors v} {s : List F} {P : F → Prop} {b : Basis d P s}
  {W : List (ι → F)} {V : List α} {A : α → ι → F}
  {t : List γ} {B : α → List (γ → R)} {S T : List (γ → R)}
  {c p n : Nat}


def Ortho (t : List γ) (S : List (γ → R)) :=
  S.Nodup ∧ (∀ x ∈ S, dot t x x=1) ∧ ∀ x ∈ S, ∀ y ∈ S, x≠y → dot t x y=0

theorem Ortho.trace_eq (h : Ortho t S) : trace t S=cnt R S.length := by
  unfold trace
  rw [fs_congr (g:=fun _ => 1) h.2.1,fsK]
  grind

theorem fs_one101 {S : List β} {f : β → R} (nd : S.Nodup) {x : β}
    (hx : x ∈ S) (h : ∀ y ∈ S, x ≠ y → f y=0) : fs S f=f x := by
  rw [fs_perm (List.perm_cons_erase hx),fs_cons,fs_vanish (fun y hy =>
    h y (List.mem_of_mem_erase hy) (fun e => nd.not_mem_erase (e ▸ hy)))]
  grind

theorem Ortho.own (h : Ortho t S) : cross t S S=cnt R S.length := by
  rw [←h.trace_eq]
  apply fs_congr
  intro x hx
  rw [fs_one101 h.1 hx (by
    intro y hy hn
    rw [h.2.2 x hx y hy hn]
    grind),h.2.1 x hx]
  grind

theorem cross_flip (t : List γ) (S T : List (γ → R)) : cross t S T=cross t T S := by
  unfold cross
  rw [fs_comm]
  exact fs_congr (fun _ _ => fs_congr (fun _ _ => by rw [dot_flip]))

theorem cross_split (t : List γ) (S T U : List (γ → R)) :
    cross t (S++T) U=cross t S U+cross t T U := fsA _ _ _

theorem cross_splitR (t : List γ) (S T U : List (γ → R)) :
    cross t U (S++T)=cross t U S+cross t U T := by
  rw [cross_flip, cross_split, cross_flip t S, cross_flip t T]

theorem cnt_mass (V : List α) (f : α → Nat) :
    cnt R (mass V f) = fs V (fun i => cnt R (f i)) := by
  induction V with
  | nil => exact cnt_zero
  | cons a V ih => rw [mass_cons101,cnt_add,fs_cons,ih]

theorem flat_trace (V : List α) (B : α → List (γ → R)) (t : List γ) :
    trace t (V.flatMap B) = fs V (fun i => trace t (B i)) := fsF _ _ _

theorem cross_pairs (V : List α) (B : α → List (γ → R)) (t : List γ) :
    cross t (V.flatMap B) (V.flatMap B) =
    fs (orderedPairs V) (fun z => cross t (B z.1) (B z.2)) := by
  unfold cross orderedPairs
  rw [fsF,fsF]
  apply fs_congr
  intro i _
  rw [fsM]
  simp only [fsF]
  rw [fs_comm (B i) V]

theorem mark_decomposition (B : α → List (γ → R)) (e : Quad α) (t : List γ)
    (h : ∀ i ∈ corners e, Ortho t (B i)) :
    cross t ((corners e).flatMap B) ((corners e).flatMap B)=
      trace t ((corners e).flatMap B)+2*fs (edges e) (fun z => cross t (B z.1) (B z.2)) := by
  have ha := h e.a (by simp [corners])
  have hb := h e.b (by simp [corners])
  have hc := h e.c (by simp [corners])
  have hd := h e.d (by simp [corners])
  rw [flat_trace]
  simp only [corners, edges,List.flatMap_cons,List.flatMap_nil,List.append_nil,fs_cons,fs_nil,
    cross_split,cross_splitR,ha.trace_eq,hb.trace_eq,hc.trace_eq,hd.trace_eq,
    ha.own,hb.own,hc.own,hd.own]
  have := cross_flip t (B e.a) (B e.b)
  have := cross_flip t (B e.a) (B e.c)
  have := cross_flip t (B e.a) (B e.d)
  have := cross_flip t (B e.b) (B e.c)
  have := cross_flip t (B e.b) (B e.d)
  have := cross_flip t (B e.c) (B e.d)
  grind


variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

def Balanced (t : List γ) (S : List (γ → R)) (n p : Nat) :=
  ∀ x : γ → R, cnt R p * fs S (fun y => dot t x y*dot t x y) ≤
    2*cnt R n*dot t x x

structure Frame (b : Basis d P s) (A : α → ι → F) (V : List α) (W : List (ι → F))
    (p c : Nat) (t : List γ) (B : α → List (γ → R)) : Prop where
  factor : 0<c
  size : ∀ i ∈ V, (B i).length=c*defect b (A i) W
  ortho : ∀ i ∈ V, Ortho t (B i)
  weight : Balanced t (V.flatMap B) V.length p
  rank : ∀ U : List α, U ⊆ V → ∀ D : List (ι → F), familyFill d P A U W D →
    ∃ L : List (γ → R), L.length ≤ c*D.length ∧ ∀ x ∈ U.flatMap B, InSpan t L x

theorem cnt_reflect {n m : Nat} (h : cnt R n ≤ cnt R m) : n ≤ m := by
  apply Nat.le_of_not_gt
  intro hgt
  have hh := cnt_mono (R:=R) (Nat.succ_le_of_lt hgt)
  rw [cnt_succ] at hh
  grind

theorem cancel_left {x y z : R} (hx : 0<x) (h : x*y ≤ x*z) : y ≤ z := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_lt_mul_of_pos_left (by grind : z<y) hx
  grind

theorem cross_nonneg (t : List γ) (S T : List (γ → R)) : 0 ≤ cross t S T :=
  fs_nonnegative (fun _ _ => fs_nonnegative (fun _ _ => sq_pos101 _))

theorem Balanced.total (h : Balanced t S n p) :
    cnt R p*cross t S S ≤ 2*cnt R n*trace t S := by
  unfold cross trace
  rw [←fs_mul,←fs_mul]
  exact fs_le (fun x _ => h x)

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem whole_trace (h : Frame b A V W p c t B) {U : List α} (hs : U ⊆ V) :
    trace t (U.flatMap B)=cnt R c*cnt R (totalDefect b A U W) := by
  unfold totalDefect
  rw [flat_trace,cnt_mass,←fs_mul]
  apply fs_congr
  intro i hi
  rw [(h.ortho i (hs hi)).trace_eq,h.size i (hs hi),cnt_mul]

theorem rounded (hc : 0<c) {x : R} (hx : 0≤x) (hm : x ≤ cnt R n) :
    ∃ m : Nat, x ≤ cnt R c * cnt R m ∧ cnt R c * cnt R m ≤ x+cnt R c := by
  have one : (1:R) ≤ cnt R c := by
    have h := cnt_mono (R:=R) (show 0+1≤c by omega)
    rw [cnt_succ,cnt_zero] at h
    grind
  have init : ∃ m : Nat, x ≤ cnt R c * cnt R m := by
    have := OrderedRing.mul_le_mul_of_nonneg_right one (cnt_nonneg (R:=R) n)
    exact ⟨n,by grind⟩
  obtain ⟨m,h,lo⟩ := leastNat101 init
  refine ⟨m,h,?_⟩
  cases m with
  | zero =>
    have := cnt_nonneg (R:=R) c
    rw [cnt_zero]
    grind
  | succ m =>
    have hn : ¬ x ≤ cnt R c*cnt R m := fun hh => Nat.not_succ_le_self m (lo m hh)
    rw [cnt_succ]
    grind

theorem frame_round (h : Frame b A V W p c t B) (hp : 0<p) :
    ∃ g : α × α → Nat, ∀ z ∈ orderedPairs V,
      cross t (B z.1) (B z.2) ≤ cnt R c * cnt R (g z) ∧
      cnt R c * cnt R (g z) ≤ cross t (B z.1) (B z.2)+cnt R c := by
  have all : ∀ z : α × α, ∃ m : Nat, z ∈ orderedPairs V →
      cross t (B z.1) (B z.2) ≤ cnt R c * cnt R m ∧
      cnt R c * cnt R m ≤ cross t (B z.1) (B z.2)+cnt R c := by
    intro z
    by_cases hz : z ∈ orderedPairs V
    · have upper := h.weight.total
      rw [cross_pairs,whole_trace h (List.Subset.refl _)] at upper
      have each := fs_each (f:=fun w => cross t (B w.1) (B w.2))
        (fun _ _ => cross_nonneg _ _ _) hz
      have cp := cnt_mono (R:=R) (show 0+1≤p by omega)
      rw [cnt_succ,cnt_zero] at cp
      have poss := cross_nonneg t (B z.1) (B z.2)
      have gain := OrderedRing.mul_le_mul_of_nonneg_right cp poss
      have bound := OrderedRing.mul_le_mul_of_nonneg_left each (cnt_nonneg (R:=R) p)
      have total : cross t (B z.1) (B z.2) ≤
          cnt R (2*V.length*(c*totalDefect b A V W)) := by
        rw [cnt_mul,cnt_mul,cnt_mul,show cnt R 2=2 by rw [cnt_succ,cnt_succ,cnt_zero]; grind]
        grind
      obtain ⟨m,hm⟩ := rounded h.factor poss total
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun h' => False.elim (hz h')⟩
  exact ⟨fun z => Classical.choose (all z),fun z => Classical.choose_spec (all z)⟩


theorem Frame.price (h : Frame b A V W p c t B) (hp : 0<p) : ∃ g, Price b A V W p g := by
  obtain ⟨g,hg⟩ := frame_round h hp
  have two : cnt R 2=2 := by rw [cnt_succ,cnt_succ,cnt_zero]; grind
  have pos := cnt_pos (R:=R) h.factor
  refine ⟨g,?_,?_⟩
  · have raw := fs_le (s:=orderedPairs V)
      (f:=fun z => cnt R c*cnt R (g z)) (g:=fun z => cross t (B z.1) (B z.2)+cnt R c)
      (fun z hz => (hg z hz).2)
    rw [fs_mul,←cnt_mass,fs_add,←cross_pairs,fsK,pair_count,cnt_mul] at raw
    have scaled := OrderedRing.mul_le_mul_of_nonneg_left raw (cnt_nonneg (R:=R) p)
    have bound := h.weight.total
    rw [whole_trace h (List.Subset.refl _)] at bound
    apply cnt_reflect (R:=R)
    apply cancel_left pos
    simp only [cnt_mul,cnt_add,two]
    grind
  intro e _ mem D fill
  have sub : corners e ⊆ V := fun _ hm => mem _ hm
  obtain ⟨L,hL,span⟩ := h.rank _ sub _ fill
  have outer := low_rank span
  rw [mark_decomposition B e t (fun i hi => h.ortho i (mem i hi)),
    whole_trace h sub] at outer
  have hupper : ∀ z ∈ edges e, z ∈ orderedPairs V := by
    intro z hz
    have hE : e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V :=
      ⟨mem _ (by simp [corners]),mem _ (by simp [corners]),
       mem _ (by simp [corners]),mem _ (by simp [corners])⟩
    obtain ⟨ha,hb⟩ := all_endpoints hE _ hz
    exact List.mem_flatMap.mpr ⟨z.1,ha,List.mem_map.mpr ⟨z.2,hb,rfl⟩⟩
  have raw := fs_le (s:=edges e) (f:=fun z => cross t (B z.1) (B z.2))
    (g:=fun z => cnt R c*cnt R (g z)) (fun z hz => (hg z (hupper z hz)).1)
  rw [fs_mul,←cnt_mass] at raw
  have bound := cnt_mono (R:=R) hL
  rw [cnt_mul] at bound
  apply cnt_reflect (R:=R)
  apply cancel_left pos
  rw [cnt_add,cnt_mul,two]
  grind

/-- The remaining geometric normalization sought:
real vector spaces of dimension c times quotient dimension,
after one simultaneous sub-isotropic change of coordinates. -/
def IsotropicModel (d : Divisors v) (α R : Type) [Field R] [LE R] :=
  ∀ (ι : Type) (P : F → Prop) (s : List F) (b : Basis d P s) (A : α → ι → F)
    (V : List α) (W : List (ι → F)) (p : Nat), Linear d P → V.Nodup →
    0 < p → Saturated b A V W p →
      ∃ γ : Type, ∃ c : Nat, ∃ t : List γ, ∃ B : α → List (γ → R), Frame b A V W p c t B

theorem model_placement (m : IsotropicModel d α R) : Placement d α := by
  intro ι P s b A V W p hp hn pp hs
  obtain ⟨_,_,_,_,frame⟩ := m ι P s b A V W p hp hn pp hs
  exact frame.price pp

theorem model_basis {z : F} (res : ConstantResidue d) (hz : 0<sizeH d z)
    (m : IsotropicModel d α R) (J : Nat) :
    BasisIX d α J (2*chargeRate J) (anchorCost (2*chargeRate J) (2*windowRate J*sizeH d z)) :=
  placement_basis res hz (model_placement m) J

end
end CapProjectionIX101
#print axioms CapProjectionIX101.Frame.price
#print axioms CapProjectionIX101.model_basis
