import CapPivotIX101

/- A single pivot inequality. Eliminate the selected coordinate by
shearing before projecting to its orthogonal complement. -/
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


theorem vol_append_upper (t : List γ) (S : List (γ → R)) (x : γ → R) :
    vol t (S++[x]) ≤ dot t x x*vol t S := by
  induction S using residual_induction (R:=R) t generalizing x with
  | h0 => rw [List.nil_append,vol_cons,List.map_nil,vol_nil]; grind
  | step h S ih =>
    rw [List.cons_append,vol_cons,vol_cons,List.map_append,List.map_cons,List.map_nil]
    have high := mul_le_mul_of_nonneg_right (drop_le t h x)
      (vol_nonneg t (S.map (dropDir t h)))
    have := mul_le_mul_of_nonneg_left (Std.le_trans (ih (dropDir t h x)) high) (dot_pos t h)
    grind

theorem vol_prefix_positive (hv : 0<vol t (S++[x])) : 0<vol t S := by
  apply Classical.byContradiction
  intro hh
  have := vol_nonneg t S
  have hz : vol t S=0 := by grind
  have le := vol_append_upper t S x
  rw [hz] at le
  grind

theorem vol_append_lower (hh : 0<dot t h h) (hx : dot t x h=dot t h h*a)
    (perp : ∀ y∈S, dot t y h=0) :
    dot t h h*(a*a)*vol t S ≤ vol t (S++[x]) := by
  induction S using residual_induction (R:=R) t generalizing x with
  | h0 =>
    have := eval_lower hh hx
    rw [List.nil_append,vol_cons,List.map_nil,vol_nil]
    grind
  | step u S ih =>
    have hp := perp u (by simp)
    have hx' : dot t (dropDir t u x) h=dot t h h*a := by
      change dot t (fun i => x i-slope t u x*u i) h=_
      rw [dot_sub,hp,hx]; grind
    have perp' : ∀ y∈S.map (dropDir t u), dot t y h=0 := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      change dot t (fun i => z i-slope t u z*u i) h=0
      rw [dot_sub,hp,perp z (List.mem_cons_of_mem _ hz)]; grind
    have := mul_le_mul_of_nonneg_left (ih hx' perp') (dot_pos t u)
    rw [List.cons_append,vol_cons,vol_cons,List.map_append,List.map_cons,List.map_nil]
    grind

theorem residual_shear (hx : 0<dot t x x) (k : R) (y : γ → R) :
    dropDir t x (fun i => y i-k*x i)=dropDir t x y := by
  have h : slope t x (fun i => y i-k*x i)=slope t x y-k := by
    apply cancel_eq_left hx
    have r := slope_cancel t x (fun i => y i-k*x i)
    rw [dot_sub] at r
    have := slope_cancel t x y
    grind
  funext i
  unfold dropDir
  rw [h]; grind

def shear (t : List γ) (f x y : γ → R) :=
  fun i => y i - (dot t f y/dot t f x)*x i

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem shear_dot (f : γ → R) (hn : dot t f x≠0) (y : γ → R) :
    dot t f (shear t f x y)=0 := by
  change dot t f (fun i => y i - (dot t f y/dot t f x)*x i)=0
  rw [dot_subR,Field.div_mul_cancel hn]
  grind

theorem vol_shear (act : Action t L) (f x : γ → R) (S : List (γ → R)) :
    vol t ((x::S).map L) = vol t ((S.map (shear t f x)).map L++[L x]) := by
  rw [vol_perm t (List.perm_append_singleton (L x) ((S.map (shear t f x)).map L)),
      List.map_cons,vol_cons,vol_cons]
  by_cases hx : 0<dot t (L x) (L x)
  · have eq : dropDir t (L x) ∘ L ∘ shear t f x=dropDir t (L x) ∘ L := by
      funext y
      change dropDir t (L x) (L (fun i => y i-(dot t f y/dot t f x)*x i))=_
      rw [act.lin,residual_shear hx]
      rfl
    simp only [List.map_map]
    change _ = _ * vol t (S.map (dropDir t (L x) ∘ L ∘ shear t f x))
    rw [eq]
  have hz : dot t (L x) (L x)=0 := by have := dot_pos t (L x); grind
  rw [hz]; grind

theorem shear_positive (hv : 0<vol t (x::S)) (f : γ → R) :
    0<vol t (S.map (shear t f x)) := by
  have he := vol_shear (id_action t) f x S
  simp only [List.map_id,id_eq] at he
  rw [he] at hv
  exact vol_prefix_positive hv

theorem shear_volume (act : Action t L) (f : γ → R) (hh : 0<dot t h h)
    (cf : CoeffRow t L h f) (hn : dot t f x≠0) (S : List (γ → R)) :
    dot t h h*(dot t f x*dot t f x)*vol t ((S.map (shear t f x)).map L) ≤
      vol t ((x::S).map L) := by
  rw [vol_shear act f]
  apply vol_append_lower hh (cf x)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  obtain ⟨z',_,rfl⟩ := List.mem_map.mp hz
  rw [cf,shear_dot f hn]
  grind


theorem vol_span_zero (hs : InSpan t S x) : vol t (S++[x])=0 := by
  induction S using residual_induction (R:=R) t generalizing x with
  | h0 =>
    have := hs x (by simp)
    rw [List.nil_append,vol_cons,this]; grind
  | step h S ih =>
    rw [List.cons_append,vol_cons,List.map_append,List.map_cons,List.map_nil,ih (drop_span hs)]
    grind

theorem vol_span_pos (hv : 0<vol t S) (hn : ¬InSpan t S x) :
    0<vol t (S++[x]) := by
  obtain ⟨h,hh⟩ := Classical.not_forall.mp hn
  have perp : ∀ y∈S, dot t h y=0 := Classical.byContradiction (fun hc => hh (fun h' => (hc h').elim))
  have ne : dot t h x≠0 := fun h' => hh (fun _ => h')
  have pos : 0<dot t h h := by
    apply Classical.byContradiction
    intro he
    have hz : dot t h h=0 := by have := dot_pos t h; grind
    have := dot_vanish hz x
    rw [dot_flip] at this
    contradiction
  have hx : dot t x h=dot t h h*slope t h x := by have := slope_cancel t h x; grind
  have p : 0<slope t h x*slope t h x := by
    apply Classical.byContradiction
    intro hp
    have := sq_pos101 (slope t h x)
    have h0 : slope t h x*slope t h x=0 := by grind
    have he : slope t h x=0 := by grind
    rw [he,dot_flip] at hx
    grind
  have lower := vol_append_lower pos hx (S:=S) (fun y hy => (dot_flip t y h).trans (perp _ hy))
  have := mul_pos (mul_pos pos p) hv
  grind

theorem vol_cons_iff :
    0<vol t (x::S) ↔ 0<vol t S ∧ ¬ InSpan t S x := by
  rw [←vol_perm t (List.perm_append_singleton x S)]
  constructor
  · intro h
    exact ⟨vol_prefix_positive h,fun hs => by rw [vol_span_zero hs] at h; grind⟩
  · exact fun h => vol_span_pos h.1 h.2

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem InSpan.orthogonal (hs : InSpan t S x) (perp : ∀ y∈S, dot t x y=0) :
    dot t x x=0 := hs _ perp

theorem vol_axes (nd : t.Nodup) (sub : l ⊆ t) (nl : l.Nodup) :
    0 < vol t (axes R l) := by
  induction l with
  | nil => rw [show axes R ([] : List γ)=[] from rfl,vol_nil]; grind
  | cons i l ih =>
    obtain ⟨hn,nl'⟩ := List.nodup_cons.mp nl
    have hi := sub (by simp : i∈i::l)
    have sub' : l ⊆ t := fun _ hm => sub (List.mem_cons_of_mem _ hm)
    apply vol_cons_iff.mpr
    refine ⟨ih sub' nl',?_⟩
    intro h
    have hp : ∀ y∈axes R l, dot t (axis R i) y=0 := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      have hn' : j≠i := fun he => hn (he ▸ hj)
      rw [dot_axis nd (sub' hj),axis,if_neg hn']
    have hz := h.orthogonal hp
    rw [dot_axis nd hi] at hz
    change (if i=i then (1:R) else 0)=0 at hz
    rw [if_pos rfl] at hz
    grind

theorem init_axes {Y : α → List (γ → R)} (nd : t.Nodup)
    (hv : ∀ i∈V, 0<vol t (Y i)) : Legal t V (axes R t) Y id := by
  refine ⟨id_action t,?_,?_,?_⟩
  · rw [List.map_id]; exact vol_axes nd (List.Subset.refl _) nd
  · intro i hi; rw [List.map_id]; exact hv i hi
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  change dot t (axis R i) (axis R i) ≤ 1
  rw [dot_axis nd hi]
  change (if i=i then (1:R) else 0)≤1
  rw [if_pos rfl]; grind

end
end CapProjectionIX101
#print axioms CapProjectionIX101.shear_volume
#print axioms CapProjectionIX101.vol_cons_iff
#print axioms CapProjectionIX101.init_axes
