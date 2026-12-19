import CapFrameIX101

/- Squared volumes and orthogonal frames by ordered residuals. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
open CapWide101 (cnt cnt_zero cnt_succ cnt_add cnt_mul cnt_nonneg cnt_pos cnt_mono)
noncomputable section
set_option maxHeartbeats 2200000
variable {R β γ α : Type} [Field R] {s : List β} {t : List γ}
  {x y u h : γ → R} {S B : List (γ → R)} {k a w : R}


def vol (t : List γ) (S : List (γ → R)) : R :=
  match S with
  | [] => 1
  | h::U => dot t h h * vol t (U.map (dropDir t h))
termination_by S.length
decreasing_by simp

theorem vol_nil (t : List γ) : vol t ([] : List (γ → R))=1 := by rw [vol]

theorem vol_cons (t : List γ) (h : γ → R) (U : List (γ → R)) :
    vol t (h::U) = dot t h h * vol t (U.map (dropDir t h)) := by rw [vol]

def scale (k : R) (x : γ → R) := fun i => k*x i

theorem dot_scale (t : List γ) (x y : γ → R) (k : R) :
    dot t (scale k x) y=k*dot t x y := by
  unfold dot scale
  rw [←fs_mul]
  exact fs_congr (fun _ _ => by grind)

theorem dot_scaleR (t : List γ) (x y : γ → R) (k : R) :
    dot t x (scale k y)=k*dot t x y := by
  rw [dot_flip,dot_scale,dot_flip]

theorem dot_subR (t : List γ) (a : R) (x y h : γ → R) :
    dot t y (fun i => x i-a*h i) = dot t y x-a*dot t y h := by
  rw [dot_flip,dot_sub,dot_flip t x y,dot_flip t h y]

def gain (t : List γ) (h : γ → R) :=
  if hh : ∃ k : R, k*k*dot t h h=1 then Classical.choose hh else 1

def unitRow (t : List γ) (h : γ → R) := scale (gain t h) h

def orthoRows (t : List γ) (S : List (γ → R)) : List (γ → R) :=
  match S with
  | [] => []
  | h::U => unitRow t h :: orthoRows t (U.map (dropDir t h))
termination_by S.length
decreasing_by simp

theorem ortho_nil (t : List γ) : orthoRows t ([] : List (γ → R))=[] := by rw [orthoRows]

theorem ortho_cons (t : List γ) (h : γ → R) (U : List (γ → R)) :
    orthoRows t (h::U) = unitRow t h :: orthoRows t (U.map (dropDir t h)) := by
  rw [orthoRows]

theorem residual_induction (t : List γ) {p : List (γ → R) → Prop}
    (h0 : p []) (step : ∀ h S, p (S.map (dropDir t h)) → p (h::S)) (S : List (γ → R)) :
    p S := by
  suffices ∀ n : Nat, ∀ B : List (γ → R), B.length=n → p B from this _ S rfl
  intro n
  induction n with
  | zero =>
    intro B hb; rw [List.length_eq_zero_iff.mp hb]; exact h0
  | succ n ih =>
    intro B hb
    cases B with
    | nil => simp at hb
    | cons h B => exact step h B (ih _ (by simpa using hb))

theorem ortho_length (t : List γ) (S : List (γ → R)) :
    (orthoRows t S).length=S.length := by
  induction S using residual_induction (R:=R) t with
  | h0 => rw [ortho_nil]
  | step h S ih => rw [ortho_cons,List.length_cons,ih,List.length_map,List.length_cons]

theorem ortho_in_span (t : List γ) (S : List (γ → R)) :
    ∀ y ∈ orthoRows t S, InSpan t S y := by
  induction S using residual_induction (R:=R) t with
  | h0 => rw [ortho_nil]; simp
  | step h S ih =>
    intro y hy f hf
    rw [ortho_cons] at hy
    have hh := hf h (by simp)
    rcases List.mem_cons.mp hy with rfl|hm
    · rw [unitRow,dot_scaleR,hh]; grind
    apply ih y hm
    intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    change dot t f (fun i => x i-slope t h x*h i)=0
    rw [dot_subR,hh,hf x (by simp [hx])]
    grind

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem vol_nonneg (t : List γ) (S : List (γ → R)) : 0 ≤ vol t S := by
  induction S using residual_induction (R:=R) t with
  | h0 => rw [vol_nil]; grind
  | step h S ih => rw [vol_cons]; exact OrderedRing.mul_nonneg (dot_pos _ _) ih

theorem vol_pos_cons (hv : 0<vol t (h::S)) :
    0<dot t h h ∧ 0<vol t (S.map (dropDir t h)) := by
  have := vol_nonneg t (S.map (dropDir t h))
  have := dot_pos t h
  rw [vol_cons] at hv
  constructor <;> apply Classical.byContradiction <;> intro hn
  · have hz : dot t h h=0 := by grind
    rw [hz] at hv
    grind
  · have hz : vol t (S.map (dropDir t h))=0 := by grind
    rw [hz] at hv
    grind

theorem gain_ok (root : CapRank101.PositiveRoots R) (hh : 0<dot t h h) :
    gain t h*gain t h*dot t h h=1 := by
  have hex : ∃ k : R, k*k*dot t h h=1 := by
    obtain ⟨u,_,hu⟩ := root _ (by grind : 0 ≤ dot t h h)
    have hn : u≠0 := by grind
    have hinv := Field.inv_mul_cancel hn
    exact ⟨u⁻¹,by grind⟩
  rw [gain,dif_pos hex]
  exact Classical.choose_spec hex

theorem ortho_ok (root : CapRank101.PositiveRoots R) (hv : 0<vol t S) :
    Ortho t (orthoRows t S) := by
  induction S using residual_induction (R:=R) t with
  | h0 => simp [ortho_nil,Ortho]
  | step h S ih =>
    obtain ⟨hh,hv'⟩ := vol_pos_cons hv
    have rest := ih hv'
    have unit : dot t (unitRow t h) (unitRow t h)=1 := by
      rw [unitRow,dot_scale,dot_scaleR]
      have := gain_ok root hh
      grind
    have perp : ∀ y ∈ orthoRows t (S.map (dropDir t h)), dot t (unitRow t h) y=0 := by
      intro y hy
      rw [unitRow,dot_scale]
      have hy' : dot t h y=0 := by
        apply ortho_in_span _ _ _ hy
        intro z hz
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
        rw [dot_flip,drop_zero]
      rw [hy']; grind
    rw [ortho_cons]
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_,rest.1⟩,?_,?_⟩
    · have := perp _ hm; grind
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hm
      · exact unit
      · exact rest.2.1 _ hm
    intro x hx y hy hn
    rcases List.mem_cons.mp hx with rfl|hx'
    · exact perp _ ((List.mem_cons.mp hy).resolve_left hn.symm)
    rcases List.mem_cons.mp hy with rfl|hy'
    · rw [dot_flip]; exact perp _ hx'
    exact rest.2.2 _ hx' _ hy' hn


theorem gain_nonzero (t : List γ) (x : γ → R) : gain t x≠0 := by
  unfold gain
  split
  · rename_i hx
    have h := Classical.choose_spec hx
    intro he
    rw [he] at h
    grind
  · grind

theorem span_ortho (t : List γ) (S : List (γ → R)) :
    ∀ y ∈ S, InSpan t (orthoRows t S) y := by
  induction S using residual_induction (R:=R) t with
  | h0 => simp
  | step h S ih =>
    intro y hy f hf
    rw [ortho_cons] at hf
    have hu := hf _ (by simp : unitRow t h ∈ unitRow t h :: orthoRows t (S.map (dropDir t h)))
    rw [unitRow,dot_scaleR] at hu
    have hn := gain_nonzero t h
    have hh : dot t f h=0 := by grind
    rcases List.mem_cons.mp hy with rfl|hm
    · exact hh
    have h' := ih _ (List.mem_map.mpr ⟨_,hm,rfl⟩) f (fun _ hx => hf _ (List.mem_cons_of_mem _ hx))
    change dot t f (fun i => y i-slope t h y*h i)=0 at h'
    rw [dot_subR,hh] at h'
    grind

def projected (t : List γ) (B : List (γ → R)) (u : γ → R) :=
  fs B (fun x => dot t x u*dot t x u)

theorem projected_ortho (t : List γ) (h : γ → R) (u : γ → R) (S : List (γ → R)) :
    projected t (orthoRows t (S.map (dropDir t h))) u =
      projected t (orthoRows t (S.map (dropDir t h))) (dropDir t h u) := by
  apply fs_congr
  intro x hx
  have perp : dot t x h=0 := by
    rw [dot_flip]
    apply ortho_in_span _ _ _ hx
    intro y hy
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    rw [dot_flip,drop_zero]
  change _=dot t x (fun i => u i-slope t h u*h i)*dot t x (fun i => u i-slope t h u*h i)
  rw [dot_subR,perp]
  grind

theorem unit_loss (root : CapRank101.PositiveRoots R) (hh : 0<dot t h h) (u : γ → R) :
    dot t (unitRow t h) u*dot t (unitRow t h) u =
       slope t h u*dot t u h := by
  have he := gain_ok root hh
  rw [unitRow,dot_scale,dot_flip t h u,←slope_cancel t h u]
  grind

theorem norm_loss (root : CapRank101.PositiveRoots R) (hh : 0<dot t h h) (u : γ → R) :
    dot t u u = dot t (dropDir t h u) (dropDir t h u)+
       dot t (unitRow t h) u*dot t (unitRow t h) u := by
  rw [drop_gram t h u u,unit_loss root hh,←slope_cancel t h u]
  grind

theorem projected_step (t : List γ) (h : γ → R) (u : γ → R) (S : List (γ → R)) :
    projected t (orthoRows t (h::S)) u =
      dot t (unitRow t h) u*dot t (unitRow t h) u+
      projected t (orthoRows t (S.map (dropDir t h))) (dropDir t h u) := by
  rw [ortho_cons,←projected_ortho]
  exact fs_cons _ _ _

theorem projected_le (root : CapRank101.PositiveRoots R) (hv : 0<vol t S)
    (u : γ → R) : projected t (orthoRows t S) u ≤ dot t u u := by
  induction S using residual_induction (R:=R) t generalizing u with
  | h0 => rw [ortho_nil]; exact dot_pos t u
  | step h S ih =>
    obtain ⟨hh,hv'⟩ := vol_pos_cons hv
    have := ih hv' (dropDir t h u)
    rw [projected_step,norm_loss root hh]
    grind


def pivotPair (t : List γ) (x y : γ → R) :=
  dot t x x*dot t y y-dot t x y*dot t y x

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem pivot_flip (t : List γ) (x y : γ → R) :
    pivotPair t x y=pivotPair t y x := by unfold pivotPair; grind

theorem pivot_product (t : List γ) (x y : γ → R) :
    dot t x x*dot t (dropDir t x y) (dropDir t x y) = pivotPair t x y := by
  unfold pivotPair
  rw [drop_gram t x y y,dot_flip t x y,←slope_cancel t x y]
  grind

theorem pivot_coef (t : List γ) (x y z : γ → R) :
    pivotPair t x y*slope t (dropDir t x y) (dropDir t x z) =
      dot t x x*dot t z y-dot t z x*dot t x y := by
  rw [←pivot_product,drop_gram t x z y,dot_flip t x y,←slope_cancel t x z,←slope_cancel t x y]
  have h := slope_cancel t (dropDir t x y) (dropDir t x z)
  grind

theorem pivot_value (t : List γ) (x y z : γ → R) (j : γ) :
    pivotPair t x y*dropDir t (dropDir t x y) (dropDir t x z) j =
      pivotPair t x y*z j -
        (dot t y y*dot t z x-dot t z y*dot t y x)*x j -
        (dot t x x*dot t z y-dot t z x*dot t x y)*y j := by
  rw [show dropDir t (dropDir t x y) (dropDir t x z) j=
      dropDir t x z j-slope t (dropDir t x y) (dropDir t x z)*dropDir t x y j from rfl]
  have hc := pivot_coef t x y z
  rw [show dropDir t x z j=z j-slope t x z*x j from rfl,
      show dropDir t x y j=y j-slope t x y*x j from rfl]
  rw [show pivotPair t x y*(z j-slope t x z*x j-
      slope t (dropDir t x y) (dropDir t x z)*(y j-slope t x y*x j))=
        pivotPair t x y*(z j-slope t x z*x j)-
        (pivotPair t x y*slope t (dropDir t x y) (dropDir t x z))*(y j-slope t x y*x j) by grind,hc]
  unfold pivotPair
  rw [dot_flip t x y,←slope_cancel t x y,←slope_cancel t x z]
  grind

theorem vol_swap (t : List γ) (x y : γ → R) (S : List (γ → R)) :
    vol t (x::y::S)=vol t (y::x::S) := by
  have unfold2 : ∀ x y, vol t (x::y::S)=
      pivotPair t x y * vol t (S.map (dropDir t (dropDir t x y) ∘ dropDir t x)) := by
    intro a b
    rw [vol_cons,List.map_cons,vol_cons,List.map_map,←pivot_product]
    grind
  rw [unfold2,unfold2,pivot_flip t y x]
  by_cases hz : pivotPair t x y=0
  · rw [hz]; grind
  have he : dropDir t (dropDir t x y) ∘ dropDir t x =
      dropDir t (dropDir t y x) ∘ dropDir t y := by
    funext z j
    dsimp only [Function.comp]
    have e1 := pivot_value t x y z j
    have e2 := pivot_value t y x z j
    rw [pivot_flip t y x] at e2
    grind
  rw [he]

theorem vol_perm (t : List γ) (hp : S.Perm B) : vol t S=vol t B := by
  suffices ∀ (S B : List (γ → R)), S.Perm B →
      ∀ f : (γ → R) → γ → R, vol t (S.map f)=vol t (B.map f) by
    simpa using this S B hp id
  intro X Y h
  induction h with
  | nil => intro f; rfl
  | cons z h ih =>
    intro f
    rw [List.map_cons,List.map_cons,vol_cons,vol_cons,List.map_map,List.map_map,ih]
  | swap z w l => intro f; exact vol_swap t (f w) (f z) (l.map f)
  | trans _ _ ih₁ ih₂ => exact fun f => (ih₁ f).trans (ih₂ f)

end
end CapProjectionIX101
#print axioms CapProjectionIX101.ortho_ok
#print axioms CapProjectionIX101.projected_le
#print axioms CapProjectionIX101.vol_perm
