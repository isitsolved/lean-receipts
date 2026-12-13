import CapModIX101

/- Real span, independent sublists, and the dimension of each
partial flag kernel. -/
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


section
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem InSpan.submul (hx : InSpan t S x) (hy : InSpan t S y) (a : R) :
    InSpan t S (fun i => x i-a*y i) := by
  intro f hf
  rw [dot_subR,hx f hf,hy f hf]
  grind

theorem InSpan.zero (t : List γ) (S : List (γ → R)) :
    InSpan t S (fun _ => 0) :=
  fun _ _ => fs_vanish (fun _ _ => by grind)

theorem InSpan.mono (hx : InSpan t S x) (hs : S ⊆ B) : InSpan t B x :=
  hx.trans (fun _ hm => InSpan.self t (hs hm))

theorem InSpan.split (hx : InSpan t (h::S) x) :
    ∃ r : R, InSpan t S (fun i => x i-r*h i) := by
  by_cases hh : InSpan t S h
  · have hx' : InSpan t S x := by
      apply hx.trans
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hm
      · exact hh
      · exact InSpan.self _ hm
    exact ⟨0,hx'.submul hh 0⟩
  obtain ⟨f,hf⟩ := Classical.not_forall.mp hh
  have rest : ∀ y∈S, dot t f y=0 := Classical.byContradiction (fun hn => hf (fun h' => (hn h').elim))
  have ne : dot t f h≠0 := fun hz => hf (fun _ => hz)
  refine ⟨dot t f x/dot t f h,?_⟩
  intro g hg
  have hz : ∀ y∈h::S, dot t (fun i => g i-dot t g h/dot t f h*f i) y=0 := by
    intro y hy
    rw [dot_sub]
    rcases List.mem_cons.mp hy with rfl|hm
    · rw [Field.div_mul_cancel ne]; grind
    rw [hg _ hm,rest _ hm]; grind
  have := hx _ hz
  rw [dot_sub] at this
  rw [dot_subR]
  grind

theorem InSpan.induct {P : (γ → R) → Prop} (hx : InSpan t S x)
    (zero : ∀ x : γ → R, (∀ i∈t, x i=0) → P x)
    (lin : ∀ u v : γ → R, P u → P v → ∀ r : R, P (fun i => u i-r*v i))
    (mem : ∀ u∈S, P u) (nd : t.Nodup) : P x := by
  induction S generalizing x with
  | nil =>
    apply zero
    intro i hi
    have he := hx (axis R i) (by simp)
    rw [dot_flip,dot_axis nd hi] at he
    exact he
  | cons h S ih =>
    obtain ⟨r,hrest⟩ := hx.split
    have res := ih hrest (fun _ hm => mem _ (List.mem_cons_of_mem _ hm))
    have := lin _ h res (mem _ (by simp)) (-r)
    rwa [show (fun i => x i-r*h i-(-r)*h i)=x by funext i; grind] at this

theorem InSpan.of_zero (hz : ∀ i∈t, x i=0) (S : List (γ → R)) : InSpan t S x := by
  intro f _
  exact fs_vanish (fun i hi => by rw [hz _ hi]; grind)

end

theorem real_basis (t : List γ) (S : List (γ → R)) :
    ∃ B : List (γ → R), B.Sublist S ∧ 0<vol t B ∧ ∀ x∈S, InSpan t B x := by
  induction S with
  | nil => exact ⟨[],List.Sublist.refl _,by rw [vol_nil]; grind,by simp⟩
  | cons h S ih =>
    obtain ⟨B,hs,hv,all⟩ := ih
    by_cases hh : InSpan t B h
    · refine ⟨B,hs.cons h,hv,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hm
      · exact hh
      · exact all x hm
    refine ⟨h::B,hs.cons_cons h,vol_cons_iff.mpr ⟨hv,hh⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · exact InSpan.self t (by simp)
    exact (all x hm).mono (fun _ hy => List.mem_cons_of_mem _ hy)

theorem real_rank (root : CapRank101.PositiveRoots R) (nd : t.Nodup)
    (hv : 0<vol t S) : S.length ≤ t.length := by
  have ort := ortho_ok root hv
  have all : ∀ x∈orthoRows t S, InSpan t (axes R t) x := fun _ _ => axis_span t nd _
  have h := low_rank all
  rw [ort.trace_eq,ort.own,ortho_length,axes,List.length_map] at h
  exact cnt_reflect (R:=R) (by grind)


theorem perpendicular_part (t : List γ) (S : List (γ → R)) (f : γ → R) :
    ∃ g : γ → R, (∀ y∈S, dot t g y=0) ∧
      ∀ x : γ → R, (∀ y∈S, dot t x y=0) → dot t g x=dot t f x := by
  induction S using residual_induction (R:=R) t with
  | h0 => exact ⟨f,by simp,by simp⟩
  | step h S ih =>
    obtain ⟨g,hg,match'⟩ := ih
    refine ⟨dropDir t h g,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hm
      · exact drop_zero t _ _
      · rw [drop_adjoint]
        exact hg _ (List.mem_map_of_mem hm)
    intro x hx
    have hp := hx h (by simp)
    have rest : ∀ y∈S.map (dropDir t h), dot t x y=0 := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      change dot t x (fun i => z i-slope t h z*h i)=_
      rw [dot_subR,hp,hx _ (List.mem_cons_of_mem _ hz)]
      grind
    change dot t (fun i => g i-slope t h g*h i) x=_
    rw [dot_sub,dot_flip t h x,hp,match' x rest]
    grind

theorem perp_union (hS : 0<vol t S) (hB : 0<vol t B)
    (perp : ∀ x∈S, ∀ y∈B, dot t x y=0) : 0<vol t (S++B) := by
  induction S with
  | nil => exact hB
  | cons x S ih =>
    obtain ⟨hS',hn⟩ := vol_cons_iff.mp hS
    have rest : ∀ z∈S, ∀ y∈B, dot t z y=0 := fun _ hm => perp _ (List.mem_cons_of_mem _ hm)
    refine vol_cons_iff.mpr ⟨ih hS' rest,?_⟩
    intro hh
    apply hn
    intro f hf
    obtain ⟨g,hg,eq⟩ := perpendicular_part t B f
    rw [←eq x (perp x (by simp))]
    apply hh g
    intro y hy
    rcases List.mem_append.mp hy with hm|hm
    · exact (eq y (rest y hm)).trans (hf _ hm)
    exact hg y hm

theorem flag_independent (nd : t.Nodup) (hs : l ⊆ t) (tri : Triangular l F) :
    0<vol t (l.map F) := by
  induction l with
  | nil => rw [List.map_nil,vol_nil]; grind
  | cons i l ih =>
    have hl : l ⊆ t := fun _ hm => hs (List.mem_cons_of_mem _ hm)
    have hi : i∈t := hs (by simp)
    obtain ⟨low,tail⟩ := List.pairwise_cons.mp tri.below
    have rest : Triangular l F :=
      ⟨fun _ hm => tri.diag _ (List.mem_cons_of_mem _ hm),tail,
        fun _ hm _ hn => tri.small _ (List.mem_cons_of_mem _ hm) _ (List.mem_cons_of_mem _ hn)⟩
    refine vol_cons_iff.mpr ⟨ih hl rest,?_⟩
    intro h
    have hh : ∀ y∈l.map F, dot t (axis R i) y=0 := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      rw [dot_flip,dot_axis nd hi,low j hj]
    have hz := h (axis R i) hh
    rw [dot_flip,dot_axis nd hi,tri.diag i (by simp)] at hz
    grind

theorem flag_span_bound (root : CapRank101.PositiveRoots R) (nd : t.Nodup)
    (perm : J.Perm t) (tri : Triangular J F) {r : List γ} (split : l++r=J)
    (hv : 0<vol t S) (vanish : ∀ x∈S, ∀ j∈l, dot t (F j) x=0) :
    S.length ≤ r.length := by
  have sub : l ⊆ J := by rw [←split]; exact List.subset_append_left _ _
  have tri' : Triangular l F := by
    have hh := tri.below
    rw [←split] at hh
    exact ⟨fun _ hm => tri.diag _ (sub hm),(List.pairwise_append.mp hh).1,
      fun _ hm _ hn => tri.small _ (sub hm) _ (sub hn)⟩
  have inds := flag_independent nd (fun _ hm => perm.subset (sub hm)) tri'
  have orth : ∀ y∈l.map F, ∀ x∈S, dot t y x=0 := by
    intro y hy x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    exact vanish _ hx _ hj
  have total := real_rank root nd (perp_union inds hv orth)
  rw [List.length_append,List.length_map,←perm.length_eq,←split,List.length_append] at total
  omega

end
end CapProjectionIX101
#print axioms CapProjectionIX101.InSpan.induct
#print axioms CapProjectionIX101.flag_span_bound
