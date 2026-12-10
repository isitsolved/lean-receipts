import HeZhangSphere.Branch411Regular
import HeZhangSphere.Branch600Seam

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600 Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

theorem regular_large_inside (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ g : Face G, arity P r g < 2) {s k} (cut : BoundaryAt s (level P r) k)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false) (zero : charge P s (!s r) = 0) :
    4 < (Seam.vertices (pureShore s (!s r))).card := by
  let S := pureShore s (!s r)
  obtain ⟨_,two,_,avoid⟩ := regular_cut_shape P r part ac bc cc qa qb qc ra sq none cut yes no zero
  obtain ⟨u,um,v,vm,uv⟩ := Finset.one_lt_card.mp (show 1 < (lowWhites P r s k).card by omega)
  obtain ⟨wu,lu,pu⟩ := (Finset.mem_filter.mp um).2
  obtain ⟨wv,lv,pv⟩ := (Finset.mem_filter.mp vm).2
  obtain ⟨a,aa,ua⟩ := List.mem_flatten.mp (ac.mem_iff.mpr (List.mem_finRange u))
  let q : Face G := ⟨a,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [aa]))⟩
  have qa' : q.val ∈ A := aa
  have inQ : q.val.toFinset ⊆ Seam.vertices S := by
    intro x hx
    have eq := class_uniform avoid qa' (List.mem_toFinset.mp hx) ua
    exact Finset.mem_filter.mpr ⟨by simp,eq.trans (decide_eq_true pu)⟩
  have card := List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp q.property)).1)
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  change 4 < (Seam.vertices S).card
  by_contra small
  have eq := Finset.eq_of_subset_of_card_le inQ (show _ ≤ _ by omega)
  have vq : v ∈ q.val := List.mem_toFinset.mp (eq ▸ (show v ∈ Seam.vertices S from
    Finset.mem_filter.mpr ⟨by simp,decide_eq_true pv⟩))
  have uq : u ∈ q.val := ua
  have hi : 6*k < height P r (corner q) := by
    apply lt_of_not_ge
    intro low
    have e := (low_corner_root P r cut low).symm.trans (pu q uq)
    cases b : s r <;> simp [b] at e
  have ph := height_mod P r (corner q)
  have rad := height_of_radius P r uq
  simp [phase,wu] at rad ph
  have exactH : height P r (corner q) = 6*k+6 := by unfold level at lu; omega
  have whiteLow {x} (xq : x ∈ q.val) (w : P.part x = true) (lx : level P r x = k) : x ∈ lows P r q true := by
    have ht : height P r (center x) < height P r (corner q) := by unfold level at lx; omega
    simp [lows,below,xq,w,ht]
  have count := packing_length [u,v] (lows P r q true) (by simp [uv])
    (by simp [whiteLow uq wu lu, whiteLow vq wv lv])
  have empty : lows P r q false = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro x hx
    obtain ⟨xq,bx,low⟩ : x ∈ q.val ∧ P.part x = false ∧ height P r (center x) < height P r (corner q) := by
      simpa [lows,below,and_assoc] using hx
    obtain ⟨t,xt,ht⟩ := black_has_low_corner P r bx
    have modT := height_mod P r (corner t)
    simp only [phase] at modT
    have root := low_corner_root P r cut (f := t) (by omega)
    have pure : S x = true := (Finset.mem_filter.mp (inQ (List.mem_toFinset.mpr xq))).2
    have eq' := root.symm.trans (of_decide_eq_true pure t xt)
    cases b : s r <;> simp [b] at eq')
  have cap := none q
  simp [arity,empty] at cap
  simp at count
  omega

omit part ac bc cc qa qb qc in
theorem root_anchor_outside {s : Face G → Bool} (sq : r.val.length = 4)
    {x : Fin n} (xr : x ∈ r.val) (white : P.part x = true) (sealed : Strict s (s r) x) :
    4 < (Seam.vertices (fun v => !pureShore s (!s r) v)).card := by
  let R := fun v => !pureShore s (!s r) v
  have free {v} {g : Face G} (vg : v ∈ g.val) (root : s g = s r) : v ∈ Seam.vertices R := by
    have no : ¬Strict s (!s r) v := fun m => by
      have e := root.symm.trans (m g vg)
      cases b : s r <;> simp [b] at e
    simp [Seam.vertices,R,pureShore,no]
  have sub : r.val.toFinset ⊆ Seam.vertices R := fun v h => free (List.mem_toFinset.mp h) rfl
  have neigh : ∃ v ∈ G.neighbors x, v ∉ r.val := by
    by_contra! all
    let roots := r.val.filter (fun v => !P.part v)
    have total := (List.filter_append_perm P.part r.val).length_eq
    have wh := face_whites P r
    simp only [List.length_append] at total
    have nroots : roots.length = 2 := by unfold roots; omega
    have cap := packing_length (G.neighbors x) roots (G.simple x).1 (fun v h => by
      simp [roots,all v h,P.cross _ _ h,white])
    simp [G.cubic,nroots] at cap
  obtain ⟨v,adj,out⟩ := neigh
  obtain ⟨g,_,_,xg,vg,_⟩ := edge_faces adj
  have plus : insert v r.val.toFinset ⊆ Seam.vertices R := Finset.insert_subset (free vg (sealed g xg)) sub
  have sz := Finset.card_le_card plus
  rw [Finset.card_insert_of_not_mem (by simpa using out),
    List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp r.property)).1,sq] at sz
  exact sz

/-- With no integer saddle, the unmodified root anchor forces completely
unless the actual map contains a nontrivial four-edge seam of the two
small colors. Both shores have more than four original vertices. -/
theorem regular_or_seam (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ g : Face G, arity P r g < 2) :
    cfSize G (2*A.length+B.length) ∨ ∃ S : Fin n → Bool, FourSeam G A S := by
  classical
  let old := Finset.univ.filter (selected P r)
  obtain ⟨x,a,d,b,xr,white,xa,xd,xb,bo,na,nd,ad,sz⟩ := square_anchor P r sq
  let U := insert a (insert d old)
  have cap := (exact_point_profile P r part ac bc cc qa qb qc ra sq).2.2.2
  have size : U.card = 2*A.length+B.length := sz.trans cap
  by_cases force : forcing G (primalEdges G U)
  · left; exact ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
      by simpa [primalEdges] using size,fun _ he => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp he; exact ⟨e.property,adjacent G e.val⟩,force⟩
  right
  obtain ⟨s,k,yes,no,_,_,closure,cut,_,zero⟩ := short_obstruction_of_failure P r sq U (fun e he => by simp [U,old,he]) force
  have ab : a ≠ b := fun eq => na (eq ▸ bo)
  have db : d ≠ b := fun eq => nd (eq ▸ bo)
  let T := Finset.univ.filter (atVertex (G := G) x)
  have sub : {a,d,b} ⊆ T := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> simp [T,xa,xd,xb]
  have eq : {a,d,b} = T := Finset.eq_of_subset_of_card_le sub (by
    have c : T.card = 3 := star_size x
    simp [c,ad,ab,db])
  have whole (e : Edge G) (inc : atVertex x e) : e ∈ U := by
    have m : e ∈ T := Finset.mem_filter.mpr ⟨by simp,inc⟩
    rw [←eq] at m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> simp [U,old,bo]
  have root := sealed_star P closure whole xr
  have ⟨_,_,four,avoid⟩ := regular_cut_shape P r part ac bc cc qa qb qc ra sq none cut yes no (zero _)
  exact ⟨_,four,avoid,regular_large_inside P r part ac bc cc qa qb qc ra sq none cut yes no (zero _),
    root_anchor_outside P r sq xr white root⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.regular_or_seam
