import HeZhangSphere.ThreeColor
import HeZhang.ColorMatching

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} (G : Map n)

theorem around_distinct (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {x : Fin n} {f g : Face G}
    (xf : x ∈ f.val) (xg : x ∈ g.val) (eq : c f = c g) : f = g := by
  obtain ⟨y,fa,ga⟩ := common_edge_at_vertex (List.mem_toFinset.mp f.property)
    (List.mem_toFinset.mp g.property) xf xg
  let d := dartOf G (touch_adj (List.mem_toFinset.mp f.property) fa)
  have neq (d : Dart G) : c (faceOf G d) ≠ c (faceOf G (reverseDart G d)) := by
    obtain ⟨e,rfl⟩ := (orientations G).surjective d
    cases e with
    | inl e => exact proper e
    | inr e => exact (proper e).symm
  have fmem := (faceOf_eq G (f := f) (d := d)).mpr
  have gmem := (faceOf_eq G (f := g) (d := d)).mpr
  have frem := (faceOf_eq G (f := f) (d := reverseDart G d)).mpr
  have grem := (faceOf_eq G (f := g) (d := reverseDart G d)).mpr
  rcases fa with h|h <;> rcases ga with j|j
  · exact (fmem h).symm.trans (gmem j)
  · exact False.elim ((neq d) (by simpa [fmem h,grem j] using eq))
  · exact False.elim ((neq d) (by simpa [gmem j,frem h] using eq.symm))
  · exact (frem h).symm.trans (grem j)

private theorem all_around (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) (x : Fin n) (k : ZMod 3) :
    ∃ f : Face G, x ∈ f.val ∧ c f = k := by
  let ns := (G.neighbors x).toFinset
  let d (y : ↥ns) := dartOf G (List.mem_toFinset.mp y.property)
  let face (y : ↥ns) := faceOf G (d y)
  have inc (y : ↥ns) : (x,y.val) ∈ darts (face y).val := (faceOf_eq G).mp (rfl : faceOf G (d y) = face y)
  have inj : Function.Injective (fun y => c (face y)) := by
    intro a b eq
    have same := around_distinct G c proper (dart_ends (inc a)).1 (dart_ends (inc b)).1 eq
    have db : (x,b.val) ∈ darts (face a).val := same ▸ inc b
    have nd := (G.facial _ (List.mem_toFinset.mp (face a).property)).1
    have lens (l : List (Fin n)) : l.length ≤ (l.rotateLeft 1).length := by
      by_cases h : l.length ≤ 1 <;> simp [List.rotateLeft,h] <;> omega
    have nodup : ((darts (face a).val).map Prod.fst).Nodup := by
      rwa [darts,List.map_fst_zip (lens _)]
    exact Subtype.ext (congrArg Prod.snd (List.inj_on_of_nodup_map nodup (inc a) db rfl))
  have card : Fintype.card (↥ns) = Fintype.card (ZMod 3) := by
    rw [Fintype.card_coe,ZMod.card]; exact (List.toFinset_card_of_nodup (G.simple x).1).trans (G.cubic x)
  obtain ⟨y,hy⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩).2 k
  exact ⟨face y,(dart_ends (inc y)).1,hy⟩

theorem color_classes_from_coloring (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (i j k : ZMod 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ A B C : List (List (Fin n)),
      (A ++ B ++ C).Perm G.faces ∧ CoversOnce A ∧ CoversOnce B ∧ CoversOnce C ∧
      ∀ f : Face G, (f.val ∈ A ↔ c f = i) ∧ (f.val ∈ B ↔ c f = j) ∧ (f.val ∈ C ↔ c f = k) := by
  classical
  let col (f : List (Fin n)) : ZMod 3 := if h : f ∈ G.faces then c ⟨f,List.mem_toFinset.mpr h⟩ else 0
  let cls (k : ZMod 3) := G.faces.filter (fun f => col f = k)
  have assigned (f : Face G) : col f.val = c f := by simp [col,List.mem_toFinset.mp f.property]
  have cov (k) : CoversOnce (cls k) := by
    apply (List.perm_ext_iff_of_nodup _ (List.nodup_finRange n)).mpr
    · intro x
      obtain ⟨f,hx,hc⟩ := all_around G c proper x k
      simp only [List.mem_finRange,iff_true,List.mem_flatten]
      exact ⟨f.val,List.mem_filter.mpr ⟨List.mem_toFinset.mp f.property,by simp [assigned,hc]⟩,hx⟩
    · apply List.pairwise_flatten.mpr
      constructor
      · exact fun f hf => (G.facial _ (List.mem_filter.mp hf).1).1
      · apply ((faces_nodup G).filter (fun f => decide (col f = k))).imp_of_mem
        intro f g hf hg ne x hx y hy eq
        subst y
        obtain ⟨hf,fc⟩ := List.mem_filter.mp hf
        obtain ⟨hg,gc⟩ := List.mem_filter.mp hg
        let F : Face G := ⟨f,List.mem_toFinset.mpr hf⟩
        let H : Face G := ⟨g,List.mem_toFinset.mpr hg⟩
        have e : c F = c H := (assigned F).symm.trans ((of_decide_eq_true fc).trans
          ((of_decide_eq_true gc).symm.trans (assigned H)))
        exact ne (congrArg Subtype.val (around_distinct G c proper hx hy e))
  refine ⟨cls i,cls j,cls k,?_,cov _,cov _,cov _,fun f => ?_⟩
  · have nd := faces_nodup G
    apply (List.perm_ext_iff_of_nodup _ nd).mpr
    · intro f
      have trich : ∀ i j k a : ZMod 3, i ≠ j → i ≠ k → j ≠ k → a = i ∨ a = j ∨ a = k := by decide
      rcases trich i j k (col f) ij ik jk with h|h|h <;>
        simp [cls,h,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]
    · simp only [cls,List.nodup_append]
      have each k : (cls k).Nodup := nd.filter _
      refine ⟨⟨each i,each j,?_⟩,each k,?_⟩
      · intro f hi hj
        have eq (k) (h : f ∈ cls k) : col f = k := of_decide_eq_true (List.mem_filter.mp h).2
        exact ij ((eq i hi).symm.trans (eq j hj))
      · intro f hf hk
        have eq (k) (h : f ∈ cls k) : col f = k := of_decide_eq_true (List.mem_filter.mp h).2
        rcases List.mem_append.mp hf with h|h
        · exact ik ((eq i h).symm.trans (eq k hk))
        · exact jk ((eq j h).symm.trans (eq k hk))
  · simp [cls,assigned,List.mem_toFinset.mp f.property]

theorem color_classes : ∃ A B C : List (List (Fin n)),
    (A ++ B ++ C).Perm G.faces ∧ CoversOnce A ∧ CoversOnce B ∧ CoversOnce C := by
  obtain ⟨c,proper⟩ := face_three_color G
  obtain ⟨A,B,C,p,ha,hb,hc,_⟩ := color_classes_from_coloring G c proper 0 1 2
    (by decide) (by decide) (by decide)
  exact ⟨A,B,C,p,ha,hb,hc⟩

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.color_classes
