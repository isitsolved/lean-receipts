import HeZhangSphere.FoldSaddle
import HeZhangSphere.SquareAnchor
import HeZhangSphere.ShortObstruction

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
include proper

/-- An arriving low wedge retains the source color even if its face is regular. -/
theorem wedge_color {q : Face G} {z} (w : LowWedge P r q z) : c q = c r := by
  obtain ⟨p,u,fan,a⟩ := low_wedge_predecessor P r w
  obtain ⟨s,t,st,us,zs,ut,zt⟩ := edge_faces a.across
  have ps : c p ≠ c s := fun e => a.leftOld ((around_distinct G c proper fan.2.1 us e) ▸ zs)
  have pt : c p ≠ c t := fun e => a.leftOld ((around_distinct G c proper fan.2.1 ut e) ▸ zt)
  have qs : c q ≠ c s := fun e => a.leftNew ((around_distinct G c proper w.1 zs e) ▸ us)
  have qt : c q ≠ c t := fun e => a.leftNew ((around_distinct G c proper w.1 zt e) ▸ ut)
  have cs : c s ≠ c t := fun e => st (around_distinct G c proper us ut e)
  have three : ∀ a b s t : ZMod 3, a ≠ s → a ≠ t → b ≠ s → b ≠ t → s ≠ t → a = b := by decide
  exact (three _ _ _ _ qs qt ps pt cs).trans (fan_root_color P r c proper fan)

/-- Two different high white centers imply a source-colored corner. -/
theorem two_high_color {f : Face G} {x y} (xf : x ∈ f.val) (yf : y ∈ f.val)
    (xy : x ≠ y) (wx : P.part x = true) (wy : P.part y = true)
    (hx : height P r (corner f) < height P r (center x))
    (hy : height P r (corner f) < height P r (center y)) : c f = c r := by
  by_cases fr : f = r
  · rw [fr]
  obtain ⟨z,zf,lo⟩ := lower_incident_center P r fr
  have high {b : Fin n} := @all_black_high _ G P r f x y xf yf xy wx wy hx hy b
  have white : P.part z = true := by
    cases eq : P.part z with
    | false => have := high zf eq; omega
    | true => rfl
  apply wedge_color P r c proper (z := z)
  refine ⟨zf,white,lo,fun i ti => high (touch_ends ti).2 ?_⟩
  simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp f.property) ti),white]

/-- At a black center below a source-colored corner the descending step
exists in the original graph. At a peak it supplies the anchor base. -/
theorem black_descent {q : Face G} (color : c q = c r) {b} (bq : b ∈ q.val)
    (black : P.part b = false) (low : height P r (center b) < height P r (corner q)) :
    ∃ w ∈ G.neighbors b, level P r b = level P r w + 1 := by
  obtain ⟨f,bf,hf⟩ := black_has_low_corner P r black
  have diff : c f ≠ c r := by
    intro h
    have eq := around_distinct G c proper bf bq (h.trans color.symm)
    rw [eq] at hf
    omega
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp f.property) bf
  have ax := touch_adj (List.mem_toFinset.mp f.property) tx
  have ay := touch_adj (List.mem_toFinset.mp f.property) ty
  have wx : P.part x = true := by simp [P.cross _ _ ax,black]
  have wy : P.part y = true := by simp [P.cross _ _ ay,black]
  by_contra! missing
  have rise {v} (vAdj : v ∈ G.neighbors b) (white : P.part v = true) :
      height P r (corner f) < height P r (center v) := by
    have eq := (level_step r vAdj black).resolve_right (missing v vAdj)
    have hm := height_mod P r (center v)
    have bm := height_mod P r (center b)
    unfold level at eq
    simp [phase,white,black] at hm bm
    omega
  exact diff (two_high_color P r c proper (touch_ends tx).2 (touch_ends ty).2 xy wx wy
    (rise ax wx) (rise ay wy))

omit proper in
private theorem constant_on_boundary {α : Type} (L : α → Nat) (f : List α)
    (flat : ∀ d ∈ darts f, L d.1 = L d.2) {a b} (ha : a ∈ f) (hb : b ∈ f) :
    L a = L b := by
  have chain (x t : α) (xs : List α)
      (h : ∀ d ∈ (x :: xs).zip (xs ++ [t]), L d.1 = L d.2) :
      ∀ y ∈ x :: xs, L x = L y := by
    induction xs generalizing x with
    | nil => simp
    | cons v vs ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · rfl
      · exact (h (x,v) (by simp [List.zip])).trans
          (ih v (fun d hd => h d (by simpa [List.zip] using Or.inr hd)) y mem)
  cases f with
  | nil => simp at ha
  | cons x xs =>
    have rot : (x::xs).rotateLeft 1 = xs ++ [x] := by
      cases xs <;> simp [List.rotateLeft,Nat.mod_eq_of_lt]
    rw [darts,rot] at flat
    exact (chain x x xs flat a ha).symm.trans (chain x x xs flat b hb)

omit proper in
theorem zero_arity_centers {q : Face G} (qr : q ≠ r) (zero : arity P r q = 0) :
    ∀ x ∈ q.val, height P r (center x) < height P r (corner q) := by
  have degree := degree_eq_twice_arity P r q
  rw [zero,mul_zero,List.length_eq_zero_iff] at degree
  have flat (d) (hd : d ∈ darts q.val) : level P r d.1 = level P r d.2 := by
    by_contra ne
    have h : d ∈ (darts q.val).filter (fun e => decide (level P r e.1 ≠ level P r e.2)) := List.mem_filter.mpr ⟨hd,decide_eq_true ne⟩
    rw [degree] at h
    exact List.not_mem_nil h
  obtain ⟨b,bq,low⟩ := lower_incident_center P r qr
  intro x xq
  have eq := constant_on_boundary (level P r) q.val flat bq xq
  have bm := height_of_radius P r bq
  have xm := height_of_radius P r xq
  have qm := height_mod P r (corner q)
  unfold level at eq
  cases bx : P.part b <;> cases xx : P.part x <;> simp [phase,bx,xx] at bm xm qm <;> omega

/-- At every non-root arity-zero corner of the source color there is an actual
triangle of dual edges with exactly its opposite edge already selected. The
two added primal edges have both endpoints in the peak face. -/
theorem peak_anchor {q : Face G} (qr : q ≠ r) (color : c q = c r)
    (zero : arity P r q = 0) :
    let old := Finset.univ.filter (selected P r)
    ∃ b : Fin n, ∃ a d base : Edge G, b ∈ q.val ∧ P.part b = false ∧
      atVertex b a ∧ atVertex b d ∧ atVertex b base ∧ base ∈ old ∧
      a ∉ old ∧ d ∉ old ∧ a ≠ d ∧
      src G a ∈ q.val ∧ dst G a ∈ q.val ∧ src G d ∈ q.val ∧ dst G d ∈ q.val := by
  classical
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  have whites := face_whites P q
  have total := (List.filter_append_perm P.part q.val).length_eq
  simp only [List.length_append] at total
  obtain ⟨b,bm⟩ := List.exists_mem_of_length_pos (show 0 < (q.val.filter (fun x => !P.part x)).length by omega)
  obtain ⟨bq,bb⟩ := List.mem_filter.mp bm
  have black : P.part b = false := by simpa using bb
  have low := zero_arity_centers P r qr zero
  obtain ⟨w,bw,desc⟩ := black_descent P r c proper color bq black (low b bq)
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) bq
  let E {v : Fin n} (adj : v ∈ G.neighbors b) := undirected (dartOf G adj)
  have pair {v} (a : v ∈ G.neighbors b) : (E a).val.val = edge b v := edge_pair _
  have inc {v} (a : v ∈ G.neighbors b) : atVertex b (E a) := by
    unfold atVertex src dst; rw [pair]; unfold edge; split <;> simp
  have sel {v} (a : v ∈ G.neighbors b) : selected P r (E a) ↔ level P r b ≠ level P r v := by
    unfold selected src dst; rw [pair]; unfold edge; split <;> simp [ne_comm]
  have ends {v} (vIn : v ∈ q.val) (a : v ∈ G.neighbors b) :
      src G (E a) ∈ q.val ∧ dst G (E a) ∈ q.val := by
    unfold src dst; rw [pair]; unfold edge; split <;> simp [bq,vIn]
  have miss {v} (vIn : v ∈ q.val) (a : v ∈ G.neighbors b) : ¬ selected P r (E a) := by
    rw [sel,not_ne_iff]
    have h := height_of_radius P r vIn
    have j := height_of_radius P r bq
    have hv := low v vIn
    have hb := low b bq
    have hm := height_mod P r (corner q)
    have wh : P.part v = true := by simp [P.cross _ _ a,black]
    simp [phase,black,wh] at h j hm
    unfold level
    omega
  have ax := touch_adj (List.mem_toFinset.mp q.property) tx
  have ay := touch_adj (List.mem_toFinset.mp q.property) ty
  have xq := (touch_ends tx).2
  have yq := (touch_ends ty).2
  have ne : E ax ≠ E ay := by
    intro eq
    have h := congrArg (fun e : Edge G => e.val.val) eq
    change (E ax).val.val = (E ay).val.val at h
    rw [pair,pair] at h
    unfold edge at h
    split at h <;> split at h <;> simp_all
  exact ⟨b,E ax,E ay,E bw,bq,black,inc ax,inc ay,inc bw,by simpa [sel] using (show level P r b ≠ level P r w by omega),
    by simp [miss xq ax],by simp [miss yq ay],ne,(ends xq ax).1,(ends xq ax).2,ends yq ay⟩

end HeZhang.FacialMap.Sphere.Branch600
