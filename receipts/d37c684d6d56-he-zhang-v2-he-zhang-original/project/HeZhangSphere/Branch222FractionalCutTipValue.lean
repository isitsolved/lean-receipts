import HeZhangSphere.Branch222FractionalCutTrace
import HeZhangSphere.FaceRim

namespace HeZhang.FacialMap.Sphere.Branch222
open Fold
variable {n : ℕ} {G : Map n} (P : Bipartition G)

private theorem along_rim_vertex_removed (q : Face G) {b z x : Fin n}
    (bq : b ∈ q.val) (zq : z ∈ q.val) (xq : x ∈ q.val) (zb : z ≠ b) (xb : x ≠ b)
    (U : Fin n → Prop) (stable : ∀ u v, Touch q.val u v → u ≠ b → v ≠ b → (U u ↔ U v)) :
    U z ↔ U x := by
  have zipped : ((darts q.val).map Prod.fst) = q.val := by
    have perm : (q.val.rotateLeft 1).Perm q.val := by
      dsimp only [List.rotateLeft]
      split
      · rfl
      · exact List.perm_append_comm.trans (List.take_append_drop .. ▸ List.Perm.refl _)
    unfold darts
    exact List.map_fst_zip perm.length_eq.ge
  obtain ⟨⟨a,y⟩,edge,ab⟩ := List.mem_map.mp (show b ∈ (darts q.val).map Prod.fst by rwa [zipped])
  change a = b at ab
  subst a
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  obtain ⟨tail,verts,edges⟩ := start_at_dart (by omega) edge
  have nd := verts.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp q.property)).1
  have out := (List.nodup_cons.mp nd).1
  have shape : darts (b::y::tail) = (b::y::tail).zip ((y::tail)++[b]) := by
    unfold darts
    have hs : ¬ (b::y::tail).length ≤ 1 := by simp
    simp [List.rotateLeft,hs,Nat.mod_eq_of_lt (by simp : 1 < (b::y::tail).length)]
  have inTail {u : Fin n} (uq : u ∈ q.val) (ub : u ≠ b) : u ∈ y::tail := by
    exact (List.mem_cons.mp (verts.mem_iff.mpr uq)).resolve_left ub
  have along (a : Fin n) (xs : List (Fin n)) :
      (∀ d ∈ (a::xs).zip (xs++[b]), d.1 ≠ b → d.2 ≠ b → (U d.1 ↔ U d.2)) →
      b ∉ (a::xs) → ∀ u ∈ a::xs, U a ↔ U u := by
    induction xs generalizing a with
    | nil => intro _ _ u m; obtain rfl := List.mem_singleton.mp m; rfl
    | cons t ts ih =>
      intro hold outside u m
      rcases List.mem_cons.mp m with rfl|m
      · rfl
      have atip : a ≠ b := fun eq => outside (by simp [eq])
      have tt : t ≠ b := fun eq => outside (by simp [eq])
      have adjacent := hold (a,t) (by simp [List.zip]) atip tt
      have rest := ih t (fun d hd => hold d (by simp only [List.cons_append,List.zip_cons_cons,List.mem_cons]; exact .inr hd))
        (fun e => outside (List.mem_cons_of_mem _ e)) u m
      exact adjacent.trans rest
  have hold (d : Fin n × Fin n) (on : d ∈ (y::tail).zip (tail++[b])) (db : d.1 ≠ b) (eb : d.2 ≠ b) :
      U d.1 ↔ U d.2 := by
    have e : d ∈ darts (b::y::tail) := by rw [shape]; simp only [List.cons_append,List.zip_cons_cons,List.mem_cons]; exact .inr on
    exact stable _ _ (.inl (edges.mem_iff.mp e)) db eb
  have left := along y tail hold out z (inTail zq zb)
  have right := along y tail hold out x (inTail xq xb)
  exact left.symm.trans right

private theorem white_neighbor_value {f : Fin n → ℚ} (bin : Binary P f) {z x : Fin n}
    (wz : P.part z = true) (adj : x ∈ G.neighbors z) : f z ≤ f x ∧ f x ≤ f z+1 := by
  have bx : P.part x = false := by simp [P.cross _ _ adj,wz]
  let e := undirected (dartOf G adj)
  have pair : e.val.val = edge z x := edge_pair _
  have value : load P f e = f x-f z := by
    unfold load src dst
    rw [pair]
    unfold edge
    split <;> simp [wz,bx]
  have h := bin e
  rw [value] at h
  rcases h with h|h <;> constructor <;> linarith

/-- Once one half of a rhombus has been moved between opposite rim tips,
the value at its black tip is one above the white tip. Both old and new
connections are measured on the actual facial rim. -/
theorem half_repair_tip_value {f : Fin n → ℚ} (bin : Binary P f) (q : Face G) {z b : Fin n}
    (zq : z ∈ q.val) (bq : b ∈ q.val) (white : P.part z = true) (black : P.part b = false)
    (flat : ∀ u v, Touch q.val u v → u ≠ b → v ≠ b → u ≠ z → v ≠ z → f u = f v)
    (changed : ∃ u, Touch q.val b u ∧ f b = f u+1)
    (unchanged : ∃ v, Touch q.val b v ∧ f b = f v) : f b = f z+1 := by
  let U (u : Fin n) := f z ≤ f u ∧ f u ≤ f z+1
  have stable (u v : Fin n) (t : Touch q.val u v) (ub : u ≠ b) (vb : v ≠ b) : U u ↔ U v := by
    have act := List.mem_toFinset.mp q.property
    by_cases uz : u = z
    · subst u
      exact ⟨fun _ => white_neighbor_value P bin white (touch_adj act t),fun _ => ⟨le_rfl,by linarith⟩⟩
    by_cases vz : v = z
    · subst v
      exact ⟨fun _ => ⟨le_rfl,by linarith⟩,fun _ => white_neighbor_value P bin white (touch_adj act t.symm)⟩
    simp [U,flat u v t ub vb uz vz]
  have zb : z ≠ b := fun eq => by simp [eq,black] at white
  have each {u : Fin n} (uQ : u ∈ q.val) (ub : u ≠ b) : U u :=
    (along_rim_vertex_removed q bq zq uQ zb ub U stable).mp ⟨le_rfl,by linarith⟩
  obtain ⟨u,tu,fu⟩ := changed
  obtain ⟨v,tv,fv⟩ := unchanged
  have outside {x : Fin n} (t : Touch q.val b x) : x ≠ b := by
    intro eq
    subst x
    exact (G.simple b).2 (touch_adj (List.mem_toFinset.mp q.property) t)
  have ub := (each (touch_ends tu).2 (outside tu)).1
  have vb := (each (touch_ends tv).2 (outside tv)).2
  change f z ≤ f u at ub
  change f v ≤ f z+1 at vb
  linarith

#print axioms half_repair_tip_value
end HeZhang.FacialMap.Sphere.Branch222
