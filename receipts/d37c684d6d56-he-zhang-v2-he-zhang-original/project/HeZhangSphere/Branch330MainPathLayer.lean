import HeZhangSphere.Branch330LayerDegree
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.List.FinRange

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}

def LayerArc (P : Bipartition G) (r : Face G) (h : ℕ) (u v : Face G) : Prop :=
  ∃ e : Edge G, 0 < load P (layerPotential P r h) e ∧ tail P e = u ∧ head P e = v

private theorem tail_mem_sides (P : Bipartition G) (e : Edge G) : tail P e ∈ sides e := by
  cases hb : P.part (src G e) <;> simp [tail,sides,hb]

private theorem head_mem_sides (P : Bipartition G) (e : Edge G) : head P e ∈ sides e := by
  cases hb : P.part (src G e) <;> simp [head,sides,hb]

private theorem arc_ne (P : Bipartition G) (e : Edge G) : tail P e ≠ head P e := by
  obtain ⟨c,h⟩ := face_three_color G
  have lr : left G e ≠ right G e := fun q => h e (congrArg c q)
  cases b : P.part (src G e) <;> simp [tail,head,b,lr,lr.symm]

theorem positive_arc_layer (P : Bipartition G) (r : Face G) (h : ℕ) {e : Edge G}
    (pos : 0 < load P (layerPotential P r h) e) (g : Face G) (inc : g ∈ sides e) :
    height P r (corner g) = 6*h := by
  have a := adjacent G e.val
  change dst G e ∈ G.neighbors (src G e) at a
  have gap : level P r (src G e) ≤ level P r (dst G e)+1 ∧
      level P r (dst G e) ≤ level P r (src G e)+1 := by
    cases b : P.part (src G e)
    · have := level_step r a b
      omega
    · have hb : P.part (dst G e) = false := by simp [P.cross _ _ a,b]
      have := level_step r (G.symmetric _ _ a) hb
      omega
  rw [layer_load] at pos
  split at pos
  · rename_i sep
    by_cases l : h ≤ level P r (src G e)
    · have k : ¬ h ≤ level P r (dst G e) := fun k => sep (propext ⟨fun _ => k,fun _ => l⟩)
      have old : selected P r e := by unfold selected; omega
      rw [selected_at_height P r old inc,max_eq_left (by omega)]
      omega
    · have k : h ≤ level P r (dst G e) :=
        Classical.byContradiction fun k => sep (propext ⟨fun c => (l c).elim,fun c => (k c).elim⟩)
      have old : selected P r e := by unfold selected; omega
      rw [selected_at_height P r old inc,max_eq_right (by omega)]
      omega
  · norm_num at pos

/-- The directed cycle at one layer, opened at a specified positive edge.
The ordered faces contain each actual corner of this layer exactly once. -/
structure OpenedLayer (P : Bipartition G) (r : Face G) (h : ℕ) (removed : Edge G) where
  faces : List (Face G)
  nodup : faces.Nodup
  complete : ∀ q, q ∈ faces ↔ height P r (corner q) = 6*h
  first : faces.head? = some (head P removed)
  last : faces.getLast? = some (tail P removed)
  chain : faces.Chain' (LayerArc P r h)

/-- The directed graph formed from actual edges satisfying a selection
predicate. -/
def SupportArc (P : Bipartition G) (live : Edge G → Prop) (u v : Face G) : Prop :=
  ∃ e : Edge G, live e ∧ tail P e = u ∧ head P e = v

structure OpenedSupport (P : Bipartition G) (live : Edge G → Prop)
    (member : Face G → Prop) (removed : Edge G) where
  faces : List (Face G)
  nodup : faces.Nodup
  complete : ∀ q, q ∈ faces ↔ member q
  first : faces.head? = some (head P removed)
  last : faces.getLast? = some (tail P removed)
  chain : faces.Chain' (SupportArc P live)

/-- Open a cycle on a set of faces whose supported incoming and outgoing
arcs are unique. All connections and the removed edge belong to the same
actual edge predicate. -/
theorem open_supported_cycle (P : Bipartition G) (live : Edge G → Prop) (member : Face G → Prop)
    (ports : ∀ q, member q → (∃! e : Edge G, live e ∧ tail P e = q) ∧
      (∃! e : Edge G, live e ∧ head P e = q))
    (tailPort : ∀ e, live e → member (tail P e))
    (headPort : ∀ e, live e → member (head P e))
    (reach : ∀ e d : Edge G, live e → live d →
      Relation.ReflTransGen (SupportArc P live) (tail P e) (tail P d))
    (removed : Edge G) (pos : live removed) :
    Nonempty (OpenedSupport P live member removed) := by
  classical
  let T := {q : Face G // member q}
  have port (q : T) := ports q.val q.property
  let edge (q : T) : Edge G := (port q).1.choose
  have edgePos (q : T) : live (edge q) := (port q).1.choose_spec.1.1
  have edgeTail (q : T) : tail P (edge q) = q.val := (port q).1.choose_spec.1.2
  have edgeUnique (q : T) {e : Edge G} (p : live e)
      (t : tail P e = q.val) : e = edge q := (port q).1.choose_spec.2 _ ⟨p,t⟩
  let succ (q : T) : T :=
    ⟨head P (edge q),headPort _ (edgePos q)⟩
  have inj : Function.Injective succ := by
    intro x y eq
    have v := (port (succ x)).2.choose_spec.2
    have same := (v (edge x) ⟨edgePos x,rfl⟩).trans
      ((v (edge y) ⟨edgePos y,(congrArg Subtype.val eq).symm⟩).symm)
    exact Subtype.ext ((edgeTail x).symm.trans ((congrArg (tail P) same).trans (edgeTail y)))
  let perm : Equiv.Perm T := Equiv.ofBijective succ ⟨inj,Finite.surjective_of_injective inj⟩
  have move (x y : T) (h : SupportArc P live x.val y.val) : perm x = y := by
    obtain ⟨e,p,t,d⟩ := h
    exact Subtype.ext ((congrArg (head P) (edgeUnique x p t)).symm.trans d)
  have reachable {a b : Face G} (w : Relation.ReflTransGen (SupportArc P live) a b) :
      ∀ x y : T, x.val = a → y.val = b → ∃ k : ℕ, (perm ^ k) x = y := by
    induction w with
    | refl =>
      intro x y hx hy
      exact ⟨0,by simpa using (Subtype.ext (hx.trans hy.symm) : x = y)⟩
    | @tail b z path next ih =>
      intro x y hx hy
      obtain ⟨e,ep,et,eh⟩ := next
      let q : T := ⟨b,et ▸ tailPort e ep⟩
      obtain ⟨k,eq⟩ := ih x q hx rfl
      have next' : perm q = y := move q y ⟨e,ep,et,eh.trans hy.symm⟩
      exact ⟨k+1,by rw [pow_succ',Equiv.Perm.mul_apply,eq,next']⟩
  have same (x y : T) : perm.SameCycle x y := by
    obtain ⟨k,eq⟩ := reachable (reach (edge x) (edge y) (edgePos x) (edgePos y))
      x y (edgeTail x).symm (edgeTail y).symm
    exact ⟨(k : ℤ),by simpa using eq⟩
  let start : T := ⟨head P removed,headPort removed pos⟩
  let finish : T := ⟨tail P removed,tailPort removed pos⟩
  have noFix (q : T) : perm q ≠ q := fun eq =>
    arc_ne P (edge q) ((edgeTail q).trans ((congrArg Subtype.val eq).symm))
  have wraps : perm finish = start := move finish start ⟨removed,pos,rfl,rfl⟩
  have isCycle : perm.IsCycle := ⟨start,noFix start,fun {_} _ => same _ _⟩
  let count := orderOf perm
  have positive : 0 < count := orderOf_pos perm
  let orbit (i : Fin count) : T := (perm ^ i.val) start
  have unique : Function.Injective orbit := by
    intro i j eq
    have pq : perm ^ i.val = perm ^ j.val :=
      isCycle.pow_eq_pow_iff.mpr ⟨start,noFix start,eq⟩
    exact Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt pq)
  have lastOrbit : orbit ⟨count-1,by omega⟩ = finish := by
    apply perm.injective
    change perm ((perm ^ (count-1)) start) = perm finish
    rw [wraps,←Equiv.Perm.mul_apply,←pow_succ',Nat.sub_add_cancel (by omega)]
    change (perm ^ orderOf perm) start = start
    rw [pow_orderOf_eq_one]
    rfl
  let get (i : Fin count) : Face G := (orbit i).val
  let ls := List.ofFn get
  have len : ls.length = count := List.length_ofFn
  have chain : ls.Chain' (SupportArc P live) := by
    rw [List.chain'_iff_get]
    intro i hi
    simp only [ls,List.get_ofFn]
    change SupportArc P live ((perm ^ i) start).val ((perm ^ (i+1)) start).val
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ⟨edge _,edgePos _,edgeTail _,rfl⟩
  refine ⟨⟨ls,List.nodup_ofFn_ofInjective (fun _ _ eq => unique (Subtype.ext eq)),
    ?_,?_,?_,chain⟩⟩
  · intro q
    constructor
    · intro hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact (orbit i).property
    · intro hq
      let v : T := ⟨q,hq⟩
      obtain ⟨i,eq⟩ := (same start v).exists_fin_pow_eq
      exact List.mem_ofFn.mpr ⟨i,congrArg Subtype.val eq⟩
  · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega : 0 < ls.length)]
    simp [ls,get,orbit,start]
  · have ne : ls ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getLast?_eq_getLast ne,List.getLast_eq_getElem]
    simp only [ls,List.getElem_ofFn,List.length_ofFn]
    exact congrArg (fun y : T => some y.val) lastOrbit

/-- Strong connectivity and regular ports identify one traversable cycle on
the entire layer. Cutting any of its arcs orders the remaining directed path. -/
theorem open_layer (P : Bipartition G) (r : Face G) (h : ℕ)
    (reg : ∀ q : Face G, height P r (corner q) = 6*h → arity P r q = 1)
    (reach : ∀ e d : Edge G, 0 < load P (layerPotential P r h) e →
      0 < load P (layerPotential P r h) d →
      Relation.ReflTransGen (LayerArc P r h) (tail P e) (tail P d))
    (removed : Edge G) (pos : 0 < load P (layerPotential P r h) removed) :
    Nonempty (OpenedLayer P r h removed) := by
  have inTail (e : Edge G) (live : 0 < load P (layerPotential P r h) e) :
      height P r (corner (tail P e)) = 6*h :=
    positive_arc_layer P r h live _ (tail_mem_sides P e)
  have inHead (e : Edge G) (live : 0 < load P (layerPotential P r h) e) :
      height P r (corner (head P e)) = 6*h :=
    positive_arc_layer P r h live _ (head_mem_sides P e)
  obtain ⟨d⟩ := open_supported_cycle P (fun e => 0 < load P (layerPotential P r h) e)
    (fun q => height P r (corner q) = 6*h)
    (fun q hq => regular_layer_ports P r (reg q hq) hq) inTail inHead reach removed pos
  exact ⟨⟨d.faces,d.nodup,d.complete,d.first,d.last,d.chain⟩⟩

/-- Open any layer of the saddle-free square point source once its two
zero-arity corners are excluded from the layer. -/
theorem saddle_free_open_layer (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (h : ℕ) (reg : ∀ q : Face G, height P r (corner q) = 6*h → arity P r q = 1)
    (e : Edge G) (pos : 0 < load P (layerPotential P r h) e) :
    Nonempty (OpenedLayer P r h e) :=
  open_layer P r h reg
    (fun _ _ ep dp => saddle_free_layer_path P r part ac bc cc qa qb qc ra sq free h ep dp) e pos

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.positive_arc_layer
#print axioms HeZhang.FacialMap.Sphere.Branch330.open_layer
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_open_layer
#print axioms HeZhang.FacialMap.Sphere.Branch330.open_supported_cycle
