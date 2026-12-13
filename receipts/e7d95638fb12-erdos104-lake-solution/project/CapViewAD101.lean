import CapBackedAD101
import CapSupply101

/- Adapter from the original projected real records. The nonvertical
chart bound alone does NOT give the vertical part of the no-five test;
for that case return to the raw no-five witness through the shear. -/

namespace CapViewAD101
open Lean.Grind Classical CapAD101 CapVal101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α ι β : Type} [Field F]
  {V : List α} {l : List ι} {q : ι → CapRoles101.Quad α}
  {x y : α → F} {a b z : α}

def pack (q : CapRoles101.Quad α) : Quad α := ⟨q.a,q.b,q.c,q.d⟩
def records (l : List ι) (q : ι → CapRoles101.Quad α) := l.map (fun e => pack (q e))
def point (x y : α → F) (a : α) (i : XYZ) :=
  if i=0 then x a else if i=1 then y a else (1:F)

theorem coord_expr (x y : α → F) (a b z : α) :
    orient3 (point x y z) (point x y a) (point x y b) =
    x z*(y a-y b)-y z*(x a-x b)+(x a*y b-x b*y a) := by
  change x z*(y a*1-1*y b)-y z*(x a*1-1*x b)+1*(x a*y b-y a*x b) = _
  grind

theorem graph_line {m k : F}
    (ha : y a=m*x a+k) (hb : y b=m*x b+k) (hz : y z=m*x z+k) (hn : x a≠x b) :
    ∃ r t, ∀ i, point x y z i=r*point x y a i+t*point x y b i := by
  let r := (x z - x b)/(x a - x b)
  have hr : r*(x a-x b)=x z-x b := Field.div_mul_cancel (by grind)
  refine ⟨r,1-r,?_⟩
  intro i
  unfold point
  split
  · grind
  split
  · rw [ha,hb,hz]
    have := congrArg (fun t => m*t) hr
    grind
  · grind

theorem points_distinct (h : CapRecords101.Points V x y) :
    DistinctPoints V (point x y) := by
  constructor
  · intro a _
    exact ⟨2,show (1:F) ≠ 0 by grind⟩
  · intro a ha b hb hn
    by_cases hx : x a=x b
    · have hy : y a≠y b := fun he => hn (h _ ha _ hb hx he)
      exact ⟨1,2,show y a*1-1*y b ≠ 0 by grind⟩
    · exact ⟨0,2,show x a*1-1*x b ≠ 0 by grind⟩

theorem injective_map101 {f : ι → β} (nd : l.Nodup)
    (h : ∀ e ∈ l, ∀ g ∈ l, f e=f g → e=g) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn (fun a ha b hb => h a (by simp [ha]) b (by simp [hb]))⟩
    intro hm
    obtain ⟨g,hg,hge⟩ := List.mem_map.mp hm
    exact he ((h g (by simp [hg]) e (by simp) hge) ▸ hg)

theorem packed_proper (p : CapRoles101.Quad α) (h : p.Distinct) : proper (pack p) := by
  simp [proper,pack]
  unfold CapRoles101.Quad.Distinct at h
  grind

theorem pair_unique (h : CapProjection101.Data V l q x y) :
    UniquePairs (records l q) := by
  intro e he f hf p hpe hpf
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  obtain ⟨a,b⟩ := p
  have han := inner_attends (e:=pack (q i)) (a:=a) (b:=b) (Or.inl hpe)
  have hbn := inner_attends (e:=pack (q j)) (a:=a) (b:=b) (Or.inl hpf)
  have hn := (direct_data (packed_proper _ (h.dist i hi)) (V:=V) (h.members i hi) hpe).2.2
  rw [h.uniq i hi j hj a b hn han.1 han.2 hbn.1 hbn.2]

theorem pack_off (h : CapProjection101.Data V l q x y)
    {i j : ι} (hi : i∈l) (hj : j∈l) (hne : i≠j) :
    ∃ z, (q i).Uses z ∧ ¬ (q j).Uses z := by
  apply Classical.byContradiction; intro hno
  have hh (z : α) (hz : (q i).Uses z) : (q j).Uses z :=
    Classical.byContradiction fun hn => hno ⟨z,hz,hn⟩
  exact hne (h.uniq _ hi _ hj _ _ (h.dist i hi).1 (Or.inl rfl) (Or.inr (Or.inl rfl))
    (hh _ (Or.inl rfl)) (hh _ (Or.inr (Or.inl rfl))))

theorem proj_line (h : CapProjection101.Data V l q x y) {i : ι} (hi : i∈l) :
    ∃ m k, x (q i).a ≠ x (q i).b ∧ ∀ z ∈ V, y z=m*x z+k ↔ (q i).Uses z := by
  obtain ⟨m,k,he⟩ := h.inc i hi
  exact ⟨m,k,fun hn => (h.dist i hi).1 (h.inj i hi _ _ (Or.inl rfl)
    (Or.inr (Or.inl rfl)) hn),CapRecords101.exact_hits h hi (w:=(m,k)) he⟩

theorem record_distinct (h : CapProjection101.Data V l q x y) :
    (records l q).Nodup := by
  apply injective_map101 h.edges
  intro i hi j hj he
  by_cases hn : i=j
  · exact hn
  obtain ⟨a,ha,hab⟩ := pack_off h hi hj hn
  have he' : pack (q i)=pack (q j) := he
  have ha' : attends (pack (q i)) a := ha
  rw [he'] at ha'
  exact False.elim (hab ha')

theorem lines_apart (h : CapProjection101.Data V l q x y) :
    ApartRows (point x y) (records l q) := by
  intro e he f hf hne
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  have hij : i≠j := fun he => hne (by rw [he])
  obtain ⟨z,hz,hnot⟩ := pack_off h hi hj hij
  obtain ⟨m,k,hx,hgraph⟩ := proj_line h hj
  have hv := h.members j hj
  have ha := (hgraph _ hv.1).mpr (Or.inl rfl)
  have hb := (hgraph _ hv.2.1).mpr (Or.inr (Or.inl rfl))
  refine ⟨z,hz,?_⟩
  change orient3 (point x y z) (point x y (q j).a) (point x y (q j).b) ≠ 0
  intro hh
  apply hnot
  apply (hgraph z (h.mem hi hz)).mp
  rw [coord_expr,ha,hb] at hh
  grind

theorem record_frame (h : CapProjection101.Data V l q x y)
    (hp : CapRecords101.Points V x y) :
    FrameGraph V (records l q) (point x y) := by
  refine ⟨⟨points_distinct hp,?_,?_⟩,?_,h.vertices,record_distinct h,
    pair_unique h,lines_apart h⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact packed_proper _ (h.dist i hi)
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact h.members i hi
  · intro e he z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    obtain ⟨m,k,hx,hgraph⟩ := proj_line h hi
    have hv := h.members i hi
    have ha := (hgraph _ hv.1).mpr (Or.inl rfl)
    have hb := (hgraph _ hv.2.1).mpr (Or.inr (Or.inl rfl))
    have hu := (hgraph z (h.mem hi hz)).mpr hz
    exact graph_line ha hb hu hx

theorem no_five (h : CapProjection101.Data V l q x y)
    (hp : CapRecords101.Points V x y)
    (vert : ∀ a ∈ V, pop V (fun z => x z=x a) ≤ 4) :
    ThinLines V (point x y) := by
  intro a ha b hb hab
  by_cases hx : x a=x b
  · have hy : y a≠y b := fun h' => hab (hp _ ha _ hb hx h')
    apply Nat.le_trans _ (vert _ ha)
    apply mass_mono
    intro z _
    by_cases he : x z=x a
    · rw [tick_true he]; exact tick_le _
    · have hh : orient3 (point x y z) (point x y a) (point x y b)≠0 := by
        rw [coord_expr,hx]
        grind
      rw [tick_false hh]; omega
  let m := (y a-y b)/(x a-x b)
  let k := y a-m*x a
  have hm : m*(x a-x b)=y a-y b := Field.div_mul_cancel (by grind)
  obtain ⟨U,hU,hcover⟩ := h.cap m k
  rw [pop_filter]
  apply Nat.le_trans _ hU
  apply length_sub (h.vertices.filter _)
  intro z hz
  obtain ⟨hz',hzero⟩ := List.mem_filter.mp hz
  have he : orient3 (point x y z) (point x y a) (point x y b)=0 :=
    of_decide_eq_true hzero
  rw [coord_expr] at he
  apply hcover z hz'
  unfold k
  have := congrArg (fun c => c*x z) hm
  have := congrArg (fun c => c*x a) hm
  grind

variable [LE F] [LT F] {η A : F} {D d m₀ : Nat}

theorem view_vertical (v : CapSupply101.View α ι F η A D d m₀)
    (a : α) (ha : a∈v.input.s) :
    pop v.input.s (fun z => v.X z=v.X a) ≤ 4 := by
  rw [pop_filter]
  let U := v.input.s.filter (fun z => decide (v.X z=v.X a))
  apply Nat.le_of_not_gt
  intro h
  have hh : 5 ≤ U.length := h
  have hs : U.Sublist v.input.s := List.filter_sublist
  apply v.input.raw.cap (U.take 5) ((List.take_sublist 5 U).trans hs)
    (List.length_take_of_le hh)
  refine ⟨v.input.x a + v.t*v.input.y a,0,-v.t,1,?_⟩
  intro z hz
  obtain ⟨hm,he⟩ := List.mem_filter.mp ((List.take_sublist 5 U).subset hz)
  have hzx : v.X z=v.X a := of_decide_eq_true he
  have hshear := v.chart.injective hm ha hzx
  unfold CapPlane101.shear at hshear
  exact ⟨v.input.y z,by grind,by grind⟩

theorem view_frame (v : CapSupply101.View α ι F η A D d m₀) :
    FrameGraph v.input.s (records v.l v.q) (point v.X v.Y) ∧
    ThinLines v.input.s (point v.X v.Y) ∧
    v.input.s.length^2 ≤ D*(records v.l v.q).length :=
  ⟨record_frame v.frame.data v.frame.physical.points,
   no_five v.frame.data v.frame.physical.points (view_vertical v),
   by simpa [records,Nat.pow_two] using v.dense⟩

end
end CapViewAD101
#print axioms CapViewAD101.record_frame
#print axioms CapViewAD101.view_vertical
#print axioms CapViewAD101.view_frame
