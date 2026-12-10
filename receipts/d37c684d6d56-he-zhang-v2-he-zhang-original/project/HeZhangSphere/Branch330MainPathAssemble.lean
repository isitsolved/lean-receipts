import HeZhangSphere.Branch330MainPathColor
import HeZhangSphere.Branch330PathEnds
import Mathlib.Data.List.NodupEquivFin

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold
variable {n : ℕ} {G : Map n}

def MainArc (P : Bipartition G) (u v : Face G) :=
  ∃ e : Edge G, tail P e = u ∧ head P e = v

theorem LayerArc.mainArc {P : Bipartition G} {r : Face G} {h : ℕ} {u v : Face G}
    (a : LayerArc P r h u v) : MainArc P u v := by
  obtain ⟨e,_,u,v⟩ := a
  exact ⟨e,u,v⟩

/-- A list of actual faces and the two closing arcs give the indexed
augmented path used by the cut criterion. -/
theorem endPath_of_list_rank (P : Bipartition G) (l : List (Face G)) (long : 6 ≤ l.length)
    (nodup : l.Nodup) (span : ∀ g, g ∈ l) (ordered : l.Chain' (MainArc P))
    (first : MainArc P l[2] l[0])
    (last : MainArc P l[l.length-1] l[l.length-3]) :
    ∃ p : EndPath P (l.length-1), ∀ (i : ℕ) (hi : i < l.length),
      (p.rank l[i]).val = i := by
  classical
  let m := l.length-1
  have hm : m+1 = l.length := by omega
  let get := (Fin.castOrderIso hm).toEquiv.trans (List.Nodup.getEquivOfForallMemList l nodup span)
  have rank (i : ℕ) (hi : i < m+1) : (get.symm (l.get ⟨i,by omega⟩)).val = i := by
    have eq : get ⟨i,hi⟩ = l.get ⟨i,by omega⟩ := rfl
    rw [←eq,get.symm_apply_apply]
  obtain ⟨e₀,e₀t,e₀h⟩ := first
  obtain ⟨e₁,e₁t,e₁h⟩ := last
  have neighbor (i : Fin m) : MainArc P (l.get ⟨i.val,by have := i.isLt; omega⟩)
      (l.get ⟨i.val+1,by have := i.isLt; omega⟩) :=
    List.chain'_iff_get.mp ordered i.val i.isLt
  choose steps ht hh using neighbor
  refine ⟨⟨by omega,get.symm,steps,e₀,e₁,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i
    rw [ht i]
    exact rank _ (by have := i.isLt; omega)
  · intro i
    rw [hh i]
    exact rank _ (by have := i.isLt; omega)
  · rw [e₀t]
    exact rank 2 (by omega)
  · rw [e₀h]
    exact rank 0 (by omega)
  · rw [e₁t]
    exact rank _ (by omega)
  · rw [e₁h]
    exact (rank (l.length-3) (by omega)).trans (by omega)

  · intro i hi
    exact rank i (by omega)

theorem endPath_of_list (P : Bipartition G) (l : List (Face G)) (long : 6 ≤ l.length)
    (nodup : l.Nodup) (span : ∀ g, g ∈ l) (ordered : l.Chain' (MainArc P))
    (first : MainArc P l[2] l[0])
    (last : MainArc P l[l.length-1] l[l.length-3]) :
    Nonempty (EndPath P (l.length-1)) := by
  obtain ⟨p,_⟩ := endPath_of_list_rank P l long nodup span ordered first last
  exact ⟨p⟩

/-- A positive height-layer arc read using the chosen dual orientation. -/
def MainLayerArc (P Q : Bipartition G) (r : Face G) (h : ℕ) (a b : Face G) : Prop :=
  ∃ e : Edge G, 0 < load P (layerPotential P r h) e ∧ tail Q e = a ∧ head Q e = b

theorem MainLayerArc.mainArc {P Q : Bipartition G} {r : Face G} {h : ℕ} {a b : Face G}
    (p : MainLayerArc P Q r h a b) : MainArc Q a b := by
  obtain ⟨e,_,a,b⟩ := p
  exact ⟨e,a,b⟩

/-- An opened height layer read in the requested dual orientation. -/
structure OrientedOpenedLayer (P Q : Bipartition G) (r : Face G) (h : ℕ) (e : Edge G) where
  faces : List (Face G)
  nodup : faces.Nodup
  complete : ∀ q, q ∈ faces ↔ height P r (corner q) = 6*h
  first : faces.head? = some (head Q e)
  last : faces.getLast? = some (tail Q e)
  chain : faces.Chain' (MainLayerArc P Q r h)

def OpenedLayer.oriented {P Q : Bipartition G} {r : Face G} {h : ℕ} {e : Edge G}
    (l : OpenedLayer P r h e) (q : Q = P ∨ Q = reverseMainOrientation P) :
    Nonempty (OrientedOpenedLayer P Q r h e) := by
  rcases q with rfl|rfl
  · exact ⟨⟨l.faces,l.nodup,l.complete,l.first,l.last,l.chain⟩⟩
  · refine ⟨⟨l.faces.reverse,(by simpa using l.nodup),fun g => by simpa using l.complete g,
      by simpa using l.last,by simpa using l.first,?_⟩⟩
    rw [List.chain'_reverse]
    apply l.chain.imp
    intro a b w
    obtain ⟨d,dp,da,db⟩ := w
    exact ⟨d,dp,by simpa using db,by simpa using da⟩

/-- Data for opening each integer layer along the chosen arc on an ascending
route. A positive layer index is represented by a zero-based index plus one.
The field `link` joins the exit of one opened cycle to the entry of the next. -/
structure LayerLinks (P Q : Bipartition G) (r peak : Face G) (k : ℕ) where
  nonempty : 0 < k
  peakNe : peak ≠ r
  rootLevel : height P r (corner r) = 0
  peakLevel : height P r (corner peak) = 6*(k+1)
  belowPeak : ∀ g, height P r (corner g) ≤ 6*(k+1)
  rootOnly : ∀ g, height P r (corner g) = 0 → g = r
  topOnly : ∀ g, height P r (corner g) = 6*(k+1) → g = peak
  removed : Fin k → Edge G
  opened : ∀ j : Fin k, OrientedOpenedLayer P Q r (j.val+1) (removed j)
  enter : MainArc Q r (head Q (removed ⟨0,nonempty⟩))
  leave : MainArc Q (tail Q (removed ⟨k-1,by omega⟩)) peak
  link : ∀ (i : ℕ) (hi : i+1 < k),
    MainArc Q (tail Q (removed ⟨i,by omega⟩)) (head Q (removed ⟨i+1,hi⟩))

private theorem head_flatten_of {α : Type} {pieces : List (List α)} {l : List α}
    (first : pieces.head? = some l) (ne : l ≠ []) :
    pieces.flatten.head? = l.head? := by
  cases pieces with
  | nil => simp at first
  | cons a rest =>
    have eq : a = l := by simpa using first
    subst a
    exact List.head?_append_of_ne_nil _ ne

private theorem last_flatten_of {α : Type} {pieces : List (List α)} {l : List α}
    (last : pieces.getLast? = some l) (ne : l ≠ []) :
    pieces.flatten.getLast? = l.getLast? := by
  have first : (pieces.reverse.map List.reverse).head? = some l.reverse := by
    rw [List.head?_map,List.head?_reverse,last]
    rfl
  rw [←List.head?_reverse,←List.head?_reverse,List.reverse_flatten,←List.map_reverse]
  exact head_flatten_of first (by simpa using ne)

/-- The first root and last peak enclose the concatenated opened layers. -/
def LayerLinks.faces {P Q : Bipartition G} {r peak : Face G} {k : ℕ}
    (data : LayerLinks P Q r peak k) : List (Face G) :=
  [r] ++ (List.ofFn (fun i : Fin k => (data.opened i).faces)).flatten ++ [peak]

/-- Concatenate the opened cycles without repeating any face. Completeness
uses the integer height of every actual corner. -/
theorem LayerLinks.spanning_list {P Q : Bipartition G} {r peak : Face G} {k : ℕ}
    (data : LayerLinks P Q r peak k) :
    data.faces.Nodup ∧ (∀ g : Face G, g ∈ data.faces) ∧ data.faces.Chain' (MainArc Q) ∧
      data.faces.head? = some r ∧ data.faces.getLast? = some peak := by
  classical
  let pieces : List (List (Face G)) := List.ofFn (fun i : Fin k => (data.opened i).faces)
  let middle := pieces.flatten
  let all := [r] ++ middle ++ [peak]
  have positive := data.nonempty
  have sliceNe (i : Fin k) : (data.opened i).faces ≠ [] := by
    intro eq
    have first := (data.opened i).first
    rw [eq] at first
    cases first
  have memMid (g : Face G) : g ∈ middle ↔ ∃ j : Fin k, height P r (corner g) = 6*(j.val+1) := by
    change g ∈ pieces.flatten ↔ _
    constructor
    · intro gm
      obtain ⟨l,mem,hit⟩ := List.mem_flatten.mp gm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      exact ⟨i,(data.opened i).complete g |>.mp hit⟩
    · rintro ⟨i,hi⟩
      exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,(data.opened i).complete g |>.mpr hi⟩
  have pairwisePieces : pieces.Pairwise List.Disjoint := by
    change (List.ofFn _).Pairwise List.Disjoint
    apply List.pairwise_ofFn.mpr
    intro i j ij
    apply List.disjoint_left.mpr
    intro x xm xn
    have e := ((data.opened i).complete x |>.mp xm).symm.trans ((data.opened j).complete x |>.mp xn)
    have ne : i.val < j.val := ij
    omega
  have midNodup : middle.Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨?_,pairwisePieces⟩
    intro l h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (data.opened i).nodup
  have notRoot : r ∉ middle := by
    intro mr
    obtain ⟨j,hj⟩ := (memMid r).mp mr
    rw [data.rootLevel] at hj
    omega
  have notPeak : peak ∉ middle := by
    intro mp
    obtain ⟨j,hj⟩ := (memMid peak).mp mp
    have bound := j.isLt
    rw [data.peakLevel] at hj
    omega
  have each : ∀ l ∈ pieces, l.Chain' (MainArc Q) := by
    intro l h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (data.opened i).chain.imp (fun _ _ h => h.mainArc)
  have noEmpty : [] ∉ pieces := fun h => by
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp h
    exact sliceNe i eq
  have bridge : pieces.Chain' (fun l₁ l₂ => ∀ᵉ (x ∈ l₁.getLast?) (y ∈ l₂.head?), MainArc Q x y) := by
    rw [List.chain'_iff_get]
    intro i hi
    have ht : i+1 < k := by change i < (List.ofFn _).length-1 at hi; simp at hi; omega
    simp only [pieces,List.get_ofFn]
    intro x hx y hy
    have left := (data.opened ⟨i,by omega⟩).last
    have right := (data.opened ⟨i+1,ht⟩).first
    change x ∈ (data.opened ⟨i,by omega⟩).faces.getLast? at hx
    change y ∈ (data.opened ⟨i+1,ht⟩).faces.head? at hy
    rw [left] at hx
    rw [right] at hy
    have rx : x = tail Q (data.removed ⟨i,by omega⟩) := by simpa [eq_comm] using hx
    have ry : y = head Q (data.removed ⟨i+1,ht⟩) := by simpa [eq_comm] using hy
    rw [rx,ry]
    exact data.link i ht
  have midChain : middle.Chain' (MainArc Q) := (List.chain'_flatten noEmpty).mpr ⟨each,bridge⟩
  have hd : middle.head? = some (head Q (data.removed ⟨0,positive⟩)) := by
    have take : pieces.head? = some (data.opened ⟨0,positive⟩).faces := by
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp [pieces,positive])]
      simp [pieces]
    exact (head_flatten_of take (sliceNe _)).trans (data.opened _).first
  have tl : middle.getLast? = some (tail Q (data.removed ⟨k-1,by omega⟩)) := by
    have take : pieces.getLast? = some (data.opened ⟨k-1,by omega⟩).faces := by
      have ne : pieces ≠ [] := by simp [pieces,positive.ne']
      rw [List.getLast?_eq_getLast ne,List.getLast_eq_getElem]
      simp [pieces]
    exact (last_flatten_of take (sliceNe _)).trans (data.opened _).last
  have fromRoot : ([r] ++ middle).Chain' (MainArc Q) := by
    apply (List.chain'_singleton r).append midChain
    intro x hx y hy
    have ex : x = r := by simpa [eq_comm] using hx
    have ey : y = head Q (data.removed ⟨0,positive⟩) := by simpa [hd,eq_comm] using hy
    rw [ex,ey]
    exact data.enter
  have path : all.Chain' (MainArc Q) := by
    apply fromRoot.append (List.chain'_singleton peak)
    intro x hx y hy
    have ne : middle ≠ [] := by intro eq; simp [eq] at tl
    have ex : x = tail Q (data.removed ⟨k-1,by omega⟩) := by
      rw [List.getLast?_append_of_ne_nil _ ne,tl] at hx
      simpa [eq_comm] using hx
    have ey : y = peak := by simpa [eq_comm] using hy
    rw [ex,ey]
    exact data.leave
  change all.Nodup ∧ (∀ g : Face G, g ∈ all) ∧ all.Chain' (MainArc Q) ∧
    all.head? = some r ∧ all.getLast? = some peak
  refine ⟨?_,?_,path,by simp [all],?_⟩
  · apply List.nodup_append.mpr
    refine ⟨?_,by simp,?_⟩
    · simp [midNodup,notRoot]
    · apply List.disjoint_left.mpr
      intro v hv vPeak
      have e : v = peak := by simpa using vPeak
      subst v
      simp [data.peakNe,notPeak] at hv

  · intro q
    by_cases qr : q = r
    · simp [all,qr]
    by_cases qp : q = peak
    · simp [all,qp]
    have positiveQ : 0 < height P r (corner q) := Nat.pos_of_ne_zero (fun z => qr (data.rootOnly q z))
    have below : height P r (corner q) < 6*(k+1) :=
      lt_of_le_of_ne (data.belowPeak q) (fun e => qp (data.topOnly q e))
    have mod0 := height_mod P r (corner q)
    simp [phase] at mod0
    let h := height P r (corner q) / 6
    have eq : height P r (corner q) = 6*h := by omega
    have bounds : 0 < h ∧ h ≤ k := by omega
    have qmid := (memMid q).mpr ⟨⟨h-1,by omega⟩,by change height P r (corner q) = 6*(h-1+1); omega⟩
    simp [all,qmid]
  · change (([r] ++ middle) ++ [peak]).getLast? = some peak
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.endPath_of_list
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.spanning_list
