import HeZhangSphere.DiskComponents

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : Nat} {G : Map n}

private theorem monochrome_three_dvd (P : Bipartition G) {R : Fin n → Bool} {b : Bool}
    (color : ∀ d ∈ crossings (G := G) R, P.part d.val.1 = b) :
    3 ∣ boundaryLength (G := G) R := by
  classical
  have h := three_times_mass P R
  have L : (∑ d ∈ crossings (G := G) R, spin P d.val.1) =
      (if b then -(boundaryLength (G := G) R : ℤ) else (boundaryLength (G := G) R : ℤ)) := by
    have eq : (∑ d ∈ crossings (G := G) R, spin P d.val.1) =
        ∑ _d ∈ crossings (G := G) R, if b then (-1 : ℤ) else 1 := by
      exact Finset.sum_congr rfl fun d hd => by simp [spin,color d hd]
    rw [eq,Finset.sum_const]
    change boundaryLength (G := G) R • _ = _
    cases b <;> simp
  conv_rhs at h => rw [←Finset.sum_filter]
  change 3 * _ = ∑ d ∈ crossings (G := G) R, spin P d.val.1 at h
  rw [L] at h
  apply Int.natCast_dvd_natCast.mp
  cases b
  · exact Dvd.intro _ (by simpa using h)
  · let mass : ℤ := ∑ v, if R v then spin P v else 0
    change 3 * mass = -(boundaryLength (G := G) R : ℤ) at h
    refine Dvd.intro (-mass) ?_
    change (3 : ℤ) * -mass = (boundaryLength (G := G) R : ℤ)
    rw [mul_neg,h,neg_neg]

private theorem disconnected_partition (R : Fin n → Bool) (h : ¬(shoreGraph G R).Preconnected) :
    ∃ C D : Fin n → Bool, (∃ u, C u = true) ∧ (∃ u, D u = true) ∧
      (∀ v, R v = (C v || D v)) ∧ (∀ v, C v = true → D v = false) ∧
      (∀ u v, C u = true → D v = true → v ∉ G.neighbors u) ∧
      (∀ d ∈ crossings (G := G) C, d ∈ crossings (G := G) R) ∧
      (∀ d ∈ crossings (G := G) D, d ∈ crossings (G := G) R) ∧
      boundaryLength (G := G) R = boundaryLength (G := G) C + boundaryLength (G := G) D := by
  classical
  change ¬∀ u v, (shoreGraph G R).Reachable u v at h
  push_neg at h
  obtain ⟨a,b,ab⟩ := h
  let C (x : Fin n) := decide (∃ hx : R x = true, (shoreGraph G R).Reachable a ⟨x,hx⟩)
  let D (x : Fin n) := R x && !C x
  have incl {v} (hc : C v = true) : R v = true := (of_decide_eq_true hc).choose
  have ca : C a = true := decide_eq_true ⟨a.property,.refl _⟩
  have cb : C b = false := decide_eq_false (fun ⟨_,p⟩ => ab p)
  have db : D b = true := by simp [D,cb,show R b = true from b.property]
  have union (v) : R v = (C v || D v) := by
    cases cv : C v <;> simp [D,cv]; exact incl cv
  have dc {v} (d : D v = true) : C v = false := (by simpa [D] using d : R v = true ∧ C v = false).2
  have no {u v} (c : C u = true) (d : D v = true) (edge : v ∈ G.neighbors u) : False := by
    obtain ⟨hu,path⟩ := of_decide_eq_true c
    have hr : R v = true := (by simpa [D] using d : R v = true ∧ C v = false).1
    have reach : (shoreGraph G R).Reachable a ⟨v,hr⟩ :=
      path.trans (show (shoreGraph G R).Adj ⟨u,hu⟩ ⟨v,hr⟩ from edge).reachable
    exact Bool.noConfusion ((dc d).symm.trans (decide_eq_true ⟨hr,reach⟩ : C v = true))
  have edges (d : Dart G) :
      (d ∈ crossings (G := G) R ↔ d ∈ crossings (G := G) C ∨ d ∈ crossings (G := G) D) ∧
      ¬(d ∈ crossings (G := G) C ∧ d ∈ crossings (G := G) D) := by
    have uv := adjacent G d
    let u := d.val.1
    let v := d.val.2
    have hn := fun (hu : C u = true) (hv : D v = true) => no hu hv uv
    have hn' := fun (hv : C v = true) (hu : D u = true) => no hv hu (G.symmetric _ _ uv)
    simp only [mem_crossings]
    change (R u = true ∧ R v = false ↔ (C u = true ∧ C v = false) ∨ (D u = true ∧ D v = false)) ∧
      ¬((C u = true ∧ C v = false) ∧ D u = true ∧ D v = false)
    rcases hc : C u <;> rcases hd : C v <;> rcases ru : R u <;> rcases rv : R v <;>
      simp [D,hc,hd,ru,rv] at hn hn' ⊢
    all_goals
      first
      | contradiction
      | exact Bool.noConfusion (ru.symm.trans (incl hc))
      | exact Bool.noConfusion (rv.symm.trans (incl hd))
  have dj := Finset.disjoint_left.mpr (fun d hc hd => (edges d).2 ⟨hc,hd⟩)
  have eq : crossings (G := G) R = crossings C ∪ crossings D :=
    Finset.ext fun d => (edges d).1.trans Finset.mem_union.symm
  refine ⟨C,D,⟨_,ca⟩,⟨_,db⟩,union,fun v hc => by simp [D,hc],fun _ _ c d e => no c d e,
    fun d h => (edges d).1.mpr (.inl h),fun d h => (edges d).1.mpr (.inr h),?_⟩
  change (crossings (G := G) R).card = (crossings (G := G) C).card + (crossings (G := G) D).card
  rw [eq,Finset.card_union_of_disjoint dj]

/-- A disconnected shore with at most nine gates of a single inward part
either yields a nontrivial three-cut or loses one isolated vertex and leaves
a shore of width at most six. -/
theorem monochrome_nine_split (P : Bipartition G) (R : Fin n → Bool) {b : Bool}
    (color : ∀ d ∈ crossings (G := G) R, P.part d.val.1 = b)
    (small : boundaryLength (G := G) R ≤ 9) (outside : ∃ w, R w = false)
    (disc : ¬(shoreGraph G R).Preconnected) :
    (∃ T : Fin n → Bool, boundaryLength (G := G) T = 3 ∧
      largeShore T ∧ largeShore (fun v => !T v)) ∨
    ∃ u : Fin n, ∃ T : Fin n → Bool, R u = true ∧ T u = false ∧
      (∀ v, R v = true ↔ v = u ∨ T v = true) ∧
      (∀ v, T v = true → v ∉ G.neighbors u) ∧
      3 ≤ boundaryLength (G := G) T ∧ boundaryLength (G := G) T ≤ 6 := by
  classical
  obtain ⟨C,D,⟨u,cu⟩,⟨v,dv⟩,union,sep,no,subC,subD,sum⟩ := disconnected_partition R disc
  obtain ⟨w,rw⟩ := outside
  have cv : C v = false := by cases h : C v <;> simp_all
  have du := sep u cu
  have cf : C w = false := by have h := union w; rw [rw] at h; simpa using (Bool.or_eq_false_iff.mp h.symm).1
  have df : D w = false := by have h := union w; rw [rw] at h; simpa using (Bool.or_eq_false_iff.mp h.symm).2
  have lowC := at_least_three_crossings (G := G) C ⟨_,cu⟩ ⟨_,cv⟩
  have lowD := at_least_three_crossings (G := G) D ⟨_,dv⟩ ⟨_,du⟩
  obtain ⟨c,hc⟩ := monochrome_three_dvd P (R := C) (fun d hd => color d (subC d hd))
  obtain ⟨d,hd⟩ := monochrome_three_dvd P (R := D) (fun z hz => color z (subD z hz))
  have one : boundaryLength (G := G) C = 3 ∨ boundaryLength (G := G) D = 3 := by omega
  have single {S : Fin n → Bool} {x} (sx : S x = true) (h : ¬largeShore S) :
      ∀ z, S z = true ↔ z = x :=
    fun z => ⟨fun sz => Classical.byContradiction (fun ne => h ⟨z,x,sz,sx,ne⟩),fun eq => eq ▸ sx⟩
  rcases one with three|three
  · by_cases large : largeShore C
    · exact Or.inl ⟨C,three,large,v,w,by simp [cv],by simp [cf],fun eq => by simp [eq,df] at dv⟩
    · refine Or.inr ⟨u,D,by simp [union,cu],du,fun z => ?_,fun z dz => no _ _ cu dz,lowD,by omega⟩
      rw [union,Bool.or_eq_true,single cu large]
  · by_cases large : largeShore D
    · exact Or.inl ⟨D,three,large,u,w,by simp [du],by simp [df],fun eq => by simp [eq,cf] at cu⟩
    · refine Or.inr ⟨v,C,by simp [union,dv],cv,fun z => ?_,fun z cz vz => no _ _ cz dv (G.symmetric _ _ vz),lowC,by omega⟩
      rw [union,Bool.or_eq_true,single dv large,or_comm]

/-- Above the three-vertex case, a disconnected monochromatic nine-edge
shore has precisely one isolated vertex and a connected six-edge shore,
unless an independent nontrivial three-cut occurs. -/
theorem monochrome_nine_components (P : Bipartition G) (R : Fin n → Bool) {b : Bool}
    (color : ∀ d ∈ crossings (G := G) R, P.part d.val.1 = b)
    (small : boundaryLength (G := G) R ≤ 9) (outside : ∃ w, R w = false)
    (size : 4 ≤ (vertices R).card) (disc : ¬(shoreGraph G R).Preconnected) :
    (∃ T : Fin n → Bool, boundaryLength (G := G) T = 3 ∧
      largeShore T ∧ largeShore (fun v => !T v)) ∨
    ∃ u : Fin n, ∃ T : Fin n → Bool,
      (∀ v, R v = true ↔ v = u ∨ T v = true) ∧
      T u = false ∧ (∀ v, T v = true → v ∉ G.neighbors u) ∧
      boundaryLength (G := G) T = 6 ∧ (shoreGraph G T).Preconnected := by
  classical
  rcases monochrome_nine_split P R color small outside disc with three | ⟨u,T,_,tu,shape,iso,lo,hi⟩
  · exact Or.inl three
  have vin : vertices R = insert u (vertices T) := by ext v; simp [vertices,shape]
  have more : 3 ≤ (vertices T).card := by
    have h := Finset.card_insert_le u (vertices T)
    rw [←vin] at h
    omega
  have outT {w : Fin n} (rw : R w = false) : T w = false := by
    cases t : T w
    · rfl
    · have := (shape w).2 (.inr t)
      simp [rw] at this
  have sub {d : Dart G} (h : d ∈ crossings (G := G) T) : d ∈ crossings (G := G) R := by
    obtain ⟨a,b⟩ := mem_crossings.mp h
    refine mem_crossings.mpr ⟨(shape _).2 (.inr a),?_⟩
    cases eq : R d.val.2
    · rfl
    · rcases (shape _).1 eq with h|q
      · have edge := G.symmetric _ _ (adjacent G d)
        rw [h] at edge
        exact False.elim (iso _ a edge)
      · simp [b] at q
  have divisible := monochrome_three_dvd P (R := T) (fun d hd => color d (sub hd))
  rcases (show boundaryLength (G := G) T = 3 ∨ boundaryLength (G := G) T = 6 by omega) with three|six
  · have big : largeShore T := by
      obtain ⟨v,hv,w,hw,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (vertices T).card)
      exact ⟨v,w,(Finset.mem_filter.mp hv).2,(Finset.mem_filter.mp hw).2,ne⟩
    obtain ⟨w,rw⟩ := outside
    have ne : u ≠ w := by
      intro eq
      have r := (shape w).2 (.inl eq.symm)
      simp [rw] at r
    exact Or.inl ⟨T,three,big,u,w,by simp [tu],by simp [outT rw],ne⟩
  · by_cases conn : (shoreGraph G T).Preconnected
    · exact Or.inr ⟨u,T,shape,tu,iso,six,conn⟩
    · obtain two|three := six_components T hi ⟨u,tu⟩ conn
      · omega
      · exact Or.inl three

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.monochrome_nine_split
#print axioms HeZhang.FacialMap.Sphere.Disk.monochrome_nine_components
