import HeZhangSphere.Branch222Collar

namespace HeZhang.FacialMap.Sphere.Branch222
open Seam
variable {n : ℕ} {G : Map n}
abbrev Pair (n : ℕ) := Fin n × Fin n

def Legal (G : Map n) (e : Pair n) := e.1 < e.2 ∧ e.2 ∈ G.neighbors e.1

private theorem ordered {x y u v : Fin n} (h : edge x y = edge u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold edge at h; split at h <;> split at h <;> simp_all

private theorem ends (R : Fin n → Bool) (x y : Fin n) :
    (R (edge x y).1 = true ∧ R (edge x y).2 = true) ↔ R x = true ∧ R y = true := by
  unfold edge; split <;> simp [and_comm]

def gates (G : Map n) (R : Fin n → Bool) : Finset (Pair n) :=
  Finset.univ.image (fun d : Gate G R => edge (x d) (y d))

private theorem gate_mem {R : Fin n → Bool} (d : Gate G R) : edge (x d) (y d) ∈ gates G R :=
  Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩

theorem gates_card (R : Fin n → Bool) : (gates G R).card = boundaryLength (G := G) R := by
  have inj : Function.Injective (fun d : Gate G R => edge (x d) (y d)) := by
    intro d e eq
    rcases ordered eq with h|h
    · exact Subtype.ext (Subtype.ext (Prod.ext h.1 h.2))
    · exact False.elim (by have hx := x_in d; rw [h.1,y_out e] at hx; contradiction)
  rw [gates,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
  rfl

private theorem legal_gate {R : Fin n → Bool} {e} (mem : e ∈ gates G R) : Legal G e := by
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp mem
  have adj : y d ∈ G.neighbors (x d) := adjacent G d.val
  have ne : x d ≠ y d := unequal G d.val
  unfold Legal edge; split <;> simp_all [G.symmetric _ _ adj] <;> omega

def AgreeOn (G : Map n) (M N : Perfect G) (U : Finset (Pair n)) :=
  ∀ v, edge v (M.mate v) ∈ U → N.mate v = M.mate v

def FixedCut (G : Map n) (R : Fin n → Bool) (M N : Perfect G) :=
  ∀ d : Gate G R, M.mate (x d) = y d ↔ N.mate (x d) = y d

theorem fix_gates (P : Bipartition G) {R : Fin n → Bool} (three : boundaryLength (G := G) R = 3)
    {M N : Perfect G} (agree : AgreeOn G M N (gates G R)) : FixedCut G R M N := by
  have known (v) (h : v ∈ matchedPorts M R) : N.mate v = M.mate v := by
    obtain ⟨iv,ov⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp h).2
    let d : Gate G R := ⟨dartOf G (M.adjacent v),mem_crossings.mpr ⟨iv,by simpa using ov⟩⟩
    exact agree v (gate_mem d)
  have eq := seam_agreement (P := P) three known
  intro d
  have test (T : Perfect G) (h : T.mate (x d) = y d) : x d ∈ matchedPorts T R := by
    simp [matchedPorts,h,x_in,y_out]
  exact ⟨fun h => (known _ (test M h)).trans h,fun h => (known _ (eq ▸ test N h)).symm.trans h⟩

def area (R : Fin n → Bool) := (Finset.univ.filter (fun v => R v = true)).card

private theorem shell_area (P : Bipartition G) {R : Fin n → Bool} (three : boundaryLength (G := G) R = 3)
    (big : largeShore R) (t : ∀ d : Gate G R, Strip d) :
    area R = area (deepShore t) + 6 := by
  classical
  let A := Finset.univ.image (x (G := G) (R := R))
  let B := Finset.univ.image (fun i => (t i).inner)
  let D := Finset.univ.filter (fun v => deepShore t v = true)
  have c := (Fintype.card_coe (crossings (G := G) R)).trans three
  have ca : A.card = 3 := by rw [Finset.card_image_of_injective _ (x_injective P three big),Finset.card_univ]; exact c
  have cb : B.card = 3 := by rw [Finset.card_image_of_injective _ (strip_inner_injective three t),Finset.card_univ]; exact c
  have disj : Disjoint A B := by
    obtain ⟨b,bu⟩ := three_crossings_part P R three
    refine Finset.disjoint_left.mpr ?_
    rintro v ha hb
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hb
    have cd : P.part (x d) = b := bu d.val d.property
    have ci : P.part (x i) = b := bu i.val i.property
    have h := P.cross _ _ (t i).adjacent_inner.1
    rw [hi,cd,ci] at h
    cases b <;> contradiction
  have det (v) : v ∈ D ↔ R v = true ∧ v ∉ A ∧ v ∉ B := by
    simp only [D,A,B,deepShore,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq,Finset.mem_image,not_exists]
    constructor <;> rintro ⟨h,a,b⟩ <;> exact ⟨h,fun i e => a i e.symm,fun i e => b i e.symm⟩
  have union : Finset.univ.filter (fun v => R v = true) = D ∪ (A ∪ B) := by
    ext v
    have h := det v
    have inA : v ∈ A → R v = true := by rintro m; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m; exact x_in i
    have inB : v ∈ B → R v = true := by rintro m; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m; exact (t i).inside
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    tauto
  have adj : Disjoint D (A ∪ B) := Finset.disjoint_left.mpr (by
    intro v h j; obtain ⟨_,a,b⟩ := (det v).mp h; exact (Finset.mem_union.mp j).elim a b)
  change (Finset.univ.filter (fun v => R v = true)).card = D.card + 6
  rw [union,Finset.card_union_of_disjoint adj,Finset.card_union_of_disjoint disj,ca,cb]

/-- A relative construction includes every interior seam, leaving the
three edges of the initial cut to the caller. -/
structure Inside (G : Map n) (R : Fin n → Bool) (U : Finset (Pair n)) : Prop where
  size : 2*U.card + 1 = area R
  internal : ∀ e ∈ U, Legal G e ∧ R e.1 = true ∧ R e.2 = true
  fixes : ∀ M N : Perfect G, AgreeOn G M N U → FixedCut G R M N →
    ∀ v, R v = true → N.mate v = M.mate v

theorem peel_inside (P : Bipartition G) (R : Fin n → Bool) (three : boundaryLength (G := G) R = 3)
    (other : largeShore (fun z => !R z)) : ∃ U, Inside G R U := by
  classical
  by_cases big : largeShore R
  · let t := strip P three big other
    let D := deepShore t
    obtain ⟨next,_,smaller⟩ := peel_three P three big t
    have toR {z} (h : D z = true) : R z = true := (of_decide_eq_true h).1
    have far : largeShore (fun z => !D z) := by
      obtain ⟨a,b,ha,hb,ne⟩ := other
      have lift (v) (hv : (!R v) = true) : (!D v) = true := by
        cases hd : D v <;> simp_all [toR]
      exact ⟨a,b,lift _ ha,lift _ hb,ne⟩
    obtain ⟨U,proof⟩ := peel_inside P D next far
    let E := gates G D
    have endpoints {e} (h : e ∈ E) : Legal G e ∧ R e.1 = true ∧ R e.2 = true := by
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp h
      have a := toR (x_in d)
      have b : R (y d) = true := by
        by_contra no
        let i : Gate G R := ⟨d.val,mem_crossings.mpr ⟨a,Bool.eq_false_iff.mpr no⟩⟩
        exact (of_decide_eq_true (x_in d)).2.1 i rfl
      exact ⟨legal_gate (gate_mem d),(ends R _ _).mpr ⟨a,b⟩⟩
    have disj : Disjoint U E := by
      refine Finset.disjoint_left.mpr ?_
      intro e hu he
      obtain ⟨_,a,b⟩ := proof.internal e hu
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp he
      have h := ((ends D _ _).mp ⟨a,b⟩).2
      rw [y_out d] at h; contradiction
    refine ⟨U ∪ E,⟨?_,?_,?_⟩⟩
    · rw [Finset.card_union_of_disjoint disj,show E.card = 3 from (gates_card D).trans next]
      have a := shell_area P three big t
      have b := proof.size
      change area R = area D + 6 at a
      omega
    · intro e he
      rcases Finset.mem_union.mp he with u|v
      · obtain ⟨law,a,b⟩ := proof.internal _ u
        exact ⟨law,toR a,toR b⟩
      · exact endpoints v
    · intro M N agree cut v rv
      have ae : AgreeOn G M N E := fun z h => agree z (Finset.mem_union_right _ h)
      have fix := proof.fixes M N (fun z h => agree z (Finset.mem_union_left _ h)) (fix_gates P next ae)
      by_cases h : D v = true
      · exact fix v h
      have collar := collar_agreement P three big t M N cut (fun i => by
        have same := fix _ (deepNeighbor_mem P three big t i)
        have inv (T : Perfect G) (a b : Fin n) : T.mate a = b ↔ T.mate b = a :=
          ⟨fun h => h ▸ T.invol a,fun h => h ▸ T.invol b⟩
        rw [inv M,inv N,same])
      have which : (∃ i : Gate G R, v = x i) ∨ ∃ i : Gate G R, v = (t i).inner := by
        by_contra! no
        exact h (decide_eq_true ⟨rv,no.1,no.2⟩)
      rcases which with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact (collar i).1.symm
      · exact (collar i).2.symm
  · have card : (crossings (G := G) R).card = 3 := three
    obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < (crossings (G := G) R).card by omega)
    let i : Gate G R := ⟨d,hd⟩
    have only {v} (rv : R v = true) : v = x i := by
      by_contra ne
      exact big ⟨v,x i,rv,x_in i,ne⟩
    refine ⟨∅,⟨?_,by simp,?_⟩⟩
    · have eq : Finset.univ.filter (fun v => R v = true) = {x i} := by
        ext v
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        exact ⟨only,fun h => h ▸ x_in i⟩
      simp [area,eq]
    · intro M N _ cut v rv
      have out : R (M.mate v) = false := by
        cases h : R (M.mate v) with
        | false => rfl
        | true =>
          have a := M.adjacent v
          rw [(only h).trans (only rv).symm] at a
          exact False.elim ((G.simple v).2 a)
      let g : Gate G R := ⟨dartOf G (M.adjacent v),mem_crossings.mpr ⟨rv,out⟩⟩
      exact (cut g).mp rfl
termination_by area R
decreasing_by exact smaller

#print axioms peel_inside
end HeZhang.FacialMap.Sphere.Branch222
