import HeZhangSphere.TriangleSupport

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

/-- Each geometric crossing is recorded once, directed from the chosen
shore to its complement in the original cubic graph. -/
def crossings (R : Fin n → Bool) : Finset (Dart G) :=
  Finset.univ.filter (fun d => R d.val.1 && !R d.val.2)

theorem mem_crossings {R : Fin n → Bool} {d : Dart G} :
    d ∈ crossings (G := G) R ↔ R d.val.1 = true ∧ R d.val.2 = false := by simp [crossings]

/-- Every three-edge cut has all three endpoints on each shore of a single
bipartite color. It follows from cubic flux without any planarity lemma. -/
theorem three_crossings_part (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3) :
    ∃ b : Bool, ∀ d ∈ crossings (G := G) R, P.part d.val.1 = b := by
  classical
  let T := crossings (G := G) R
  let S := T.filter (fun d => P.part d.val.1)
  have sub : S ⊆ T := Finset.filter_subset _ _
  have tc : T.card = 3 := three
  have bal := three_times_mass P R
  rw [← Finset.sum_filter,← Finset.sum_filter] at bal
  change _ = ∑ d ∈ T, spin P d.val.1 at bal
  have arith (v : Fin n) : spin P v = 1 - 2 * (if P.part v then (1 : ℤ) else 0) := by
    cases c : P.part v <;> simp [spin,c]
  have total : (∑ d ∈ T, spin P d.val.1) = 3 - 2 * (S.card : ℤ) := by
    simp_rw [arith]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole]
    simp [tc,S]
  rw [total] at bal
  have le := Finset.card_le_card sub
  have choices : S.card = 0 ∨ S.card = T.card := by omega
  rcases choices with z|all
  · refine ⟨false,fun d hd => ?_⟩
    cases c : P.part d.val.1 with
    | false => rfl
    | true =>
      have inS : d ∈ S := Finset.mem_filter.mpr ⟨hd,c⟩
      rw [Finset.card_eq_zero.mp z] at inS
      simp at inS
  · have eq := Finset.eq_of_subset_of_card_le sub all.ge
    exact ⟨true,fun d hd => (Finset.mem_filter.mp (show d ∈ S from eq ▸ hd)).2⟩

def ports (R : Fin n → Bool) : Finset (Fin n) :=
  (crossings (G := G) R).image (fun d => d.val.1)

theorem port_of_cross {R : Fin n → Bool} {x y : Fin n} (xy : y ∈ G.neighbors x)
    (rx : R x = true) (ry : R y = false) : x ∈ ports (G := G) R :=
  Finset.mem_image.mpr ⟨dartOf G xy,mem_crossings.mpr ⟨rx,ry⟩,rfl⟩

/-- At most two distinct boundary vertices cannot separate an interior
vertex from the outside in a three-connected map. -/
theorem shore_is_ports_of_small (R : Fin n → Bool) (outside : ∃ y, R y = false)
    (small : (ports (G := G) R).card ≤ 2) : ∀ x, R x = true → x ∈ ports (G := G) R := by
  intro x hx
  by_contra nx
  obtain ⟨y,hy⟩ := outside
  let D := (ports (G := G) R).toList
  have ny : y ∉ D := by
    simp only [D,Finset.mem_toList,ports]
    intro mem
    obtain ⟨d,hd,dy⟩ := Finset.mem_image.mp mem
    have h := (mem_crossings.mp hd).1
    simp [dy,hy] at h
  have walk := G.connected D (by simpa [D] using small) x y (by simpa [D] using nx) ny
  have stay {v : Fin n} (p : Reach (fun u z => z ∈ G.neighbors u) D x v) : R v = true ∧ v ∉ D := by
    induction p with
    | start ok => exact ⟨hx,ok⟩
    | step prev uv ok ih =>
      refine ⟨?_,ok⟩
      cases c : R _ with
      | true => rfl
      | false => exact False.elim (ih.2 (by simpa [D] using port_of_cross uv ih.1 c))
  have e := (stay walk).1
  simp [hy] at e

/-- On a three-edge cut each nonsingleton shore has three distinct ports;
their three outgoing darts form a matching on that side. -/
theorem three_ports_or_cap (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3) :
    (ports (G := G) R).card = 3 ∨ ∃ x, ∀ y, R y = true ↔ y = x := by
  classical
  let T := crossings (G := G) R
  have count : T.card = 3 := three
  have cap := Finset.card_image_le (s := T) (f := fun d => d.val.1)
  by_cases full : (ports (G := G) R).card = 3
  · exact Or.inl full
  right
  change (ports (G := G) R).card ≤ T.card at cap
  have small : (ports (G := G) R).card ≤ 2 := by omega
  have nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨d,hd⟩ := nonempty
  have cy := (mem_crossings.mp hd).2
  have allPorts := shore_is_ports_of_small R ⟨_,cy⟩ small
  obtain ⟨c,part⟩ := three_crossings_part P R three
  have uniform {x} (h : R x = true) : P.part x = c := by
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp (allPorts _ h)
    exact eq ▸ part u hu
  have outgoing {x y} (rx : R x = true) (adj : y ∈ G.neighbors x) : R y = false := by
    cases ry : R y with
    | false => rfl
    | true =>
      have e := (uniform ry).symm.trans ((P.cross _ _ adj).trans (congrArg Bool.not (uniform rx)))
      cases c <;> contradiction
  let x := d.val.1
  have rx : R x = true := (mem_crossings.mp hd).1
  let star := Finset.univ.filter (fun d : Dart G => d.val.1 = x)
  have sub : star ⊆ T := by
    intro u hu
    have ux := (Finset.mem_filter.mp hu).2
    have ru : R u.val.1 = true := ux ▸ rx
    exact mem_crossings.mpr ⟨ru,outgoing ru (adjacent G u)⟩
  have card := Fintype.card_congr (starEquiv G x)
  rw [Fintype.card_subtype,Fintype.card_coe,List.toFinset_card_of_nodup (G.simple x).1,G.cubic] at card
  have eq : star = T := Finset.eq_of_subset_of_card_le sub (show T.card ≤ star.card by
    change T.card ≤ (Finset.univ.filter (fun d : Dart G => d.val.1 = x)).card
    omega)
  refine ⟨x,fun y => ⟨fun ry => ?_,fun e => e ▸ rx⟩⟩
  obtain ⟨u,hu,uy⟩ := Finset.mem_image.mp (allPorts y ry)
  have us : u ∈ star := eq ▸ hu
  exact uy.symm.trans (Finset.mem_filter.mp us).2

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.three_crossings_part
#print axioms HeZhang.FacialMap.Sphere.three_ports_or_cap
