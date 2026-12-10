import HeZhangSphere.Branch411Shore
import HeZhangSphere.ShortBoundary

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

def MissedLevel (f : Fin n → ℚ) (j : Nat) (s : Face G → Bool) :=
  ∀ e : Edge G, s (left G e) ≠ s (right G e) →
    f (src G e) = (j : ℚ)+1 ∧ f (dst G e) = (j : ℚ)+1

/-- The only old corner below the next high region that can have moved
onto the non-root shore is the upper tip of the rhombus in this band.
The terminal white and all the corners of the black center touch the
root side. -/
theorem Repaired.low_exception {k t f} (rep : Repaired P r k t f) (j : Nat)
    (s : Face G → Bool) (cut : MissedLevel (G := G) f j s) :
    (∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → s g = s r) ∨
    ∃ p q u z, Fan P r p u ∧ Arrival P r p u q z ∧ height P r (corner q) = 6*(j+1) ∧
      (∀ g : Face G, u ∈ g.val → s g = s r) ∧
      (∀ g : Face G, z ∈ g.val → g ≠ q → s g = s r) ∧
      (∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → g ≠ q → s g = s r) := by
  have lower := rep.low_shore P r j s cut
  have tiny {x} (l : level P r x < j) : Strict s (s r) x := by
    apply lower
    have le : (level P r x : ℚ) + 1 ≤ j := by exact_mod_cast l
    rcases rep.range P r x with v|v <;> unfold initial at v <;> linarith
  have source {g : Face G} (low : height P r (corner g) ≤ 6*j) : s g = s r := by
    by_cases eq : g = r
    · rw [eq]
    obtain ⟨x,xg,lo⟩ := lower_incident_center P r eq
    exact tiny (x := x) (by unfold level; omega) g xg
  have low {x} (lx : level P r x = j) (fx : f x = initial P r x) : Strict s (s r) x :=
    lower x (by rw [fx]; simp [initial,lx])
  rcases rep.band P r j with flat|⟨p,q,u,z,fan,ar,hu,hz,changes⟩
  · left; intro g gh
    by_cases gr : g = r
    · rw [gr]
    obtain ⟨x,xg,lx⟩ := lower_incident_center P r gr
    have ge : level P r x ≤ j := by unfold level; omega
    rcases lt_or_eq_of_le ge with h|h
    · exact tiny h g xg
    · exact low h (flat x h) g xg
  · have hp := (arrival_levels P r fan ar).1
    have hm := height_mod P r (corner p)
    simp only [phase] at hm
    have rise := ar.unitRise
    have pval : height P r (corner p) = 6*j := by omega
    have rootU (g : Face G) (ug : u ∈ g.val) : s g = s r := by
      obtain ⟨v,tv,tg⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
        (List.mem_toFinset.mp g.property) fan.2.1 ug
      have vp := (touch_ends tv).2
      have vz : v ≠ z := fun e => ar.leftOld (e ▸ vp)
      have vu := (G.simple u).2
      have uv := touch_adj (List.mem_toFinset.mp p.property) tv
      have diff : v ≠ u := fun e => vu (e ▸ uv)
      have lv := (arrival_levels P r fan ar).2.2.1 v uv vz
      have vv : level P r v = j := lv.trans (hp.symm.trans hu)
      exact low vv (by simpa [diff,vz] using changes v vv) g (touch_ends tg).2
    have rootZ (g : Face G) (zg : z ∈ g.val) (gq : g ≠ q) : s g = s r :=
      rootU _ (other_corners_shared (G.symmetric _ _ ar.across) ar.wedge.1 ar.leftNew zg gq)
    refine Or.inr ⟨p,q,u,z,fan,ar,by omega,rootU,rootZ,?_⟩
    intro g gh gq
    by_cases gr : g = r
    · rw [gr]
    obtain ⟨v,vg,lo⟩ := lower_incident_center P r gr
    have le : level P r v ≤ j := by unfold level; omega
    rcases lt_or_eq_of_le le with h|h
    · exact tiny h g vg
    by_cases vu : v = u
    · exact rootU _ (vu ▸ vg)
    by_cases vz : v = z
    · exact rootZ _ (vz ▸ vg) gq
    exact low h (by simpa [vu,vz] using changes v h) g vg

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.low_exception

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Two exceptional pure white centers at the tip always have a pure
black center between them. All three are on the original face boundary.
This is the cancellation behind the possible loss of one unit. -/
theorem compensate_two {p q : Face G} {u z} (ar : Arrival P r p u q z)
    {s : Face G → Bool} {c : Bool} {a d : Fin n} (aq : a ∈ q.val) (dq : d ∈ q.val)
    (ad : a ≠ d) (az : a ≠ z) (dz : d ≠ z) (wa : P.part a = true) (wd : P.part d = true)
    (pa : Strict s c a) (pd : Strict s c d) :
    ∃ b ∈ q.val, P.part b = false ∧ Strict s c b := by
  let ws := q.val.filter P.part
  let bs := q.val.filter (fun x => !P.part x)
  have wh := face_whites P q
  have both := (List.filter_append_perm P.part q.val).length_eq
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  simp only [List.length_append] at both
  change ws.length + bs.length = _ at both
  change 2*ws.length = _ at wh
  have cap := packing_length [a,d,z] ws (by simp [ad,az,dz])
    (by simp [ws,aq,dq,ar.wedge.1,wa,wd,ar.wedge.2.1])
  change 3 ≤ ws.length at cap
  have complete {v} (vq : v ∈ q.val) (vw : P.part v = true) (vz : v ≠ z) : v = a ∨ v = d := by
    by_contra no
    push_neg at no
    have size := packing_length [v,a,d,z] ws (by simp [no.1,no.2,ad,az,dz,vz])
      (by simp [ws,aq,dq,ar.wedge.1,wa,wd,ar.wedge.2.1,vq,vw])
    change 4 ≤ ws.length at size
    omega
  have existsB : ∃ b ∈ bs, b ∉ G.neighbors z := by
    by_contra! sub
    have un : u ∉ bs := fun h => ar.leftNew ((List.mem_filter.mp h).1)
    have nd := (G.facial _ (List.mem_toFinset.mp q.property)).1.filter (fun x => !P.part x)
    have count := packing_length (u::bs) (G.neighbors z) (List.nodup_cons.mpr ⟨un,nd⟩)
      (fun b h => (List.mem_cons.mp h).elim (fun e => e ▸ G.symmetric _ _ ar.across) (sub b))
    rw [List.length_cons,G.cubic] at count
    omega
  obtain ⟨b,bm,bz⟩ := existsB
  obtain ⟨bq,bb⟩ := List.mem_filter.mp bm
  have black : P.part b = false := by simpa using bb
  refine ⟨b,bq,black,?_⟩
  intro g bg
  obtain ⟨v,tq,tg⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property) (List.mem_toFinset.mp g.property) bq bg
  have bv := touch_adj (List.mem_toFinset.mp q.property) tq
  have vw : P.part v = true := by simp [P.cross _ _ bv,black]
  have ne : v ≠ z := fun e => bz (e ▸ G.symmetric _ _ bv)
  rcases complete (touch_ends tq).2 vw ne with eq|eq
  · exact pa g (eq ▸ (touch_ends tg).2)
  · exact pd g (eq ▸ (touch_ends tg).2)

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.compensate_two
