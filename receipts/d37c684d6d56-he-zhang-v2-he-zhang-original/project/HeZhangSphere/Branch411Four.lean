import HeZhangSphere.Branch411Construction
import HeZhangSphere.Branch600Four

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site Branch600 Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Each white-to-black exit of the full pure shore belongs to the
specified tip of a genuine live source arm, on the actual cut level. -/
theorem white_gate_arm {s : Face G → Bool} {k : ℕ} (cut : BoundaryAt s (level P r) k)
    {w b : Fin n} (adj : w ∈ G.neighbors b) (white : P.part w = true)
    (inside : Strict s (!s r) w) (outside : ¬Strict s (!s r) b) :
    ∃ base q, Arm P r base k q b ∧ w ∉ q.val := by
  obtain ⟨g,_,_,bg,wg,_⟩ := edge_faces adj
  have bk : level P r b = k := by
    by_contra diff
    exact outside ((inside g wg) ▸ strict_off_level cut diff bg)
  have black : P.part b = false := by have c := P.cross _ _ adj; cases h : P.part b <;> simp_all
  have wk : level P r w = k := by
    have wl : k ≤ level P r w := le_of_not_gt (fun lt => by
      have e := (low_strict_root P r cut lt g wg).symm.trans (inside g wg)
      cases i : s r <;> simp [i] at e)
    rcases level_step r adj black with m|m <;> omega
  have high (t : Face G) (wt : w ∈ t.val) : height P r (corner t) = 6*k+6 := by
    have big : ¬height P r (corner t) ≤ 6*k := fun le => by
      have eq := (low_corner_root P r cut le).symm.trans (inside t wt)
      cases i : s r <;> simp [i] at eq
    have hm := height_mod P r (corner t)
    have rad := height_of_radius P r wt
    simp [phase,white] at hm rad; unfold level at wk; omega
  obtain ⟨q,bq,qh⟩ := black_has_low_corner P r black
  have modq := height_mod P r (corner q)
  simp only [phase] at modq
  have qk : height P r (corner q) = 6*k := by unfold level at bk; omega
  have wq : w ∉ q.val := fun hit => by have := high q hit; omega
  have fan : Fan P r q b := ⟨black,bq,fun t bt tq => by
    rw [qk]; exact high t (other_corners_shared adj bq wq bt tq)⟩
  obtain ⟨base,j,arm,ht⟩ := every_fan_on_arm P r fan
  obtain rfl : j = k := by omega
  exact ⟨base,q,arm,wq⟩

theorem pure_four_parity {s : Face G → Bool} {k : ℕ} (sq : r.val.length = 4)
    (cut : BoundaryAt s (level P r) k) (zero : charge P s (!s r) = 0) :
    boundaryLength (G := G) (pureShore s (!s r)) ≤ 4 ∧ Even (boundaryLength (G := G) (pureShore s (!s r))) := by
  classical
  let S := pureShore s (!s r)
  let D := crossings (G := G) S
  let W := D.filter (fun d => P.part d.val.1)
  have arm (d : ↥W) : ∃ b q, Arm P r b k q d.val.val.2 ∧ d.val.val.1 ∉ q.val := by
    obtain ⟨m,white⟩ := Finset.mem_filter.mp d.property
    obtain ⟨i,o⟩ := mem_crossings.mp m
    exact white_gate_arm P r cut (G.symmetric _ _ (adjacent G d.val)) white (of_decide_eq_true i)
      (fun z => by have yes : S d.val.val.2 = true := decide_eq_true z; simp [yes] at o)
  let base (d : ↥W) := (arm d).choose
  have root (d : ↥W) : base d ∈ r.val ∧ P.part (base d) = false := by
    obtain ⟨q,a,_⟩ := (arm d).choose_spec
    exact ⟨(a.base_fan P r).2.1,(a.base_fan P r).1⟩
  have inj : Function.Injective base := by
    intro i j eq
    obtain ⟨q,ai,ni⟩ := (arm i).choose_spec
    obtain ⟨t,aj,nj⟩ := (arm j).choose_spec
    change Arm P r (base i) _ _ _ at ai
    change Arm P r (base j) _ _ _ at aj
    obtain ⟨rfl,tips⟩ := ai.deterministic P r (eq.symm ▸ aj)
    have white := next_white_unique (ai.fan P r).2.1 (G.symmetric _ _ (adjacent G i.val))
      (tips.symm ▸ G.symmetric _ _ (adjacent G j.val)) ni nj
    exact Subtype.ext (Subtype.ext (Prod.ext white tips))
  let B := (r.val.filter (fun v => !P.part v)).toFinset
  have sub : Finset.univ.image base ⊆ B := by
    intro b hb
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hb
    simp [B,(root d).1,(root d).2]
  have total := (List.filter_append_perm P.part r.val).length_eq
  have count := face_whites P r
  simp only [List.length_append] at total
  have sz : B.card = 2 := by
    rw [show B.card = (r.val.filter (fun v => !P.part v)).length from
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp r.property)).1.filter _)]
    omega
  have cap := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,sz] at cap
  have mass := three_times_mass P S
  have z : (∑ v : Fin n, if S v then spin P v else 0) = -charge P s (!s r) := by
    unfold charge
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases m : Strict s (!s r) v <;> cases b : P.part v <;> simp [S,pureShore,spin,m,b]
  rw [z,zero,neg_zero,mul_zero,←Finset.sum_filter] at mass
  change 0 = ∑ d ∈ D, spin P d.val.1 at mass
  have per (d : Dart G) : spin P d.val.1 = 1 - 2*(if P.part d.val.1 then 1 else 0) := by
    cases b : P.part d.val.1 <;> simp [spin,b]
  simp_rw [per] at mass
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole] at mass
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at mass
  change 0 = (D.card : ℤ) - 2*(W.card : ℤ) at mass
  change D.card ≤ 4 ∧ Even D.card
  exact ⟨by omega,⟨W.card,by omega⟩⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.pure_four_parity
