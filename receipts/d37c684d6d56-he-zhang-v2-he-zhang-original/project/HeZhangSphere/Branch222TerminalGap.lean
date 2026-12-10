import HeZhangSphere.Branch222RestoreBand
import HeZhangSphere.Branch600NineApplications
import HeZhangSphere.SixCovered

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem neighbor_off_face {g : Face G} {v : Fin n} (vg : v ∈ g.val) :
    ∃ u ∈ G.neighbors v, u ∉ g.val := by
  classical
  obtain ⟨a,b,ab,ta,tb⟩ := two_neighbors (List.mem_toFinset.mp g.property) vg
  by_contra! all
  have sub : (G.neighbors v).toFinset ⊆ {a,b} := by
    intro u um
    have adj := List.mem_toFinset.mp um
    have touch := Disk.facial_induced adj vg (all u adj)
    rcases Disk.two_rim_options ta tb ab touch with rfl|rfl <;> simp
  have cap := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (G.simple v).1,G.cubic] at cap
  simp [ab] at cap

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

/-- If the nonroot shore of the repaired level has just two A faces,
its terminal saddle has to lie in the very next band. A taller saddle
would put its complete rim in the restored high shore and expose a
white gate, contrary to the bipartite level order. -/
theorem terminal_gap_two_faces (ra : r.val ∈ A)
    {k t f} (rep : Repaired P r k t f) (sd : 2 ≤ arity P r t)
    (unit : ∀ g, occupancyQ P f g = 1) {s j}
    (cut : MissedLevel (G := G) f j s) {p q : Face G} {u z : Fin n}
    (fan : Fan P r p u) (arr : Arrival P r p u q z)
    (qh : height P r (corner q) = 6*(j+1))
    (later : 6*(j+1) < height P r (corner t)) (opp : s q = !s r)
    (two : Branch330.shoreCount s (!s r) A = 2) :
    height P r (corner t) = 6*(j+2) := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have colorA {g : Face G} (col : c g = c r) : g.val ∈ A := by
    by_cases ga : g.val ∈ A
    · exact ga
    by_cases gb : g.val ∈ B
    · have bad : (1 : ZMod 3) = 0 := by simpa only [c,classColor,if_pos ra,if_neg ga,if_pos gb] using col
      exact False.elim ((by decide : (1 : ZMod 3) ≠ 0) bad)
    · have bad : (2 : ZMod 3) = 0 := by simpa only [c,classColor,if_pos ra,if_neg ga,if_neg gb] using col
      exact False.elim ((by decide : (2 : ZMod 3) ≠ 0) bad)
  have qa := colorA (Branch411.arrival_color P r c proper fan arr)
  have ta := colorA (saddle_root_color P r c proper sd)
  let S (g : Face G) := if g = q then s r else s g
  have qt : q ≠ t := fun e => (Nat.ne_of_lt later) (qh.symm.trans (congrArg (fun g => height P r (corner g)) e))
  have cn := restore_band P r rep cut qh opp
  have terminal : S t = !s r := restored_shore_contains_terminal P r part ac bc cc ra rep unit cut fan arr qh opp
  have ts : s t = !s r := by simpa [S,qt.symm] using terminal
  let H := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = !s r)
  have only : H = {q,t} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro g hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl|rfl
      · simp [H,qa,opp]
      · simp [H,ta,ts]
    · change H.card ≤ ({q,t} : Finset (Face G)).card
      rw [Finset.card_pair qt]; exact two.le
  let R (v : Fin n) := decide (j+1 < level P r v ∧ Strict S (!s r) v)
  have onlyR {v : Fin n} (hv : R v = true) : v ∈ t.val := by
    obtain ⟨hi,pure⟩ := of_decide_eq_true hv
    obtain ⟨a,aa,va⟩ := Disk.class_owner part ac v
    have neq : a ≠ q := by
      rintro rfl
      have rad := height_of_radius P r va
      unfold level at hi
      cases k : P.part v <;> simp [phase,k] at rad <;> omega
    have av : s a = !s r := by simpa [S,neq] using pure a va
    have ah : a ∈ H := Finset.mem_filter.mpr ⟨by simp,aa,av⟩
    rw [only] at ah
    obtain rfl := Finset.mem_singleton.mp ((Finset.mem_insert.mp ah).resolve_left neq)
    exact va
  have mod := height_mod P r (corner t)
  simp only [phase] at mod
  apply Classical.byContradiction
  intro diff
  have decomp := Nat.mod_add_div (height P r (corner t)) 6
  have beyond : 6*(j+3) ≤ height P r (corner t) := by
    have divis : height P r (corner t) = 6*(height P r (corner t)/6) := by omega
    have divUp : j+2 ≤ height P r (corner t)/6 := by omega
    have divNe : height P r (corner t)/6 ≠ j+2 := fun e => diff (e ▸ divis)
    omega
  have all {v : Fin n} (vt : v ∈ t.val) : R v = true := by
    have rad := height_of_radius P r vt
    have up : j+1 < level P r v := by
      unfold level
      cases k : P.part v <;> simp [phase,k] at rad <;> omega
    exact decide_eq_true ⟨up,terminal ▸ strict_off_level cn up.ne' vt⟩
  have sz := face_whites P t
  have ff := (G.facial _ (List.mem_toFinset.mp t.property)).2
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (show 0 < (t.val.filter P.part).length by omega)
  obtain ⟨vt,vw⟩ := List.mem_filter.mp hv
  obtain ⟨w,adj,wout⟩ := neighbor_off_face vt
  have wo : R w = false := decide_eq_false (fun yes => wout (onlyR (decide_eq_true yes)))
  have nonneg (e : Edge G) : 0 ≤ load P (Branch411.initial P r) e := by
    unfold Branch411.initial; rw [height_load]; split <;> norm_num
  have bc' (e : Edge G) (d : S (left G e) ≠ S (right G e)) :
      Branch411.initial P r (src G e) = ((j+1 : ℕ) : ℚ) ∧
      Branch411.initial P r (dst G e) = ((j+1 : ℕ) : ℚ) := by
    obtain ⟨le,ri⟩ := cn e d
    simp [Branch411.initial,le,ri]
  have hi (v : Fin n) : R v = true ↔ ((j+1 : ℕ) : ℚ) < Branch411.initial P r v ∧ Strict S (!s r) v := by
    have levelEq : j+1 < level P r v ↔ ((j+1 : ℕ) : ℚ) < (level P r v : ℚ) := by exact_mod_cast Iff.rfl
    simp only [R,decide_eq_true_eq,Branch411.initial,levelEq]
  have vb := Disk.rational_high_gate P (Branch411.initial P r) _ S (!s r) nonneg bc' R hi
    (dartOf G adj) (mem_crossings.mpr ⟨all vt,wo⟩)
  change P.part v = false at vb
  simp [vb] at vw

#print axioms terminal_gap_two_faces
end HeZhang.FacialMap.Sphere.Branch222
