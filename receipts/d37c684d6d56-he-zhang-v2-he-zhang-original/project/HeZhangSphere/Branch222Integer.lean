import HeZhangSphere.Branch222Common
import HeZhangSphere.Branch600Pairing
import HeZhangSphere.Branch411Width

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem no_fractional_stop_budget (sq : r.val.length = 4) (none : ∀ v : Fin n, ¬Critical P r (center v)) :
    n ≤ 2*(Finset.univ.filter (selected P r)).card := by
  have point (v : Fin n) : markedCount P r v ≤ selectedDegree P r v + 1 := by
    have idx := (show markedCount P r v ≤ selectedDegree P r v + 1 ∨
        markedCount P r v ≤ selectedDegree P r v + 2 ∧ Critical P r (center v) from by
      cases e : P.part v with
      | false => exact black_local_index P r e
      | true => exact white_local_index P r sq e)
    exact idx.resolve_right (fun h => none _ h.2)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  simp only [Finset.sum_add_distrib,sum_selectedDegree,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] at h
  have eu := marked_euler P r; omega

theorem single_saddle_downward {q : Face G} {v : Fin n} (sq : r.val.length = 4)
    (s : 2 ≤ arity P r q) (w : LowWedge P r q v)
    (unique : ∀ g : Face G, 2 ≤ arity P r g → g = q)
    (cost : (Finset.univ.filter (selected P r)).card = G.faces.length) :
    ∃ k f, Branch411.Repaired P r k q f ∧ Binary P f ∧ (support P f).card = G.faces.length ∧
      ∀ g : Face G, occupancyQ P f g = 1 := by
  classical
  obtain ⟨k,p,b,old,_,_,rep,card,bin⟩ := Branch411.saddle_wedge_repair P r s w
  refine ⟨_,_,rep,bin,?_,?_⟩
  · exact card.trans ((congrArg Finset.card (initial_support P r)).trans cost)
  let f := rhombusPotential old b v
  have r0 : arity P r r = 0 := by simp [arity,lows,below,root_height]
  have cap (g : Face G) : occupancyQ P f g ≤ 1 := by
    rw [show occupancyQ P f g = _ from repaired_occupancy P r rep g]
    by_cases gr : g = r
    · subst g; simp [r0]; split <;> norm_num
    by_cases gq : g = q
    · subst g; have small := arity_le_two P r sq q
      simp [gr]; exact_mod_cast (show arity P r q ≤ 1+1 by omega)
    have one : arity P r g ≤ 1 := by by_contra! h; exact gq (unique _ h)
    simpa [gr,gq] using (show (arity P r g : ℚ) ≤ 1 by exact_mod_cast one)
  have val (g : Face G) := repaired_occupancy P r rep g
  have total : (∑ g : Face G, occupancyQ P f g) = ∑ _g : Face G, (1 : ℚ) := by
    unfold f
    simp_rw [val]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      if_true,add_sub_cancel_right,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    have count : Fintype.card (Face G) = G.faces.length :=
      (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
    exact_mod_cast ((support_card_eq_sum P r).symm.trans (cost.trans count.symm))
  exact fun g => (Finset.sum_eq_sum_iff_of_le (fun x _ => cap x)).mp total g (Finset.mem_univ _)

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

theorem double_wedge_downward (ra : r.val ∈ A) (sq : r.val.length = 4)
    {q : Face G} {x y : Fin n} (s : 2 ≤ arity P r q)
    (wx : LowWedge P r q x) (wy : LowWedge P r q y) (xy : x ≠ y) :
    ∀ z, LowWedge P r q z → ∃ k f, Branch411.Repaired P r k q f ∧ Binary P f ∧
      (support P f).card = 2*A.length+B.length ∧ ∀ g : Face G, occupancyQ P f g = 1 := by
  have crit := fun {t} (h : Critical P r t) => double_wedge_exhausts P r sq s wx wy xy h
  have low := no_fractional_stop_budget P r sq (fun v h => Site.noConfusion (crit (t := center v) h))
  have profile := (point_profile part ac bc cc qa qb qc P r ra sq).2.2.2.2
  have sizes := balanced_sizes part ac bc cc qa qb qc
  have a := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have budget : (Finset.univ.filter (selected P r)).card = G.faces.length := by omega
  intro z wz
  obtain ⟨k,f,rep,bin,card,occ⟩ := single_saddle_downward P r sq s wz
    (fun g hg => Site.corner.inj (crit (t := corner g) hg)) budget
  exact ⟨k,f,rep,bin,card.trans sizes.2.2,occ⟩

#print axioms single_saddle_downward
#print axioms double_wedge_downward
end HeZhang.FacialMap.Sphere.Branch222
