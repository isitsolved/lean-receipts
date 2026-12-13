import CapOnAxes101

noncomputable section
namespace CapCub101
open Classical CapNet101 CapHJGrid101
set_option maxHeartbeats 1200000
variable {E : Type} {M : Finset E} {n : ℕ} {a b c : E → Pt} {s : Finset Pt}
variable [NeZero n]

def shadow (A : Finset (Torus n)) (x : ZMod n) := A.filter fun g => (x,g.2) ∈ A
def degree (A : Finset (Torus n)) (y : ZMod n) := (A.filter fun g => g.2 = y).card

theorem deg_eq (A : Finset (Torus n)) (y : ZMod n) :
    (∑ x : ZMod n, if (x,y) ∈ A then 1 else 0) = degree A y := by
  rw [Finset.sum_boole,Nat.cast_id]
  apply Finset.card_nbij (fun x => (x,y))
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2,rfl⟩
  · exact fun _ _ _ _ he => (Prod.mk.inj he).1
  rintro ⟨x,z⟩ hz
  obtain ⟨hh,rfl⟩ := Finset.mem_filter.mp hz
  exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,rfl⟩

theorem shadow_sum (A : Finset (Torus n)) :
    ∑ x : ZMod n, (shadow A x).card = ∑ y : ZMod n, (degree A y)^2 := by
  calc
    _ = ∑ x : ZMod n, ∑ g ∈ A, if (x,g.2) ∈ A then (1:ℕ) else 0 := by
      simp [shadow,Finset.sum_boole]
    _ = ∑ g ∈ A, degree A g.2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => deg_eq A g.2
    _ = _ := by
      rw [←Finset.sum_fiberwise_of_maps_to' (s:=A) (t:=Finset.univ)
        (g:=fun g => g.2) (fun _ _ => Finset.mem_univ _) (degree A)]
      simp [degree,sq]

theorem best (A : Finset (Torus n)) (B : ℕ) (h : n^2 ≤ B * A.card) :
    ∃ x : ZMod n, n^2 ≤ B^2 * (shadow A x).card := by
  have sumdeg : A.card = ∑ y : ZMod n, degree A y :=
    Finset.card_eq_sum_card_fiberwise (s:=A) (t:=Finset.univ) (f:=fun g : Torus n => g.2) (fun _ _ => Finset.mem_univ _)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ZMod n => 1) (degree A)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
    mul_one, ←sumdeg, ←shadow_sum] at cs
  by_contra! bad
  have less := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => bad x)
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul] at less
  have hn : 0 < n := NeZero.pos _
  have contra : (n^2)^2 < (n^2)^2 := calc
    _ ≤ (B*A.card)^2 := Nat.pow_le_pow_left h _
    _ ≤ B^2*(n * ∑ x : ZMod n, (shadow A x).card) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ cs
    _ = n * (B^2 * ∑ x : ZMod n, (shadow A x).card) := by ring
    _ < n * (n * n^2) := Nat.mul_lt_mul_of_pos_left less hn
    _ = _ := by ring
  exact contra.false

omit [NeZero n] in
theorem at_anchor (P : Patches M a b c 40 n) (g : Torus n) (hg : g ∈ P.anchors) :
    g ∈ P.nodes := by
  have he : spot g P.k 0 0 = g := by simp [spot,advance]
  simpa only [he] using node_in P g hg 0 0 (by decide) (by decide)

theorem cover (P : Patches M a b c 40 n) (h : Display s M a b c) (B : ℕ)
    (hb : n^2 ≤ B * P.anchors.card) :
    ∃ p ∈ C, p ≠ 0 ∧ n^2 ≤ B^2 * (M.filter fun e => p (a e) = 0 ∧ p (b e) = 0).card := by
  obtain ⟨x,hx⟩ := best P.anchors B hb
  have ne : (shadow P.anchors x).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he,Finset.card_empty,mul_zero] at hx
    exact (pow_pos (NeZero.pos n) 2).not_ge hx
  obtain ⟨g,hg⟩ := ne
  have hrow := (Finset.mem_filter.mp hg).2
  obtain ⟨p,hp,np,all⟩ := on_axes P _ h hrow
  refine ⟨p,hp,np,hx.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply Finset.card_le_card_of_injOn P.edge
  · intro z hz
    obtain ⟨a₁,a₂⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨P.mem _ (at_anchor P z a₁),all z a₁ a₂⟩
  · intro z hz w hw he
    have nz := at_anchor P z (Finset.mem_filter.mp hz).1
    have nw := at_anchor P w (Finset.mem_filter.mp hw).1
    exact Prod.ext ((P.ra _ nz _ nw).mp (congrArg a he)) ((P.rb _ nz _ nw).mp (congrArg b he))

end CapCub101

