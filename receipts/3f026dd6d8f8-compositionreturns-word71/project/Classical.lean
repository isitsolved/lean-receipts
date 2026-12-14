import Full
namespace FL

/-- A consecutive chain of occupied heights ending at a shared step. -/
def chain (g p : Seq) (i : Nat) := (List.range p.length).any fun j =>
  decide (i ≤ j ∧ val p j = val g j ∧ val p j = val p i + (j-i))

def blockReturn (g p : Seq) := (List.range p.length).countP (chain g p)

variable {H : Nat} {g p : Seq}
theorem chain_iff (hg : Weak g) (hp : Path g p) (e : ∀ a ∈ g, a ≤ H)
    {i : Nat} (hi : i < p.length) :
    chain g p i = true ↔
      val (coords (full H) p) i = val (roof (full H) g p) i := by
  let y := coords (full H) p
  let u := roof (full H) g p
  obtain ⟨sel,out⟩ := full_split hp e
  have yl : y.length = p.length := by simp [y,sel]
  have ul : u.length = p.length := by simp [u,roof,sel]
  have a := full_at hp e hi
  change i + val y i + 1 = _ at a
  obtain ⟨gu,fit⟩ := roof_good (full_palette H) hg hp
  change Gates _ _ _ u at gu
  change Fits 0 u y at fit
  have mono := (feasible (full_palette H) hg hp).1
  change Weak y at mono
  have lo := ((fits_iff ..).mp fit).2.2 i (by omega)
  have size := hp.size
  rw [out] at gu
  simp only [chain,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  change _ ↔ val y i = val u i
  constructor
  · rintro ⟨j,hj,ij,t,d⟩
    have r := (full_allow hg e (i:=j) (by omega) _).mp (gu.2 j (by omega))
    have s := gu.1.mono ij (by omega)
    omega
  · intro eq
    apply Classical.byContradiction
    intro no
    have big : suffixOK (full H) g [] p.length i (val y i + 1) = true := by
      apply (suffix_iff ..).mpr
      intro j ij hj
      apply (full_allow hg e (i:=j) (by omega) _).mpr
      have b := full_at hp e hj
      change j + val y j + 1 = _ at b
      have m := mono.mono ij (by omega)
      have bound := hp.below j hj
      apply Nat.lt_of_not_ge
      intro bad
      exact no ⟨j,hj,ij,by omega,by omega⟩
    have r := hp.below i hi
    have ub := e _ (at_mem (show i < g.length by omega))
    have z := (best_spec _ (full H).length (val y i+1)
      (by rw [full_len]; omega) big).1
    have at_i : val u i = best (suffixOK (full H) g [] p.length i) (full H).length := by
      unfold u
      rw [roof,sel,out,cap_at hi]
    omega

theorem classical (hg : Weak g) (hp : Path g p) (e : ∀ a ∈ g, a ≤ H) :
    ret (full H) g p = blockReturn g p := by
  have sel := (full_split hp e).1
  rw [ret,hits_count _ _ (by simp [roof]),coords_len,sel,blockReturn]
  apply List.countP_congr
  intro i hi
  rw [decide_eq_true_eq,chain_iff hg hp e (List.mem_range.mp hi)]

theorem full_paths {b s : Seq} (hb : Boundary b) (h : Bounded b s)
    (e : ∀ a ∈ b, a ≤ H) :
    returns (full H) b s = blockReturn (sample b (widths s)) (floors s) := by
  have d := data_of hb h
  obtain ⟨w,m⟩ := sample_ok hb.mono d.pos d.size
  exact classical w d.ok (fun a ha => e a (m a ha))
end FL
