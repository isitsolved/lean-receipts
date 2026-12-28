import PermBlow
import PermProject
namespace Blockwise
noncomputable section
set_option maxHeartbeats 1300000
variable {n j k : ℕ} (size : n+1=j+k) (hk : 0 < k)
include size hk
variable (σ : P j) (i : Fin j) (α : P k)

theorem unique_band (hj : 4 ≤ j) (hσ : Simple σ) (hα : Simple α)
    {s t l : ℕ} (hl : 2 ≤ l) (hs : s+l ≤ n) (ht : t+l ≤ n) (hp : l < n)
    (hb : band (blow size hk σ i α) s t l) :
    l=k ∧ s=i.val ∧ t=(σ i).val := by
  obtain ⟨hi,hi',hv,hv'⟩ := project_band size hk i (blow_pin size hk σ i α) hl hs ht hb hj hσ hp
  have ha : band α (s-i.val) (t-(σ i).val) l := by
    intro x
    have hh := hb (inner size i x)
    rw [blow_inner] at hh
    simp only [inner] at hh
    omega
  have hh := simple_band hα (by omega) (by omega) ha
  omega

theorem blow_inj (hj : 4 ≤ j) (hkl : 2 ≤ k) (hσ : Simple σ) (hα : Simple α)
    (τ : P j) (a : Fin j) (β : P k) (he : blow size hk σ i α = blow size hk τ a β) :
    σ = τ ∧ i = a ∧ α = β := by
  have hb := blow_band size hk τ a β
  rw [←he] at hb
  obtain ⟨_,hi,hv⟩ := unique_band size hk σ i α hj hσ hα hkl (by omega) (by omega) (by omega) hb
  obtain rfl : a = i := Fin.ext hi
  have hsi : τ a = σ a := Fin.ext hv
  have hστ : σ = τ := by
    apply Equiv.ext
    intro x
    have h := blow_pin size hk σ a α (loc size hk a x)
    rw [he,←hsi,←blow_pin,collapse_loc] at h
    exact h
  subst τ
  refine ⟨rfl,rfl,Equiv.ext (fun x => inner_inj size (σ a) ?_)⟩
  rw [←blow_inner size hk σ a α,he,blow_inner]

theorem project_second (s t l : ℕ) (hs : s+l ≤ n) (ht : t+l ≤ n) (hl : 0 < l)
    (hb : band (blow size hk σ i α) s t l)
    (hd : s+l ≤ i.val ∨ i.val+k ≤ s) (hv : t+l ≤ (σ i).val ∨ (σ i).val+k ≤ t) :
    σ ∈ intervals j l := by
  let a := pin i.val k s
  let b := pin (σ i).val k t
  have hpin (z : Fin j) (x u : ℕ) (hx : x < n) (hu : u+l ≤ n)
      (hz : u+l ≤ z.val ∨ z.val+k ≤ u) :
      pin z.val k u ≤ pin z.val k x ∧ pin z.val k x < pin z.val k u+l ↔
      u ≤ x ∧ x < u+l := by
    unfold pin
    split_ifs <;> omega
  have hh (z : Fin j) (u : ℕ) (hu : u+l ≤ n) (hz : u+l ≤ z.val ∨ z.val+k ≤ u) :
      pin z.val k u+l ≤ j := by unfold pin; split_ifs <;> omega
  apply band_mem (hh i s hs hd) (hh (σ i) t ht hv)
  intro x
  let y := loc size hk i x
  have he : collapse size hk i y = x := collapse_loc _ _ _ _
  have he' : σ x = collapse size hk (σ i) (blow size hk σ i α y) :=
    (congrArg σ he.symm).trans (blow_pin _ _ _ _ _ _)
  rw [he']
  have hx : x.val = pin i.val k y.val := congrArg Fin.val he.symm
  rw [hx]
  exact (hpin i y.val s y.isLt hs hd).trans ((hb y).trans (hpin (σ i)
    (blow size hk σ i α y).val t (Fin.isLt _) ht hv).symm)

end
end Blockwise
