import N18.Triple.Edges
import N18.Triple.Tail

/-! # Complete coverage in the cut coordinate -/
namespace N18.Triple
open Radial
noncomputable section

def links (k : Frame) : List Frame → Bool
  | [] => 998000000 == k.a
  | j::js => k.follows j && links j js

def supplied (q : Band) : List Frame → Prop
  | [] => True
  | k::ks => Ready q k ∧ supplied q ks

def complete (q : Band) : List Frame → Bool
  | [] => false
  | k :: ks => q.check && k.initial q && links k ks

def Covers (q : Band) := ∀ p : ℝ, 1/2 < p → p < 1 →
  val q.lo.c ≤ bias p → bias p ≤ val q.hi.c →
  ∀ u, InTilt q u → ∀ v, Box v → mass v ≤ 0.998 → Sufficient p u v

variable {q : Band} {p a b : ℝ} {u : Direction} {v : R3}

theorem through (hm : Mix q p a b) (hc : q.check = true) (ht : InTilt q u)
    (hv : Box v) (ha : mass v ≤ 0.998) {k : Frame} {ks : List Frame}
    (hf : supplied q (k::ks)) (he : links k ks = true) (hl : val k.a ≤ mass v) :
    Sufficient p u v := by
  induction ks generalizing k with
  | nil =>
    have hend : 998000000 = k.a := by simpa [links] using he
    have heq : val k.a = 0.998 := by norm_num [← hend,val,Quadrature.Exact.read,dim]
    have hv' : mass v = val k.a := le_antisymm (ha.trans_eq heq.symm) hl
    apply supports_of_corners (b := k.slope a b) hv
    intro o
    rw [hv']
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (ready_pass hf.1 hc hm ht o)
  | cons j js ih =>
    rw [links,Bool.and_eq_true] at he
    rcases le_total (mass v) (val j.a) with hj|hj
    · have hs := follows_mix hm he.1
      have h := he.1
      simp only [Frame.follows,Bool.and_eq_true,decide_eq_true_eq] at h
      exact interpolate hv hl hj (val_lt.mpr h.1.1.1) (straight_sound h.1.1.2) hs
        (ready_pass hf.1 hc hm ht) (ready_pass hf.2.1 hc hm ht)
    · exact ih hf.2 he.2 hj

theorem covers_of {ks : List Frame} (he : complete q ks = true) (hd : supplied q ks) : Covers q := by
  cases ks with
  | nil => simp [complete] at he
  | cons k ks =>
    simp only [complete,Bool.and_eq_true] at he
    intro p hp hq hl hu u ht v hv ha
    obtain ⟨a,b,hm⟩ := mix_exists he.1.1 hp hq hl hu
    rcases le_total (mass v) (val k.a) with h|h
    · exact beforeFirst hm he.1.2 hp hq hv h (ready_pass hd.1 he.1.1 hm ht)
    · exact through hm he.1.1 ht hv ha hd he.2 h

#print axioms covers_of
end
end N18.Triple
