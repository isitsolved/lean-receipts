import Delta

namespace Wheel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def jet (w : Seq p) (j : ℕ) := level w j 0

def decode (a : Seq p) : ℕ → ℕ → ZMod p
  | 0,j => a j
  | n+1,j => decode a n j + decode a n (j+1)

theorem triangleRead (w : Seq p) (i j : ℕ) :
    decode (jet w) i j = level w j i := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [decode, ih, ih, step, add_sub_cancel]

theorem triangleWrite (a : Seq p) (i j : ℕ) :
    level (fun t => decode a t 0) j i = decode a i j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [step, ih, ih, decode, add_sub_cancel_left]

theorem jetsEquiv : Function.Bijective (jet (p:=p)) := by
  constructor
  · intro w v eq
    funext t
    change level w 0 t = level v 0 t
    rw [← triangleRead, ← triangleRead v, eq]
  · intro a
    refine ⟨fun i => decode a i 0,?_⟩
    funext j
    exact triangleWrite a 0 j

theorem upper (a : Seq p) {j n : ℕ} (h : ∀ i ≥ j, a i = 0) :
    decode a n j = 0 := by
  induction n generalizing j with
  | zero => exact h j le_rfl
  | succ n ih =>
    rw [decode, ih h, ih (fun i hi => h i (by omega)), add_zero]

theorem unpackPeriodic (a : Seq p) (h : ∀ i ≥ p, a i = 0) :
    ∀ i, decode a (i+p) 0 = decode a i 0 := by
  intro i
  have e := triangleWrite a i p
  rw [upper a h,level,fresh] at e
  change (E ^ p : Op p) (fun t => decode a t 0) i - decode a i 0 = 0 at e
  rw [shift] at e
  exact sub_eq_zero.mp e

theorem packedSum (a : Seq p) :
    (∑ i ∈ Finset.range p, decode a i 0) = a (p-1) := by
  have e := topDigit (fun t => decode a t 0) 0
  have s := triangleWrite a 0 (p-1)
  unfold level at s
  rw [s] at e
  simpa only [zero_add, decode] using e.symm

theorem encodePeriodic (w : Seq p) (per : ∀ i, w (i+p) = w i) :
    ∀ i ≥ p, jet w i = 0 := by
  intro i hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold jet level
  rw [add_comm, pow_add, Module.End.mul_apply]
  have h := vanish w per
  unfold level at h
  rw [h, map_zero]
  rfl

theorem rotateLevel (w : Seq p) (j s t : ℕ) :
    level (fun i => w (s+i)) j t = level w j (s+t) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih => rw [step, step w, ih, ih, Nat.add_assoc]

theorem uniqueRotation (w : Seq p) (per : ∀ i, w (i+p) = w i)
    (nc : ∃ t, w t ≠ w 0) :
    ∃ j, j+1 < p ∧ (∀ t, level w (j+1) t = jet w (j+1)) ∧ jet w (j+1) ≠ 0 ∧
      ∃! t : ZMod p, jet (fun i => w (t.val+i)) j = 0 := by
  obtain ⟨j,hj,hz,hn,t,ht,hu⟩ := topExists w per nc
  have hc := fixed w (j+1) hz
  refine ⟨j,hj,hc,?_,t,?_,?_⟩
  · intro h
    exact hn (funext fun i => (hc i).trans h)
  · change level (fun i => w (t.val+i)) j 0 = 0
    rw [rotateLevel, Nat.add_zero]
    exact ht
  · intro a ha
    apply hu
    unfold jet at ha
    rw [rotateLevel, Nat.add_zero] at ha
    exact ha
end
end Wheel
