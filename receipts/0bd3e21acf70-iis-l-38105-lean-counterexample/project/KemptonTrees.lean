import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Tom Kempton's weighted prefix trees. A vertex is its finite edge path from the root. -/
namespace Kempton
open MeasureTheory Filter
abbrev Seq := ℕ → Bool
abbrev Word := Σ n : ℕ, Fin n → Bool
abbrev Family := Seq → Set Word

def cylinder (w : Word) : Set Seq := {a | ∀ i : Fin w.1, a i = w.2 i}

def prepend (w : Word) (a : Seq) : Seq :=
  fun i => if hi : i < w.1 then w.2 ⟨i, hi⟩ else a (i - w.1)

theorem prepend_mem (w : Word) (a : Seq) : prepend w a ∈ cylinder w := by
  intro i; simp [prepend, i.isLt]

def Admissible (F : Family) : Prop :=
  (∀ a, (F a).Countable) ∧
  (∀ a, ∀ u ∈ F a, ∀ v ∈ F a, u ≠ v → Disjoint (cylinder u) (cylinder v)) ∧
  (∀ n : ℕ, ∃ m : ℕ, ∀ a b : Seq, (∀ i < m, a i = b i) →
    ∀ w : Word, w.1 ≤ n → (w ∈ F a ↔ w ∈ F b))

def Valid (F : Family) (a : Seq) : List Word → Prop
  | [] => True
  | w :: t => w ∈ F a ∧ Valid F (prepend w a) t

def weight : List Word → ℕ
  | [] => 0
  | w :: t => w.1 + weight t

abbrev Ball (F : Family) (a : Seq) (n : ℕ) :=
  {p : List Word // Valid F a p ∧ weight p < n}

noncomputable def growth (F : Family) (a : Seq) (n : ℕ) : ℝ :=
  Real.log (Nat.card (Ball F a n)) / n

def zeroSeq : Seq := fun _ => false
def shift (a : Seq) : Seq := fun i => a (i+1)

def code (k : ℕ) (u : Fin k → Bool) : Word :=
  ⟨2*k+1, fun i => if h₁ : i.val < k then true else if h₂ : i.val = k then false
    else u ⟨i.val-(k+1), by have := i.isLt; omega⟩⟩

def block (j : ℕ) := 16^j

theorem block_pos (j : ℕ) : 0 < block j := by unfold block; positivity

theorem block_mono : StrictMono block :=
  fun _ _ h => pow_lt_pow_right₀ (by decide : 1 < (16:ℕ)) h

def bursts (a : Seq) : Set Word :=
  {w | a 0 = false ∧ ∃ j, ∃ u : Fin (block j) → Bool, w = code (block j) u}

theorem code_unique {k l : ℕ} {u : Fin k → Bool} {v : Fin l → Bool} {a : Seq}
    (hu : a ∈ cylinder (code k u)) (hv : a ∈ cylinder (code l v)) :
    code k u = code l v := by
  have impossible {b c : ℕ} (h : b < c) {s : Fin b → Bool} {t : Fin c → Bool}
      (hs : a ∈ cylinder (code b s)) (ht : a ∈ cylinder (code c t)) : False := by
    have h₁ := hs ⟨b, by change b < 2*b+1; omega⟩
    have h₂ := ht ⟨b, by change b < 2*c+1; omega⟩
    simp [code] at h₁
    simp [code, h] at h₂
    simp_all
  rcases lt_trichotomy k l with h|rfl|h
  · exact (impossible h hu hv).elim
  · congr 1
    funext ⟨i,hi⟩
    have h₁ := hu ⟨k+1+i, by change k+1+i < 2*k+1; omega⟩
    have h₂ := hv ⟨k+1+i, by change k+1+i < 2*k+1; omega⟩
    simpa [code, show ¬k+1+i < k by omega, show k+1+i ≠ k by omega] using h₁.symm.trans h₂
  · exact (impossible h hv hu).elim

theorem admissible : Admissible bursts := by
  refine ⟨fun a => Set.to_countable _, ?_, ?_⟩
  · intro a u hu v hv hne
    obtain ⟨_, i, s, rfl⟩ := hu
    obtain ⟨_, j, t, rfl⟩ := hv
    exact Set.disjoint_left.mpr fun _ hs ht => hne (code_unique hs ht)
  · intro n; refine ⟨1, ?_⟩
    intro a b hab w _
    simp only [bursts, Set.mem_setOf_eq, hab 0 (by decide)]

theorem child_starts_true {a : Seq} {w : Word} (hw : w ∈ bursts a) :
    prepend w a 0 = true := by
  obtain ⟨_,j,u,rfl⟩ := hw
  simp [prepend, code, block_pos]

theorem shape {a : Seq} {p : List Word} (hp : Valid bursts a p) :
    p = [] ∨ ∃ w ∈ bursts a, p = [w] := by
  cases p with
  | nil => simp
  | cons w p =>
    right; refine ⟨w,hp.1,?_⟩
    cases p with
    | nil => rfl
    | cons v t =>
      have h := hp.2.1.1
      rw [child_starts_true hp.1] at h
      contradiction

theorem prefix_identical {a : Seq} {w v : Word} (hw : w ∈ bursts a) (hv : v ∈ bursts a)
    {m : ℕ} (hmw : w.1 ≤ m) (hmv : v.1 ≤ m)
    (he : (fun i : Fin m => prepend w zeroSeq i) = (fun i : Fin m => prepend v zeroSeq i)) :
    w = v := by
  by_contra hne
  have hdis := Set.disjoint_left.mp (admissible.2.1 a w hw v hv hne)
  apply hdis (prepend_mem w zeroSeq)
  intro i
  have := congrFun he ⟨i, lt_of_lt_of_le i.isLt hmv⟩
  exact this.trans (prepend_mem v zeroSeq i)

def compress {F : Family} {a : Seq} {n : ℕ} (m : ℕ) (p : Ball F a n) :
    Option (Fin m → Bool) :=
  match p.1 with
  | [] => none
  | w :: _ => some (fun i => prepend w zeroSeq i)

theorem compress_injective {a : Seq} {m n : ℕ}
    (hb : ∀ w ∈ bursts a, w.1 < n → w.1 ≤ m) :
    Function.Injective (compress (F := bursts) (a := a) (n := n) m) := by
  rintro ⟨p,hp,wp⟩ ⟨q,hq,wq⟩ he
  apply Subtype.ext
  rcases shape hp with rfl | ⟨u,hu,rfl⟩ <;> rcases shape hq with rfl | ⟨v,hv,rfl⟩
  · rfl
  · simp [compress] at he
  · simp [compress] at he
  · simp [compress] at he
    simp only [weight, Nat.add_zero] at wp wq
    change [u] = [v]
    rw [prefix_identical hu hv (hb _ hu wp) (hb _ hv wq) he]

instance (a : Seq) (n : ℕ) : Finite (Ball bursts a n) :=
  Finite.of_injective _ (compress_injective (a := a) (n := n) (m := n)
    (fun _ _ hw => hw.le))

end Kempton
