import M2Bridge104
import PoseActive104

/-!
# Decode the retained M3 table (draft; requires pinned Mathlib check)
Names of source modules assume the prescribed private split.
-/
namespace Erdos104.M2
open Finset UnitCircleNetwork.Chords UnitCircleNetwork.Spectral
open Erdos104C4.Link (Seats)
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

def seats (W : Finset V) (A : Finset (Row V)) (c : V→Fin 3) (p : Fin 3) :
    Seats W A supp (shown (·∈W) c p (·∈A)) where
  p := Subtype.val
  q := Subtype.val
  r := Subtype.val
  c := read (·∈W) c p
  vertP x := x.property.1
  vertQ y := y.property.1
  vertR z := z.property.1
  edge _ _ _ h := h
  labels x y z _ i := (mem_supp _ _).trans (has_undo p (x.val,y.val,z.val) i)

variable {U : Finset V} {A : Finset (Row V)} {c₀ : V→Fin 3}

theorem seat_cover (p : Fin 3)
    (grounded : ∀e∈A, supp e ⊆ U) (tags : ∀ e∈A, Tags c₀ e) :
    ∀ e∈A, ∃ x y z, shown (·∈U) c₀ p (·∈A) x y z ∧ (seats U A c₀ p).c x y z = e := by
  intro e he
  obtain ⟨x,y,z,g⟩ := cover (·∈U) c₀ p
    (fun i hi => grounded e he ((mem_supp e i).mpr hi)) (tags e he)
  refine ⟨x,y,z,?_,g⟩
  change read (·∈U) c₀ p x y z ∈ A
  rw [g]
  exact he

theorem seat_count (p : Fin 3)
    (grounded : ∀e∈A, supp e ⊆ U) (tags : ∀ e∈A, Tags c₀ e)
    (l : List (Role (·∈U) c₀ p)) (r : List (Role (·∈U) c₀ (next p)))
    (s : List (Role (·∈U) c₀ (last p)))
    (allX : ∀ x, x∈l) (allY : ∀ y, y∈r) (allZ : ∀ z, z∈s) :
    A.card ≤ recordCount l r s (shown (·∈U) c₀ p (·∈A)) := by
  have count := retained_count (·∈U) c₀ p (·∈A) A.toList A.nodup_toList
    (fun e he => ⟨Finset.mem_toList.mp he,(fun i hi => grounded _ (Finset.mem_toList.mp he) ((mem_supp e i).mpr hi)),
      tags _ (Finset.mem_toList.mp he)⟩) l r s allX allY allZ
  rw [Finset.length_toList] at count
  exact count

theorem separate (U : Finset V) (A : Finset (Row V)) (c₀ : V→Fin 3) (p : Fin 3) :
    Anchor.Separate (seats U A c₀ p) := by
  obtain ⟨h,j,k⟩ := both_sparse p
  exact Anchor.Separate.colors (seats U A c₀ p) c₀ h j k
    (fun _ _ eq => Subtype.ext eq) (fun _ _ eq => Subtype.ext eq)
    (fun _ _ eq => Subtype.ext eq)
    (fun x => x.property.2) (fun y => y.property.2) (fun z => z.property.2)

variable {D : ℕ} {q : ℕ→Key} {c : ℕ→ℕ→Fin 3} {X : ℕ→ℕ→Pt ℂ}
    {γ : ℝ} {p : Fin 3} {idx : ℕ→ℕ} {W : ℕ→Finset ℕ} {K : ℕ→Finset (Row ℕ)}

theorem Selected.design (s : Selected q c X γ p idx W K) (h : ∀ i, Compressed D i (q i))
    (tags : ∀ i, ∀ e∈edges (q i), Tags (c i) e)
    (n : ℕ) (large : 2<γ*(W n).card) (hn : 2≤(W n).card) :
    A0.Design (K n) supp (W n) (γ/2) := by
  obtain ⟨_,_,sub,_,_,gr,md,part⟩ := s.data n
  exact A0.ofM3 s.pos large hn gr (fun e he => three (tags _ _ (sub he)))
    (fun e he f hf => pair_unique (h (idx n)).toProper e (sub he) f (sub hf)) md part

theorem Selected.scarce (s : Selected q c X γ p idx W K)
    (r : Fin 3) (ne : r≠p) (d : ℕ) (ε : ℝ) (he : 0<ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Anchor.Scarce (W n) (X (idx n)) (fun i => c (idx n) i=r) d ε := by
  obtain ⟨N,h⟩ := s.sparse r ne d ε he
  refine ⟨N,?_⟩
  intro n hn f pf nz
  let B := (points (q (idx n))).filter (fun i => c (idx n) i=r ∧ f (X (idx n) i)=0)
  have le := h n hn B ⟨f,pf,nz,rfl⟩
  have eq : W n ∩ B = (W n).filter (fun i => c (idx n) i=r ∧ f (X (idx n) i)=0) := by
    ext i
    simp only [B, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun u => ⟨u.1,(s.data n).2.1 u.1,u.2⟩⟩
  rw [eq] at le
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) le
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact hi

theorem Selected.ready (s : Selected q c X γ p idx W K) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → 2 < γ * (W n).card ∧ 2 ≤ (W n).card := by
  obtain ⟨N,l⟩ := exists_nat_gt (max (4/γ) (4/(γ*γ)))
  have g := s.pos
  refine ⟨N,?_⟩
  intro n hn
  have t := l.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn)
  have a := (div_lt_iff₀' g).mp ((le_max_left _ _).trans_lt t)
  have b := (div_lt_iff₀' (mul_pos g g)).mp ((le_max_right _ _).trans_lt t)
  have c₁ := (s.data n).2.2.2.1
  have c₂ := mul_le_mul_of_nonneg_left c₁ g.le
  constructor
  · linarith only [b,c₂]
  · have j : (2:ℝ) ≤ (W n).card := by linarith only [a,c₁]
    exact_mod_cast j

end
end Erdos104.M2
