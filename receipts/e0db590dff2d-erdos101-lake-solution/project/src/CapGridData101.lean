import CapImplicit101
import Mathlib.Data.Finset.Image
namespace CapGridData101
open Filter Classical
noncomputable section

open CapImplicit101
variable {ι : Type}

/-- The two curved roles are X and Z. P is the remaining role and m the slope.
Each bound counts different real coordinates, not incidences. -/
structure Input (D J n : ℕ) (E : Finset ι) (X Z P m : ι → ℝ) (Y : ℝ → ℝ) : Prop where
  dense : n^2 ≤ J*E.card
  nx : (E.image X).card ≤ n
  nz : (E.image Z).card ≤ n
  np : (E.image P).card ≤ n
  xz : Set.InjOn (fun i => (X i,Z i)) (E : Set ι)
  xp : Set.InjOn (fun i => (X i,P i)) (E : Set ι)
  zp : Set.InjOn (fun i => (Z i,P i)) (E : Set ι)
  mp : Set.InjOn (fun i => (m i,P i)) (E : Set ι)
  mz : Set.InjOn (fun i => (m i,Z i)) (E : Set ι)
  dx : ∀ i∈E, X i ≠ P i
  dz : ∀ i∈E, Z i ≠ P i
  vx : ∀ i∈E, m i*(X i-P i)=Y (X i)-Y (P i)
  vz : ∀ i∈E, m i*(Z i-P i)=Y (Z i)-Y (P i)
  fx : ∃ f : Poly, f≠0 ∧ f.totalDegree≤D ∧ ∀i∈E, ev f (X i) (Y (X i))=0
  fz : ∃ f : Poly, f≠0 ∧ f.totalDegree≤D ∧ ∀i∈E, ev f (Z i) (Y (Z i))=0

def Path (E : Finset ι) (Z : ι → ℝ) (r:ι×ι) :=
  r.1∈E ∧ r.2∈E ∧ r.1≠r.2 ∧ Z r.1=Z r.2

structure Output (L b K n : ℕ) (E : Finset ι) (X Z P : ι → ℝ)
    (R : Finset (ι×ι)) (U V : ℝ → Finset ℝ) (B : (ι×ι) → Fin L → ι×ι) : Prop where
  dense : n^3 ≤ K*R.card
  sizeU : ∀x,(U x).card≤b
  sizeV : ∀z,(V z).card≤b
  symU : ∀{x y}, y∈U x → x∈U y
  symV : ∀{z y}, y∈V z → z∈V y
  base : ∀r∈R, Path E Z r
  valid : ∀r∈R,∀ i, Path E Z (B r i)
  centers : ∀r∈R,∀ i, P (B r i).1=P r.1 ∧ P (B r i).2=P r.2
  near : ∀r∈R,∀ i, X (B r i).1∈U (X r.1) ∧ X (B r i).2∈U (X r.2) ∧
    Z (B r i).1∈V (Z r.1)
  distinct : ∀r∈R, Function.Injective (fun i => Z (B r i).1)

def Grid (D J L:ℕ) :=
  ∃ b K N:ℕ,0<b ∧ 0<K ∧ 0<N ∧ ∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P m:ι→ℝ}
    {Y:ℝ→ℝ}, N≤n → Input D J n E X Z P m Y →
    ∃ R U V B, Output L b K n E X Z P R U V B

theorem Output.path {L b K n:ℕ} {E:Finset ι} {X Z P:ι→ℝ} {R U V B}
    (h : Output L b K n E X Z P R U V B) {r} (hr:r∈R) : Path E Z r :=
  h.base r hr


end
end CapGridData101
#print axioms CapGridData101.Output.path
