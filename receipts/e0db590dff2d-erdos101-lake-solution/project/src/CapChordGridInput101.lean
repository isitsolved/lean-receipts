import CapAnnulusSelect101
import CapChordData101

namespace CapChordGrid101
open CapChordData101 CapAnnulusAxis101 CapProbe101 CapBandPoly101
open CapGridCount101 (group in_group size)
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {ι α β:Type} {E F G:Finset ι} {n m D J L p K:ℕ} {X Z P a:ι→ℂ} {Y:ℂ→ℂ}

open CapAnnulusSelect101 (selectJ slopes)

structure Input (D J n:ℕ) (E:Finset ι) (X Z P a:ι→ℂ) (Y:ℂ→ℂ) : Prop
    extends Record D n E X Z P a Y where
  dense:n^2≤J*E.card

def Path (E : Finset ι) (Z : ι → ℂ) (r:ι×ι) :=
  r.1∈E ∧ r.2∈E ∧ r.1≠r.2 ∧ Z r.1=Z r.2

structure Output (L b K n : ℕ) (E : Finset ι) (X Z P : ι → ℂ)
    (R : Finset (ι×ι)) (U V : ℂ → Finset ℂ) (B : (ι×ι) → Fin L → ι×ι) : Prop where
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
  ∃ b K N:ℕ,0<b ∧ 0<K ∧ 0<N ∧ ∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P m:ι→ℂ}
    {Y:ℂ→ℂ}, N≤n → Input D J n E X Z P m Y →
    ∃ R U V B, Output L b K n E X Z P R U V B

theorem Output.path {L b K n:ℕ} {E:Finset ι} {X Z P:ι→ℂ} {R U V B}
    (h : Output L b K n E X Z P R U V B) {r} (hr:r∈R) : Path E Z r :=
  h.base r hr


structure Panels (E:Finset ι) (X Z P a:ι→ℂ) (u v:Axis D m n) (w:ℂ→Axis D m n) : Prop where
  x:∀i∈E,X i∈u.S
  z:∀i∈E,Z i∈v.S
  b:∀i∈E,a i∈(w (P i)).S

def fee (J p:ℕ) := 4*selectJ (selectJ J p) p*p
def reserve (J p m:ℕ) := 4*J*m+4*selectJ J p*m+2*selectJ (selectJ J p) p*m

theorem purchase (adm:Admits D p) (hp:0<p) (h:Input D J n E X Z P a Y)
    (hj:0<J) (hm:0<m) (hn:reserve J p m≤n) :
    ∃G⊆E,Input D (fee J p) n G X Z P a Y ∧
      ∃(u v:Axis D m n) (w:ℂ→Axis D m n),Panels G X Z P a u v w:=by
  unfold reserve at hn
  obtain ⟨u,F,hF,dF,ux⟩:=CapAnnulusSelect101.select adm hj hm (by omega)
    h.dense h.nx h.np h.xp
  have h':=h.toRecord.sub hF
  have pos:0<selectJ J p:=by unfold selectJ;positivity
  obtain ⟨v,R,hR,dR,vz⟩:=CapAnnulusSelect101.select adm pos hm (by omega)
    dF h'.nz h'.np h'.zp
  have h'':=h'.sub hR
  obtain ⟨w,G,hG,dG,wa⟩:=slopes adm hm (by omega) dR h''.nx h''.np h''.xp h''.mp
  exact ⟨G,fun _ hi=>hF (hR (hG hi)),⟨h''.sub hG,dG⟩,
    u,v,w,fun i hi=>ux i (hR (hG hi)),fun i hi=>vz i (hG hi),wa⟩
end
end CapChordGrid101
#print axioms CapChordGrid101.Output.path
#print axioms CapChordGrid101.purchase
