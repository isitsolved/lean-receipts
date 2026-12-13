import CapChordFocus101

namespace CapChordDual101
open CapBandPoly101 CapChordImplicit101 CapChordData101 CapChordWeb101 CapChordSmooth101
open CapChordLaw101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {ι α β:Type} {E F G:Finset ι} {n m D J L p K:ℕ}
  {X Z P b:ι→ℂ} {Y:ℂ→ℂ} {f g:Poly}

open CapChordLabels101 (OnConic)

theorem conics (D J:ℕ) (hd:2≤D) :
    ∃K N:ℕ,0<K ∧ ∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P b:ι→ℂ} {Y:ℂ→ℂ},
      N≤n → n^2≤J*E.card → Record D n E X Z P b Y →
      ∃F⊆E,n^2≤K*F.card ∧ OnConic F X Z Y:=by
  obtain ⟨K,N,hK,step⟩:=laws D J
  let L:=K*3
  let M:=price L
  have hm:0<M:=by unfold M price L;positivity
  obtain ⟨R,t⟩:=avoid D M
  refine ⟨2*M,N+R+2*(2*L)*D+2*M*D+1,by positivity,?_⟩
  intro ι n E X Z P b Y big den h
  have pos:0<n:=by omega
  obtain ⟨A,a,dA,f,g,law⟩:=step (by omega : N≤n) den h
  have nz:A.Nonempty:=card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.pow_pos pos).trans_le dA))
  obtain ⟨B,d,cost,r,s,lin⟩:=signs law nz
  have dB:n^2≤L*B.card:=by
    unfold L
    rw [Nat.mul_assoc]
    exact dA.trans (Nat.mul_le_mul_left _ cost)
  have hB:=law.sub d
  obtain ⟨F,hf,dF,u,v,w,tri,pins⟩:=three hB.recd dB hd pos (by omega)
  change n^2≤M*F.card at dF
  obtain ⟨H,fit⟩:=interpolate lin tri pins
  have hF:=hB.sub hf
  have sub:linear F X Z Y f g r s:=
    ⟨fun x hx=>lin.1 x (image_mono X hf hx),fun i hi=>lin.2 i (hf hi)⟩
  have na:=t (by omega : R≤n) dF hF.recd hF.left sub.1 fit
  obtain ⟨G,hg,dG,span⟩:=right_dense hF.recd dF (by omega)
  have diag:=diagonal hF.recd hd sub fit hg span
  exact ⟨G,hg.trans (hf.trans (d.trans a)),dG,conic na diag⟩
end
end CapChordDual101
#print axioms CapChordDual101.conics
