import CapGrid101
import CapArc101
namespace CapGridRecord101
open Filter Classical
noncomputable section

open CapImplicit101 CapGridData101 CapArc101
variable {ι:Type} {n J D:ℕ} {E:Finset ι} {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ}

structure Record (D n:ℕ) (E:Finset ι) (role:Fin 4→ι→ℝ) (A:ι→ℝ) (Y:ℝ→ℝ) : Prop where
  size : ∀i,(E.image (role i)).card≤n
  pair : ∀i j,i≠j → Set.InjOn (fun e => (role i e,role j e)) E
  slope : ∀i,Set.InjOn (fun e => (A e,role i e)) E
  diff : ∀i j,i≠j → ∀e∈E,role i e≠role j e
  line : ∀i j,∀e∈E,A e*(role i e-role j e)=Y (role i e)-Y (role j e)
  thin : ∀i,Thin Y (E.image (role i))
  curve : ∀i:Fin 4,i.val<2 → ∃ f:Poly,f≠0 ∧ f.totalDegree≤D ∧ ∀e∈E,
    ev f (role i e) (Y (role i e))=0

def Bound (D J:ℕ) :=
  ∃N:ℕ,∀{ι:Type} {n:ℕ} {E:Finset ι} {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ},
    N≤n → Record D n E role A Y → J*E.card<n^2

theorem Record.input (h:Record D n E role A Y) (den:n^2≤J*E.card) (p:Fin 4)
    (hx:0≠p) (hz:1≠p) :
    Input D J n E (role 0) (role 1) (role p) A Y :=
  ⟨den,h.size _,h.size _,h.size _,h.pair _ _ (by decide),h.pair _ _ hx,h.pair _ _ hz,
    h.slope _,h.slope _,h.diff _ _ hx,h.diff _ _ hz,h.line _ _,h.line _ _,
    h.curve 0 (by decide),h.curve 1 (by decide)⟩


end
end CapGridRecord101
#print axioms CapGridRecord101.Record.input
