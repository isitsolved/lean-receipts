import M2Budget104
import D2Panel104

/-!
# Strict order of the finite panel quantifiers (source draft)

The density in Menu is already the design parameter (M3 output / 2).
The tariff is fixed first. Every subsequent finite list, including an
empty list or a list with repeated tests, reads one common physical panel.
-/
namespace Erdos104.M2
open UnitCircleNetwork.T4.QE
open Erdos104C4.Bridge (Task Ready)
open Erdos104C4.Link (Seats)
open scoped Classical
noncomputable section

def jets (L : List Task) := L.toFinset.image Task.k
def degrees (L : List Task) := L.toFinset.sup Task.d
def margins (L : List Task) := L.toFinset.sup Task.r
def lengths (L : List Task) := L.toFinset.sup Task.n

theorem jets_valid (L : List Task) : ∀ i ∈ jets L, 1 < i := by
  intro i hi
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
  exact lt_trans (by decide : 1<2) t.ok

theorem menu_ready (L : List Task) (n : ℕ) (h : lengths L ≤ n) :
    ∀ t∈L, Ready t (jets L) (degrees L) (margins L) n := by
  intro t ht
  have m : t ∈ L.toFinset := List.mem_toFinset.mpr ht
  exact ⟨Finset.mem_image_of_mem Task.k m,Finset.le_sup (f:=Task.d) m,
    Finset.le_sup (f:=Task.r) m,(Finset.le_sup (f:=Task.n) m).trans h⟩

abbrev role_finite (V : Finset ℕ) (c : ℕ→Fin 3) (i : Fin 3) :
    Fintype (Role (·∈V) c i) :=
  Fintype.ofInjective
    (fun x : Role (·∈V) c i => (⟨x.val,x.property.1⟩ : ↥V))
    (fun _ _ e => Subtype.ext (congrArg (fun z : ↥V => z.val) e))

/-- The existential Fintypes are the three separate subtype enumerations.
The ordered row IDs, support, fee and geometric labels remain the same
for every requested task. -/
def ObtainPanel (γ : ℝ) (τ : ℕ→ℕ) (L : List Task) (N : ℕ) : Prop :=
  ∃ (X Y Z : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z)
    (H : X→Y→Z→Prop) (V : Finset ℕ) (A : Finset (Row ℕ))
    (U : Coords104) (O : Ctr104) (l : Seats V A supp H),
    Nonempty (Anchor.Panel Concrete.slice U O l γ τ (jets L) (degrees L) (margins L)) ∧
    Anchor.Separate l ∧ Anchor.Complete l ∧
    A0.Design A supp V γ ∧ M1.sharp supp A U ∧
    N ≤ V.card ∧ ∀ t∈L, Ready t (jets L) (degrees L) (margins L) V.card

theorem ObtainPanel.small {γ : ℝ} {τ : ℕ→ℕ} {L : List Task} {N : ℕ}
    (a : ObtainPanel γ τ L N) : γ ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨b⟩,_⟩ := a
  exact b.small

/-- Chord budget → a fixed positive expansion scale and tariff → every
finite menu and lower size cutoff. There is no simultaneous assertion
for an infinite menu, and no choice of γ or τ after seeing the tasks. -/
theorem menu (bad : ¬ Extract.target) (sb : SingleBound) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∃ τ : ℕ→ℕ, (∀ i,0<τ i) ∧
      ∀ L : List Task, ∀ N : ℕ, ObtainPanel γ τ L N := by
  obtain ⟨g,hg,p,W,K,c,X,C,large,⟨n₀,win⟩,scarce⟩ := from_chord bad sb
  have g2 : 0 < g/2 := by positivity
  obtain ⟨τ,pos,build⟩ := Anchor.simultaneous (g/2) g2
  have all (L : List Task) (N : ℕ) : ObtainPanel (g/2) τ L N := by
    let m := margins L
    let ε : ℝ := 1/((m:ℝ)+1)
    obtain ⟨pe,price⟩ := Anchor.ticket m
    obtain ⟨qn,q⟩ := scarce (next p) (both_sparse p).1.symm (degrees L) ε pe
    obtain ⟨rn,r⟩ := scarce (last p) (both_sparse p).2.2.symm (degrees L) ε pe
    let R := max N (lengths L)
    obtain ⟨a,ha⟩ := exists_nat_gt (2*(R:ℝ)/g)
    let n := max (max n₀ qn) (max rn a)
    have w := win n ((le_max_left n₀ qn).trans (le_max_left _ _))
    have sq := q n ((le_max_right n₀ qn).trans (le_max_left _ _))
    have sr := r n ((le_max_left rn a).trans (le_max_right _ _))
    have an : a ≤ n := (le_max_right rn a).trans (le_max_right _ _)
    have enough : R ≤ (W n).card := by
      have lo := (div_lt_iff₀' hg).mp (ha.trans_le (Nat.cast_le.mpr an))
      have hi := large n
      have z : (R:ℝ) ≤ (W n).card := by linarith only [lo,hi]
      exact_mod_cast z
    let xi := role_finite (W n) (c n) p
    let yi := role_finite (W n) (c n) (next p)
    let zi := role_finite (W n) (c n) (last p)
    let l := seats (W n) (K n) (c n) p
    have sep : Anchor.Separate l := separate (W n) (K n) (c n) p
    have full : Anchor.Complete l := seat_cover p w.design.ground w.tags
    have made : Nonempty (Anchor.Panel Concrete.slice (X n) (C n) l
        (g/2) τ (jets L) (degrees L) (margins L)) :=
      build (jets L) (jets_valid L) (degrees L) m ε price
        w.design w.actual.physical w.actual.shape w.actual.rv w.actual.re
        (S:=Concrete.slice) (fun _ => rfl) l sep full
        (Q:=fun i => c n i = next p) (R:=fun i => c n i = last p)
        (fun y => y.property.2) (fun z => z.property.2) sq sr
    exact ⟨_,_,_,xi,yi,zi,_,W n,K n,X n,C n,l,made,sep,full,w.design,w.sharp,
      (le_max_left _ _).trans enough,
      menu_ready _ _ ((le_max_right _ _).trans enough)⟩
  exact ⟨g/2,g2,(all [] 0).small,τ,pos,all⟩

end
end Erdos104.M2
