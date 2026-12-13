import CapBandPoly101

namespace CapChordData101
open CapBandPoly101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι:Type} {n J D:ℕ} {E F:Finset ι} {X Z P b:ι→ℂ} {Y:ℂ→ℂ}

def line (Y:ℂ→ℂ) (S:Finset ℂ) (m c:ℂ) := S.filter (fun x=>Y x=m*x+c)
def Thin (D:ℕ) (Y:ℂ→ℂ) (S:Finset ℂ) := ∀m c,(line Y S m c).card≤D
def Curve (D:ℕ) (E:Finset ι) (X:ι→ℂ) (Y:ℂ→ℂ) :=
  ∃f:Poly,f≠0 ∧ f.totalDegree≤D ∧ ∀i∈E,ev f (X i) (Y (X i))=0

structure Record (D n:ℕ) (E:Finset ι) (X Z P b:ι→ℂ) (Y:ℂ→ℂ) : Prop where
  nx:(E.image X).card≤n
  nz:(E.image Z).card≤n
  np:(E.image P).card≤n
  xz:Set.InjOn (fun i=>(X i,Z i)) E
  xp:Set.InjOn (fun i=>(X i,P i)) E
  zp:Set.InjOn (fun i=>(Z i,P i)) E
  mp:Set.InjOn (fun i=>(b i,P i)) E
  diff:∀i∈E,X i≠Z i
  vx:∀i∈E,Y (X i)=P i*X i+b i
  vz:∀i∈E,Y (Z i)=P i*Z i+b i
  thinX:Thin D Y (E.image X)
  thinZ:Thin D Y (E.image Z)
  fx:Curve D E X Y
  fz:Curve D E Z Y

def Goal (D J:ℕ) :=
  ∃ K N:ℕ,∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P b:ι→ℂ} {Y:ℂ→ℂ},
    N≤n → n^2≤J*E.card → Record D n E X Z P b Y →
    ∃ F⊆E,n^2≤K*F.card ∧ ∃f g h:ℂ→ℂ, Set.InjOn f (F.image X) ∧
      Set.InjOn g (F.image Z) ∧ Set.InjOn h (F.image P) ∧ ∀i∈F,f (X i)+g (Z i)=h (P i)

theorem Thin.sub {S T:Finset ℂ} (h:Thin D Y S) (hs:T⊆S) : Thin D Y T :=
  fun m c=>(card_le_card (filter_subset_filter _ hs)).trans (h m c)

theorem Curve.sub (h:Curve D E X Y) (hf:F⊆E) : Curve D F X Y :=by
  obtain ⟨f,nz,deg,hit⟩:=h
  exact ⟨f,nz,deg,fun i hi=>hit i (hf hi)⟩

theorem Record.sub (h:Record D n E X Z P b Y) (hf:F⊆E) : Record D n F X Z P b Y :=
  ⟨(card_le_card (image_mono X hf)).trans h.nx,(card_le_card (image_mono Z hf)).trans h.nz,
    (card_le_card (image_mono P hf)).trans h.np,h.xz.mono hf,h.xp.mono hf,h.zp.mono hf,h.mp.mono hf,
    fun i hi=>h.diff i (hf hi),fun i hi=>h.vx i (hf hi),fun i hi=>h.vz i (hf hi),
    h.thinX.sub (image_mono X hf),h.thinZ.sub (image_mono Z hf),h.fx.sub hf,h.fz.sub hf⟩
end
end CapChordData101
#print axioms CapChordData101.Record.sub
