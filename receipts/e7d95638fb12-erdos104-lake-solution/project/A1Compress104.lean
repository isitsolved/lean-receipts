import A1Witness104


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
  {β γ : Type} [Fintype β] [Fintype γ] {b : β→F} {g : γ→F} {u v x : F} {h k : ℕ}

variable {α δ : Type} {f : α→Fin 2→F} {y : δ→F} {n : ℕ}

open Frames
variable [Fintype δ] [DecidableEq α] {E : Type} {s:E→Finset α}
    {V:Finset α} {A:Finset E} {c : E→α→Fin 2→F} {D B:ℕ}

variable {S : State f y h} {X U : Finset α}

def costly (S:State f y h) (c:E→α→Fin 2→F) (B:ℕ) (e:E) (i:α) :=
  ¬ Form S.b (2*(h+B)) (row f c e i)

def useRows (A : Finset E) (s:E→Finset α) (S:State f y h)
    (c:E→α→Fin 2→F) (B:ℕ) (X U : Finset α) :=
  A.filter (fun e => Disjoint (s e) U ∧ ∃ i∈s e ∩ X,costly S c B e i)

theorem System.busy (sys:System f y c V A s B)
    (sub:X⊆S.active V) (i) (hi:i∈X)
    (hard : ∀ j, ¬ Form S.b (2*(2*(h+B)+B)+4*B) (S.g i j)) :
    (only A s (S.active V \ X) i).card ≤
      (starAt (useRows A s S c B X (S.active V \ X)) s i).card + 2 := by
  let P := only A s (S.active V \ X) i
  let T := P.filter fun e => costly S c B e i
  let W := P.filter fun e => ¬costly S c B e i
  obtain ⟨hv,ng⟩ := mem_filter.mp (sub hi)
  have w : W.card ≤ 2 := by
    by_contra! t
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp ng
    obtain ⟨z,r⟩ := S.origin i j
    apply hard j
    rw [←r]
    exact sys.fix hv (U:=W) ((filter_subset _ _).trans (filter_subset _ _)) t
      (fun _ e => not_not.mp (mem_filter.mp e).2) z
  have inc : T ⊆ starAt (useRows A s S c B X (S.active V \ X)) s i := by
    intro e he
    obtain ⟨he₀,hs⟩ := mem_filter.mp he
    obtain ⟨u,d⟩ := mem_filter.mp he₀
    obtain ⟨r,t⟩ := mem_filter.mp u
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨r,?_,i,mem_inter.mpr ⟨t,hi⟩,hs⟩,t⟩
    apply disjoint_left.mpr
    intro x hx hy
    exact False.elim ((mem_sdiff.mp hy).2 ((d x hx hy).symm ▸ hi))
  have eq : T.card + W.card = P.card := card_filter_add_card_filter_not _
  exact eq.symm.le.trans (Nat.add_le_add (card_le_card inc) w)

theorem Data.pays (a:Data V A s D) (sys:System f y c V A s B)
    (S:State f y h) (X:Finset α) (e) (he:e∈useRows A s S c B X (S.active V \ X)) :
    Limited S.b S.g (fee δ h B) (s e ∩ X) := by
  obtain ⟨e₀,d,t⟩ := mem_filter.mp he
  have z : Form S.b (((s e) \ X).card * (2*(h+B)))
      (∑ i∈s e \ X,row f c e i) := by
    apply Form.sum
    intro i hi
    obtain ⟨v,n⟩ := mem_sdiff.mp hi
    have r : i∉S.active V := fun k => disjoint_left.mp d v (mem_sdiff.mpr ⟨k,n⟩)
    exact row_cost (S.cold (a.inc _ e₀ v) r) (sys.low _ e₀ i v)
  have k₀ : s e \ (s e ∩ X) = s e \ X := by ext i;simp
  have prod := (sys.charged S e e₀).sub z
  rw [←k₀,sum_sdiff_eq_sub (show s e ∩ X ⊆ s e from inter_subset_left),sub_sub_cancel] at prod
  apply Limited.of_forms (fun i hi => row_cost (S.expand i) (sys.low _ e₀ i
    (mem_inter.mp hi).1)) prod t
  · have q := Nat.mul_le_mul_right (2*(h+B))
      ((card_le_card (show s e ∩ X ⊆ s e from inter_subset_left)).trans (a.triple e e₀))
    have w := Nat.mul_le_mul_right (2*(h+B))
      ((card_le_card (show s e \ (s e ∩ X) ⊆ s e from sdiff_subset)).trans (a.triple e e₀))
    rw [fee,add_mul]
    omega
  rw [fee,add_mul]
  omega

end
end Erdos104.A1

namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
  {β γ : Type} [Fintype β] [Fintype γ] {b : β→F} {g : γ→F} {u v x : F} {h k : ℕ}

variable {α δ : Type} {f : α→Fin 2→F} {y : δ→F} {n : ℕ}

open Frames
variable [Fintype δ] [DecidableEq α] {E : Type} {s:E→Finset α}
    {V:Finset α} {A:Finset E} {c : E→α→Fin 2→F} {D B:ℕ}

variable [Algebra ℂ F] [IsScalarTower ℂ RF F]
variable {S : State f y h} {X J : Finset α} {l:ℕ}

def threshold (δ:Type) [Fintype δ] (l h B:ℕ) := 48*(l*l)*fee δ h B

theorem Data.blocks (a:Data V A s D) (sys:System f y c V A s B)
    (large : 12*D ≤ V.card) (z:F) (hz:0<height z) (bz:height z≤B)
    (lim : S.size + 2*(64*D) + 6 ≤ l)
    (batch : Packing (S.active V)
      (fun W => Separated (block S.b S.g W) (threshold δ l h B)) (64*D) X J)
    (nx:X.Nonempty) (tiny:4*D*(S.active V \ X).card≤V.card) : False := by
  obtain ⟨κ,fin,u,card,g⟩ := batch.regular nx
  let H := useRows A s S c B X (S.active V \ X)
  let support (e:E) := s e ∩ X
  have sub : X⊆S.active V := batch.inside
  have sub' : H⊆A := filter_subset _ _
  have uq : Unique H support := by
    intro e he d hd i j n v w q r
    exact a.unique e (sub' he) d (sub' hd) _ _ n (mem_inter.mp v).1 (mem_inter.mp w).1
      (mem_inter.mp q).1 (mem_inter.mp r).1
  have inc : ∀ e∈H,support e⊆X := fun _ _ => inter_subset_right
  have pl : 0<l := by omega
  have cap (W:Finset α) (q:W.card≤64*D+3) :
      Fintype.card (Pack S.β S.G W) ≤ l :=
    (pack_size _ _ _ S.thin).trans (by unfold State.size at lim;omega)
  have wide (j) : Fintype.card (Pack S.β S.G (X.filter fun i => u i=j)) ≤ l :=
    cap _ (by rw [(g j).2];omega)
  have bq : B ≤ fee δ h B := by rw [fee,add_mul];omega
  have cheap : 64*D*H.card ≤ 8*X.card^2 :=
    many_groups (b:=S.b) (g:=S.g) (B:=fee δ h B) u (fun i _ => S.thin i)
      wide (fun j => (g j).1) card.le (Nat.mul_pos (by decide) a.pos)
      uq inc (K:=l) (fun e he => cap _ (((card_le_card
        (show support e ⊆ s e from inter_subset_left)).trans (a.triple _ (sub' he))).trans (by omega)))
      (fun _ he => a.pays sys S X _ he) pl pl z hz (bz.trans bq)
  have costs : 2*(2*(h+B)+B)+4*B ≤ threshold δ l h B := by
    have p := Nat.le_mul_of_pos_left (fee δ h B) (by positivity : 0<48*(l*l))
    refine le_trans ?_ p
    rw [fee,add_mul]
    omega
  apply a.conflict large tiny (sub.trans (filter_subset _ _)) nx sub' _ cheap
  intro i hi
  exact sys.busy sub i hi (fun j => (g (u i)).1.local_forbidden
    (mem_filter.mpr ⟨hi,rfl⟩) j costs)

end
end Erdos104.A1

namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
  {β γ : Type} [Fintype β] [Fintype γ] {b : β→F} {g : γ→F} {u v x : F} {h k : ℕ}

variable {α δ : Type} {f : α→Fin 2→F} {y : δ→F} {n : ℕ}

open Frames
variable [Fintype δ] [DecidableEq α] {E : Type} {s:E→Finset α}
    {V:Finset α} {A:Finset E} {c : E→α→Fin 2→F} {D B:ℕ}

variable [Algebra ℂ F] [IsScalarTower ℂ RF F]
variable {S : State f y h} {X J : Finset α} {l:ℕ}

def bonus (D:ℕ) := 4*D*(2*(64*D)+1)
def weight (D:ℕ) (V:Finset α) (S : State f y h) := S.size*V.card + bonus D*S.load V
def room (D k:ℕ) := k + 2*(64*D)+6

omit [Fintype δ] [DecidableEq α] [Algebra ℂ F] [IsScalarTower ℂ RF F] in
theorem price_reduce {T:State f y k} {U : Finset α}
    (u : V.card ≤ 4*D*U.card)
    (small : T.size ≤ S.size+2*(64*D))
    (loss : T.load V + U.card ≤ S.load V) :
    weight D V T + V.card ≤ weight D V S := by
  have x := Nat.mul_le_mul_right (2*(64*D)+1) u
  have g := Nat.mul_le_mul_left (bonus D) loss
  have z := Nat.mul_le_mul_right V.card small
  unfold weight
  unfold bonus at *
  nlinarith only [x,g,z]

theorem Data.progress (a:Data V A s D) (sys:System f y c V A s B)
    (large : 12*D ≤ V.card) (z:F) (hz:0<height z) (bz:height z≤B)
    (lim : S.size + 2*(64*D) + 6 ≤ l) :
    Finish f y V S.size (finalCost δ h B) ∨
      ∃ T:State f y (next l (threshold δ l h B) h),weight D V T + V.card ≤ weight D V S := by
  by_cases small : 4*D*(S.active V).card≤V.card
  · exact .inl (a.quiet large sys S small)
  right
  let H := threshold δ l h B
  by_cases clear : Separated S.b H
  · obtain ⟨X,J,q⟩ := pack (S.active V) (good:=fun J => Separated (block S.b S.g J) H)
      (empty_block clear) (Nat.mul_pos (by decide) a.pos : 0<64*D)
    have w : V.card ≤ 4*D*(S.active V \ X).card := by
      by_cases nx : X.Nonempty
      · exact le_of_not_ge (a.blocks sys large z hz bz lim q nx)
      rw [not_nonempty_iff_eq_empty.mp nx,sdiff_empty]
      exact le_of_not_ge small
    have v : S.active V \ X ⊆ V := sdiff_subset.trans (filter_subset _ _)
    obtain ⟨T,r,t⟩ := State.reduce (S:=S) v (show S.size + 2*(64*D) ≤ l by omega)
      q.tiny q.basis (fun _ e => (mem_filter.mp (mem_sdiff.mp e).1).2) q.blocked
    exact ⟨T,price_reduce w r t⟩
  obtain ⟨T,g,t⟩ := S.forget V (l:=l) (by omega) clear
  refine ⟨T,?_⟩
  unfold weight
  rw [←g,t,Nat.add_mul,Nat.one_mul]
  omega

end
end Erdos104.A1

namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
  {β γ : Type} [Fintype β] [Fintype γ] {b : β→F} {g : γ→F} {u v x : F} {h k : ℕ}

variable {α δ : Type} {f : α→Fin 2→F} {y : δ→F} {n : ℕ}

open Frames
variable [Fintype δ] [DecidableEq α] {E : Type} {s:E→Finset α}
    {V:Finset α} {A:Finset E} {c : E→α→Fin 2→F} {D B:ℕ}

variable [Algebra ℂ F] [IsScalarTower ℂ RF F]
variable {S : State f y h} {X J : Finset α} {l:ℕ}

def feeRate (n m:ℕ) := (n+20)*(m+1)
def stopRate (n m:ℕ) := 2*(feeRate n m+1)+4
def advance (n l m:ℕ) := next l (48*(l*l)*feeRate n m) m
def rate (n D:ℕ) : ℕ→ℕ→ℕ
  | 0,m => stopRate n m
  | r+1,m => stopRate n m + rate n D r (advance n (room D (r+1)) m)

theorem rate_end (δ:Type) [Fintype δ] (D r m B:ℕ) :
    finalCost δ (m*B) B ≤ rate (Fintype.card δ) D r m * B := by
  have w : finalCost δ (m*B) B = stopRate (Fintype.card δ) m * B := by
    unfold finalCost fee stopRate feeRate
    ring
  rw [w]
  apply Nat.mul_le_mul_right
  cases r <;> rw [rate]
  omega

theorem advance_eq (δ:Type) [Fintype δ] (l m B:ℕ) :
    next l (threshold δ l (m*B) B) (m*B) = advance (Fintype.card δ) l m * B := by
  unfold advance Erdos104.A1.next threshold feeRate fee
  ring

theorem Data.run (a:Data V A s D) (sys:System f y c V A s B)
    (large : 12*D ≤ V.card) (z:F) (hz:0<height z) (bz:height z≤B)
    (r m:ℕ) (T:State f y (m*B)) (budget:weight D V T ≤ r*V.card) :
    Finish f y V r (rate (Fintype.card δ) D r m * B) := by
  induction r generalizing m with
  | zero =>
    have small : T.size≤0 := Nat.le_of_mul_le_mul_right
      ((Nat.le_add_right _ _).trans budget) ((Nat.mul_pos (by decide : 0<12) a.pos).trans_le large)
    have step := a.progress sys large z hz bz (S:=T) (l:=room D 0) (by unfold room;omega)
    rcases step with v|⟨W,d⟩
    · exact v.mono small (rate_end _ _ _ _ _)
    have := a.pos
    omega
  | succ r ih =>
    have small : T.size≤r+1 := Nat.le_of_mul_le_mul_right
      ((Nat.le_add_right _ _).trans budget) ((Nat.mul_pos (by decide : 0<12) a.pos).trans_le large)
    have step := a.progress sys large z hz bz (S:=T) (l:=room D (r+1)) (by unfold room;omega)
    rw [advance_eq] at step
    rcases step with v|⟨W,d⟩
    · exact v.mono small (rate_end _ _ _ _ _)
    rw [Nat.succ_mul] at budget
    have f₀ := ih _ W (by omega)
    exact f₀.mono (Nat.le_succ _) (Nat.mul_le_mul_right _ (by rw [rate];omega))

end
end Erdos104.A1

namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
  {β γ : Type} [Fintype β] [Fintype γ] {b : β→F} {g : γ→F} {u v x : F} {h k : ℕ}

variable {α δ : Type} {f : α→Fin 2→F} {y : δ→F} {n : ℕ}

open Frames
variable [Fintype δ] [DecidableEq α] {E : Type} {s:E→Finset α}
    {V:Finset α} {A:Finset E} {c : E→α→Fin 2→F} {D B:ℕ}

variable [Algebra ℂ F] [IsScalarTower ℂ RF F]
variable {S : State f y h} {X J : Finset α} {l:ℕ}

def fuel (n D:ℕ) := n+2*bonus D
def labels (n D:ℕ) := fuel n D + 24*D
def coefficientCost (n D:ℕ) := rate n D (fuel n D) 1

theorem Data.compress (a:Data V A s D) (sys:System f y c V A s B)
    (z:F) (hz:0<height z) (bz:height z≤B) :
    Finish f y V (labels (Fintype.card δ) D) (coefficientCost (Fintype.card δ) D * B) := by
  by_cases big : 12*D ≤ V.card
  · let S := original f y (1*B)
    have budget : weight D V S ≤ fuel (Fintype.card δ) D * V.card := by
      unfold weight fuel
      have r : S.size = Fintype.card δ := rfl
      rw [r,add_mul]
      exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ (S.bound V)).trans_eq (by ring)) _
    exact (a.run sys big z hz bz _ _ S budget).mono (Nat.le_add_right _ _) le_rfl
  exact (Finish.bounded V y f _).mono (by unfold labels fuel;omega) le_rfl

end
end Erdos104.A1
