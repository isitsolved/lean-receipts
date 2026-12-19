import A1Many104
import Mathlib.Tactic

namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
  {β γ : Type} [Fintype β] [Fintype γ] {b : β→F} {g : γ→F} {u v x : F} {h k : ℕ}

def Form (b : β → F) (h : ℕ) (x : F) :=
  ∃ c:β→F, (∀ i,height (c i)≤h) ∧ ∑ i,b i*c i=x

theorem zero_cost : height (0:F) = 0 := sizeH_zero _
theorem unit_cost : height (1:F) = 0 := sizeH_one _

theorem neg_cost (x:F) : height (-x) ≤ height x := by
  simpa only [zero_sub,sizeH_zero,zero_add] using sizeH_sub (ffDiv F) 0 x

theorem div_cost (x y:F) : height (x/y) ≤ height x+height y := by
  by_cases e:y=0
  · rw [e,div_zero,zero_cost];omega
  exact sizeH_solve _ e (div_mul_cancel₀ _ e)

theorem sum_cost {α:Type} (s : Finset α) (f : α→F)
    (g : ∀ i∈s,height (f i)≤h) : height (∑i∈s,f i) ≤ s.card*h := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,zero_cost];omega
  | insert i t hi ih =>
    have q := ih (fun j hj => g _ (mem_insert_of_mem hj))
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm _ h]
    exact (sizeH_add _ _ _).trans (Nat.add_le_add (g _ (mem_insert_self _ _)) q)

theorem Form.mono (a : Form b h x) (r:h≤k) : Form b k x := by
  obtain ⟨c,w,e⟩ := a
  exact ⟨c,fun i => (w i).trans r,e⟩

theorem Form.zero (b:β→F) (h:ℕ) : Form b h 0 :=
  ⟨fun _ => 0,fun _ => by rw [zero_cost];omega,by simp⟩

theorem Form.self (b:β→F) (i:β) (h:ℕ) : Form b h (b i) := by
  refine ⟨fun j => if i=j then 1 else 0,?_,?_⟩
  · intro j
    dsimp only
    split <;> simp [height]
  simp

theorem Form.add (a:Form b h u) (d:Form b k v) : Form b (h+k) (u+v) := by
  obtain ⟨c,w,rfl⟩ := a
  obtain ⟨e,r,rfl⟩ := d
  exact ⟨fun i => c i + e i,fun i =>
    (sizeH_add _ _ _).trans (Nat.add_le_add (w i) (r i)),by simp [mul_add,sum_add_distrib]⟩

theorem Form.sub (a:Form b h u) (d:Form b k v) : Form b (h+k) (u-v) := by
  obtain ⟨c,w,rfl⟩ := a
  obtain ⟨e,r,rfl⟩ := d
  exact ⟨fun i => c i - e i,fun i =>
    (sizeH_sub _ _ _).trans (Nat.add_le_add (w i) (r i)),by simp [mul_sub,sum_sub_distrib]⟩

theorem Form.mul (a:Form b h u) (d:height v≤k) : Form b (h+k) (u*v) := by
  obtain ⟨c,w,rfl⟩ := a
  exact ⟨fun i => c i * v,fun i =>
    (sizeH_mul _ _ _).trans (Nat.add_le_add (w i) d),by simp [sum_mul,mul_assoc]⟩

theorem Form.sum {α:Type} {s:Finset α} {f:α→F} (q : ∀i∈s, Form b h (f i)) :
    Form b (s.card*h) (∑i∈s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact Form.zero _ _
  | insert i t hi ih =>
    have a := ih (fun j hj => q _ (mem_insert_of_mem hj))
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm _ h]
    exact (q _ (mem_insert_self _ _)).add a

theorem Form.transfer (a : Form b h x) (s : ∀i,Form g k (b i)) :
    Form g (Fintype.card β*(k+h)) x := by
  obtain ⟨c,w,rfl⟩ := a
  simpa only [card_univ] using (Form.sum (s:=univ) (f:=fun i=>b i*c i)
    (fun i _ => (s i).mul (w i)))

theorem Form.found (r : ∃ i,b i=x) : Form b h x := by
  obtain ⟨i,rfl⟩ := r
  exact Form.self b i h

theorem Form.div (a : Form b h u) (d:height v≤k) : Form b (h+k) (u/v) := by
  obtain ⟨c,w,rfl⟩ := a
  exact ⟨fun i => c i / v,fun i =>
    (div_cost _ _).trans (Nat.add_le_add (w i) d),by simp [sum_div,mul_div_assoc]⟩

theorem Form.recover {c:β→F} {j:β} (w : ∀i,height (c i)≤h)
    (r : ∑ i,b i*c i=0) (ne : c j≠0)
    (q : ∀i,i≠j → ∃ k, g k=b i) :
    Form g (Fintype.card β*h+h) (b j) := by
  have p : Form g ((univ.erase j).card*(0+h)) (∑ i∈univ.erase j,b i*c i) :=
    Form.sum (fun i hi => (Form.found (q i (mem_erase.mp hi).1)).mul (w i))
  rw [zero_add,sum_erase_eq_sub (mem_univ j),r,zero_sub] at p
  have a := p.div (neg_cost (c j) |>.trans (w j))
  rw [neg_div_neg_eq,mul_div_cancel_right₀ _ ne] at a
  exact a.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_univ _)) _)

theorem Form.others {c:β→F} {j:β} (w : ∀i,height (c i)≤h)
    (r : ∑ i,b i*c i=0) (ne : c j≠0)
    (q : ∀i,i≠j → ∃ k, g k=b i) (i) :
    Form g (Fintype.card β*h+h) (b i) := by
  by_cases e:i=j
  · subst i
    exact Form.recover w r ne q
  exact Form.found (q i e)

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
  {β γ : Type} [Fintype β] [Fintype γ] {b : β→F} {g : γ→F} {h : ℕ}

theorem minus_one (j:β) :
    Fintype.card {i:β // i ≠ j}+1=Fintype.card β := by
  have e : Fintype.card {i:β // i ≠ j}=Fintype.card β - 1 := Set.card_ne_eq j
  have w := Fintype.card_pos_iff.mpr (show Nonempty β from ⟨j⟩)
  omega

theorem erase_one (bad:¬Separated b h) :
    ∃ j:β, ∀ i, Form (fun a:{i:β // i≠j}=>b a.val) (Fintype.card β*h+h) (b i) := by
  unfold Separated at bad
  push Not at bad
  obtain ⟨c,w,r,n⟩:=bad
  have t : ∃j,c j≠0 := by
    by_contra! z
    exact n (funext z)
  obtain ⟨j,nj⟩:=t
  exact ⟨j,Form.others w r nj (fun i e=>⟨⟨i,e⟩,rfl⟩)⟩

/-- If the old subfamily is separated, every nontrivial short relation
has a nonzero coefficient outside that subfamily. -/
theorem extension_pivot (p:β→γ) (inj:Function.Injective p)
    (fits:∀i,b i=g (p i)) (sep:Separated b h) (bad:¬Separated g h) :
    ∃ c:γ→F,(∀ i,height (c i)≤h) ∧ (∑i,g i*c i=0) ∧
      ∃ j,j∉Set.range p ∧ c j≠0 := by
  unfold Separated at bad
  push Not at bad
  obtain ⟨c,w,r,n⟩:=bad
  refine ⟨c,w,r,?_⟩
  by_contra! z
  have q : (∑i,b i*c (p i))=0 := by
    exact (Fintype.sum_of_injective p inj (fun i=>b i*c (p i)) (fun j=>g j*c j)
      (fun j hj=>by rw [z j hj,mul_zero]) (fun i=>by rw [fits])).trans r
  have a:=sep (c ∘ p) (fun i=>w _) q
  apply n
  apply funext
  intro i
  by_cases e:i∈Set.range p
  · obtain ⟨j,rfl⟩:=e
    exact congrFun a j
  exact z i e

variable {α:Type} {G:α→Type} [∀ i,Fintype (G i)] {a:(i:α)→G i→F} {S:Finset α}

theorem pack_size (β:Type) [Fintype β] (G:α→Type) [∀ i,Fintype (G i)] (S:Finset α)
    (t:∀ i,Fintype.card (G i)≤2) :
    Fintype.card (Pack β G S) ≤ Fintype.card β + 2*S.card := by
  unfold Pack
  rw [Fintype.card_sum,Fintype.card_sigma]
  refine Nat.add_le_add_left ?_ _
  have d:=sum_le_sum (s:=univ) (fun i:S=>fun _=>t i.val)
  rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,Nat.mul_comm] at d
  exact d

theorem empty_block (q:Separated b h) : Separated (block b a ∅) h := by
  by_contra bad
  obtain ⟨_,_,_,x,n,_⟩:=extension_pivot Sum.inl Sum.inl_injective (fun _=>rfl) q bad
  rcases x with j|⟨⟨i,e⟩,_⟩
  · exact n ⟨j,rfl⟩
  exact notMem_empty i e

variable [DecidableEq α] {i:α}

theorem no_block (q:Separated (block b a S) h) (bad:¬Separated (block b a (insert i S)) h) :
    ∃ j:G i, ∀ k, Form (Sum.elim (block b a S) (fun z:{l:G i // l≠j}=>a i z.val))
        (Fintype.card (Pack β G (insert i S))*h+h) (a i k) := by
  let p : Pack β G S → Pack β G (insert i S) := Sum.elim Sum.inl
    (fun x=>.inr ⟨⟨x.1.val,mem_insert_of_mem x.1.property⟩,x.2⟩)
  have inj:Function.Injective p := by
    rintro (x|⟨⟨u,hu⟩,j⟩) (y|⟨⟨v,hv⟩,k⟩) e
    · exact congrArg Sum.inl (Sum.inl.inj e)
    · cases e
    · cases e
    · have t:=Sum.inr.inj e
      have eq:u=v:=congrArg (fun z:((j:↥(insert i S : Finset α)) × G j.val) => z.1.val) t
      subst v
      have h₀:j=k:=eq_of_heq (Sigma.mk.inj t).2
      subst k
      rfl
  have fixed (z:Pack β G S) : block b a S z=block b a (insert i S) (p z) := by
    cases z <;> rfl
  obtain ⟨c,w,r,m,n,ne⟩:=extension_pivot p inj fixed q bad
  rcases m with x|⟨⟨u,hu⟩,j⟩
  · exact False.elim (n ⟨.inl x,rfl⟩)
  have ui:u=i:=(mem_insert.mp hu).resolve_right (fun h=>n ⟨.inr ⟨⟨u,h⟩,j⟩,rfl⟩)
  subst u
  refine ⟨j,fun k=>Form.others w r ne ?_ (.inr ⟨⟨i,mem_insert_self _ _⟩,k⟩)⟩
  rintro (x|⟨⟨v,hv⟩,l⟩) z
  · exact ⟨.inl (.inl x),rfl⟩
  rcases mem_insert.mp hv with e|e
  · subst v
    exact ⟨.inr ⟨l,fun a=>z (by subst l;rfl)⟩,rfl⟩
  exact ⟨.inl (.inr ⟨⟨v,e⟩,l⟩),rfl⟩

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
  {β γ : Type} [Fintype β] [Fintype γ] {b : β→F} {g : γ→F} {u v x : F} {h k : ℕ}

variable {α δ : Type} {f : α→Fin 2→F} {y : δ→F} {n : ℕ}

structure State (f : α→Fin 2→F) (y : δ→F) (h : ℕ) where
  β : Type
  [fib : Fintype β]
  b : β→F
  G : α→Type
  [fig : ∀ i,Fintype (G i)]
  g : (i:α)→G i→F
  thin : ∀ i,Fintype.card (G i)≤2
  origin : ∀ i j,∃ k,f i k=g i j
  retained : ∀ j,Form b h (y j)
  expand : ∀ i k,Form (Sum.elim b (g i)) h (f i k)

attribute [instance] State.fib State.fig

variable {S : State f y h} {V : Finset α}

def original [Fintype δ] (f : α→Fin 2→F) (y : δ→F) (h : ℕ) : State f y h where
  β := δ
  b := y
  G _ := Fin 2
  g := f
  thin _ := by simp
  origin _ j := ⟨j,rfl⟩
  retained j := Form.self _ j _
  expand i k := Form.found ⟨.inr k,rfl⟩

def State.size (S : State f y h) := Fintype.card S.β
def State.load (S : State f y h) (V : Finset α) := ∑ i∈V,Fintype.card (S.G i)
def State.active (S : State f y h) (V : Finset α) := V.filter fun i => 0<Fintype.card (S.G i)

theorem State.bound (S : State f y h) (V : Finset α) : S.load V ≤ 2*V.card := by
  have q := sum_le_sum (s:=V) (fun i _ => S.thin i)
  unfold State.load
  rw [sum_const,smul_eq_mul,Nat.mul_comm V.card 2] at q
  exact q

theorem Form.left (a : Form b h x) (g : γ→F) : Form (Sum.elim b g) h x := by
  obtain ⟨c,u,rfl⟩ := a
  refine ⟨Sum.elim c (fun _ => 0),?_,?_⟩
  · rintro (i|i)
    · exact u _
    · change height (0:F)≤h;rw [zero_cost];omega
  rw [Fintype.sum_sum_type]
  simp

theorem Form.clear {g : γ→F} (q : Fintype.card γ=0)
    (w : Form (Sum.elim b g) h x) : Form b h x := by
  obtain ⟨c,u,r⟩ := w
  let : IsEmpty γ := Fintype.card_eq_zero_iff.mp q
  rw [Fintype.sum_sum_type,Fintype.sum_empty (ι:=γ),add_zero] at r
  exact ⟨fun j => c (.inl j),fun _ => u _,r⟩

theorem State.easy (S:State f y h) (hi : Fintype.card (S.G i)=0) (j) :
    Form S.b h (f i j) := Form.clear hi (S.expand i j)

theorem State.transform {C : Type} [Fintype C] {b' : C→F} {R : α→Type} [∀ i,Fintype (R i)]
    {g' : (i:α)→R i→F} (w : ∀ j,Form b' k (S.b j))
    (e : ∀ i j,Form (Sum.elim b' (g' i)) k (S.g i j))
    (t : (S.size+2)*(k+h) ≤ n) :
    (∀ j,Form b' n (y j)) ∧ (∀ i j,Form (Sum.elim b' (g' i)) n (f i j)) := by
  refine ⟨fun j => ((S.retained j).transfer w).mono
    ((Nat.mul_le_mul_right _ (show S.size≤S.size+2 by omega)).trans t),?_⟩
  intro i j
  apply ((S.expand i j).transfer (g:=Sum.elim b' (g' i)) (k:=k) ?_).mono
  · rw [Fintype.card_sum]
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_left (S.thin i) S.size)).trans t
  rintro (a|a)
  · exact (w a).left _
  exact e i a

def next (l H h : ℕ) := (l+2)*((l*H+H)+h)

theorem State.forget (S:State f y h) (V:Finset α) {l H:ℕ}
    (nS : S.size≤l) (bad : ¬Separated S.b H) :
    ∃ T:State f y (next l H h), T.size+1=S.size ∧ T.load V=S.load V := by
  obtain ⟨j,e⟩ := erase_one bad
  let c := fun v:{i:S.β// i≠j} => S.b v.val
  have p (i) : Form c (l*H+H) (S.b i) := (e i).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right H nS) _)
  have r (i k) : Form (Sum.elim c (S.g i)) (l*H+H) (S.g i k) := Form.found ⟨.inr k,rfl⟩
  obtain ⟨a,b⟩ := S.transform (g':=S.g) p r
    (n:=next l H h) (Nat.mul_le_mul_right _ (Nat.add_le_add_right nS _))
  exact ⟨⟨_,c,_,S.g,S.thin,S.origin,a,b⟩,minus_one j,rfl⟩

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
  {β γ : Type} [Fintype β] [Fintype γ] {b : β→F} {g : γ→F} {u v x : F} {h k : ℕ}

variable {α δ : Type} {f : α→Fin 2→F} {y : δ→F} {n : ℕ}

structure LocalState (S : State f y h) (b : β→F) (i:α) (k:ℕ) where
  R : Type
  [fr : Fintype R]
  g : R → F
  origin : ∀ j,∃ z,f i z=g j
  direct : ∀ j,Form (Sum.elim b g) k (S.g i j)

attribute [instance] LocalState.fr

variable [DecidableEq α] {S : State f y h} {V U J : Finset α} {l H t : ℕ}

theorem State.trim
    (sf : S.size+2*t≤l) (tiny : J.card<t)
    (sep : Separated (block S.b S.g J) H)
    (pos : ∀ i∈U,0<Fintype.card (S.G i))
    (bad : ∀ i∈U, i∉J → ¬Separated (block S.b S.g (insert i J)) H) (i:α) :
    ∃ T:LocalState S (block S.b S.g J) i (l*H+H),
      Fintype.card T.R + (if i∈U then 1 else 0) ≤ Fintype.card (S.G i) := by
  by_cases e : i∈U
  · rw [if_pos e]
    by_cases g : i∈J
    · refine ⟨⟨Empty,Empty.elim,fun j => j.elim,?_⟩,?_⟩
      · intro j
        exact Form.found ⟨.inl (.inr ⟨⟨i,g⟩,j⟩),rfl⟩
      · simp;exact pos i e
    obtain ⟨j,w⟩ := no_block sep (bad i e g)
    have z : Fintype.card (Pack S.β S.G (insert i J)) ≤ l := by
      refine (pack_size _ _ _ S.thin).trans ?_
      rw [card_insert_of_notMem g]
      unfold State.size at sf
      omega
    refine ⟨⟨{k:S.G i // k≠j},fun k => S.g i k.val,fun k => S.origin i k.val,?_⟩,?_⟩
    · exact fun m => (w m).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ z) _)
    · exact (minus_one j).le
  rw [if_neg e]
  exact ⟨⟨S.G i,S.g i,S.origin i,fun j => Form.found ⟨.inr j,rfl⟩⟩,le_rfl⟩

theorem State.reduce (sub : U ⊆ V)
    (sf : S.size+2*t≤l) (tiny : J.card<t)
    (sep : Separated (block S.b S.g J) H)
    (pos : ∀ i∈U,0<Fintype.card (S.G i))
    (bad : ∀ i∈U, i∉J → ¬Separated (block S.b S.g (insert i J)) H) :
    ∃ T:State f y (next l H h), T.size ≤ S.size+2*t ∧ T.load V + U.card ≤ S.load V := by
  choose w q using S.trim sf tiny sep pos bad
  let R := fun i => (w i).R
  let g := fun i => (w i).g
  let b' := block S.b S.g J
  have thin (i) : Fintype.card (R i) ≤ 2 := by
    change Fintype.card (w i).R ≤ _
    have := q i
    have := S.thin i
    omega
  have t' : (S.size+2)*(l*H+H+h) ≤ next l H h :=
    Nat.mul_le_mul_right _ (by omega : S.size+2 ≤ l+2)
  obtain ⟨a,c⟩ := S.transform (g':=g) (R:=R) (b':=b')
    (fun j => Form.found ⟨.inl j,rfl⟩) (fun i => (w i).direct) t'
  refine ⟨⟨_,b',R,g,thin,fun i => (w i).origin,a,c⟩,?_,?_⟩
  · exact (pack_size _ _ J S.thin).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 tiny.le) _)
  have eq := sum_le_sum (s:=V) (fun i _ => q i)
  rw [sum_add_distrib,←sum_filter,show V.filter (fun x => x∈U) = U from
    by ext i;simp only [mem_filter,and_iff_right_iff_imp];exact fun r => sub r,sum_const,
    smul_eq_mul,mul_one] at eq
  exact eq

end
end Erdos104.A1


namespace Erdos104.A1
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {X U : Finset α} {t : ℕ} {good : Finset α → Prop}

structure Packing (U : Finset α) (good : Finset α → Prop) (t : ℕ) (X J : Finset α) : Prop where
  inside : X ⊆ U
  regular : X.Nonempty → ∃ (β : Type) (_ : Fintype β) (f : α → β),
    t * Fintype.card β = X.card ∧ ∀ j:β,
      good (X.filter fun i => f i=j) ∧ (X.filter fun i => f i=j).card=t
  extra : J ⊆ U \ X
  tiny : J.card < t
  basis : good J
  blocked : ∀ v∈U \ X, v∉J → ¬good (insert v J)

theorem pack (U : Finset α) (empty : good ∅) (pos : 0<t) :
    ∃ X J, Packing U good t X J := by
  let L := U.powerset.powerset.filter (fun q : Finset (Finset α) =>
    (q:Set (Finset α)).PairwiseDisjoint id ∧ ∀ s∈q,good s ∧ s.card=t)
  obtain ⟨q,r,a⟩ := exists_max_image L Finset.card
    ⟨∅,by simp [L]⟩
  obtain ⟨u,m,v⟩ := mem_filter.mp r
  let X := q.biUnion id
  have sub : X ⊆ U := by
    intro i hi
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp hi
    exact mem_powerset.mp (mem_powerset.mp u hs) h
  let G := (U \ X).powerset.filter (fun s => good s ∧ s.card≤t)
  obtain ⟨J,e,b⟩ := exists_max_image G Finset.card ⟨∅,by simp [G,empty]⟩
  obtain ⟨o,k,h⟩ := mem_filter.mp e
  have inside := mem_powerset.mp o
  have small : J.card<t := by
    by_contra! w
    have eq : J.card=t := Nat.le_antisymm h w
    have n : J∉q := by
      intro j
      obtain ⟨i,hi⟩ := card_pos.mp (eq.symm ▸ pos : 0<J.card)
      exact (mem_sdiff.mp (inside hi)).2 (mem_biUnion.mpr ⟨J,j,hi⟩)
    have ds : ∀ s∈(q:Set (Finset α)), Disjoint (id J) (id s) := by
      intro s hs
      exact disjoint_left.mpr fun _ hi hj =>
        (mem_sdiff.mp (inside hi)).2 (mem_biUnion.mpr ⟨s,hs,hj⟩)
    have join : insert J q ∈ L := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset
        (mem_powerset.mpr (inside.trans sdiff_subset)) (mem_powerset.mp u)),?_,?_⟩
      · rw [coe_insert]
        exact m.insert_of_notMem n ds
      intro s hs
      rcases mem_insert.mp hs with rfl|e'
      · exact ⟨k,eq⟩
      exact v s e'
    have q₀ := a _ join
    rw [card_insert_of_notMem n] at q₀
    omega
  refine ⟨X,J,sub,?_,inside,small,k,?_⟩
  · rintro ⟨i,hi⟩
    choose l hl using fun z:X => (show ∃s:q,z.val∈ s.val by
      obtain ⟨s,hs,hz⟩ := mem_biUnion.mp z.property
      exact ⟨⟨s,hs⟩,hz⟩)
    let f (y:α) : q := if e:y∈X then l ⟨y,e⟩ else l ⟨i,hi⟩
    refine ⟨↥q,inferInstance,f,?_,?_⟩
    · rw [Fintype.card_coe]
      unfold X
      rw [card_biUnion m]
      simp only [id_eq]
      rw [sum_congr rfl (fun s hs => (v s hs).2),sum_const,smul_eq_mul,Nat.mul_comm]
    intro j
    suffices k : ∀ s:Finset α, (∀ y,y∈s ↔ y∈X ∧ f y=j) → good s ∧ s.card=t by
      exact k _ (fun _ => @mem_filter _ _ (fun _ => Classical.propDecidable _) _ _)
    intro s hs
    have eq : s = j.val := by
      ext y
      rw [hs]
      have u (e:y∈X) : y∈(f y).val := by
        rw [show f y=l ⟨y,e⟩ by simp [f,e]]
        exact hl ⟨_,e⟩
      refine ⟨fun z => z.2 ▸ u z.1,fun z => ?_⟩
      have t₀ : y∈X := mem_biUnion.mpr ⟨j.val,j.property,z⟩
      refine ⟨t₀,Subtype.ext ?_⟩
      by_contra n
      exact disjoint_left.mp (m (f y).property j.property n) (u t₀) z
    rw [eq]
    exact v _ j.property
  intro i hi ni e'
  have j' : insert i J ∈ G := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi inside),e',?_⟩
    rw [card_insert_of_notMem ni];omega
  have z := b _ j'
  rw [card_insert_of_notMem ni] at z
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

def row (f:α→Fin 2→F) (c:E→α→Fin 2→F) (e:E) (i:α) := f i 0*c e i 0 + f i 1*c e i 1
def starAt (A:Finset E) (s:E→Finset α) (i:α) := A.filter fun e => i∈s e

structure Data (V : Finset α) (A : Finset E) (s:E→Finset α) (D:ℕ) : Prop where
  pos : 0<D
  inc : ∀ e∈A,s e ⊆ V
  triple : ∀ e∈A,(s e).card≤3
  unique : Unique A s
  full : ∀ i∈V,V.card ≤ D * (starAt A s i).card

structure System (f:α→Fin 2→F) (y:δ→F) (c:E→α→Fin 2→F)
    (V : Finset α) (A:Finset E) (s:E→Finset α) (B:ℕ) : Prop where
  low : ∀ e∈A,∀ i∈s e,∀ j,height (c e i j) ≤ B
  eqn : ∀ e∈A,Form y B (∑ i∈s e,row f c e i)
  spread : ∀ i∈V, ∀ U⊆starAt A s i, 3 ≤ U.card →
    ∃ e∈U,∃ r∈U,c e i 0*c r i 1-c e i 1*c r i 0 ≠ 0

omit [DecidableEq α] in
theorem row_cost {e:E} {i:α} (r:∀ j,Form b h (f i j))
    (m:∀ j,height (c e i j)≤B) : Form b (2*(h+B)) (row f c e i) := by
  rw [two_mul]
  exact ((r 0).mul (m 0)).add ((r 1).mul (m 1))

theorem System.fix (sys : System f y c V A s B) {i:α} (hi:i∈V)
    {U:Finset E} (sub:U⊆starAt A s i) (large:3≤U.card)
    (m : ∀ e∈U, Form b h (row f c e i)) (j:Fin 2) :
    Form b (2*(h+B)+4*B) (f i j) := by
  obtain ⟨e,he,r,hr,d⟩ := sys.spread i hi U sub large
  have u := mem_filter.mp (sub he)
  have v := mem_filter.mp (sub hr)
  have a := sys.low e u.1 i u.2
  have g := sys.low r v.1 i v.2
  have d₀ : height (c e i 0*c r i 1-c e i 1*c r i 0) ≤ 4*B := by
    have q := (sizeH_mul (ffDiv F) _ _).trans (Nat.add_le_add (a 0) (g 1))
    have t := (sizeH_mul (ffDiv F) _ _).trans (Nat.add_le_add (a 1) (g 0))
    exact ((sizeH_sub (ffDiv F) _ _).trans (Nat.add_le_add q t)).trans (by omega)
  rw [two_mul]
  fin_cases j
  · have w := (((m _ he).mul (g 1)).sub ((m _ hr).mul (a 1))).div d₀
    convert w using 1
    change f i 0 = _
    apply (eq_div_iff d).mpr
    unfold row
    ring
  · have w := (((m _ hr).mul (a 0)).sub ((m _ he).mul (g 0))).div d₀
    convert w using 1
    change f i 1 = _
    apply (eq_div_iff d).mpr
    unfold row
    ring

end
end Erdos104.A1


namespace Erdos104.A1
open Finset Frames
open scoped Classical

variable {α E : Type} [DecidableEq α] {s : E→Finset α}
  {V X U : Finset α} {A H : Finset E} {D:ℕ}

noncomputable def only (A:Finset E) (s:E→Finset α) (U:Finset α) (i:α) :=
  (starAt A s i).filter (fun e=>∀j∈s e,j∈U→j=i)

theorem Data.many (a:Data V A s D) (large:12*D≤V.card)
    (tiny:4*D*U.card≤V.card) {i:α} (hi:i∈V) :
    3≤(only A s U i).card ∧ 3*V.card≤4*D*(only A s U i).card := by
  let M:=(starAt A s i).filter (fun e=>¬∀j∈s e,j∈U→j=i)
  have u : (only A s U i).card+M.card=(starAt A s i).card :=
    card_filter_add_card_filter_not _
  have t:M.card≤U.card := by
    have bad (e:E) (he:e∈M) : ∃ j∈s e,j∈U ∧ j≠i := by
      have z:=(mem_filter.mp he).2
      push Not at z
      exact z
    choose j hj using bad
    let y (e:E) := if h:e∈M then j e h else i
    have get (e:E) (he:e∈M) : y e∈s e ∧ y e∈U ∧ y e≠i := by
      rw [show y e=j e he by simp [y,he]]
      exact hj e he
    apply card_le_card_of_injOn y
    · exact fun e he => (get e he).2.1
    intro e he f hf eq
    change e∈M at he
    change f∈M at hf
    have we:=mem_filter.mp (mem_filter.mp he).1
    have wf:=mem_filter.mp (mem_filter.mp hf).1
    exact a.unique e we.1 f wf.1 _ _ (get e he).2.2 (get e he).1 we.2
      (eq.symm ▸ (get f hf).1) wf.2
  have w := (a.full i hi).trans (Nat.mul_le_mul_left D
    (show (starAt A s i).card ≤ (only A s U i).card+U.card by omega))
  rw [Nat.mul_add] at w
  rw [Nat.mul_assoc] at tiny
  have v:3*V.card≤4*D*(only A s U i).card:=by rw [Nat.mul_assoc];omega
  refine ⟨?_,v⟩
  by_contra! z
  have s₀:=Nat.mul_le_mul_left (4*D) (show (only A s U i).card≤2 by omega)
  have p:=a.pos
  omega

theorem Data.conflict (a:Data V A s D) (large:12*D≤V.card)
    (tiny:4*D*U.card≤V.card) (sub:X⊆V) (nx:X.Nonempty)
    (live:H⊆A)
    (busy:∀i∈X,(only A s U i).card≤(starAt H s i).card+2)
    (cheap:64*D*H.card≤8*X.card^2) : False := by
  have high (i:α) (hi:i∈X) : V.card ≤ 2*D*(starAt H s i).card := by
    have r:=(a.many large tiny (sub hi)).2.trans (Nat.mul_le_mul_left (4*D) (busy i hi))
    rw [Nat.mul_add,Nat.mul_assoc 4 D] at r
    rw [Nat.mul_assoc]
    omega
  have low : (∑i∈X,(starAt H s i).card)≤3*H.card := by
    calc
      _ = ∑i∈X,∑e∈H,if i∈s e then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro i _
        unfold starAt
        rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
      _ = ∑e∈H,∑i∈X,if i∈s e then (1:ℕ) else 0 := sum_comm
      _ ≤ ∑_∈H,3 := by
        apply sum_le_sum
        intro e he
        rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
        exact (card_le_card (show X.filter (fun i=>i∈s e) ⊆ s e from
          fun _ h=>(mem_filter.mp h).2)).trans (a.triple e (live he))
      _ = 3*H.card := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
  have r := sum_le_sum high
  rw [sum_const,smul_eq_mul,←mul_sum] at r
  have u : X.card^2≤6*D*H.card := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left X.card (card_le_card sub)).trans
      (r.trans ((Nat.mul_le_mul_left (2*D) low).trans_eq (by ring)))
  rw [Nat.mul_assoc] at u cheap
  have z : 0<X.card^2:=pow_pos (card_pos.mpr nx) _
  omega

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

variable {S : State f y h}

def fee (δ:Type) [Fintype δ] (h B:ℕ) := (Fintype.card δ + 20) * (h+B)
def finalCost (δ:Type) [Fintype δ] (h B:ℕ) := 2*(fee δ h B + B)+4*B

structure Finish (f:α→Fin 2→F) (y:δ→F) (V:Finset α) (r n:ℕ) : Prop where
  lift : ∃ (β:Type) (_:Fintype β) (b:β→F),
    Fintype.card β ≤ r ∧ (∀ j,Form b n (y j)) ∧ (∀ i∈V,∀ j,Form b n (f i j))

omit [Fintype δ] [DecidableEq α] in
theorem Finish.mono {r:ℕ} (a:Finish f y V r h) (l:r≤k) (w:h≤n) :
    Finish f y V k n := by
  obtain ⟨β,g,b,r,y,x⟩ := a.lift
  exact ⟨β,g,b,r.trans l,fun j => (y j).mono w,fun i hi j => (x i hi j).mono w⟩

omit [DecidableEq α] in
theorem Finish.bounded (V:Finset α) (y:δ→F) (f:α→Fin 2→F) (h:ℕ) :
    Finish f y V (Fintype.card δ+2*V.card) h := by
  let g := fun i:α => f i
  refine ⟨Pack δ (fun _ => Fin 2) V, inferInstance,
    block (G:=fun _ => Fin 2) y g V,pack_size _ _ V (by simp),?_,?_⟩
  · exact fun j => Form.found ⟨.inl j,rfl⟩
  exact fun i hi j => Form.found ⟨.inr ⟨⟨_,hi⟩,j⟩,rfl⟩

theorem System.charged (sys:System f y c V A s B) (S:State f y h) (e) (he:e∈A) :
    Form S.b (Fintype.card δ*(h+B)) (∑ i∈s e,row f c e i) :=
  (sys.eqn e he).transfer S.retained

omit [Fintype δ] [DecidableEq α] in
theorem State.cold (S:State f y h) (hi : i∈V) (e:i∉S.active V) (j):
    Form S.b h (f i j) := by
  have q : Fintype.card (S.G i)=0 :=
    Nat.eq_zero_of_not_pos (fun r => e (mem_filter.mpr ⟨hi,r⟩))
  exact S.easy q j

theorem Data.quiet (a : Data V A s D) (large : 12*D≤V.card)
    (sys:System f y c V A s B) (S:State f y h)
    (tiny : 4*D*(S.active V).card≤V.card) : Finish f y V S.size (finalCost δ h B) := by
  refine ⟨S.β,S.fib,S.b,le_rfl,?_,?_⟩
  · intro j
    apply (S.retained j).mono
    unfold finalCost fee
    rw [add_mul]
    omega
  intro i hi j
  apply sys.fix hi (U:=only A s (S.active V) i) (filter_subset _ _)
    (a.many large tiny hi).1 _ j
  intro e he
  obtain ⟨k,cold⟩ := mem_filter.mp he
  obtain ⟨e₀,k₀⟩ := mem_filter.mp k
  have r : Form S.b (((s e).erase i).card * (2*(h+B)))
      (∑ z∈(s e).erase i,row f c e z) := by
    refine Form.sum (h:=2*(h+B)) ?_
    intro z hz
    obtain ⟨n,t⟩ := mem_erase.mp hz
    have g := S.cold (a.inc _ e₀ t) (fun u => n (cold z t u))
    exact row_cost g (sys.low _ e₀ z t)
  have m := (sys.charged S e e₀).sub r
  rw [sum_erase_eq_sub k₀,sub_sub_cancel] at m
  apply m.mono
  have q := Nat.mul_le_mul_right (2*(h+B))
    ((card_le_card (erase_subset i (s e))).trans (a.triple e e₀))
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

variable {α:Type} {G:α→Type} [∀ i,Fintype (G i)] {a:(i:α)→G i→F} {S:Finset α}

theorem Separated.local_forbidden (sep:Separated (block b a S) h) {i:α} (hi:i∈S)
    (j:G i) (small:k≤h) : ¬ Form b k (a i j) := by
  rintro ⟨c,w,r⟩
  let x : (l:S) × G l.val := ⟨⟨i,hi⟩,j⟩
  let d : Pack β G S → F := Sum.elim c (fun t => if x=t then -1 else 0)
  have z : d=0 := by
    apply sep
    · rintro (t|t)
      · exact (w t).trans small
      change height (if x=t then (-1:F) else 0) ≤ h
      split
      · exact (neg_cost _).trans (by rw [unit_cost];omega)
      rw [zero_cost];omega
    rw [Fintype.sum_sum_type]
    change ∑ t,b t*c t + ∑ t,block b a S (.inr t)*(if x=t then -1 else 0) = 0
    simp only [r,mul_ite,mul_neg,mul_one,mul_zero,Fintype.sum_ite_eq]
    exact add_neg_cancel _
  exact neg_ne_zero.mpr one_ne_zero (by
    have t := congrFun z (.inr x)
    simpa only [d,Sum.elim_inr,ite_true,Pi.zero_apply] using t)

theorem Limited.of_forms {f:α→F} {m:ℕ}
    (u : ∀ i∈S,Form (Sum.elim b (a i)) h (f i))
    (w : Form b k (∑ i∈S,f i)) (v : ∃ i∈S,¬Form b h (f i))
    (small : S.card*h + k ≤ m) (low : h≤m) :
    Limited b a m S := by
  choose c r q using fun i:S => u i.val i.property
  obtain ⟨d,l,eq⟩ := w
  let t (j:β) := (∑ i:S,c i (.inl j))-d j
  let y : Pack β G S → F := Sum.elim t (fun x => c x.1 (.inr x.2))
  refine ⟨y,?_,?_,?_⟩
  · rintro (j|z)
    · have a₀ := sum_cost univ (fun i:S => c i (.inl j)) (h:=h) (fun i _ => r i _)
      rw [card_univ,Fintype.card_coe] at a₀
      exact ((sizeH_sub _ _ _).trans (Nat.add_le_add a₀ (l j))).trans small
    · exact (r _ _).trans low
  · rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    change (∑ j,b j*((∑ i:S,c i (.inl j))-d j)) +
      (∑ i:S,∑ j,a i.val j*c i (.inr j)) = 0
    simp only [mul_sub,mul_sum,sum_sub_distrib,eq]
    rw [sum_comm,sub_add_eq_add_sub,←sum_add_distrib,←sum_coe_sort S f]
    apply sub_eq_zero.mpr
    apply sum_congr rfl
    intro i _
    have g := q i
    rw [Fintype.sum_sum_type] at g
    exact g
  obtain ⟨i,hi,bad⟩ := v
  let z:S := ⟨i,hi⟩
  by_contra! e
  apply bad
  refine ⟨fun j => c z (.inl j),fun j => r z _,?_⟩
  have h₀ := q z
  have g (j) : c z (.inr j)=0 := e z j
  rw [Fintype.sum_sum_type] at h₀
  simp only [g,mul_zero,sum_const_zero,add_zero] at h₀
  exact h₀

end
end Erdos104.A1
