import CapGridPoly101
namespace CapGridCount101
open Filter Classical
noncomputable section

open Finset CapGridPoly101 CapImplicit101
variable {α β ι : Type} {m n d : ℕ} {S : Finset α} {T : Finset β}
def group (S:Finset α) (k:α→β) (a:β) := S.filter fun x => k x=a

@[simp] theorem in_group {k:α→β} {a:β} {x:α} : x∈group S k a ↔ x∈S ∧ k x=a :=
  Finset.mem_filter

theorem size (k:α→β) (hk:∀x∈S,k x∈T) (h:∀y∈T,(group S k y).card≤m) :
    S.card≤m*T.card :=
  card_le_mul_card_image_of_maps_to hk m h

theorem compare {p:α→Prop} [DecidablePred p] (A B:Finset α)
    (h:∀x∈S,p x → x∈A ∨ x∈B) : (S.filter p).card≤A.card+B.card := by
  apply (card_le_card _).trans (card_union_le A B)
  intro x hx
  exact mem_union.mpr (h x (mem_filter.mp hx).1 (mem_filter.mp hx).2)

structure Axis where
  s : Finset ℕ
  l : ℕ→ℝ
  r : ℕ→ℝ
  valid : ∀i∈s,l i≤r i
  separate : ∀i∈s,∀j∈s,∀x:ℝ,x∈Set.Icc (l i) (r i) → x∈Set.Icc (l j) (r j) → i=j

def box (A:Axis) (i:ℕ) := Set.Icc (A.l i) (A.r i)

def hits (A B:Axis) (f:Poly) :=
  (A.s ×ˢ B.s).filter fun p => ∃x∈box A p.1,∃y∈box B p.2,ev f x y=0

theorem cover (A:Axis) (S:Finset ι) (i:ι→ℕ) (h:∀a∈S,i a∈A.s)
    (sep:Set.InjOn i S) {R:Finset ℝ}
    (w:∀a∈S,∃x∈R,x∈box A (i a)) : S.card≤R.card := by
  have aux (a:ι) : ∃x:ℝ,a∈S → x∈R ∧ x∈box A (i a) := by
    by_cases ha:a∈S
    · obtain ⟨x,hx,hb⟩ := w a ha
      exact ⟨x,fun _ => ⟨hx,hb⟩⟩
    exact ⟨0,fun e => (ha e).elim⟩
  choose f hf using aux
  refine card_le_card_of_injOn f (fun a ha => (hf a ha).1) ?_
  intro a ha b hb e
  exact sep ha hb (A.separate _ (h a ha) _ (h b hb) (f b) (e ▸ (hf a ha).2) (hf b hb).2)

theorem border (A B:Axis) {D M:ℕ} (ha:A.s.card≤M) (hb:B.s.card≤M) (u:ℕ→ℝ)
    (hu:∀i∈A.s,u i∈box A i) (H:ℝ→ℝ→ℝ)
    (hv:∀x,Slice (H x) D) (hh:∀y,Slice (fun x => H x y) D)
    (nz:∃x y,H x y≠0) (S:Finset ι) (i j:ι→ℕ)
    (hi:∀a∈S,i a∈A.s) (hj:∀a∈S,j a∈B.s)
    (sep:Set.InjOn (fun a => (i a,j a)) S)
    (hit:∀a∈S,∃y∈box B (j a), H (u (i a)) y=0) : S.card≤2*D*M := by
  obtain ⟨x,y,hxy⟩ := nz
  obtain ⟨R,hR,root⟩ := zeroes (hh y) ⟨x,hxy⟩
  let F := A.s.filter fun a => H (u a) y=0
  have few : F.card≤D := by
    apply le_trans _ hR
    apply cover A F id (fun _ ha => (mem_filter.mp ha).1) (Set.injOn_id _)
    intro a h
    exact ⟨u a,root _ (mem_filter.mp h).2,hu _ (mem_filter.mp h).1⟩
  let U := S.filter fun a => H (u (i a)) y=0
  let V := S.filter fun a => ¬H (u (i a)) y=0
  have small : U.card≤D*M := by
    apply le_trans _ (Nat.mul_le_mul few hb)
    rw [←card_product]
    apply card_le_card_of_injOn (fun a => (i a,j a)) _ (sep.mono (filter_subset _ _))
    intro a h
    obtain ⟨ma,eq⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hi a ma,eq⟩,hj a ma⟩
  have other : V.card≤D*M := by
    apply le_trans _ (Nat.mul_le_mul_left _ ha)
    apply size i (fun a h => hi a (mem_filter.mp h).1)
    intro k _
    let W := group V i k
    by_cases hn : W.Nonempty
    · obtain ⟨a,ma⟩ := hn
      have e := in_group.mp ma
      have non : H (u k) y≠0 := e.2 ▸ (mem_filter.mp e.1).2
      obtain ⟨R',h',root'⟩ := zeroes (hv (u k)) ⟨y,non⟩
      have mem (b) (hm:b∈W) : b∈S := (mem_filter.mp (in_group.mp hm).1).1
      apply le_trans _ h'
      apply cover B W j (fun b hw => hj b (mem b hw))
      · intro b mb c mc he
        exact sep (mem b mb) (mem c mc) (Prod.ext
          ((in_group.mp mb).2.trans (in_group.mp mc).2.symm) he)
      intro b hm
      obtain ⟨z,hz,eq⟩ := hit b (mem b hm)
      rw [(in_group.mp hm).2] at eq
      exact ⟨z,root' _ eq,hz⟩
    exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)).le.trans (Nat.zero_le _)
  have sum : U.card+V.card=S.card := card_filter_add_card_filter_not _
  rw [Nat.mul_assoc];omega

open MvPolynomial
def factor (D:ℕ) := 6*(D+1)^2

theorem poly (A B:Axis) {D M:ℕ} (ha:A.s.card≤M) (hb:B.s.card≤M)
    {f:Poly} (hd:f.totalDegree≤D) (hn:f≠0) : (hits A B f).card≤factor D*M := by
  induction D using Nat.strong_induction_on generalizing f with
  | h D ih =>
    let E := A.s ×ˢ B.s
    let V := E.filter fun p => ∃y∈box B p.2,ev f (A.l p.1) y=0
    let H (u:ℕ→ℝ) := E.filter fun p => ∃x∈box A p.1,ev f x (u p.2)=0
    have nz : ∃x y,ev f x y≠0 := by by_contra! h;exact hn (vanish h)
    have hv : V.card≤2*D*M := by
      apply border A B ha hb A.l (fun i hi => ⟨le_rfl,A.valid i hi⟩)
        (ev f) (vertical hd) (horizontal hd) nz V Prod.fst Prod.snd
      · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
      · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).2
      · exact Set.injOn_id _
      exact fun _ h => (mem_filter.mp h).2
    have hh (u:ℕ→ℝ) (hu:∀i∈B.s,u i∈box B i) : (H u).card≤2*D*M := by
      have nz' : ∃y x,ev f x y≠0 := by rwa [exists_comm]
      apply border B A hb ha u hu (fun y x => ev f x y)
        (horizontal hd) (vertical hd) nz' (H u) Prod.snd Prod.fst
      · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).2
      · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
      · exact fun _ _ _ _ he => Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
      exact fun _ h => (mem_filter.mp h).2
    have h₁ := hh B.l fun i hi => ⟨le_rfl,B.valid i hi⟩
    have h₂ := hh B.r fun i hi => ⟨B.valid i hi,le_rfl⟩
    by_cases h : pderiv true f=0
    · have sub : hits A B f ⊆ H B.l := by
        intro p hp
        obtain ⟨pE,x,hx,y,_,hr⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨pE,x,hx,(flat h x _ y).trans hr⟩
      apply ((card_le_card sub).trans h₁).trans
      apply Nat.mul_le_mul_right
      unfold factor
      nlinarith
    have pos : 0<D := by
      by_contra! hz
      have h0 := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hd.trans hz))
      exact h (by rw [h0,pderiv_C])
    let T := hits A B (pderiv true f)
    have prior : T.card≤factor (D-1)*M := ih _ (by omega) (lower hd _) h
    have sub : hits A B f ⊆ H B.l ∪ (H B.r ∪ (V ∪ T)) := by
      intro p hp
      obtain ⟨pE,x,hx,y,hy,hr⟩ := mem_filter.mp hp
      simp only [mem_union]
      rcases rectangle hx hy hr with h|h|h|h
      · exact .inl (mem_filter.mpr ⟨pE,h⟩)
      · exact .inr (.inl (mem_filter.mpr ⟨pE,h⟩))
      · exact .inr (.inr (.inl (mem_filter.mpr ⟨pE,h⟩)))
      exact .inr (.inr (.inr (mem_filter.mpr ⟨pE,h⟩)))
    have h₃ := card_union_le V T
    have h₄ := card_union_le (H B.r) (V∪T)
    have h₅ := (card_le_card sub).trans (card_union_le _ _)
    have h₆ : (2*D*M)+(2*D*M)+(2*D*M)+factor (D-1)*M ≤ factor D*M := by
      rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
      apply Nat.mul_le_mul_right
      unfold factor
      rw [Nat.sub_add_cancel pos]
      nlinarith
    omega


end
end CapGridCount101
#print axioms CapGridCount101.size
#print axioms CapGridCount101.cover
#print axioms CapGridCount101.border
#print axioms CapGridCount101.poly
