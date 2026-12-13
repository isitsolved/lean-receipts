import CapVariation101
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Algebra.MvPolynomial.Funext
import CapBandPoly101
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Polynomial.Roots

namespace CapChordFlex101
open Filter MvPolynomial CapVariation101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {α β ι : Type}
abbrev Limit {S : Type} (u : Ultrafilter S) := Germ (u:Filter S) ℂ
def g {S : Type} (u : Ultrafilter S) (x : S→ℂ) : Limit u := x


instance instLimitCharZero {S:Type} (u:Ultrafilter S) : CharZero (Limit u) where
  cast_injective:=by
    have cast (n:ℕ) : (n:Limit u)=g u (fun _=>(n:ℂ)):=by
      induction n with
      | zero=>simp only [Nat.cast_zero];rfl
      | succ n h=>simp only [Nat.cast_succ,h];rfl
    intro m n eq
    rw [cast,cast] at eq
    have hh:∀ᶠ _z in (u:Filter S),(m:ℂ)=(n:ℂ):=Germ.coe_eq.mp eq
    exact Nat.cast_injective hh.exists.choose_spec

variable (u : Ultrafilter β) (a:β→α)
def ground : Subfield (Limit u) where
  carrier := {z | ∃x:α→ℂ,g u (x ∘ a)=z}
  mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x*y,rfl⟩
  one_mem' := ⟨fun _ => 1,rfl⟩
  add_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x+y,rfl⟩
  zero_mem' := ⟨fun _ => 0,rfl⟩
  neg_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨-x,rfl⟩
  inv_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨x⁻¹,rfl⟩

def values (x:β→ι→ℂ) (j:ι) : Limit u := g u (fun b => x b j)

theorem represent (f : MvPolynomial ι (ground u a)) :
    ∃n:ℕ,∃r:α→MvPolynomial ι ℂ,(∀s,(r s).totalDegree≤n) ∧
      ∀x:β→ι→ℂ,aeval (values u x) f = g u (fun b => eval (x b) (r (a b))) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨h,hh⟩ := c.property
    refine ⟨0,fun s=>C (h s),fun _=>by simp,fun x=>?_⟩
    rw [aeval_C]
    change c.val=_
    simp only [eval_C]
    exact hh.symm
  | add f h ih jh =>
    obtain ⟨m,r,hm,hr⟩:=ih
    obtain ⟨n,s,hn,hs⟩:=jh
    refine ⟨max m n,r+s,fun i=>?_,fun x=>?_⟩
    · exact (totalDegree_add _ _).trans (max_le_max (hm i) (hn i))
    · simp only [map_add,Pi.add_apply,hr,hs]
      rfl
  | mul_X f i ih =>
    obtain ⟨m,r,hm,hr⟩:=ih
    refine ⟨m+1,fun j=>r j*X i,fun j=>?_,fun x=>?_⟩
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hm j) (by simp))
    · simp only [map_mul,hr,aeval_X,eval_X]
      rfl

def Covered (x : β→ι→ℂ) : Prop :=
  ∃n:ℕ,∀p:α,∃f:MvPolynomial ι ℂ,f≠0 ∧ f.totalDegree≤n ∧
    ∀b:β,a b=p → eval (x b) f=0

def Avoids (x : β→ι→ℂ) : Prop :=
  ∀ (n:ℕ) (r:α→MvPolynomial ι ℂ), (∀p,(r p).totalDegree≤n) →
    ∀ᶠ b in (u:Filter β), r (a b)≠0 → eval (x b) (r (a b))≠0

open scoped Filter in
theorem avoid (x : β→ι→ℂ) (h : ¬Covered a x) :
    ∃ U:Ultrafilter β,Avoids U a x := by
  let T := {r:α→MvPolynomial ι ℂ // ∃n:ℕ,∀p,r p≠0 ∧ (r p).totalDegree≤n}
  let L := fun t : T => 𝓟 {b | eval (x b) (t.val (a b))≠0}
  have : Nonempty T := ⟨⟨fun _=>1,0,fun _=>by simp⟩⟩
  have hd : Directed (· ≥ ·) L := by
    intro r s
    obtain ⟨m,hm⟩ := r.property
    obtain ⟨n,hn⟩ := s.property
    refine ⟨⟨r.val*s.val,m+n,fun p=>⟨mul_ne_zero (hm p).1 (hn p).1,
      (totalDegree_mul _ _).trans (Nat.add_le_add (hm p).2 (hn p).2)⟩⟩,?_,?_⟩
    · apply principal_mono.mpr
      intro b h
      exact left_ne_zero_of_mul (by simpa only [Set.mem_ofPred_eq,Pi.mul_apply,map_mul] using h)
    · apply principal_mono.mpr
      intro b h
      exact right_ne_zero_of_mul (by simpa only [Set.mem_ofPred_eq,Pi.mul_apply,map_mul] using h)
  have hb : ∀ t:T, (L t).NeBot := by
    intro t
    obtain ⟨m,hm⟩ := t.property
    apply principal_neBot_iff.mpr
    by_contra! ht
    apply h
    refine ⟨m,fun p=>⟨t.val p,(hm p).1,(hm p).2,?_⟩⟩
    intro b e
    subst p
    by_contra hh
    exact Set.notMem_empty b (ht ▸ show b ∈ {l| eval (x l) (t.val (a l))≠0} from hh)
  have := iInf_neBot_of_directed' hd hb
  obtain ⟨U,hU⟩:=Ultrafilter.exists_le (iInf L)
  refine ⟨U,?_⟩
  intro n r hr
  let t : T := ⟨fun p=>if r p=0 then 1 else r p,n,fun p=>by
    dsimp only
    split
    · simp
    · exact ⟨by assumption,hr p⟩⟩
  have hv : ∀ᶠ b in (U:Filter β),eval (x b) (t.val (a b))≠0 :=
    (hU.trans (iInf_le L t)) (mem_principal_self _)
  filter_upwards [hv] with b hb hn
  simpa [t,hn] using hb

theorem free (x : β→ι→ℂ) (h : Avoids u a x) :
    AlgebraicIndependent (ground u a) (values u x) := by
  suffices hz : ∀f:MvPolynomial ι (ground u a),aeval (values u x) f=0 → f=0 by
    intro f g he
    exact sub_eq_zero.mp (hz _ (by rw [map_sub,he,sub_self]))
  intro f hf
  obtain ⟨n,r,hn,hr⟩:=represent u a f
  rw [hr] at hf
  have zero : ∀ᶠ b in (u:Filter β),r (a b)=0 := by
    have h₁ : ∀ᶠ b in (u:Filter β),eval (x b) (r (a b))=0 := Germ.coe_eq.mp hf
    filter_upwards [h₁,h n r hn] with b hb he
    exact by_contra (fun h'=>he h' hb)
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  choose z hz using fun i => (y i).property
  let w : β→ι→ℂ := fun b i=>z i (a b)
  have hw : values u w = (algebraMap (ground u a) (Limit u)) ∘ y := funext hz
  have he := hr w
  rw [hw,aeval_algebraMap_apply,aeval_eq_eval] at he
  have hy : g u (fun b=>eval (w b) (r (a b)))=0 := by
    apply Germ.coe_eq.mpr
    filter_upwards [zero] with b hb
    rw [hb,map_zero]
  exact (map_eq_zero_iff _ (algebraMap (ground u a) (Limit u)).injective).mp (he.trans hy)

abbrev Motion := Derivation (ground u a) (Limit u) (Limit u)

theorem fixed (δ : Motion u a) (r : α→ℂ) :
    δ (g u (fun b=>r (a b)))=0 :=
  δ.map_algebraMap ⟨g u (r ∘ a),r,rfl⟩

theorem cover (x : β→ι→ℂ)
    (h:∀ U:Ultrafilter β, (∀ j:ι,∃δ:Motion U a,∀i,δ (values U x i)=if i=j then 1 else 0) →
      False) : Covered a x := by
  by_contra hc
  obtain ⟨U,hu⟩:=avoid a x hc
  have f:=free U a x hu
  apply h U
  intro j
  obtain ⟨δ,hδ⟩:=axes f j
  exact ⟨δ,fun i=>by simpa [f.injective.eq_iff] using hδ i⟩

def Bounded (x : β→ℂ) : Prop :=
  ∃n:ℕ,∀p:α,∃s:Finset ℂ,s.card≤n ∧ ∀b:β,a b=p → x b∈s

theorem bound (x : β→ℂ)
    (h:∀ U:Ultrafilter β,∀δ:Motion U a,δ (g U x)=1 → False) : Bounded a x := by
  have hc := cover a (fun b (_:Unit)=>x b) (by
    intro U hu
    obtain ⟨δ,hδ⟩:=hu ()
    exact h U δ (by simpa [values] using hδ ()))
  obtain ⟨n,hn⟩:=hc
  refine ⟨n,fun p => ?_⟩
  obtain ⟨f,nz,hf,hz⟩ := hn p
  let r := uniqueAlgEquiv ℂ Unit f
  have hr : r ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv ℂ Unit).injective).mpr nz
  have deg : r.natDegree≤n := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    rw [show r=uniqueAlgEquiv ℂ Unit f from rfl,coeff_uniqueAlgEquiv]
    by_contra hh
    have h' := le_degreeOf_of_mem_support () (mem_support_iff.mpr hh)
    apply (not_le.mpr hN)
    simpa using h'.trans ((degreeOf_le_totalDegree _ _).trans hf)
  refine ⟨r.roots.toFinset,(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' r).trans deg),?_⟩
  intro b e
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hr]
  exact (eval₂_uniqueAlgEquiv (R:=ℂ) (a:=fun _:Unit=>x b) (φ:=RingHom.id ℂ) (f:=f)).trans
    (hz b e)
end
end CapChordFlex101
#print axioms CapChordFlex101.avoid
#print axioms CapChordFlex101.free
#print axioms CapChordFlex101.cover
#print axioms CapChordFlex101.bound
