import CapChordShapes101
import CapChordGrid101
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CapChordWitness101
open CapChordImplicit101 CapChordGrid101 CapChordShapes101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {α β γ ι : Type} {s:Finset ι} {f:ι→α} {g:ι→β} {n m k L:ℕ}


def Small (s:Finset ι) (f:ι→α) (n:ℕ) :=
  ∃T:Finset α,T.card≤n ∧ ∀i∈s,f i∈T

namespace Small
theorem image (s:Finset ι) (f:ι→α) (h:(s.image f).card≤n) : Small s f n :=
  ⟨s.image f,h,fun _ hi=>Finset.mem_image_of_mem f hi⟩

theorem result (h:Small s f n) (hi:Set.InjOn f s) : s.card≤n := by
  obtain ⟨T,hT,hf⟩ := h
  exact (Finset.card_le_card_of_injOn f (fun _ hx=>hf _ hx) hi).trans hT

theorem on (h:Small s f n) (g:α→β) : Small s (fun i=>g (f i)) n := by
  obtain ⟨T,hT,hf⟩:=h
  exact ⟨T.image g,Finset.card_image_le.trans hT,fun i hi=>Finset.mem_image_of_mem g (hf i hi)⟩

theorem prod (h:Small s f n) (k:Small s g m) :
    Small s (fun i=>(f i,g i)) (n*m) := by
  obtain ⟨T,hT,hf⟩:=h
  obtain ⟨U,hU,hg⟩:=k
  exact ⟨T×ˢU,by rw [Finset.card_product]; exact Nat.mul_le_mul hT hU,
    fun i hi=>Finset.mem_product.mpr ⟨hf i hi,hg i hi⟩⟩

theorem push (h:Small s f n) (g:ι→β)
    (k:∀a:α,∃U:Finset β,U.card≤m ∧ ∀i∈s,f i=a→g i∈U) :
    Small s (fun i=>(f i,g i)) (n*m) := by
  obtain ⟨T,hT,hf⟩:=h
  choose u hu hv using k
  refine ⟨T.biUnion (fun a=>(u a).image (Prod.mk a)),?_,?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _∈T,m := Finset.sum_le_sum fun a _=>Finset.card_image_le.trans (hu a)
      _ = T.card*m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hT
  intro i hi
  exact Finset.mem_biUnion.mpr ⟨f i,hf i hi,Finset.mem_image_of_mem _ (hv _ i hi rfl)⟩
end Small

variable {D J b K : ℕ} {E:Finset ι} {X Z P A:ι→ℂ} {Y:ℂ→ℂ}
  {R S:Finset (ι×ι)} {U V:ℂ→Finset ℂ} {B:(ι×ι)→Fin L→ι×ι}

def ends (X:ι→ℂ) (r:ι×ι) := (X r.1,X r.2)
def key (X:ι→ℂ) (B:(ι×ι)→Fin L→ι×ι) (r:ι×ι) :=
  (ends X r,fun i=>ends X (B r i))

variable (h: Input D J n E X Z P A Y) (g₀:Output L b K n E X Z P R U V B)

include h g₀ in
theorem keys (hs:S⊆R) :
    Small S (key X B) (n*n*((b*b)^L)) := by
  have h₀ : Small S (ends X) (n*n) :=
    Small.prod (s:=S) (f:=fun r=>X r.1) (g:=fun r=>X r.2)
      ⟨E.image X,h.nx,fun _ hr=>Finset.mem_image_of_mem _ (g₀.path (hs hr)).1⟩
      ⟨E.image X,h.nx,fun _ hr=>Finset.mem_image_of_mem _ (g₀.path (hs hr)).2.1⟩
  apply h₀.push (fun r i=>ends X (B r i))
  intro a
  let T := U a.1 ×ˢ U a.2
  refine ⟨Fintype.piFinset (fun _:Fin L=>T),?_,?_⟩
  · rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    apply Nat.pow_le_pow_left
    rw [Finset.card_product]
    exact Nat.mul_le_mul (g₀.sizeU _) (g₀.sizeU _)
  intro r hr he
  subst a
  apply Fintype.mem_piFinset.mpr
  intro i
  have l:=g₀.near r (hs hr) i
  exact Finset.mem_product.mpr ⟨l.1,l.2.1⟩

include h g₀ in
theorem decoder (hL:0<L) (hs:S⊆R) :
    Set.InjOn (fun r=>(key X B r,P r.1)) S := by
  rintro r hr t ht hrt
  obtain ⟨⟨e₁,e₂⟩,hp⟩ := (Prod.mk.inj hrt).imp_left Prod.mk.inj
  have hf := g₀.path (hs hr)
  have hg := g₀.path (hs ht)
  have e₃ : X r.1=X t.1 := (Prod.mk.inj e₁).1
  have e := h.xp hf.1 hg.1 (Prod.ext e₃ hp)
  let i : Fin L := ⟨0,hL⟩
  have hi:=g₀.valid r (hs hr) i
  have hj:=g₀.valid t (hs ht) i
  have ct:=g₀.centers t (hs ht) i
  have cr:=g₀.centers r (hs hr) i
  have keyeq : ends X (B r i) = ends X (B t i) := congrFun e₂ i
  have eA := h.xp hi.1 hj.1 (Prod.ext (Prod.mk.inj keyeq).1 (cr.1.trans (hp.trans ct.1.symm)))
  have eB := h.xz hi.2.1 hj.2.1 (Prod.ext (Prod.mk.inj keyeq).2
      (hi.2.2.2.symm.trans ((congrArg Z eA).trans hj.2.2.2)))
  exact Prod.ext e (h.zp hf.2.1 hg.2.1 (Prod.ext
    (hf.2.2.2.symm.trans ((congrArg Z e).trans hg.2.2.2))
    (cr.2.symm.trans ((congrArg P eB).trans ct.2))))

include h g₀ in
theorem endpoint_budget (hL:0<L) (hs:S⊆R)
    (hc:∀ a:(ℂ × ℂ)×(Fin L→ℂ × ℂ),∃T:Finset ℂ,T.card≤k ∧
      ∀r∈S,key X B r=a→P r.1∈T) :
    S.card≤n*n*((b*b)^L)*k := by
  exact ((keys h g₀ hs).push (fun r=>P r.1) hc).result (decoder h g₀ hL hs)

include h g₀ in
theorem via_middle (hs:S⊆R) (W:(ι×ι)→ℂ)
    (hw:∀r∈S,W r∈E.image Z)
    (hv:∀r∈S,Z r.1∈V (W r))
    (hc:∀z q:ℂ,∃T:Finset ℂ,T.card≤k ∧
      ∀r∈S,W r=z→P r.2=q→P r.1∈T) :
    S.card≤n*n*k*b := by
  have h₀ : Small S (fun r=>(W r,P r.2)) (n*n) :=
    Small.prod (s:=S) (f:=W) (g:=fun r=>P r.2)
      ⟨E.image Z,h.nz,hw⟩
      ⟨E.image P,h.np,fun _ hr=>Finset.mem_image_of_mem _ (g₀.path (hs hr)).2.1⟩
  have h₁ : Small S (fun r=>((W r,P r.2),P r.1)) (n*n*k) := by
    apply h₀.push (fun r=>P r.1)
    rintro ⟨z,q⟩
    obtain ⟨T,ht,hT⟩:=hc z q
    exact ⟨T,ht,fun r hr e=>hT r hr (Prod.mk.inj e).1 (Prod.mk.inj e).2⟩
  have h₂ := h₁.push (m:=b) (fun r=>Z r.1) (by
    rintro ⟨⟨z,q⟩,p⟩
    refine ⟨V z,g₀.sizeV _,?_⟩
    intro r hr eq
    have e : W r=z := (Prod.mk.inj (Prod.mk.inj eq).1).1
    rw [←e];exact hv r hr)
  apply h₂.result
  intro r hr t ht eq
  have a:=g₀.path (hs hr)
  have c:=g₀.path (hs ht)
  obtain ⟨more,zz⟩:=Prod.mk.inj eq
  obtain ⟨k₁,pp⟩:=Prod.mk.inj more
  have qq:=(Prod.mk.inj k₁).2
  exact Prod.ext (h.zp a.1 c.1 (Prod.ext zz pp))
    (h.zp a.2.1 c.2.1 (Prod.ext (a.2.2.2.symm.trans (zz.trans c.2.2.2)) qq))
end
end CapChordWitness101
#print axioms CapChordWitness101.keys
#print axioms CapChordWitness101.decoder
#print axioms CapChordWitness101.endpoint_budget
#print axioms CapChordWitness101.via_middle
