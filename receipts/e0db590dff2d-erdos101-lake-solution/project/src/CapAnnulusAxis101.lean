import CapAnnulusPack101

namespace CapAnnulusAxis101
open CapProbe101 CapBandCount101 CapDisk101 CapMarkers101 CapAnnulusPack101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Axis (d k n:ℕ) where
  S:Finset ℂ
  U:Finset Band
  key:ℂ→Band
  sep:Separate (width d) U
  mem:∀x∈S,key x∈U
  hit:∀x∈S,(key x).core x
  cap:∀u,(S.filter (fun x=>key x=u)).card≤k
  count:U.card≤n/k

variable {d k n p:ℕ} (a:Axis d k n)

theorem Axis.ply : Ply d 1 a.U id:=by
  intro z
  apply card_le_one.mpr
  intro u hu v hv
  exact a.sep u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 z (mem_filter.mp hu).2 (mem_filter.mp hv).2

def Axis.link (x:ℂ) := if x∈a.S then a.S.filter (fun y=>a.key y=a.key x) else ∅
theorem Axis.linked {x y:ℂ} : y∈a.link x ↔ x∈a.S ∧ y∈a.S ∧ a.key y=a.key x:=by
  by_cases h:x∈a.S <;> simp [Axis.link,h]
theorem Axis.sym {x y:ℂ} (h:y∈a.link x) : x∈a.link y:=by
  obtain ⟨hx,hy,e⟩:=a.linked.mp h
  exact a.linked.mpr ⟨hy,hx,e.symm⟩
theorem Axis.size (x:ℂ) : (a.link x).card≤k:=by
  unfold Axis.link
  split
  · exact a.cap _
  simp

def Admits (d p:ℕ) := ∀ (k n:ℕ),0<k → ∀S:Finset ℂ,S.card≤n →
  ∃a:Axis d k n,a.S⊆S ∧ S.card ≤ k+2*p*a.S.card
theorem axes (d:ℕ) : ∃p:ℕ,0<p ∧ Admits d p := by
  obtain ⟨L,T,B,g⟩:=setup _ (wide d)
  obtain ⟨p,hp,mid⟩:=medium B
  refine ⟨p,hp,?_⟩
  intro k n hk S hs
  obtain ⟨U,sep,pay,_,cost⟩:=pack g mid hk S ∅ (by simp [Safe])
  have pick (u:Band) : ∃T:Finset ℂ, u∈U → T⊆S.filter u.core ∧ T.card=k:=by
    by_cases hu:u∈U
    · obtain ⟨T,t,c⟩:=exists_subset_card_eq (pay u hu)
      exact ⟨T,fun _=>⟨t,c⟩⟩
    exact ⟨∅,fun h=>(hu h).elim⟩
  choose C hC using pick
  have c (u) (hu:u∈U) (x:ℂ) (hx:x∈C u) := mem_filter.mp ((hC u hu).1 hx)
  have unic (u) (hu:u∈U) (v) (hv:v∈U) (x:ℂ) (hx:x∈C u) (hx':x∈C v) :=
    sep u hu v hv x (core_halo g.one (c u hu x hx).2) (core_halo g.one (c v hv x hx').2)
  let R:=U.biUnion C
  have sub:R⊆S:=by
    intro x hx
    obtain ⟨u,hu,hh⟩:=mem_biUnion.mp hx
    exact (c u hu x hh).1
  have eq:R.card=U.card*k:=by
    apply Eq.trans (card_biUnion ?_)
    · exact sum_const_nat fun u hu=>(hC u hu).2
    intro u hu v hv ne
    exact disjoint_left.mpr (fun {x} hx hx'=>ne (unic u hu v hv x hx hx'))
  have sel (x:ℂ) : ∃u:Band,x∈R → u∈U ∧ x∈C u:=by
    by_cases hx:x∈R
    · obtain ⟨u,hu,hh⟩:=mem_biUnion.mp hx
      exact ⟨u,fun _=>⟨hu,hh⟩⟩
    exact ⟨⟨0,1,1,zero_lt_one,le_rfl⟩,fun h=>(hx h).elim⟩
  choose f hf using sel
  have cap (u:Band) : (R.filter (fun x=>f x=u)).card≤k:=by
    by_cases hu:u∈U
    · apply le_trans _ (hC u hu).2.le
      apply card_le_card
      intro x hx
      obtain ⟨hr,e⟩:=mem_filter.mp hx
      exact e ▸ (hf x hr).2
    have emp:R.filter (fun x=>f x=u)=∅:=by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hr,e⟩:=mem_filter.mp hx
      exact hu (e ▸ (hf x hr).1)
    simp [emp]
  have width':U.card≤n/k:=(Nat.le_div_iff_mul_le hk).mpr
    (eq.symm.le.trans ((card_le_card sub).trans hs))
  refine ⟨⟨R,U,f,sep,fun x hx=>(hf x hx).1,fun x hx=>(c _ (hf x hx).1 x (hf x hx).2).2,
    cap,width'⟩,sub,?_⟩
  change S.card≤k+2*p*R.card
  simp only [card_empty,Nat.add_zero] at cost
  rw [eq]
  exact cost.trans (le_of_eq (by ring))
end
end CapAnnulusAxis101
#print axioms CapAnnulusAxis101.Axis.ply
#print axioms CapAnnulusAxis101.Axis.linked
#print axioms CapAnnulusAxis101.axes
