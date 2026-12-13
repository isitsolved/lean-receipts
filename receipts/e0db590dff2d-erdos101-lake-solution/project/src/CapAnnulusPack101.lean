import CapMarkers101

namespace CapAnnulusPack101
open CapDisk101 CapProbe101 CapBandCount101 CapMarkers101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Separate (A:ℝ) (U:Finset Band) :=
  ∀u∈U,∀v∈U,∀z,u.halo A z → v.halo A z → u=v
def Paid (k:ℕ) (S:Finset ℂ) (U:Finset Band) :=
  ∀u∈U,k≤(S.filter u.core).card
def Free (A T:ℝ) (M:Finset Marker) (U:Finset Band) :=
  ∀u∈U,∀y∈M,Avoid A T u y

variable {A L T B:ℝ} {S:Finset ℂ} {M:Finset Marker} {U:Finset Band}
  {m:Marker} {k p:ℕ}

theorem step (g:Good A L T B) (safe:Safe B M S) (hm:m.c∈S)
    (amt:k<(close S m.c m.r).card) (hk:0<k) (sep:Separate A U) (paid:Paid k S U)
    (free:Free A T (merge L M m) U) :
    ∃V:Finset Band, Separate A V ∧ Paid k S V ∧ Free A T M V ∧
      2*U.card+(merge L M m).card+1≤2*V.card+M.card:=by
  have old:Free A T M U:=fun u hu=>inherit_old g safe hm (free u hu)
  have c:=cost L M m
  by_cases ok:(M.filter (near L m)).card≤1
  · obtain ⟨v,pay,avoid,fits⟩:=productive g safe hm amt hk ok
    have dis:∀u∈U,∀z,v.halo A z → u.halo A z → False:=fun u hu z hv hz=>
      not_le.mpr (free u hu m (mem_insert_self _ _) z hz) (fits z hv)
    have newv:v∉U:=by
      intro hv
      obtain ⟨z,hz⟩:=card_pos.mp (hk.trans_le pay)
      have h:=core_halo g.one (mem_filter.mp hz).2
      exact dis v hv z h h
    refine ⟨insert v U,?_,?_,?_,?_⟩
    · intro a ha b hb z za zb
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · rfl
      · exact (dis b hb' z za zb).elim
      · exact (dis a ha' z zb za).elim
      exact sep a ha' b hb' z za zb
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact pay
      exact paid a ha
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact avoid
      exact old a ha
    rw [card_insert_of_notMem newv]
    omega
  exact ⟨U,sep,paid,old,by omega⟩
theorem pack (g:Good A L T B) (hB:Medium B p) (hk:0<k) (S:Finset ℂ) (M:Finset Marker)
    (safe:Safe B M S) :
    ∃U:Finset Band, Separate A U ∧ Paid k S U ∧ Free A T M U ∧
      S.card ≤ k+p*k*(2*U.card+M.card):=by
  by_cases h:S.card≤k
  · exact ⟨∅,by simp [Separate],by simp [Paid],by simp [Free],h.trans (Nat.le_add_right _ _)⟩
  obtain ⟨x,hx,r,hr,amt,sm⟩:=least hk (not_le.mp h)
  let m:Marker:=⟨x,r,hr⟩
  let R:=S.filter (fun z=>¬‖z-x‖≤B*r)
  have bound:=hB S x r k hr sm
  have total:(close S x (B*r)).card+R.card=S.card:=
    card_filter_add_card_filter_not (s:=S) (fun z=>‖z-x‖≤B*r)
  have hx':x∈close S x (B*r):=mem_filter.mpr ⟨hx,by
    rw [sub_self,norm_zero]
    exact mul_nonneg (zero_le_one.trans g.scale) hr.le⟩
  have decreased:R.card<S.card:=by
    have pos:=card_pos.mpr (show (close S x (B*r)).Nonempty from ⟨x,hx'⟩)
    omega
  have safe':Safe B (merge L M m) R:=by
    intro z hz y hy
    obtain ⟨zs,big⟩:=mem_filter.mp hz
    rcases mem_insert.mp hy with rfl|hy
    · exact not_le.mp big
    exact safe z zs y (mem_filter.mp hy).1
  obtain ⟨U,sep,pay,free,account⟩:=pack g hB hk R (merge L M m) safe'
  have paid:Paid k S U:=by
    intro u hu
    exact (pay u hu).trans (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  obtain ⟨V,a,b,c,d⟩:=step (m:=m) g safe hx amt hk sep paid free
  refine ⟨V,a,b,c,?_⟩
  have e:=Nat.mul_le_mul_left (p*k) d
  rw [Nat.mul_add _ _ 1, Nat.mul_one] at e
  omega
termination_by S.card
decreasing_by exact decreased
end
end CapAnnulusPack101
#print axioms CapAnnulusPack101.step
#print axioms CapAnnulusPack101.pack
