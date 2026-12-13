import CapChordWitness101
import Mathlib.Tactic.Linarith

namespace CapChordWebCount101
open CapChordImplicit101 CapChordGrid101 CapChordShapes101 CapChordWitness101 CapChordFlex101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι : Type} {D J n L b K d k : ℕ} {E:Finset ι} {X Z P A:ι→ℂ} {Y:ℂ→ℂ}
  {R S:Finset (ι×ι)} {U V:ℂ→Finset ℂ} {B:(ι×ι)→Fin L→ι×ι}

structure Panel (d:ℕ) (E:Finset ι) (X Z P:ι→ℂ) where
  c : Curves d
  m : ι → Mark d
  c₀ : ∀ i∈E,(m i).C=c
  x : ∀ i∈E,(m i).x.x=X i
  z : ∀ i∈E,(m i).z.x=Z i
  p : ∀ i∈E,(m i).m=P i
  bad : ∀ i∈E,(m i).sum≠0

variable (h: Input D J n E X Z P A Y) (o:Output L b K n E X Z P R U V B)
    (w:Panel d E X Z P)


def rate (w:Panel d E X Z P) (r:ι×ι) :=
  (w.m r.1).ratio / (w.m r.2).ratio
def split (w:Panel d E X Z P) (B:(ι×ι)→Fin L→ι×ι) (r:ι×ι) :=
  ∃ i j, rate w (B r i) ≠ rate w (B r j)
def link (w:Panel d E X Z P) (r:ι×ι) (hr:Path E Z r) : Pair d :=
  ⟨w.m r.1,w.m r.2,(w.c₀ _ hr.1).trans (w.c₀ _ hr.2.1).symm,
    (w.z _ hr.1).trans (hr.2.2.2.trans (w.z _ hr.2.1).symm)⟩

include h o in
theorem split_budget (hL:0<L) (hs:S⊆R) (ht:∀r∈S,split w B r)
    (rows:∀a:Curves d × (ℂ × ℂ) × (ℂ × ℂ),∃T:Finset ℂ,T.card≤k ∧
      ∀t:Unequal d,data t=a→t.t.left.m∈T) :
    S.card ≤ n*n*((b*b)^L)*((L*L)*k) := by
  apply endpoint_budget h o hL hs
  intro y
  choose T hT ht₀ using rows
  let R₀ := fun i:Fin L×Fin L=>T (w.c,y.2 i.1,y.2 i.2)
  refine ⟨Finset.univ.biUnion R₀,?_,?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i:Fin L × Fin L,k := Finset.sum_le_sum fun _ _=>hT _
      _ = _ := by simp
  intro r hr e
  subst y
  obtain ⟨i,j,hne⟩:=ht r hr
  have hi := o.valid r (hs hr) i
  have hj := o.valid r (hs hr) j
  have ci := o.centers r (hs hr) i
  have cj := o.centers r (hs hr) j
  let v : Unequal d := ⟨link w _ hi,link w _ hj,
    (w.c₀ _ hi.1).trans (w.c₀ _ hj.1).symm,
    ((w.p _ hi.1).trans ci.1).trans ((w.p _ hj.1).trans cj.1).symm,
    ((w.p _ hi.2.1).trans ci.2).trans ((w.p _ hj.2.1).trans cj.2).symm,hne⟩
  have ed : data v = (w.c,ends X (B r i),ends X (B r j)) := by
    simp only [data,v,Pair.ends,link,ends,w.c₀ _ hi.1,w.x _ hi.1,w.x _ hi.2.1,
      w.x _ hj.1,w.x _ hj.2.1]
  apply Finset.mem_biUnion.mpr
  refine ⟨(i,j),Finset.mem_univ _,?_⟩
  have hm := ht₀ _ v ed
  have ep : v.t.left.m=P r.1 := (w.p _ hi.1).trans ci.1
  rw [ep] at hm
  exact hm

include o in
theorem compatible {r:ι×ι} (hr:r∈R) (ht:¬split w B r) (hL:k<L)
    (positions:∀a:Curves d × ℂ × ℂ × ℂ,∃T:Finset ℂ,T.card≤k ∧
      ∀t:Off d,t.val.cost=a→t.val.left.z.x∈T) :
    ∃i:Fin L,(w.m (B r i).1).test=(w.m (B r i).2).test := by
  by_contra! hn
  let i₀ : Fin L := ⟨0,by omega⟩
  obtain ⟨T,t,bound⟩:=positions (w.c,P r.1,P r.2,rate w (B r i₀))
  have cover : ∀i:Fin L,Z (B r i).1∈T := by
    intro i
    have hi:=o.valid r hr i
    have hc:=o.centers r hr i
    let v : Off d := ⟨link w _ hi,hn i⟩
    have he : rate w (B r i)=rate w (B r i₀) := by_contra fun h'=>ht ⟨i,i₀,h'⟩
    have hv := bound v (Prod.ext (w.c₀ _ hi.1) (Prod.ext ((w.p _ hi.1).trans hc.1)
      (Prod.ext ((w.p _ hi.2.1).trans hc.2) he)))
    rw [show v.val.left.z.x=Z (B r i).1 from w.z _ hi.1] at hv
    exact hv
  have l:=Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=T)
    (fun i:Fin L=>Z (B r i).1) (fun i _=>cover i) (o.distinct r hr).injOn
  rw [Finset.card_univ,Fintype.card_fin] at l
  exact (not_le.mpr hL) (l.trans t)

include h o in
theorem common_budget (hL:0<L) (hs:S⊆R)
    (ht:∀r∈S,∃i:Fin L,(w.m (B r i).1).test=(w.m (B r i).2).test)
    (wcap:∀a:Curves d × ℂ × ℂ,∃T:Finset ℂ,T.card≤k ∧
      ∀t:Bad d,observation t=a→t.val.m∈T) :
    S.card≤n*n*k*b := by
  let : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  choose! i hi using ht
  let t := fun r => B r (i r)
  have v : ∀r∈S,Path E Z (t r) := fun r hr=>o.valid r (hs hr) (i r)
  apply via_middle h o hs (fun r=>Z (t r).1)
  · exact fun r hr=>Finset.mem_image_of_mem _ (v r hr).1
  · exact fun r hr=>o.symV (o.near r (hs hr) (i r)).2.2
  intro z q
  by_cases ha: ∃ r∈S,Z (t r).1=z ∧ P r.2=q
  · obtain ⟨r,hr,hz,hq⟩:=ha
    let y := (t r).2
    obtain ⟨T,ht,bound⟩:=wcap (w.c,z,(w.m y).test)
    refine ⟨T,ht,?_⟩
    intro f hf hz' hq'
    have u := v f hf
    have c : P (t f).1=P f.1 ∧ P (t f).2=P f.2 := o.centers f (hs hf) (i f)
    have e : (t f).2=y :=
      h.zp u.2.1 (v r hr).2.1 (Prod.ext
        (u.2.2.2.symm.trans (hz'.trans (hz.symm.trans (v r hr).2.2.2)))
        ((c.2.trans hq').trans (((o.centers r (hs hr) (i r)).2.trans hq).symm)))
    have linkeq : (w.m (t f).1).test=(w.m y).test :=
      (hi f hf).trans (congrArg (fun a=>(w.m a).test) e)
    let data : Bad d := ⟨w.m (t f).1,w.bad _ u.1⟩
    have mem := bound data (Prod.ext (w.c₀ _ u.1)
      (Prod.ext ((w.z _ u.1).trans hz') linkeq))
    rw [show data.val.m=P f.1 from (w.p _ u.1).trans c.1] at mem
    exact mem
  exact ⟨∅,by simp,fun r hr hu hv=>(ha ⟨r,hr,hu,hv⟩).elim⟩

def Grids := ∀D J L:ℕ,0<J → Grid D J L

theorem web_count (grid:Grids) (d J:ℕ) (hj:0<J) :
    ∃N:ℕ,∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P A:ι→ℂ} {Y:ℂ→ℂ},
    N≤n → Input d J n E X Z P A Y → Panel d E X Z P → False := by
  obtain ⟨r₀,rows⟩:=row_limit d
  obtain ⟨p₀,positions⟩:=position_limit d
  obtain ⟨t₀,tests⟩:=tangent_limit d
  let L := p₀+1
  obtain ⟨b,K,N,_,_,hn,solve⟩:=grid d J L hj
  let c := (b*b)^L*((L*L)*r₀) + t₀*b
  refine ⟨max N (K*c+1),?_⟩
  intro ι n E X Z P A Y hN h w
  obtain ⟨lo,hi⟩:=max_le_iff.mp hN
  obtain ⟨R,U,V,B,o⟩:=solve lo h
  let T := fun r=>split w B r
  have one:=split_budget h o w (Nat.zero_lt_succ p₀) (Finset.filter_subset T R)
    (fun _ hr=>(Finset.mem_filter.mp hr).2) rows
  have two:=common_budget h o w (Nat.zero_lt_succ p₀)
    (Finset.filter_subset (fun r=>¬T r) R)
    (fun _ hr=>compatible o w (Finset.mem_filter.mp hr).1
      (Finset.mem_filter.mp hr).2 (Nat.lt_succ_self p₀) positions) tests
  have both:=Nat.add_le_add one two
  rw [Finset.card_filter_add_card_filter_not] at both
  have hb : R.card≤n^2*c := both.trans (by unfold c; exact le_of_eq (by ring))
  have pos := hn.trans_le lo
  have lt : n^2*(K*c)<n^2*n :=
    Nat.mul_lt_mul_of_pos_left hi (Nat.pow_pos pos)
  apply (not_le.mpr lt)
  calc
    _ = n^3 := by ring
    _ ≤ K*R.card := o.dense
    _ ≤ K*(n^2*c) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring
end
end CapChordWebCount101
#print axioms CapChordWebCount101.split_budget
#print axioms CapChordWebCount101.compatible
#print axioms CapChordWebCount101.common_budget
#print axioms CapChordWebCount101.web_count
