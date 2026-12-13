import CapWebCount101
import CapGrid101
import CapRay101
import CapArc101

namespace CapFreeCount101
open CapImplicit101 CapGridData101 CapWitness101 CapFlex101 CapRay101 CapArc101 CapConic101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {ι : Type} {D J n b K d k : ℕ} {E:Finset ι} {X Z P A:ι→ℝ} {Y:ℝ→ℝ}
    {R S:Finset (ι×ι)} {U V:ℝ→Finset ℝ} {B:(ι×ι)→I→ι×ι}

structure Sight (D:ℕ) (E:Finset ι) (X Z P A:ι→ℝ) (Y:ℝ→ℝ) where
  f : Poly
  deg : f.totalDegree≤D
  j : ℝ→Jet ℝ
  posx : ∀t,(j t).x=t
  posy : ∀t,(j t).y=Y t
  reg : ∀e∈E,Regular f (j (Z e))
  ray : ∀e∈E,Ray (P e) (Y (P e)) (X e) (Y (X e)) (A e) (j (Z e))

variable (h: Input D J n E X Z P A Y) (o:Output 69 b K n E X Z P R U V B)
    (w:Sight D E X Z P A Y)


def Good (w:Sight D E X Z P A Y) (B:(ι×ι)→I→ι×ι) (r:ι×ι) :=
  Rigid (P r.1) (Y (P r.1)) (fun i=>w.j (Z (B r i).1))

def pack (Y:ℝ→ℝ) (k:I→ℝ×ℝ) : Ends :=
  fun i=>(((k i).1,Y (k i).1),((k i).2,Y (k i).2))

def scene (h:Input D J n E X Z P A Y) (o:Output 69 b K n E X Z P R U V B)
    (w:Sight D E X Z P A Y) (r:ι×ι) (hr:r∈R) (hh:Good w B r) : Scene D :=
  { f := w.f
    deg := w.deg
    w := pack Y (key X B r).2
    p := P r.1
    q := Y (P r.1)
    r := P r.2
    s := Y (P r.2)
    m := fun i=>A (B r i).1
    n := fun i=>A (B r i).2
    z := fun i=>w.j (Z (B r i).1)
    regular := fun i=>w.reg _ (o.valid r hr i).1
    left := fun i=>by
      have l:=w.ray _ (o.valid r hr i).1
      rw [(o.centers r hr i).1] at l
      exact l
    right := fun i=>by
      have u:=o.valid r hr i
      have l:=w.ray _ u.2.1
      rw [(o.centers r hr i).2,←u.2.2.2] at l
      exact l
    ne := fun he=>by
      have s:=o.path hr
      exact s.2.2.1 (h.zp s.1 s.2.1 (Prod.ext s.2.2.2 he))
    rigid := hh }

include h o in
theorem good_count (hs:S⊆R) (hg:∀r∈S,Good w B r)
    (roots:∀p:{f:Poly // f.totalDegree≤D} × Ends,∃f:Poly,f≠0 ∧ f.totalDegree≤d ∧
      ∀t:Scene D,spec t=p → ev f t.p t.q=0)
    (sp:Scarce Y (E.image P) d k) :
    S.card≤n*n*((b*b)^69)*k := by
  apply endpoint_budget h o (by decide) hs
  intro key₀
  obtain ⟨f,nz,deg,all⟩:=roots (⟨w.f,w.deg⟩,pack Y key₀.2)
  refine ⟨_,sp f nz deg,?_⟩
  intro r hr e
  have t:=o.path (hs hr)
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ t.1,?_⟩
  exact all (scene h o w r (hs hr) (hg r hr)) (by subst key₀;rfl)

include h o in
theorem other_count (hs:S⊆R) (hb:∀r∈S,¬Good w B r)
    (thin:Thin Y (E.image Z)) (sp:Scarce Y (E.image P) 2 k) :
    S.card≤n*n*(2^b*k) := by
  have h₀ : Small S (fun r=>(Z r.1,P r.2)) (n*n) :=
    Small.prod (s:=S) (f:=fun r=>Z r.1) (g:=fun r=>P r.2)
      ⟨E.image Z,h.nz,fun _ hr=>Finset.mem_image_of_mem _ (o.path (hs hr)).1⟩
      ⟨E.image P,h.np,fun _ hr=>Finset.mem_image_of_mem _ (o.path (hs hr)).2.1⟩
  have h₁ : Small S (fun r=>((Z r.1,P r.2),P r.1)) (n*n*(2^b*k)) := by
    apply h₀.push (fun r=>P r.1)
    rintro ⟨z,q⟩
    obtain ⟨T,ht,hT⟩:=nearby thin (o.sizeV z) sp
    refine ⟨T,ht,?_⟩
    intro r hr e
    have eq : Z r.1=z := (Prod.mk.inj e).1
    subst z
    let Pts := Finset.univ.image (fun i=>Z (B r i).1)
    have sz : Pts.card = 69 := by
      unfold Pts
      rw [Finset.card_image_of_injective _ (o.distinct _ (hs hr)),Finset.card_univ]
      exact Fintype.card_fin _
    have hv : Pts⊆V (Z r.1) := by
      intro p hp
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hp
      exact (o.near _ (hs hr) i).2.2
    have hz : Pts⊆E.image Z := by
      intro p hp
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hp
      exact Finset.mem_image_of_mem _ (o.valid _ (hs hr) i).1
    by_contra out
    apply hb r hr
    intro c hc hall
    by_contra nz
    apply out
    refine hT _ (Finset.mem_image_of_mem _ (o.path (hs hr)).1) Pts hv hz sz.ge c nz hc ?_
    intro p hp
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hp
    simpa only [w.posx,w.posy] using hall i
  apply h₁.result
  intro r hr t ht eq
  have a:=o.path (hs hr)
  have c:=o.path (hs ht)
  obtain ⟨more,pp⟩:=Prod.mk.inj eq
  obtain ⟨zz,qq⟩:=Prod.mk.inj more
  exact Prod.ext (h.zp a.1 c.1 (Prod.ext zz pp))
    (h.zp a.2.1 c.2.1 (Prod.ext (a.2.2.2.symm.trans (zz.trans c.2.2.2)) qq))

theorem force (D J:ℕ) (hj:0<J) :
    ∃d K N:ℕ,0<K ∧ ∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P A:ι→ℝ} {Y:ℝ→ℝ},
      N≤n → Input D J n E X Z P A Y → Sight D E X Z P A Y → Thin Y (E.image Z) →
      ∃f:Poly,f≠0 ∧ f.totalDegree≤d ∧
        n≤K*((E.image P).filter (fun x=>ev f x (Y x)=0)).card := by
  obtain ⟨d,hd⟩:=center_curve D
  obtain ⟨b,K,N,_,_,hN,run⟩:=CapGrid101.grid D J 69 hj
  let c := (b*b)^69+2^b
  let L := K*c+1
  refine ⟨max d 2,L,N,Nat.zero_lt_succ _,?_⟩
  intro ι n E X Z P A Y hn h w thin
  by_contra bad
  have pos:=hN.trans_le hn
  obtain ⟨R,U,V,B,o⟩:=run hn h
  let k:=n/L
  have sc (i:ℕ) (hi:i≤max d 2) : Scarce Y (E.image P) i k := by
    intro f nz hf
    exact (Nat.le_div_iff_mul_le (show 0<L from Nat.zero_lt_succ _)).mpr (by
      rw [Nat.mul_comm]
      exact (not_le.mp (fun e=>bad ⟨f,nz,hf.trans hi,e⟩)).le)
  have one:=good_count h o w (Finset.filter_subset (Good w B) R)
    (fun _ hr=>(Finset.mem_filter.mp hr).2) hd (sc d (le_max_left _ _))
  have two:=other_count h o w (Finset.filter_subset (fun r=>¬Good w B r) R)
    (fun _ hr=>(Finset.mem_filter.mp hr).2) thin (sc 2 (le_max_right _ _))
  have both:=Nat.add_le_add one two
  rw [Finset.card_filter_add_card_filter_not] at both
  have hb : R.card≤n^2*(c*k) := both.trans (by unfold c;exact le_of_eq (by ring))
  have le : n^2*n≤n^2*(K*c*k) := by
    calc
      _ = n^3 := by ring
      _ ≤ K*R.card := o.dense
      _ ≤ K*(n^2*(c*k)) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have r := Nat.le_of_mul_le_mul_left le (Nat.pow_pos pos)
  have kk : (K*c+1)*k ≤ n := Nat.mul_div_le n L
  rw [Nat.add_mul,Nat.one_mul] at kk
  have hk : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left
    (show K*c*k+k ≤ K*c*k+0 from (kk.trans r).trans (Nat.le_refl _)))
  rw [hk,Nat.mul_zero] at r
  omega

theorem web (d J:ℕ) (hj:0<J) :
    ∃N:ℕ,∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P A:ι→ℝ} {Y:ℝ→ℝ},
    N≤n → Input d J n E X Z P A Y → CapWebCount101.Panel d E X Z P → False :=
  CapWebCount101.web_count CapGrid101.grid d J hj
end
end CapFreeCount101
#print axioms CapFreeCount101.good_count
#print axioms CapFreeCount101.other_count
#print axioms CapFreeCount101.force
#print axioms CapFreeCount101.web
