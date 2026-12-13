import CapChordTrim101
import CapGridPaths101

namespace CapChordGrid101
open CapChordData101 CapAnnulusAxis101 CapProbe101 CapBandPoly101
open CapGridCount101 (group in_group size)
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {ι α β:Type} {E F G:Finset ι} {n m D J L p K:ℕ} {X Z P a:ι→ℂ} {Y:ℂ→ℂ}

open CapGridPaths101 (rich losses choose_paths)
open CapGridTrim101 (affordable)
variable {u v:Axis D m n} {w:ℂ→Axis D m n}

def paths (G:Finset ι) (Z:ι→ℂ) :=
  (G ×ˢ G).filter fun r => r.1≠r.2 ∧ Z r.1=Z r.2

@[simp] theorem in_paths {r:ι×ι} : r∈paths G Z ↔ Path G Z r := by
  simp [CapChordGrid101.Path,paths,and_assoc]

theorem cauchy (G:Finset ι) (Z:ι→ℂ) :
    G.card^2≤(G.image Z).card*((paths G Z).card+G.card) := by
  let s := G.image Z
  let f (z:ℂ) := G.filter fun i => Z i=z
  let H := (G ×ˢ G).filter fun r => Z r.1=Z r.2
  have into : Set.MapsTo Z G s := fun i hi => mem_image_of_mem Z hi
  have mass : G.card=∑z∈s,(f z).card := card_eq_sum_card_fiberwise into
  have hm : Set.MapsTo (fun r:ι×ι => Z r.1) H s :=
    fun _ hr => into (mem_product.mp (mem_filter.mp hr).1).1
  have eq : H.card=∑z∈s,(f z).card^2 := by
    rw [card_eq_sum_card_fiberwise hm]
    apply sum_congr rfl
    intro z _
    have he : H.filter (fun r => Z r.1=z)=f z ×ˢ f z := by
      ext r
      simp only [H,f,mem_filter,mem_product]
      grind
    rw [he,card_product,pow_two]
  have small : H.card≤(paths G Z).card+G.card := by
    let diag := G.image fun i => (i,i)
    have sub : H⊆paths G Z ∪ diag := by
      intro r hr
      obtain ⟨m,h⟩ := mem_filter.mp hr
      obtain ⟨ml,mr⟩ := mem_product.mp m
      apply mem_union.mpr
      by_cases ne:r.1=r.2
      · exact .inr (mem_image.mpr ⟨r.1,ml,Prod.ext rfl ne⟩)
      exact .inl (in_paths.mpr ⟨ml,mr,ne,h⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  apply le_trans _ (Nat.mul_le_mul_left _ small)
  rw [mass,eq]
  simpa [s] using sum_mul_sq_le_sq_mul_sq s (fun _ => 1:ℂ→ℕ) (fun z => (f z).card)

theorem path_mass (h:Input D J n E X Z P a Y) (hj:0<J)
    (hg:G⊆E) (den:n^2≤2*J*G.card) (hn:8*J^2≤n) :
    n^3 ≤ 8*J^2*(paths G Z).card := by
  have sz : G.card ≤ n^2 := by
    apply (card_le_card hg).trans
    rw [pow_two]
    apply le_trans _ (Nat.mul_le_mul h.nx h.nz)
    rw [←card_product]
    exact card_le_card_of_injOn _ (fun x hx => mem_product.mpr
      ⟨mem_image_of_mem X hx,mem_image_of_mem Z hx⟩) h.xz
  have z : (G.image Z).card≤n := (card_le_card (image_mono Z hg)).trans h.nz
  have hi : n*n^3 ≤ n*(4*J^2*((paths G Z).card+n^2)) := by
    calc
      n*n^3=(n^2)^2 := by ring
      _ ≤ (2*J*G.card)^2 := Nat.pow_le_pow_left den _
      _ = 4*J^2*G.card^2 := by ring
      _ ≤ 4*J^2*((G.image Z).card*((paths G Z).card + G.card)) :=
          Nat.mul_le_mul_left _ (cauchy G Z)
      _ ≤ 4*J^2*(n*((paths G Z).card+n^2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul z (Nat.add_le_add_left sz _))
      _ = _ := by ring
  have hpos : 0<n := (show 0<8*J^2 by positivity).trans_le hn
  have hh := Nat.le_of_mul_le_mul_left hi hpos
  have hh' : 8*J^2*n^2≤n^3 := (Nat.mul_le_mul_right _ hn).trans (le_of_eq (by ring))
  nlinarith only [hh,hh']

def code (X Z P:ι→ℂ) (u v:Axis D m n) (r:ι×ι) :=
  ((P r.1,P r.2,v.key (Z r.1)),
    u.key (X r.1),u.key (X r.2))

theorem patterns {f:ℂ→Band→Finset Band} (h:Input D J n E X Z P a Y) (hh:Panels E X Z P a u v w) (hg:G⊆E)
    (hf:∀p i,(f p i).card≤price D J^2)
    (hn:∀x∈G,u.key (X x)∈f (P x) (v.key (Z x))) :
    ((paths G Z).image (code X Z P u v)).card ≤
      (price D J)^4 * (n^2 * (n/m+1)) := by
  let H := (E.image P) ×ˢ ((E.image P) ×ˢ v.U)
  have hhcard : H.card≤n^2*(n/m+1) := by
    have hw:=v.count.trans (Nat.le_succ _)
    unfold H
    rw [card_product,card_product,pow_two,Nat.mul_assoc]
    exact Nat.mul_le_mul h.np (Nat.mul_le_mul h.np hw)
  apply le_trans _ (Nat.mul_le_mul_left _ hhcard)
  apply size Prod.fst
  · intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨e,e',_,_⟩ := in_paths.mp hr
    exact mem_product.mpr ⟨mem_image_of_mem P (hg e),mem_product.mpr
      ⟨mem_image_of_mem P (hg e'),v.mem _ (hh.z _ (hg e))⟩⟩
  intro b _
  have upper : (f b.1 b.2.2 ×ˢ f b.2.1 b.2.2).card≤price D J^4 := by
    rw [card_product]
    exact (Nat.mul_le_mul (hf _ _) (hf _ _)).trans (le_of_eq (by ring))
  apply le_trans _ upper
  apply card_le_card_of_injOn Prod.snd
  · intro a ha
    obtain ⟨h₁,he⟩ := in_group.mp ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h₁
    obtain ⟨e,e',_,eq⟩ := in_paths.mp hr
    rw [←he]
    apply mem_product.mpr
    exact ⟨hn _ e,by simpa only [code,eq] using hn _ e'⟩
  intro x hx y hy eq
  exact Prod.ext ((in_group.mp hx).2.trans (in_group.mp hy).2.symm) eq

def len (D J L:ℕ) := 32*J^2*L*(price D J)^4+1

theorem density {f:ℂ→Band→Finset Band} (h:Input D J n E X Z P a Y)
    (hh:Panels E X Z P a u v w) (hj:0<J) (hg:G⊆E) (den:n^2≤2*J*G.card) (hn:8*J^2≤n)
    (hf:∀p i,(f p i).card≤price D J^2)
    (hs:∀x∈G,u.key (X x)∈f (P x) (v.key (Z x)))
    (hm:m=len D J L) (hn':m≤n) :
    n^3 ≤ 16*J^2*(rich (paths G Z) (code X Z P u v) L).card := by
  have lb := path_mass h hj hg den hn
  have qr := patterns h hh hg hf hs
  have pos : 0<m := by rw [hm];unfold len;omega
  have ub : 16*J^2*(L*((paths G Z).image (code X Z P u v)).card) ≤ n^3 := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ ≤ 16*J^2*(L*((price D J)^4*(n^2*(n/m+1))))*m := by gcongr
      _ = (16*J^2*L*(price D J)^4)*n^2*((n/m+1)*m) := by ring
      _ ≤ (16*J^2*L*(price D J)^4)*n^2*(2*n) :=
        Nat.mul_le_mul_left _ (affordable pos hn')
      _ = n^3*(32*J^2*L*(price D J)^4) := by ring
      _ ≤ n^3*m := Nat.mul_le_mul_left _ (by rw [hm];unfold len;omega)
  have split := Nat.mul_le_mul_left (8*J^2) (losses (paths G Z) (code X Z P u v) L)
  rw [Nat.mul_add] at split
  rw [show 16*J^2=2*(8*J^2) by ring,Nat.mul_assoc] at ub ⊢
  omega

end
end CapChordGrid101
#print axioms CapChordGrid101.path_mass
#print axioms CapChordGrid101.patterns
#print axioms CapChordGrid101.density
