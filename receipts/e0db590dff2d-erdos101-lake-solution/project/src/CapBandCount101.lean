import CapBandPoly101

namespace CapBandCount101
open CapGapRadii101 CapBandPoly101 CapProbe101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {d m n k:ℕ} {α β ι:Type} {S:Finset α} {T:Finset β}
  {A:α→Band} {B:β→Band} {P:ℂ→ℂ→ℂ}

def Ply (d m:ℕ) (S:Finset α) (A:α→Band) :=
  ∀x:ℂ,(S.filter (fun a=>(A a).halo (width d) x)).card≤m

def blocks (d:ℕ) (S:Finset α) (A:α→Band) (U:Finset ℂ) :=
  U.biUnion (fun x=>S.filter (fun a=>(A a).halo (width d) x))

theorem union_le [DecidableEq β] {f:α→Finset β} (hs:S.card≤n) (h:∀i∈S,(f i).card≤m) :
    (S.biUnion f).card≤n*m := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑_i∈S,m:=sum_le_sum h
    _ = S.card*m:=by simp
    _ ≤ _:=Nat.mul_le_mul_right _ hs

theorem insides {x:ℂ} {i:α} {U:Finset ℂ} (hx:x∈U) (hi:i∈S)
    (hh:(A i).halo (width d) x) : i∈blocks d S A U:=
  mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hi,hh⟩⟩

theorem collect (nz:∃x y,P x y≠0) (low:Roots d P) (rev:Roots d (fun y x=>P x y))
    (tame:Ply d m T B) :
    ∃Z:Finset ℂ,Z.card≤d ∧ ∃Y:ℂ→Finset β, (∀x,(Y x).card≤d*m) ∧
      ∀x b,b∈T → (∃y,(B b).halo (width d) y ∧ P x y=0) → x∈Z ∨ b∈Y x := by
  obtain ⟨x,y,hxy⟩:=nz
  obtain ⟨Z,hZ,h⟩:=rev y ⟨x,hxy⟩
  have go (a:ℂ):∃U:Finset β,U.card≤d*m ∧
      ∀b∈T, (∃z,(B b).halo (width d) z ∧ P a z=0) → a∈Z ∨ b∈U:=by
    by_cases he:a∈Z
    · exact ⟨∅,by simp,fun _ _ _=>.inl he⟩
    obtain ⟨Y,hy,g⟩:=low a ⟨y,fun e=>he (h a e)⟩
    refine ⟨blocks d T B Y,union_le hy (fun z _=>tame z),?_⟩
    rintro b hb ⟨z,hz,eq⟩
    exact .inr (insides (g z eq) hb hz)
  choose Y u v using go
  exact ⟨Z,hZ,Y,u,v⟩
def price (d m:ℕ) := d*m+2*(probesN d+1)*(d*m)

theorem swept (nz:∃x y,P x y≠0) (low:Roots d P) (rev:Roots d (fun y x=>P x y))
    (ta:Ply d m S A) (tb:Ply d m T B) (hs:S.card≤n) (ht:T.card≤n) :
    ∃Z:Finset (α×β), Z.card≤price d m*n ∧
      ∀a∈S,∀b∈T,Strike d P (A a) (B b) → (a,b)∈Z := by
  obtain ⟨Z,hZ,Y,hy,cover⟩:=collect nz low rev tb
  let L:=blocks d S A Z
  let R:=fun a=>((nodes d (A a)).biUnion Y).image (Prod.mk a)
  refine ⟨L×ˢT ∪ S.biUnion R,?_,?_⟩
  · have hh:L.card≤d*m:=union_le hZ (fun x _=>ta x)
    have rr:∀a∈S,(R a).card≤2*(probesN d+1)*(d*m):=
      fun a _=>card_image_le.trans (union_le (size d (A a)) (fun x _=>hy x))
    apply (card_union_le _ _).trans
    rw [card_product,price,add_mul,mul_comm (2*(probesN d+1)*(d*m))]
    exact Nat.add_le_add (Nat.mul_le_mul hh ht) (union_le hs rr)
  rintro a ha b hb ⟨x,hx,t⟩
  rcases cover x b hb t with hz|hz
  · exact mem_union.mpr (.inl (mem_product.mpr ⟨insides hz ha (padded_node hx),hb⟩))
  exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨a,ha,
    mem_image_of_mem (Prod.mk a) (mem_biUnion.mpr ⟨x,hx,hz⟩)⟩))

theorem grid {p:Poly} (nz:p≠0) (hd:p.totalDegree≤d)
    (ta:Ply d m S A) (tb:Ply d m T B) (hs:S.card≤n) (ht:T.card≤n)
    {E:Finset ι} (x y:ι→ℂ) (i:ι→α) (j:ι→β)
    (hx:∀e∈E,i e∈S ∧ (A (i e)).core (x e))
    (hy:∀e∈E,j e∈T ∧ (B (j e)).core (y e))
    (h:∀e∈E,ev p (x e) (y e)=0) :
    (E.image (fun e=>(i e,j e))).card ≤ 2*price d m*n := by
  obtain ⟨a,b⟩:=both hd
  have w:=witness nz
  obtain ⟨L,hL,left⟩:=swept w a b ta tb hs ht
  have w':∃y x,ev p x y≠0:=by obtain ⟨x,y,r⟩:=w;exact ⟨y,x,r⟩
  obtain ⟨R,hR,right⟩:=swept (P:=fun y x=>ev p x y) w' b a tb ta ht hs
  have sub:E.image (fun e=>(i e,j e)) ⊆ L∪R.image Prod.swap:=by
    intro z hz
    obtain ⟨e,he,rfl⟩:=mem_image.mp hz
    rcases CapBandPoly101.trigger hd (hx e he).2 (hy e he).2 (h e he) with hl|hr
    · exact mem_union.mpr (.inl (left _ (hx e he).1 _ (hy e he).1 hl))
    exact mem_union.mpr (.inr (mem_image.mpr ⟨_,right _ (hy e he).1 _ (hx e he).1 hr,rfl⟩))
  apply (card_le_card sub).trans
  rw [two_mul,add_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add hL (card_image_le.trans hR))
end
end CapBandCount101
#print axioms CapBandCount101.collect
#print axioms CapBandCount101.swept
#print axioms CapBandCount101.grid
