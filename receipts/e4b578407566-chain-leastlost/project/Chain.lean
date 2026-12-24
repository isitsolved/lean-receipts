import Std

/- Witnesses in the prefix of a hypothetical realization.
   All positions in the second block are measured relative to 2f.
   A = early unit mask. L = J or Q. H = projected reverse mask.
   T = presence of PQ. Rows and the last position 3f are hypotheses.
   This file does not establish the reversal reduction. -/
namespace Letac.Chain

abbrev Mask := Nat → Prop
def Hit (A B : Mask) (i : Nat) : Prop :=
  ∃ x y, A x ∧ B y ∧ x + y = i

def Extra (L H : Mask) (i : Nat) : Prop := H i ∧ ¬ L i
def Lost (L H : Mask) (i : Nat) : Prop := L i ∧ ¬ H i

structure Data where
  f : Nat
  s : Nat
  A : Mask
  L : Mask
  H : Mask
  W : Mask
  T : Mask
  order : s ≤ f
  hit0 : A 0
  -- A shifted Q at the first S precedes it and fails to transfer.
  loss : ∃ u v, 0 < u ∧ A u ∧ u + v = s ∧ Lost L H v
  -- The rows below s with a J or Q present are ordinary and have one H pair.
  ordinary : ∀ i, i < s → L i → Hit A H i ∧ ¬ T i
  -- At an extra H before s, either a W pair occurs or there is
  -- an earlier ordinary pair of which the second label failed to transfer.
  move : ∀ i, i < s → Extra L H i → Hit A W i ∨ Hit A L i
  noCollision : ∀ i, i < s → H i → ∀ x y, 0 < x → A x → x + y = i → ¬ H y
  singleL : ∀ i, i < s → L i → ∀ x y, 0 < x → A x → x + y = i → ¬ L y
  wForces : ∀ i, i < s → Hit A W i → T i
  -- If S starts before 3f, three FQ pairs give at least two distinct shifts.
  earlier : s < f → ∃ u v, 0 < u ∧ 0 < v ∧ u ≠ v ∧ A u ∧ A v ∧ u < f ∧ v < f
  -- The PJ pair at 2f together with the absent PQ at 3f gives a return.
  returnShift : ∃ k, 0 < k ∧ k < f ∧ A k ∧ T (f-k)

variable (d : Data)

theorem leastLost (m : Nat) (hm : Lost d.L d.H m) :
    ∃ n, n ≤ m ∧ Lost d.L d.H n ∧ ∀ t < n, ¬ Lost d.L d.H t := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∃ t, t < m ∧ Lost d.L d.H t
    · obtain ⟨t, hlt, ht⟩ := h
      obtain ⟨n, hn, h1, h2⟩ := ih t hlt ht
      exact ⟨n, by omega, h1, h2⟩
    · exact ⟨m, Nat.le_refl _, hm, fun t ht h0 => h ⟨t, ht, h0⟩⟩

theorem displaced (n : Nat) (hn : n < d.s) (hl : Lost d.L d.H n) :
    ∃ x r, 0 < x ∧ d.A x ∧ x+r = n ∧ Extra d.L d.H r ∧ ¬ d.W r := by
  obtain ⟨⟨x, r, hx, hr, he⟩, ht⟩ := d.ordinary n hn hl.1
  have hp : 0 < x := by
    by_cases hz : x = 0
    · have h : n = r := by omega
      exact False.elim (hl.2 (h.symm ▸ hr))
    · omega
  exact ⟨x, r, hp, hx, he, ⟨hr, d.singleL n hn hl.1 x r hp hx he⟩,
    fun hw => ht (d.wForces n hn ⟨x, r, hx, hw, he⟩)⟩

theorem origin (n r : Nat) (hn : n < d.s) (hr : r < n)
    (hmin : ∀ t < n, ¬ Lost d.L d.H t)
    (he : Extra d.L d.H r) (hw : ¬ d.W r) :
    ∃ y t, 0 < y ∧ d.A y ∧ d.W t ∧ y+t = r := by
  rcases d.move r (by omega) he with h|h
  · obtain ⟨y, t, hy, ht, heq⟩ := h
    have hp : 0 < y := by
      by_cases hz : y = 0
      · have : r = t := by omega
        exact False.elim (hw (this.symm ▸ ht))
      · omega
    exact ⟨y, t, hp, hy, ht, heq⟩
  · obtain ⟨y, t, hy, ht, heq⟩ := h
    have hp : 0 < y := by
      by_cases hz : y = 0
      · have : r = t := by omega
        exact False.elim (he.2 (this.symm ▸ ht))
      · omega
    exact False.elim (hmin t (by omega)
      ⟨ht,d.noCollision r (by omega) he.1 y t hp hy heq⟩)

theorem chain :
    ∃ u x y t n, 0 < u ∧ 0 < x ∧ 0 < y ∧ d.A u ∧ d.A x ∧ d.A y ∧
      d.W t ∧ x+y+t = n ∧ Lost d.L d.H n ∧ u+n ≤ d.s ∧
      (∀ j < n, ¬ Lost d.L d.H j) := by
  obtain ⟨u,v,hu,ha,hv,h0⟩ := d.loss
  obtain ⟨n, hnv, hl, hmin⟩ := leastLost d v h0
  have hn : n < d.s := by omega
  obtain ⟨x,r,hx,hax,hxr,he,hw⟩ := displaced d n hn hl
  obtain ⟨y,t,hy,hay,hwt,hyt⟩ := origin d n r hn (by omega) hmin he hw
  exact ⟨u,x,y,t,n,hu,hx,hy,ha,hax,hay,hwt,by omega,hl,by omega,hmin⟩

theorem additiveGap :
    ∃ u x y t n, 0 < u ∧ 0 < x ∧ 0 < y ∧ d.A u ∧ d.A x ∧ d.A y ∧
      d.W t ∧ x+y+t = n ∧ ¬ d.A (x+y) ∧ Lost d.L d.H n ∧ u+n ≤ d.s ∧
      (∀ j < n, ¬ Lost d.L d.H j) := by
  obtain ⟨u,v,hu,ha,hv,h0⟩ := d.loss
  obtain ⟨n, hnv, hl, hmin⟩ := leastLost d v h0
  have hn : n < d.s := by omega
  obtain ⟨x,r,hx,hax,hxr,he,hw⟩ := displaced d n hn hl
  obtain ⟨y,t,hy,hay,hwt,hyt⟩ := origin d n r hn (by omega) hmin he hw
  have hole : ¬ d.A (x+y) := by
    intro had
    have hT := d.wForces n hn ⟨x+y,t,had,hwt,by omega⟩
    exact (d.ordinary n hn hl.1).2 hT
  exact ⟨u,x,y,t,n,hu,hx,hy,ha,hax,hay,hwt,by omega,hole,hl,by omega,hmin⟩

theorem notClosed (cl : ∀ x y, d.A x → d.A y → x+y < d.f → d.A (x+y)) : False := by
  obtain ⟨u,x,y,t,n,hu,_,_,_,ha,hb,_,he,hgap,_,hs,_⟩ := additiveGap d
  have := d.order
  exact hgap (cl x y ha hb (by omega))

theorem spacing (g : Nat) (bound : ∀ j, 0 < j → d.A j → g ≤ j) :
    3*g ≤ d.s ∧ 3*g ≤ d.f := by
  obtain ⟨u,x,y,t,n,hu,hx,hy,ha,hax,hay,_,he,_,hs,_⟩ := chain d
  have hu' := bound u hu ha
  have hx' := bound x hx hax
  have hy' := bound y hy hay
  have := d.order
  omega

theorem twoShifts :
    ∃ u v, 0 < u ∧ 0 < v ∧ u ≠ v ∧ d.A u ∧ d.A v ∧ u < d.f ∧ v < d.f := by
  by_cases hs : d.s < d.f
  · exact d.earlier hs
  have := d.order
  obtain ⟨u,v,hu,ha,hv,hl⟩ := d.loss
  obtain ⟨k,hk,hkf,hak,ht⟩ := d.returnShift
  obtain ⟨x,r,hx,_,hxv,_,_⟩ := displaced d v (by omega) hl
  have hb := (d.ordinary v (by omega) hl.1).2
  have hne : u ≠ k := by
    intro he
    have h : d.f-k = v := by omega
    exact hb (h ▸ ht)
  exact ⟨u,k,hu,hk,hne,ha,hak,by omega,hkf⟩

theorem shiftFromPair (A B C D : Mask) (f i j : Nat)
    (hb : B j) (hc : C i) (hij : i+j=f) (hp : 0<i)
    (hD : ¬ Hit C D f)
    
    (hd : ∀ v, v < f → Hit C B v → Hit A D v) (hc0 : C 0) :
    ∃ k, 0 < k ∧ k < f ∧ A k ∧ Hit C D (f-k) := by
  obtain ⟨k,m,hk,hm,he⟩ := hd j (by omega) ⟨0,j,hc0,hb,by omega⟩
  have hk0 : 0 < k := by
    by_cases hz : k = 0
    · exact False.elim (hD ⟨i,m,hc,hm,by omega⟩)
    · omega
  exact ⟨k,hk0,by omega,hk,i,m,hc,hm,by omega⟩

theorem twoLowerBounds (g m : Nat) (bound : ∀ j, 0 < j → d.A j → g ≤ j)
    (low : ∀ n, n < d.s → Lost d.L d.H n → (∀ j < n, ¬ Lost d.L d.H j) → m ≤ n) :
    m+g ≤ d.s ∧ 3*g ≤ d.s ∧ d.s ≤ d.f := by
  obtain ⟨u,x,y,t,n,hu,hx,hy,ha,hax,hay,_,he,hl,hs,hmin⟩ := chain d
  have hlb := low n (by omega) hl hmin
  have hu' := bound u hu ha
  exact ⟨by omega,(spacing d g bound).1,d.order⟩

/-- If B_n is a bit and D_n=0, one of two coefficients of a
nonnegatively weighted square of U-1 is negative. -/
theorem squareSign (b v ab bq abq : Int)
    (mask : ab ≤ 1) (occ : b ≤ v)
    (hB : bq = -1 + b) (hAB : abq = ab - 2*v) :
    bq < 0 ∨ abq < 0 := by omega

theorem firstNegative (m atA atB left right common : Int)
    (p : 0 < m) (ha : atA = left - m) (hb : atB = right - m)
    (na : 0 ≤ atA) (nb : 0 ≤ atB) (nv : common ≤ 1)
    (decomp : left + right - m ≤ common) :
    m = 1 ∧ left = 1 ∧ right = 1 ∧ common = 1 ∧ atA = 0 ∧ atB = 0 := by
  omega

theorem ratioSpacing (dlt m g g' u n s f i k : Nat)
    (hm : min g g' + dlt ≤ m) (hi : m ≤ i) (hk : dlt ≤ k)
    (hneg : i+k ≤ n) (hu : g ≤ u) (hs : u+n ≤ s) (hf : s ≤ f) :
    g + min g g' + 2*dlt ≤ f := by omega

/-- The diagonal m+d is occupied. Here v,w are the two
offsets at the first negative coefficient, and p stands for the
presence of a PQ pair at m+d. -/
theorem occupied (v w d : Nat) (p : Prop) (ne : v ≠ w)
    (hv : v = 0 ∨ d ≤ v) (hw : w = 0 ∨ d ≤ w)
    (left0 : v = 0 → p) (right0 : w = 0 → p)
    (left : d < v → p) (right : d < w → p) : p := by
  by_cases a : v = 0
  · exact left0 a
  by_cases b : w = 0
  · exact right0 b
  by_cases c : d < v
  · exact left c
  exact right (by omega)

theorem shiftWitness (x m v d : Nat) (a c b : Mask)
    (eq : x+v = m) (lt : d < v) (hx : a x)
    (hc : ∀ i, a i → i+d < m → c (i+d)) (hv : b v) :
    Hit c b (m+d) :=
  ⟨x+d,v,hc x hx (by omega),hv,by omega⟩

theorem strictSpacing (dlt m g g' u n s f i k : Nat) (p : Mask)
    (hm : min g g' + dlt ≤ m) (hi : m ≤ i) (hk : dlt ≤ k)
    (hneg : i+k ≤ n) (hu : g ≤ u) (hs : u+n ≤ s) (hf : s ≤ f)
    (hpos : p (m+dlt)) (hzero : ¬ p n) :
    m+dlt < n ∧ g + min g g' + 2*dlt < s ∧ g + min g g' + 2*dlt < f := by
  have h : m+dlt ≠ n := fun h => hzero (h ▸ hpos)
  omega

end Letac.Chain
#print axioms Letac.Chain.leastLost
#print axioms Letac.Chain.displaced
#print axioms Letac.Chain.origin
#print axioms Letac.Chain.chain
#print axioms Letac.Chain.spacing
#print axioms Letac.Chain.twoShifts
#print axioms Letac.Chain.shiftFromPair
#print axioms Letac.Chain.additiveGap
#print axioms Letac.Chain.notClosed
#print axioms Letac.Chain.twoLowerBounds
#print axioms Letac.Chain.squareSign
#print axioms Letac.Chain.firstNegative
#print axioms Letac.Chain.ratioSpacing
#print axioms Letac.Chain.occupied
#print axioms Letac.Chain.shiftWitness
#print axioms Letac.Chain.strictSpacing
