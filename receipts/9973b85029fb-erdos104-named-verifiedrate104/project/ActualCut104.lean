import PacketMenu104
/-! A cutting of P may be used on the actual subrelation E provided
    (i) we charge its varying columns by the light bound on E, and
    (ii) its full columns use the larger ambient cap k*d and tail.
    No transfer of cut regularity to arbitrary subrelations is asserted. -/
namespace UnitCircleNetwork.Cutting
open T4
variable {X Y : Type} {m n k b r t a j w e C p u V d A : Nat}
  {P E : X → Y → Prop} {Bad Dense : X → X → Prop}

theorem subCount (h : Tail E Bad k b) (h' : Tail P Dense (k*d) b)
    (le : ∀ x y, E x y → P x y) (g : Cut P j t)
    (R : AtMost (fun _ : X => True) m) (C : AtMost (fun _ : Y => True) n)
    (k0 : k*d ≤ a) (ak : t*k ≤ a^2) (wb : n*b ≤ w^2) :
    AtMost (incidences E) ((2*a)*m+j*(2*(n+w))) := by
  obtain ⟨f,c⟩ := g
  apply bill f R
  intro i q p
  let A := fun x => f x=i
  let T := changes A P
  let V := fun x y => A x ∧ T y ∧ E x y
  have u : AtMost T (min t n) := by
    by_cases e : t≤n
    · rw [Nat.min_eq_left e]; exact c i
    · rw [Nat.min_eq_right (Nat.le_of_not_ge e)]; exact C.weaken fun _ _ => trivial
  have z := h.subset (E:=V) (fun _ _ e => e.2.2)
  have a' := Nat.le_trans (Nat.mul_le_mul_right k (Nat.min_le_left t n)) ak
  have w' := Nat.le_trans (Nat.mul_le_mul_right b (Nat.min_le_right t n)) wb
  have k := z.entries p u (fun _ _ t => t.1) (fun _ _ t => t.2.1) a' w'
  refine ((k.union (fullBill h' p C k0 wb)).increase ?_).weaken ?_
  rotate_left
  · rintro ⟨x,y⟩ ⟨l,e⟩
    by_cases d : ∀ z, A z → P z y
    · exact .inr ⟨l,d⟩
    · left
      have r : ∃ z, A z ∧ ¬P z y :=
        Classical.byContradiction fun no => d fun z g =>
          Classical.byContradiction fun t => no ⟨z,g,t⟩
      obtain ⟨z,w,t⟩ := r
      exact ⟨l,⟨x,z,l,w,le _ _ e,t⟩,e⟩
  · rw [Nat.mul_assoc]
    omega

theorem heightScale (pu : 0<u) (hn : 0<n) (ps : p^2≤n)
    (cap : (d^2)^u*n ≤ A^u*n^u) : d*p≤A*n := by
  have hd : d^2≤A*n := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt pu)).mp
    rw [Nat.mul_pow]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ hn) cap
  apply Strata.unsquare
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul hd ps)
  rw [Nat.mul_assoc,←Nat.pow_two]
  exact Nat.mul_le_mul_right _ (Nat.le_pow (by decide))

def activeCoeff (e C k V A : Nat) :=
  2*(2*(price C k*2+k*A) + 2^e*(2*(1+(V+1)*2)))

theorem subGain (h : Tail E Bad k b) (h' : Tail P Dense (k*d) b)
    (le : ∀ x y, E x y → P x y) (cap : (d^2)^u*n ≤ A^u*n^u) (g : Regular P e C)
    (hn : 0<n) (R : AtMost (fun _ : X => True) (n^2)) (N : AtMost (fun _ : Y => True) (n^2))
    (pu : 0<u) (z : b^u*n ≤ V^u*(n^4)^u) :
    ∃ W, AtMost (incidences E) W ∧
      W^gainExp e u*n ≤ activeCoeff e C k V A ^ gainExp e u * (n^3)^gainExp e u := by
  let j := 2*e+1
  let s := gainExp e u
  have pj : 0<j := Nat.succ_pos _
  have js : j≤s := Nat.le_trans (Nat.le_mul_of_pos_right j (by decide : 0<2))
    (Nat.le_mul_of_pos_right _ pu)
  have ps := Nat.lt_of_lt_of_le pj js
  obtain ⟨p,hp,pn,np⟩ := root_scale hn ps
  have hq := Nat.le_trans (Nat.pow_le_pow_right hp js) pn
  have l := Nat.le_trans (Nat.le_pow pj) hq
  have z' : b*(p^j)^2 ≤ V*n^4 := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt pu)).mp
    rw [Nat.mul_pow,Nat.mul_pow V,←Nat.pow_mul p,←Nat.pow_mul p]
    exact Nat.le_trans (Nat.mul_le_mul_left _ pn) z
  obtain ⟨w,wb,w'⟩ := pressure hq hp z'
  obtain ⟨t,pt,g₀,g₁⟩ := rounded (n^2) (Nat.pow_pos hp) (Nat.pow_le_pow_left l 2)
  obtain ⟨a,_,ak,au⟩ := allowance C k pt
  have psq : p^2≤n := by
    have low : 2≤s := Nat.le_trans (Nat.le_mul_of_pos_left 2 pj) (Nat.le_mul_of_pos_right _ pu)
    exact Nat.le_trans (Nat.pow_le_pow_right hp low) pn
  have ht := heightScale pu hn psq cap
  have iv := subCount h h' le (g (p^2) t (N.increase g₀) pt) R N
    (Nat.le_add_left (k*d) a) (Nat.le_trans ak (Nat.pow_le_pow_left (Nat.le_add_right a (k*d)) 2)) wb
  have a0 : a*p ≤ (price C k*2)*n := by
    apply Strata.unsquare
    rw [Nat.mul_pow,Nat.mul_pow (price C k*2)]
    have t' : a^2 ≤ price C k*t := au
    refine Nat.le_trans (Nat.mul_le_mul_right _ t') ?_
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ g₁)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_pow (by decide))
  have ax : (a+k*d)*p ≤ (price C k*2+k*A)*n := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc k d,Nat.mul_assoc k A]
    exact Nat.add_le_add a0 (Nat.mul_le_mul_left _ ht)
  have a' : (2*(a+k*d)*n^2)*p ≤ (2*(price C k*2+k*A))*n^3 := by
    rw [show 2*(a+k*d)*n^2*p=2*((a+k*d)*p)*n^2 by ac_rfl]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ax))
    exact Nat.le_of_eq (by rw [Nat.pow_succ n 2]; ac_rfl)
  have q : (p^2+1)^e ≤ 2^e*p^(2*e) := by
    rw [Nat.pow_mul,←Nat.mul_pow]
    have := Nat.pow_pos (n:=2) hp
    exact Nat.pow_le_pow_left (by omega) _
  have q' : (p^2+1)^e*(2*(n^2+w))*p ≤ 2^e*(2*(1+(V+1)*2))*n^3 := by
    calc
      _ ≤ (2^e*p^(2*e))*(2*(n^2+w))*p :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ q)
      _ = 2^e*(2*((n^2+w)*p^j)) := by unfold j; rw [Nat.pow_succ p (2*e)]; ac_rfl
      _ ≤ 2^e*(2*((1+(V+1)*2)*n^3)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ w')
      _ = _ := by ac_rfl
  refine ⟨_,iv,?_⟩
  have f := Nat.add_le_add a' q'
  rw [←Nat.add_mul,←Nat.add_mul] at f
  have i := saved (Nat.le_of_lt np) f
  rw [←Nat.mul_assoc 2 _ (n^3),Nat.mul_pow _ (n^3) s] at i
  exact i

theorem fullTail (rare : AtMost (incidences Dense) (m*d*n^2))
    (medium : ∀ x x', x≠x' → ¬Dense x x' → AtMost (fun y => P x y ∧ P x' y) (m*d))
    (large : ∀ x x', x≠x' → Dense x x' → AtMost (fun y => P x y ∧ P x' y) (m*n)) :
    Tail P Dense (m*d) (2*m^2*d^2*n^3) := by
  refine ⟨medium,?_⟩
  let Q := fun (x : X × X) y => x.1≠x.2 ∧ P x.1 y ∧ P x.2 y
  have z : AtMost (fun x : (X×X)×Y => incidences Dense x.1 ∧ Q x.1 x.2) (m*d*n^2*(m*n)) := by
    apply rows (Q:=Q) rare
    intro x hx
    by_cases h : x.1≠x.2
    · exact (large _ _ h hx).weaken (fun _ u => u.2)
    · exact emptyBound (fun _ u => h u.1)
  have h : m*d*n^2*(m*n) ≤ 2*m^2*d^2*n^3 := by
    rw [show m*d*n^2*(m*n) = m^2*d*n^3 by rw [Nat.pow_two m,Nat.pow_succ n 2];ac_rfl,
       Nat.mul_assoc 2,Nat.mul_assoc 2]
    have v := Nat.mul_le_mul_left (m^2) (Nat.mul_le_mul_right (n^3)
      (Nat.le_pow (a:=d) (by decide : 0<2)))
    rw [Nat.mul_assoc, Nat.mul_assoc (m^2) (d^2)]
    omega
  exact AtMost.pull (fun z : X×X×Y => ((z.1,z.2.1),z.2.2))
    (fun _ _ e => congrArg (fun z => (z.1.1,z.1.2,z.2)) e)
    (fun _ w => ⟨w.2.1,w.1,w.2.2⟩) (z.increase h)

theorem Control.actualTransfer {I J : Type} {P : I × J → Prop} (w : Control P)
    (m A v : Nat) (pv : 0<v) :
    ∃ s B : Nat, 0<s ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {n h : Nat}
        (p : X × X → I) (q : Y × Y → J)
        (Bad Dense : (X × X) → (X × X) → Prop),
      Labels X n → Labels Y n → Labels Z n → Latin H → 0<n → 0<h →
      (h^2)^v*n ≤ A^v*n^v →
      (∀ x x' y y' z, H x y z → H x' y' z → P (p (x,x'),q (y,y'))) →
      AtMost (incidences Bad) (m*h*n^3) → AtMost (incidences Dense) (m*h*n^2) →
      (∀ x x', x≠x' → ¬Bad x x' →
        AtMost (fun y => common H x y ∧ common H x' y) m) →
      (∀ x x', x≠x' → ¬Dense x x' →
        AtMost (fun y => P (p x,q y) ∧ P (p x',q y)) (m*h)) →
      (∀ x x', x≠x' → Dense x x' →
        AtMost (fun y => P (p x,q y) ∧ P (p x',q y)) (m*n)) →
      ∃ L, AtMost (entries H) L ∧ L^s*n ≤ B^s*(n^2)^s := by
  obtain ⟨e,c,g⟩ := w
  let u := gainExp e v
  let C := activeCoeff e c m (2*m^2*A) A
  have pu : 0<u := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by decide)) pv
  refine ⟨2*max u v,2*(C+2*A),by omega,?_⟩
  intro X Y Z H n h p q Bad Dense hx hy hz lat hn _ cap hit small rare light medium large
  let T := fun x y => P (p x,q y)
  have le : ∀ x y, common H x y → T x y := by
    rintro x y ⟨z,l,r⟩
    exact hit _ _ _ _ z l r
  have lift : ∀ {x x' : X × X} {n : Nat}, AtMost (fun y => T x y ∧ T x' y) n →
      AtMost (fun y => common H x y ∧ common H x' y) n :=
    fun t => t.weaken (fun _ r => ⟨le _ _ r.1,le _ _ r.2⟩)
  obtain ⟨b,t,r⟩ := twoTail (P:=common H) hn cap small rare light
    (fun x y h _ d => lift (medium x y h d)) (fun x y h _ d => lift (large x y h d))
  let b' := 2*m^2*h^2*n^3
  have s : b'^v*n ≤ (2*m^2*A)^v*(n^4)^v := by
    calc
      _ = ((2*m^2)*n^3)^v*((h^2)^v*n) := by
        unfold b'
        rw [←Nat.mul_assoc,←Nat.mul_pow]; congr 2; ac_rfl
      _ ≤ ((2*m^2)*n^3)^v*(A^v*n^v) := Nat.mul_le_mul_left _ cap
      _ = _ := by rw [←Nat.mul_pow,←Nat.mul_pow,←Nat.mul_pow,Nat.pow_succ n 3]; congr 1; ac_rfl
  have wide : Tail T Dense (m*h) b' := fullTail rare medium large
  have f : Tail T Dense (m*h) (max b b') := ⟨wide.light,wide.heavy.increase (Nat.le_max_right _ _)⟩
  have a : Tail (common H) Bad m (max b b') := ⟨light,t.heavy.increase (Nat.le_max_left _ _)⟩
  have z : (max b b')^v*n ≤ (2*m^2*A)^v*(n^4)^v := by
    rcases Nat.le_total b b' with l|l
    · rwa [Nat.max_eq_right l]
    · rwa [Nat.max_eq_left l]
  have G : GoodCount (common H) n u C := subGain a f le cap (C:=c) (e:=e)
    (fun _ _ => g p q) hn (labelSquare hx) (labelSquare hy) pv z
  exact table (E:=fun _ _ => False) hz lat hn pu pv cap (emptyBound (fun _ t => t))
    (fun _ _ _ _ z a b _ _ => ⟨z,a,b⟩) G

end UnitCircleNetwork.Cutting
