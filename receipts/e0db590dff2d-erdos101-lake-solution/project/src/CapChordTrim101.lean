import CapChordGridInput101

namespace CapChordGrid101
open CapChordData101 CapAnnulusAxis101 CapProbe101 CapBandPoly101
open CapGridCount101 (group in_group size)
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {ι α β:Type} {E F G:Finset ι} {n m D J L p K:ℕ} {X Z P a:ι→ℂ} {Y:ℂ→ℂ}

open CapAnnulusSelect101 (fib_inj)
open CapGridTrim101 (next next_size miss trim reverse affordable)

variable {u v:Axis D m n} {w:ℂ→Axis D m n} {W:ℕ}

theorem bucket (hx:Set.InjOn X E) (he:∀a∈E,X a∈u.S) (i:Band) :
    (group E (fun x => u.key (X x)) i).card≤m := by
  apply le_trans _ (u.cap i)
  refine card_le_card_of_injOn X ?_ (hx.mono (fun _ h => (in_group.mp h).1))
  intro j hj
  obtain ⟨ma,eq⟩ := in_group.mp hj
  exact mem_filter.mpr ⟨he j ma,eq⟩

theorem chain {u v z:ι→Band} (uv:(E.image fun a => (u a,v a)).card≤W)
    (vz:(E.image fun a => (v a,z a)).card≤W)
    (bu:∀i,(group E u i).card≤m) (bv:∀i,(group E v i).card≤m) (t:ℕ) :
    ∃f:Band→Finset Band, (∀i,(f i).card≤t^2) ∧ t*(E.filter fun a => z a ∉ f (u a)).card≤2*W*m := by
  let f := fun i => (next E u v t i).biUnion (next E v z t)
  have card (i) : (f i).card≤t^2 := by
    calc
      (f i).card ≤ ∑ j∈next E u v t i,(next E v z t j).card := card_biUnion_le
      _ ≤ ∑ _∈next E u v t i,t := sum_le_sum (fun j _ => next_size _ _ _ _ _)
      _ ≤ t^2 := by simp only [sum_const,nsmul_eq_mul,pow_two];exact Nat.mul_le_mul_right _ (next_size _ _ _ _ _)
  refine ⟨f,card,?_⟩
  have sub : (E.filter fun a => z a∉f (u a)) ⊆ miss E u v t ∪ miss E v z t := by
    intro i hi
    obtain ⟨mi,no⟩ := mem_filter.mp hi
    apply mem_union.mpr
    by_cases h:v i∈next E u v t (u i)
    · exact .inr (mem_filter.mpr ⟨mi,fun hz => no (mem_biUnion.mpr ⟨v i,h,hz⟩)⟩)
    exact .inl (mem_filter.mpr ⟨mi,h⟩)
  apply (Nat.mul_le_mul_left t ((card_le_card sub).trans (card_union_le _ _))).trans
  rw [Nat.mul_add]
  exact (Nat.add_le_add (trim (W:=W) bu uv t) (trim (W:=W) bv vz t)).trans (le_of_eq (by ring))


def factor (d:ℕ) := 2*CapBandCount101.price d 1+1
def price (D J:ℕ) := 8*J*factor D

open MvPolynomial in
def shift (q:ℂ) (f:Poly) : Poly:=sub (MvPolynomial.X false) (C q*MvPolynomial.X false+MvPolynomial.X true) f

theorem shifted (q:ℂ) (f:Poly) (x b:ℂ) : ev (shift q f) x b=ev f x (q*x+b):=by
  rw [shift,substituted]
  simp [ev,atXY]

theorem line_grid (vx:∀i∈E,Y (X i)=P i*X i+a i) (fx:Curve D E X Y)
    (hX:∀i∈E,X i∈u.S) (ha:∀i∈E,a i∈(w (P i)).S) (q:ℂ):
    ((group E P q).image (fun i=>(u.key (X i),(w q).key (a i)))).card≤factor D*(n/m+1):=by
  obtain ⟨f,nf,df,ef⟩:=fx
  have nz:shift q f≠0:=by
    obtain ⟨x,y,e⟩:=witness nf
    intro h
    apply e
    have e':=shifted q f x (y-q*x)
    rw [add_sub_cancel,h] at e'
    exact e'.symm.trans (by simp [ev])
  have deg:(shift q f).totalDegree≤D:=by
    unfold shift
    apply bounded df _ _ (by simp)
    apply (MvPolynomial.totalDegree_add _ _).trans
    exact max_le ((MvPolynomial.totalDegree_mul _ _).trans (by simp)) (by simp)
  have sub:2*CapBandCount101.price D 1*(n/m)≤factor D*(n/m+1):=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  apply le_trans _ sub
  apply CapBandCount101.grid nz deg u.ply (w q).ply u.count (w q).count X a
  · intro e he
    have h:=hX e (in_group.mp he).1
    exact ⟨u.mem _ h,u.hit _ h⟩
  · intro e he
    obtain ⟨h,e'⟩:=in_group.mp he
    have hx:=ha e h
    rw [e'] at hx
    exact ⟨(w q).mem _ hx,(w q).hit _ hx⟩
  intro e he
  obtain ⟨h,e'⟩:=in_group.mp he
  rw [shifted,←e',←vx e h]
  exact ef e h

theorem branches (h:Input D J n E X Z P a Y) (hh:Panels E X Z P a u v w) (t:ℕ) (q:ℂ) :
    ∃f:Band→Finset Band,(∀i,(f i).card≤t^2) ∧
    t*((group E P q).filter fun e => u.key (X e) ∉ f (v.key (Z e))).card
      ≤ 2*(factor D*(n/m+1))*m := by
  have z:=line_grid h.vz h.fz hh.z hh.b q
  have x:=line_grid h.vx h.fx hh.x hh.b q
  have hZ (i) (hi:i∈group E P q):=hh.z i (in_group.mp hi).1
  have ha (i) (hi:i∈group E P q):a i∈(w q).S:=by
    rw [←(in_group.mp hi).2]
    exact hh.b i (in_group.mp hi).1
  exact chain z (reverse x) (bucket (fib_inj h.zp) hZ) (bucket (fib_inj h.mp) ha) t
theorem steer (h:Input D J n E X Z P a Y) (hh:Panels E X Z P a u v w) (_hj:0<J) (hm:0<m) (hn:m≤n) :
    ∃(G:Finset ι) (f:ℂ→Band→Finset Band), G⊆E ∧ n^2≤2*J*G.card ∧
      (∀p i,(f p i).card≤price D J^2) ∧
      ∀x∈G,u.key (X x)∈f (P x) (v.key (Z x)) := by
  let t := price D J
  let F := factor D
  choose f hf cost using branches h hh t
  let good (e:ι) := u.key (X e)∈f (P e) (v.key (Z e))
  let G := E.filter good
  let B := E.filter (fun x => ¬good x)
  refine ⟨G,f,filter_subset _ _,?_,hf,fun _ he => (mem_filter.mp he).2⟩
  have loc (p:ℂ) : t*(B.filter (fun x => P x=p)).card≤2*(F*(n/m+1))*m := by
    apply le_trans _ (cost p)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨hx,px⟩ := mem_filter.mp hx
    obtain ⟨me,ng⟩ := mem_filter.mp hx
    unfold good at ng
    rw [px] at ng
    exact mem_filter.mpr ⟨in_group.mpr ⟨me,px⟩,ng⟩
  have ub : t*B.card≤4*F*n^2 := by
    have into : Set.MapsTo P B (E.image P) :=
      fun i hi => mem_image_of_mem P (mem_filter.mp hi).1
    calc
      t*B.card=∑p∈E.image P,t*(B.filter fun x => P x=p).card := by
        rw [card_eq_sum_card_fiberwise into,Finset.mul_sum]
      _ ≤ ∑ _∈E.image P,2*(F*(n/m+1))*m := sum_le_sum (fun p _ => loc p)
      _ = (E.image P).card*(2*F*((n/m+1)*m)) := by simp only [sum_const,smul_eq_mul];ring
      _ ≤ n*(2*F*(2*n)) := Nat.mul_le_mul h.np (Nat.mul_le_mul_left _ (affordable hm hn))
      _ = 4*F*n^2 := by ring
  have loss : 2*J*B.card≤n^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<4*F by unfold F factor;positivity)
    convert ub using 1
    unfold t price F
    ring
  have eq : G.card + B.card=E.card := card_filter_add_card_filter_not good
  have den := h.dense
  rw [←eq,Nat.mul_add] at den
  rw [Nat.mul_assoc] at loss ⊢
  omega

end
end CapChordGrid101
#print axioms CapChordGrid101.line_grid
#print axioms CapChordGrid101.branches
#print axioms CapChordGrid101.steer
