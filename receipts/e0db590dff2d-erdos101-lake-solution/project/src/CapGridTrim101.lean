import CapGridBins101
namespace CapGridTrim101
open Filter Classical
noncomputable section

open Finset CapGridBins101 CapGridCount101 CapGridData101 CapGridPoly101
variable {ι α β:Type} {E:Finset ι} {S T:Finset ℝ} {n m W t D J :ℕ}
  {X Z P a:ι→ℝ} {Y:ℝ→ℝ}
def hood [DecidableEq β] (E:Finset ι) (u:ι→α) (v:ι→β) (i:α) := (group E u i).image v

def next [DecidableEq β] (E:Finset ι) (u:ι→α) (v:ι→β) (t:ℕ) (i:α) :=
  if (hood E u v i).card≤t then hood E u v i else ∅

theorem next_size [DecidableEq β] (E:Finset ι) (u:ι→α) (v:ι→β) (t:ℕ) (i:α) :
    (next E u v t i).card≤t := by
  unfold next;split <;> simp_all

def miss [DecidableEq β] (E:Finset ι) (u:ι→α) (v:ι→β) (t:ℕ) :=
  E.filter fun j => v j ∉ next E u v t (u j)

theorem sumgroup (U:Finset α) (P:Finset ι) (k:ι→α) :
    ∑i∈U,(group P k i).card≤P.card := by
  unfold group
  rw [sum_card_fiberwise_eq_card_filter P U k]
  exact card_filter_le _ _

theorem trim [DecidableEq α] [DecidableEq β] {u:ι→α} {v:ι→β} (bins:∀i,(group E u i).card≤m)
    (bound:(E.image fun a => (u a,v a)).card≤W) (t:ℕ) :
    t*(miss E u v t).card≤W*m := by
  let B := miss E u v t
  let U := B.image u
  let P := E.image fun a => (u a,v a)
  have hv : B.card≤m*U.card := by
    apply size u (fun x hx => mem_image_of_mem u hx)
    intro y _
    apply le_trans _ (bins y)
    apply card_le_card
    intro i hi
    obtain ⟨ma,e⟩ := in_group.mp hi
    exact in_group.mpr ⟨(mem_filter.mp ma).1,e⟩
  have deg (i:α) (hi:i∈U) : t≤(group P Prod.fst i).card := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨mj,no⟩ := mem_filter.mp hj
    have large : t<(hood E u v (u j)).card := by
      by_contra! h
      apply no
      rw [next,if_pos h]
      exact mem_image_of_mem v (in_group.mpr ⟨mj,rfl⟩)
    apply large.le.trans
    apply card_le_card_of_injOn (fun b => (u j,b))
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      obtain ⟨ma,he⟩ := in_group.mp ha
      exact in_group.mpr ⟨mem_image.mpr ⟨a,ma,Prod.ext he rfl⟩,rfl⟩
    exact fun _ _ _ _ h => congrArg Prod.snd h
  have hu : U.card*t≤W := by
    calc
      U.card*t=∑ _∈U,t := by simp
      _ ≤ ∑i∈U,(group P Prod.fst i).card := Finset.sum_le_sum deg
      _ ≤ P.card := sumgroup U P Prod.fst
      _ ≤ W := bound
  calc
    t*B.card ≤ t*(m*U.card) := Nat.mul_le_mul_left _ hv
    _ = U.card*t*m := by ring
    _ ≤ W*m := Nat.mul_le_mul_right _ hu

theorem bucket (hx:Set.InjOn X E) (hm:0<m) (he:∀a∈E,X a∈S) (i:ℕ) :
    (group E (fun x => key S m (X x)) i).card≤m := by
  apply le_trans _ (capacity S hm i)
  refine card_le_card_of_injOn X ?_ (hx.mono (fun _ h => (in_group.mp h).1))
  intro j hj
  obtain ⟨ma,eq⟩ := in_group.mp hj
  exact in_group.mpr ⟨he j ma,eq⟩

theorem reverse [DecidableEq α] [DecidableEq β] {u:ι→α} {v:ι→β}
    (bound:(E.image fun a => (u a,v a)).card≤W) :
    (E.image fun a => (v a,u a)).card≤W := by
  have eq : E.image (fun a => (v a,u a)) =
      (E.image fun a => (u a,v a)).image Prod.swap := by rw [image_image];rfl
  rw [eq]
  exact card_image_le.trans bound

theorem chain {u v z:ι→ℕ} (uv:(E.image fun a => (u a,v a)).card≤W)
    (vz:(E.image fun a => (v a,z a)).card≤W)
    (bu:∀i,(group E u i).card≤m) (bv:∀i,(group E v i).card≤m) (t:ℕ) :
    ∃f:ℕ→Finset ℕ, (∀i,(f i).card≤t^2) ∧ t*(E.filter fun a => z a ∉ f (u a)).card≤2*W*m := by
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

theorem fib_inj {p:ℝ} (h:Set.InjOn (fun i => (X i,P i)) E) :
    Set.InjOn X (group E P p) := by
  intro i hi j hj e
  obtain ⟨mi,ei⟩ := in_group.mp hi
  obtain ⟨mj,ej⟩ := in_group.mp hj
  exact h mi mj (Prod.ext e (ei.trans ej.symm))

theorem branches (h:Input D J n E X Z P a Y) (hm:0<m) (t:ℕ) (p:ℝ) :
    ∃f:ℕ→Finset ℕ,(∀i,(f i).card≤t^2) ∧
    t*((group E P p).filter fun e => key (E.image X) m (X e) ∉ f (key (E.image Z) m (Z e))).card
      ≤ 2*(factor (2*D)*(n/m+1))*m := by
  let S := group E P p
  have mem (i) (hi:i∈S) : i∈E := (in_group.mp hi).1
  have proj (i) (hi:i∈S) : P i=p := (in_group.mp hi).2
  have hX i hi := mem_image_of_mem X (mem i hi)
  have hZ i hi := mem_image_of_mem Z (mem i hi)
  have ha (i) (hi:i∈S) := mem_image_of_mem a hi
  have sizeS : S.card≤n :=
    (card_le_card_of_injOn X (fun i hi => hX i hi) (fib_inj h.xp)).trans h.nx
  have sizeA : (S.image a).card≤n := card_image_le.trans sizeS
  obtain ⟨f,nf,df,ef⟩ := h.fx
  obtain ⟨g,ng,dg,eg⟩ := h.fz
  have fx (i) (hi:i∈S) : CapImplicit101.ev (shift p (Y p) f) (X i) (a i)=0 := by
    rw [shifted,←proj i hi,h.vx i (mem i hi),add_sub_cancel]
    exact ef i (mem i hi)
  have fz (i) (hi:i∈S) : CapImplicit101.ev (shift p (Y p) g) (Z i) (a i)=0 := by
    rw [shifted,←proj i hi,h.vz i (mem i hi),add_sub_cancel]
    exact eg i (mem i hi)
  have x := grid h.nx sizeA hX ha m (shift_degree _ _ df) (shift_nz _ _ nf) fx
  have z := grid h.nz sizeA hZ ha m (shift_degree _ _ dg) (shift_nz _ _ ng) fz
  exact chain z (reverse x) (bucket (fib_inj h.zp) hm hZ) (bucket (fib_inj h.mp) hm ha) t

def price (D J:ℕ) := 8*J*factor (2*D)

theorem affordable (_hm:0<m) (hn:m≤n) :
    (n/m+1)*m ≤ 2*n := by
  rw [add_mul,one_mul]
  have h := Nat.div_mul_le_self n m
  omega

theorem steer (h:Input D J n E X Z P a Y) (_hj:0<J) (hm:0<m) (hn:m≤n) :
    ∃(G:Finset ι) (f:ℝ→ℕ→Finset ℕ), G⊆E ∧ n^2≤2*J*G.card ∧
      (∀p i,(f p i).card≤price D J^2) ∧
      ∀x∈G,key (E.image X) m (X x)∈f (P x) (key (E.image Z) m (Z x)) := by
  let t := price D J
  let F := factor (2*D)
  choose f hf cost using branches h hm t
  let good (e:ι) := key (E.image X) m (X e)∈f (P e) (key (E.image Z) m (Z e))
  let G := E.filter good
  let B := E.filter (fun x => ¬good x)
  refine ⟨G,f,filter_subset _ _,?_,hf,fun _ he => (mem_filter.mp he).2⟩
  have loc (p:ℝ) : t*(B.filter (fun x => P x=p)).card≤2*(F*(n/m+1))*m := by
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
end CapGridTrim101
#print axioms CapGridTrim101.trim
#print axioms CapGridTrim101.bucket
#print axioms CapGridTrim101.chain
#print axioms CapGridTrim101.branches
#print axioms CapGridTrim101.steer
