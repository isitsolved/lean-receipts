import PacketPrice104
namespace UnitCircleNetwork.Occ
open Lean.Grind Chords Cutting T4 T4.QE Chords.T3Fiber
variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {R : Realization F H} {n d e k M C h u E A B r p L W : Nat}

set_option exponentiation.threshold 16384

def Dual (R : Realization F H) (cost : Nat → Nat) :=
  ∀ d, Sends H R.q R.r d (cost d) ∧ Sends (swapH H) R.r R.q d (cost d)

theorem twoIterate [IsCharP F 0] (D : Grid.Split S) (big : Large F)
    (out : ∀ d, ∃ W, Output S d W) (cost : Nat → Nat) (r d : Nat) :
    ∃ L K : Nat, 0<L ∧ 0<K ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H} {n h p : Nat},
      Table R S n → Busy H h → Dual R cost → n ≤ h*p → 0<p → p^K ≤ n →
        Band R.q d L n p r ∧ Band R.r d L n p r := by
  induction r generalizing d with
  | zero =>
    refine ⟨1,1,by decide,by decide,?_⟩
    intro X Y Z H R n h p t _ _ _ _ _
    exact ⟨Band.zero (Classical.choice t.ys) _,Band.zero (Classical.choice t.zs) _⟩
  | succ r ih =>
    let e := cost d
    let k := d+(2*e+1)
    obtain ⟨L,K,pl,_,old⟩ := ih k
    obtain ⟨W,g⟩ := out k
    obtain ⟨E,C,pe,money⟩ := resources D big e 8192 (by decide)
    refine ⟨boost e C W L,K+3*E+8192,?_,by omega,?_⟩
    · exact Nat.lt_of_lt_of_le pl (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    intro X Y Z H R n h p t busy mv hp pp pn
    have le (u : Nat) (b : u≤K+3*E+8192) : p^u ≤ n :=
      Nat.le_trans (Nat.pow_le_pow_right pp b) pn
    obtain ⟨y,z⟩ := old t busy mv hp pp (le _ (by omega))
    obtain ⟨M,b,_,ma⟩ := largest (Step L n p r) (by left; simp) n
    have pm : 0<M := by
      apply ma 1 t.pos
      left
      rw [Nat.one_pow,Nat.mul_one]
      have v := le 1 (by omega)
      rw [Nat.pow_one] at v
      exact Nat.le_trans v (Nat.le_mul_of_pos_left _ pl)
    obtain ⟨u,um⟩ := top W M
    have qy := y.cap (Classical.choice t.ys) ma
    have rz := z.cap (Classical.choice t.zs) ma
    obtain ⟨A,B,c,a,b'⟩ := money R.r t.pos (Classical.choice t.zs) t.sep.inj.2.2
    obtain ⟨A',B',c',a',b''⟩ := money R.q t.pos (Classical.choice t.ys) t.sep.inj.2.1
    obtain ⟨move,reverse⟩ := mv d
    exact ⟨oneStep D.closed big t busy.2.1 move (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      c g pm um qy rz hp pe (le _ (by omega)) (le _ (by omega)) a b' b,
      oneStep D.closed big (swapTable t) busy.2.2.swap reverse (Nat.le_add_right _ _)
        (Nat.le_add_left _ _) c' g pm um rz qy hp pe (le _ (by omega))
        (le _ (by omega)) a' b'' b⟩

theorem twoRatio (D : Grid.Split S) [IsCharP F 0] (big : Large F)
    (out : ∀ d, ∃ W, Output S d W) (cost : Nat → Nat) (d : Nat) :
    ∃ L E : Nat, 0<L ∧ 0<E ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H}
      {n h p : Nat},
      Table R S n → Busy H h → Dual R cost → n ≤ h*p → 0<p → p^E ≤ n →
      ∃ U, p*U^2 ≤ L*n ∧ Occup R.q d U ∧ Occup R.r d U := by
  obtain ⟨L,K,pl,pk,b⟩ := twoIterate D big out cost 8192 d
  refine ⟨L,K,pl,pk,?_⟩
  intro X Y Z H R n h p t busy mv hp pp pn
  have cap : p≤n := Nat.le_trans (Nat.le_pow pk) pn
  obtain ⟨a,c⟩ := b t busy mv hp pp pn
  obtain ⟨M,z,_,bd⟩ := largest (fun i => p*i^2 ≤ L*n) (by simp) n
  exact ⟨M,z,a.done t.pos cap (Classical.choice t.ys) bd,
    c.done t.pos cap (Classical.choice t.zs) bd⟩

theorem twoOccupancy [IsCharP F 0] (D : Grid.Split S) (big : Large F)
    (out : ∀ d, ∃ W, Output S d W) (cost : Nat → Nat) (d : Nat) :
    ∃ E C : Nat, 0<E ∧ 0<C ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H}
      {n h : Nat},
      Table R S n → Busy H h → Dual R cost →
      h^E*n ≤ C^E*n^E ∨
      ∃ U, (U^2)^E*n ≤ C^E*n^E ∧ Occup R.q d U ∧ Occup R.r d U := by
  obtain ⟨L,E,pl,pe,b⟩ := twoRatio D big out cost d
  refine ⟨E,2*L,pe,Nat.mul_pos (by decide) pl,?_⟩
  intro X Y Z H R n h t busy mv
  obtain ⟨p,pp,pn,up⟩ := root_scale t.pos pe
  by_cases hp : n ≤ h*p
  · obtain ⟨U,z,extra⟩ := b t busy mv hp pp pn
    exact .inr ⟨U,save up z,extra⟩
  · left
    apply save up
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.le_of_not_ge hp) (Nat.le_mul_of_pos_left _ pl)

end UnitCircleNetwork.Occ

namespace UnitCircleNetwork.T4.QE.Packets
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Atoms
variable {F D : Type} [Field F] {W : D → Pt F → Pt F → Prop}

/-- The first role may have any number of parameters, as long as its
two output coordinates are in finite-to-finite correspondence. -/
theorem dual [IsCharP F 0] (cl : T3Fiber.Closed F) (big : Large F)
    (g : Uniform (fun (i : D) _ q r => W i q r))
    (f : ∀ i q, Small (W i q)) (r : ∀ i s, Small (fun q => W i q s)) :
    ∃ cost : Nat → Nat, ∀ {X Y Z : Type} {H : X → Y → Z → Prop}
      {R : Realization F H} (d : X → D),
      (∀ x y z, H x y z → W (d x) (R.q y) (R.r z)) → Occ.Dual R cost := by
  have wf := g.propagate cl big (fun i _ q => f i q)
  have wr := g.swap.propagate cl big (fun i _ s => r i s)
  refine ⟨fun n => (wf n).choose+(wr n).choose,?_⟩
  intro X Y Z H R d h n
  constructor
  · intro x u t m
    obtain ⟨a,b,c,j⟩ := (((wf n).choose_spec (d x)) (0,0) u t m).increase
      (Nat.le_add_right _ (wr n).choose)
    exact ⟨a,b,c,fun y z e i => j _ ⟨R.q y,i,h x y z e⟩⟩
  · intro x u t m
    obtain ⟨a,b,c,j⟩ := (((wr n).choose_spec (d x)) (0,0) u t m).increase
      (Nat.le_add_left _ (wf n).choose)
    exact ⟨a,b,c,fun z y e i => j _ ⟨R.r z,i,h x y z e⟩⟩

end UnitCircleNetwork.T4.QE.Packets

namespace UnitCircleNetwork.Occ
open Lean.Grind Chords Cutting T4 T4.QE Chords.T3Fiber
variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {R : Realization F H} {n d e k M C h u E A B r p L W : Nat}

set_option exponentiation.threshold 16384

/-- A possibly infinite menu of subsets of first labels, with one
degree bound fixed before any subset, record or second label. -/
def Narrow (H : X → Y → Z → Prop) (r : Z → Pt F) (e : Nat) (P : X → Prop) :=
  ∀ y, Within (fun t => ∃ x z, P x ∧ H x y z ∧ r z=t) e

theorem hop (lat : Latin H) (xs : Labels X n) (g : Dense (rotH H) h)
    {P : Y → Prop} {r : Z → Pt F}
    (move : ∀ x, Within (fun t => ∃ y z, P y ∧ H x y z ∧ r z=t) e)
    (cap : Occup r e M) (hn : 0<n) (hp : n ≤ h*p) : AtMost P (M*p) := by
  have row (x : X) : AtMost (fun t : Y × Z => H x t.1 t.2 ∧ P t.1) M := by
    obtain ⟨l,w,b,i⟩ := move x
    exact (block_cap (x:=x) (P:=P) lat (cap.tight l w b)).weaken
      fun t z => ⟨z.1,z.2,i _ ⟨t.1,t.2,z.2,z.1,rfl⟩⟩
  have upper : AtMost (fun w : X × Y × Z => H w.1 w.2.1 w.2.2 ∧ P w.2.1) (n*M) :=
    (T4.rows (Q:=fun x (t : Y × Z) => H x t.1 t.2 ∧ P t.1)
      (from_labels xs (fun _ => True)) (fun x _ => row x)).weaken fun _ z => ⟨trivial,z⟩
  apply AtMost.of_list
  intro l a b
  have z := mass g upper a b
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ ≤ l.length * (h*p) := Nat.mul_le_mul_left _ hp
    _ = l.length * h * p := (Nat.mul_assoc ..).symm
    _ ≤ n*M*p := Nat.mul_le_mul_right _ z
    _ = _ := by ac_rfl

theorem narrow (lat : Latin H) (ys : Labels Y n) (g : Dense H h)
    {P : X → Prop} {r : Z → Pt F} (move : Narrow H r e P)
    (cap : Occup r e M) (hn : 0<n) (hp : n ≤ h*p) : AtMost P (M*p) :=
  hop (H:=swapH (rotH H)) lat.rot.swap ys g.swap move cap hn hp

theorem menuRatio (D : Grid.Split S) [IsCharP F 0] (big : Large F)
    (out : ∀ d, ∃ W, Output S d W) (cost : Nat → Nat) (d : Nat) :
    ∃ L E : Nat, 0<L ∧ 0<E ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H}
      {n h p : Nat},
      Table R S n → Busy H h → Dual R cost → n ≤ h*p → 0<p → p^E ≤ n →
      ∃ U, p*U^2 ≤ L*n ∧ Occup R.q d U ∧ Occup R.r d U ∧
        ∀ P, Narrow H R.r d P → AtMost P U := by
  let k := d
  obtain ⟨L,K,pl,pk,b⟩ := twoIterate D big out cost 8192 k
  refine ⟨L,3*K,pl,Nat.mul_pos (by decide) pk,?_⟩
  intro X Y Z H R n h p t busy mv hp pp pn
  rw [Nat.pow_mul] at pn
  have cap : p^3≤n := Nat.le_trans (Nat.le_pow pk) pn
  have h3 := Nat.le_trans hp (Nat.mul_le_mul_left _ (Nat.le_pow (by decide : 0<3)))
  obtain ⟨a,c⟩ := b t busy mv h3 (Nat.pow_pos pp) pn
  obtain ⟨M,z,_,bd⟩ := largest (fun i => p^3*i^2 ≤ L*n) (by simp) n
  have q := a.done t.pos cap (Classical.choice t.ys) bd
  have r := c.done t.pos cap (Classical.choice t.zs) bd
  have le : M ≤ M*p := Nat.le_mul_of_pos_right _ pp
  refine ⟨M*p,?_,q.down (Nat.le_refl _) le,r.down (Nat.le_refl _) le,
    fun P m => narrow t.lat (Classical.choice t.ys) busy.1 m r t.pos hp⟩
  calc
    _ = p^3*M^2 := by rw [Nat.mul_pow,Nat.pow_succ p 2]; ac_rfl
    _ ≤ _ := z

theorem menuOccupancy [IsCharP F 0] (D : Grid.Split S) (big : Large F)
    (out : ∀ d, ∃ W, Output S d W) (cost : Nat → Nat) (d : Nat) :
    ∃ E C : Nat, 0<E ∧ 0<C ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H}
      {n h : Nat},
      Table R S n → Busy H h → Dual R cost →
      h^E*n ≤ C^E*n^E ∨
      ∃ U, (U^2)^E*n ≤ C^E*n^E ∧ Occup R.q d U ∧ Occup R.r d U ∧
        ∀ P, Narrow H R.r d P → AtMost P U := by
  obtain ⟨L,E,pl,pe,b⟩ := menuRatio D big out cost d
  refine ⟨E,2*L,pe,Nat.mul_pos (by decide) pl,?_⟩
  intro X Y Z H R n h t busy mv
  obtain ⟨p,pp,pn,up⟩ := root_scale t.pos pe
  by_cases hp : n ≤ h*p
  · obtain ⟨U,z,extra⟩ := b t busy mv hp pp pn
    exact .inr ⟨U,save up z,extra⟩
  · left
    apply save up
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.le_of_not_ge hp) (Nat.le_mul_of_pos_left _ pl)

end UnitCircleNetwork.Occ

