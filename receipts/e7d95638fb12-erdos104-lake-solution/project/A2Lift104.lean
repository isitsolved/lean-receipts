import A2Scale104
import A2Flex104

/-! Preserve the two directions in one finite cover. -/


namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101 CapAuxLink101 CapAuxSpec101 CapAuxScale101
open scoped Classical
noncomputable section

variable {K:IntermediateField RF AC} [FiniteDimensional RF K] {S:Finset K}
    {β:Type} {u:β→K} {C M N n j k:ℕ}
    {R:Result K C M S u N}

theorem sumLinked {ι:Type} (s:Finset ι) (f:ι→K) (g:ι→R.L)
    (zero:Linked R 0 0 0) (h:∀i∈s,Linked R j (f i) (g i)) :
    Linked R (s.card+j) (∑ i∈s,f i) (∑ i∈s,g i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact zero.up (by omega)
  | insert i t nt ih =>
    rw [sum_insert nt,sum_insert nt,card_insert_of_notMem nt,Nat.add_right_comm _ 1]
    exact ((h i (mem_insert_self _ _)).up (by omega:j≤t.card+j)).add
      (ih (fun x hx => h x (mem_insert_of_mem hx)))

def pick (R:Result K C M S u N) (j:ℕ) (x:K) : R.L :=
  if a:∃ z:R.L,Linked R j x z then a.choose else 0

theorem produced {x:K} {y:R.L} (w:Linked R j x y) : Linked R j x (pick R j x) := by
  have h : ∃ z:R.L,Linked R j x z := ⟨_,w⟩
  rw [pick,dif_pos h]
  exact h.choose_spec

theorem kept {x:K} (h:x∈S) (b:height x≤M) (l:j≤N) :
    pick R j x = IntermediateField.inclusion R.ext x := by
  have w := (scalar R h b).up (by omega : 0≤j)
  exact ((produced w).eq w l).mp rfl

def Coded (S : Finset K) (u:β→K) (M j:ℕ) (x:K) :=
  ∀ {C N:ℕ} (R:Result K C M S u N),Linked R j x (pick R j x)

def Codes (u:β→K) (M j:ℕ) (x:K) :=
  ∀ᶠ T in (Filter.atTop:Filter (Finset K)),Coded (T.filter fun z=>height z≤M) u M j x

theorem scalarCode {x:K} (a:height x≤M) (u:β→K) (j:ℕ) : Codes u M j x := by
  apply Filter.eventually_atTop.mpr
  refine ⟨{x},fun T t C N R => ?_⟩
  exact produced ((scalar R (mem_filter.mpr ⟨t (mem_singleton_self x),a⟩) a).up (Nat.zero_le _))

theorem boundedCode {x:K} {δ:Type} [Fintype δ] {y:δ→K}
    (h:Form y M x) (e:∀ i,∃ j,u j=y i) :
    Codes u M (Fintype.card δ+1) x := by
  obtain ⟨c,b,rfl⟩ := h
  choose v eq using e
  apply Filter.eventually_atTop.mpr
  refine ⟨insert 0 (univ.image c),fun T t C N R => ?_⟩
  have z : height (0:K) ≤ M := by rw [zero_cost];omega
  have a : Linked R 0 0 0 := by
    simpa using scalar R (mem_filter.mpr ⟨t (mem_insert_self _ _),z⟩) z
  have g (i:δ) : Linked R 1 (y i*c i)
      (R.w (v i)*IntermediateField.inclusion R.ext (c i)) := by
    rw [←eq]
    exact (param R (v i)).mul (scalar R (mem_filter.mpr
      ⟨t (mem_insert_of_mem (mem_image_of_mem c (mem_univ _))),b _⟩) (b _))
  have w := sumLinked univ _ _ a (fun i _ => g i)
  rw [card_univ] at w
  exact produced w

end
end Erdos104.A2



namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101 CapAuxLink101 CapAuxSpec101 CapAuxScale101
open scoped Classical
noncomputable section

variable {K:IntermediateField RF AC} [FiniteDimensional RF K] {S:Finset K}
    {β:Type} {u:β→K} {C M N n j k:ℕ}
    {R:Result K C M S u N}

open Filter
def Encoded (S : Finset K) (u:β→K) (M k j:ℕ) (p:ℕ→K×K) :=
  (p 0).1∈S ∧ (p 0).2∈S ∧
  ∀ m≤k,Coded S u M j (p m).1 ∧ Coded S u M j (p m).2

theorem encoded_of_fits {p:ℕ→K×K} {δ:Type} [Fintype δ] {y:δ→K}
    (base:short M (p 0)) (w:∀m≤k,fits y M (p m)) (e:∀i,∃j,u j=y i) :
    ∀ᶠ T in (atTop:Filter (Finset K)),
      Encoded (T.filter fun z=>height z≤M) u M k (Fintype.card δ+1) p := by
  have t : ∀ᶠ T in (atTop:Filter (Finset K)),∀m∈range (k+1),
      Coded (T.filter fun z=>height z≤M) u M (Fintype.card δ+1) (p m).1 ∧
        Coded (T.filter fun z=>height z≤M) u M (Fintype.card δ+1) (p m).2 := by
    apply (eventually_all_finset _).mpr
    intro m hm
    have r := w m (Nat.le_of_lt_succ (mem_range.mp hm))
    exact (boundedCode r.1 e).and (boundedCode r.2 e)
  filter_upwards [t,eventually_ge_atTop ({(p 0).1,(p 0).2}:Finset K)] with T ht h
  exact ⟨mem_filter.mpr ⟨h (by simp),base.1⟩,mem_filter.mpr ⟨h (by simp),base.2⟩,
    fun m hm => ht _ (mem_range.mpr (Nat.lt_succ_of_le hm))⟩

def move (R:Result K C M S u N) (j:ℕ) (p:ℕ→K×K) (m:ℕ) :=
  (pick R j (p m).1,pick R j (p m).2)

structure Trace (R:Result K C M S u N) (j k:ℕ) (p:ℕ→K×K) (p':ℕ→R.L×R.L) : Prop where
  eq : p' 0 = (IntermediateField.inclusion R.ext (p 0).1,
    IntermediateField.inclusion R.ext (p 0).2)
  left : ∀m≤k,Linked R j (p m).1 (p' m).1
  right : ∀m≤k,Linked R j (p m).2 (p' m).2

theorem Encoded.trace {p:ℕ→K×K} (h:Encoded S u M k j p)
    (R:Result K C M S u N) (a:∀x∈S,height x≤M) (l:j≤N) :
    Trace R j k p (move R j p) :=
  ⟨Prod.ext (kept h.1 (a _ h.1) l) (kept h.2.1 (a _ h.2.1) l),
    fun m hm => (h.2.2 m hm).1 R,fun m hm => (h.2.2 m hm).2 R⟩

end
end Erdos104.A2



namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101 CapAuxLink101 CapAuxSpec101 CapAuxScale101
open scoped Classical
noncomputable section

variable {K:IntermediateField RF AC} [FiniteDimensional RF K] {S:Finset K}
    {β:Type} {u:β→K} {C M N n j k:ℕ}
    {R:Result K C M S u N}

variable {F α:Type} [Field F]

def change (p q:ℕ→F×F) :=
  ((p 1).1-(q 1).1)*((p 0).2-(q 0).2) + ((p 0).1-(q 0).1)*((p 1).2-(q 1).2)

def independent (W:Finset α) (f:Fin 2→α→ℕ→F×F) :=
  ∃ i∈W,∃ l∈W,∃ a∈W,∃ d∈W,
    change (f 0 i) (f 0 l) * change (f 1 a) (f 1 d) ≠
      change (f 1 i) (f 1 l) * change (f 0 a) (f 0 d)

variable {p q:ℕ→K×K} {p' q':ℕ→R.L×R.L}

theorem Trace.change (a:Trace R j k p p') (b:Trace R j k q q') (pos:0<k) :
    Linked R (j+3) (Erdos104.A2.change p q) (Erdos104.A2.change p' q') :=
  (((a.left 1 pos).sub (b.left 1 pos)).mul
    ((a.right 0 (Nat.zero_le _)).sub (b.right 0 (Nat.zero_le _)))).add
      (((a.left 0 (Nat.zero_le _)).sub (b.left 0 (Nat.zero_le _))).mul
        ((a.right 1 pos).sub (b.right 1 pos)))

theorem rank {W:Finset α} {f:Fin 2→α→ℕ→K×K} {g:Fin 2→α→ℕ→R.L×R.L}
    (a:∀t,∀i∈W,Trace R j k (f t i) (g t i)) (pos:0<k) (lim:j+4≤N)
    (v:independent W f) : independent W g := by
  obtain ⟨i,hi,l,hl,b,hb,d,hd,r⟩ := v
  have c (u:Fin 2) {r s:α} (x:r∈W) (y:s∈W) := ((a u _ x).change (a u _ y) pos)
  have t := ((c 0 hi hl).mul (c 1 hb hd)).eq
    ((c 1 hi hl).mul (c 0 hb hd)) lim
  exact ⟨i,hi,l,hl,b,hb,d,hd,r ∘ t.mpr⟩

theorem Trace.respects (a:Trace R j k p p') (b:Trace R j k q q')
    (zero:Linked R 0 0 0) (one:Linked R 0 1 1)
    (lim:j+k+3≤N) (v:passes (k+1) p q) : passes (k+1) p' q' := by
  intro i hi
  have h (m) (hm:m∈range (i+1)) : Linked R (j+2)
      (((p m).1-(q m).1)*((p (i-m)).2-(q (i-m)).2))
      (((p' m).1-(q' m).1)*((p' (i-m)).2-(q' (i-m)).2)) := by
    have := mem_range.mp hm
    exact ((a.left m (by omega)).sub (b.left m (by omega))).mul
      ((a.right _ (by omega)).sub (b.right _ (by omega)))
  have w := sumLinked _ _ _ zero h
  have u : Linked R 0 (if i=0 then 1 else 0) (if i=0 then 1 else 0) := by
    split <;> assumption
  exact (w.eq (u.up (Nat.zero_le _)) (by rw [card_range];omega)).mp (v i hi)

end
end Erdos104.A2


namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

abbrev Duo (α F:Type) := Fin 2→α→ℕ→F×F

structure Raw (V:Finset α) (A:Finset E) (s:E→Finset α) (P:α→F×F) (C:E→F×F)
    (f:Duo α F) (g:Duo E F) (k:ℕ) : Prop where
  vert : ∀t,∀i∈V,f t i 0=P i
  edge : ∀t,∀e∈A,g t e 0=C e
  conv : ∀t,∀e∈A,∀i∈s e,passes k (f t i) (g t e)
  full : ∀e∈A,independent (s e) f

variable [DecidableEq α] {f:Duo α F} {g:Duo E F}
    [Algebra ℂ F] [Algebra RF F] [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

theorem Raw.compress {n r:ℕ} (q:Raw V A s P C f g (k+1))
    (a:Scale D k n r) (data:Data V A s D) (tri:∀e∈A,(s e).card=3)
    (base:Chassis A s V P C B) (z:F) (hz:0<height z) (bz:height z≤B) :
    ∃ y:Fin 2→Fin n→F,∀t,Known V A (f t) (g t) k (y t) (r*B) := by
  apply Classical.axiomOfChoice (β:=fun _ : Fin 2 => Fin n→F)
    (r:=fun t b => Known V A (f t) (g t) k b (r*B))
  intro t
  refine a data tri ?_ (q.conv t) z hz bz
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro i hi j hj w
    exact base.phys.vertices hi hj ((q.vert t _ hi).symm.trans (w.trans (q.vert t _ hj)))
  · intro e he d hd w
    exact base.phys.centers he hd ((q.edge t _ he).symm.trans (w.trans (q.edge t _ hd)))
  · intro e he i hi
    rw [q.edge t _ he,q.vert t _ (data.inc e he hi)]
    exact base.phys.hit _ he _ hi
  · intro e he i hi j hj n
    rw [q.vert t _ (data.inc e he hi),q.vert t _ (data.inc e he hj)]
    exact base.good _ he _ hi _ hj n
  · intro i hi
    rw [q.vert t _ hi]
    exact base.points _ hi
  intro e he
  rw [q.edge t _ he]
  exact base.centers _ he

end
end Erdos104.A2


namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101 CapAuxLink101 CapAuxSpec101 CapAuxScale101
open scoped Classical
noncomputable section

variable {K:IntermediateField RF AC} [FiniteDimensional RF K] {S:Finset K}
    {β:Type} {u:β→K} {C M N n j k:ℕ}
    {R:Result K C M S u N}


open Filter
variable {α:Type} {V:Finset α} {f:Duo α K} {r B:ℕ}

def setOfCodes (V:Finset α) (f:Duo α K) (S:Finset K)
    (u:β→K) (M k j:ℕ) := ∀t,∀i∈V,Encoded S u M k j (f t i)

def pair (v:Fin 2→Fin n→K) (ij:Fin 2×Fin n) := v ij.1 ij.2

theorem eventually_codes (a:∀t,∀i∈V,short B (f t i 0))
    {v:Fin 2→Fin n→K} (b:∀t,∀i∈V,∀m≤k,fits (v t) (r*B) (f t i m)) :
    ∀ᶠ T in (atTop:Filter (Finset K)),setOfCodes V f
      (T.filter fun x=>height x≤(r+1)*B) (pair v) ((r+1)*B) k (n+1) := by
  unfold setOfCodes
  apply eventually_all.mpr
  intro t
  apply (eventually_all_finset _).mpr
  intro i hi
  have q : r*B ≤ (r+1)*B := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have m : B ≤ (r+1)*B := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have g (j) (hj:j≤k) : fits (v t) ((r+1)*B) (f t i j) :=
    ⟨(b _ _ hi _ hj).1.mono q,(b _ _ hi _ hj).2.mono q⟩
  have h := encoded_of_fits (u:=pair v)
    (show short ((r+1)*B) (f t i 0) from ⟨(a _ _ hi).1.trans m,(a _ _ hi).2.trans m⟩)
    g (fun j=>⟨(t,j),rfl⟩)
  rw [Fintype.card_fin] at h
  exact h

end
end Erdos104.A2


namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101 CapAuxLink101 CapAuxSpec101 CapAuxScale101
open scoped Classical
noncomputable section

variable {K:IntermediateField RF AC} [FiniteDimensional RF K] {S:Finset K}
    {β:Type} {u:β→K} {C M N n j k:ℕ}
    {R:Result K C M S u N}


variable {α E:Type} {A:Finset E} {V:Finset α} {s:E→Finset α} {P:α→K×K} {O:E→K×K}
   {f:Duo α K} {g:Duo E K} {B D r:ℕ}

def mapVec {F L:Type} (a:F→L) (p:F×F) : L×L := (a p.1,a p.2)

def moved {α:Type} (R:Result K C M S u N) (j:ℕ) (f:Duo α K) : Duo α R.L :=
   fun t i => move R j (f t i)

theorem Raw.replace (q:Raw V A s P O f g (k+1)) (pos:0<k)
    (sub:∀e∈A,s e⊆V)
    (R:Result K C M S u N) (a:∀ x∈S,height x≤M)
    (z:0∈S) (o:1∈S) (lim:j+k+4≤N)
    (p:setOfCodes V f S u M k j) (c:setOfCodes A g S u M k j) :
    Raw V A s (mapVec (IntermediateField.inclusion R.ext) ∘ P)
      (mapVec (IntermediateField.inclusion R.ext) ∘ O) (moved R j f) (moved R j g) (k+1) := by
  have l (t i) (hi:i∈V) := (p t i hi).trace R a (by omega)
  have h (t e) (he:e∈A) := (c t e he).trace R a (by omega)
  constructor
  · intro t i hi
    exact (l t i hi).eq.trans (congrArg (mapVec (IntermediateField.inclusion R.ext)) (q.vert t i hi))
  · intro t e he
    exact (h t e he).eq.trans (congrArg (mapVec (IntermediateField.inclusion R.ext)) (q.edge t e he))
  · intro t e he i hi
    exact (l t i (sub e he hi)).respects (h t e he)
      (by simpa using scalar R z (a _ z)) (by simpa using scalar R o (a _ o))
      (by omega) (q.conv t e he i hi)
  intro e he
  exact rank (fun t i hi => l t i (sub _ he hi)) pos (by omega) (q.full _ he)

def Rate {L:Type} [Field L] [Algebra RF L] [FiniteDimensional RF L]
    (V:Finset α) (p:Duo α L) (k a b:ℕ) :=
  ∀t,∀i∈V,∀m<k,a * height (p t i m).1 ≤ b ∧ a * height (p t i m).2 ≤ b

theorem setOfCodes.rate (p:setOfCodes V f S u M k j)
    (R:Result K C M S u N) (a:∀ x∈S,height x≤M) (l:j≤N) :
    Rate V (moved R j f) (k+1) (fac K) (R.c * CapAuxLink101.rate C M j) := by
  intro t i hi m hm
  have w := (p t i hi).trace R a l
  exact ⟨(w.left m (by omega)).cost,(w.right m (by omega)).cost⟩

end
end Erdos104.A2


namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101 CapAuxLink101 CapAuxSpec101 CapAuxScale101
open scoped Classical
noncomputable section

variable {K:IntermediateField RF AC} [FiniteDimensional RF K] {S:Finset K}
    {β:Type} {u:β→K} {C M N n j k:ℕ}
    {R:Result K C M S u N}


variable {α E:Type} {A:Finset E} {V:Finset α} {s:E→Finset α} {P:α→K×K} {O:E→K×K}
   {f:Duo α K} {g:Duo E K} {B D r:ℕ}

def Lifted {F:Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    (V:Finset α) (A:Finset E) (s:E→Finset α) (P:α→F×F) (O:E→F×F) (k e:ℕ) :=
  ∃ (L:IntermediateField RF AC) (_:FiniteDimensional RF L)
    (w:F→ₐ[RF]L) (a b:ℕ) (f:Duo α L) (g:Duo E L),
    0<a ∧ 0<b ∧ (∀x:F,a*height (w x)=b*height x) ∧
    Raw V A s (mapVec w ∘ P) (mapVec w ∘ O) f g k ∧
    Rate V f k a (b*e) ∧ Rate A g k a (b*e)

open Filter
set_option maxHeartbeats 1200000 in
theorem Raw.up [DecidableEq α] (q:Raw V A s P O f g (k+1)) (pos:0<k)
    (x:Scale D k n r) (data:Data V A s D) (tri:∀e∈A,(s e).card=3)
    (base:Chassis A s V P O B) (z:K) (hz:0<height z) (bz:height z≤B)
    (spec:∀M:ℕ,∀S:Finset K,∀u:Fin 2×Fin n→K,(∀x∈S,height x≤M) →
      Nonempty (Result K C M S u (n+1+k+4))) :
    Lifted V A s P O (k+1) (CapAuxLink101.rate C (r+1) (n+1)*B) := by
  obtain ⟨v,w⟩ := q.compress x data tri base z hz bz
  have a (t:Fin 2) (i) (hi:i∈V) : short B (f t i 0) := by
    rw [q.vert _ _ hi]
    exact base.points _ hi
  have b (t:Fin 2) (e) (he:e∈A) : short B (g t e 0) := by
    rw [q.edge _ _ he]
    exact base.centers _ he
  have l := eventually_codes (v:=v) a (fun t => (w t).1)
  have h := eventually_codes (v:=v) b (fun t => (w t).2)
  obtain ⟨T,⟨p,c⟩,m⟩ := ((l.and h).and (eventually_ge_atTop ({0,1}:Finset K))).exists
  let U := T.filter (fun x => A1.height x≤(r+1)*B)
  have d : ∀x∈U,height x≤(r+1)*B := fun _ hx => (mem_filter.mp hx).2
  obtain ⟨R⟩ := spec _ U (pair v) d
  have z₀ : (0:K)∈U := mem_filter.mpr ⟨m (by simp),by rw [zero_cost];omega⟩
  have z₁ : (1:K)∈U := mem_filter.mpr ⟨m (by simp),by rw [unit_cost];omega⟩
  refine ⟨R.L,R.finite,IntermediateField.inclusion R.ext,fac K,R.c,
    moved R (n+1) f,moved R (n+1) g,Nat.factorial_pos _,R.pos,R.eqn,
    q.replace pos data.inc R d z₀ z₁ le_rfl p c,?_⟩
  rw [show CapAuxLink101.rate C (r+1) (n+1)*B=CapAuxLink101.rate C ((r+1)*B) (n+1) by
    unfold CapAuxLink101.rate;ring]
  exact ⟨p.rate R d (by omega),c.rate R d (by omega)⟩

end
end Erdos104.A2
