import CapQBound101
import Mathlib.Tactic.Ring

/-!
A finite-height substitute for the additive cone. There is no order on
a positive-characteristic residue field. We only forbid positive sums
of a bounded cost. Adding one new sign squares the required cost budget.
-/
namespace CapBoundedCone101
open CapAD101 CapVal101 CapResidue101 CapWide101
noncomputable section
set_option autoImplicit false
structure Lens (F : Type) [Field F] where
  place : Place F
  depth : ℤ
  nonneg : 0≤depth

def first {F : Type} [Field F] (v : Place F) : Lens F := ⟨v,1,by decide⟩

variable {F V : Type} [Field F] {v : Lens F} {n m N M : ℕ} {x y : F}
    {P : ℕ → F → Prop}

def Units (v : Lens F) (N : ℕ) :=
  ∀ n : ℕ, 0<n → n≤N → ¬At v.place (cnt F n) v.depth

theorem Units.down (h : Units v N) (hl : M≤N) : Units v M :=
  fun n hn h' => h n hn (h'.trans hl)

structure Coeff (v : Lens F) (n : ℕ) (x : F) : Prop where
  atOne : At v.place (x-cnt F n) v.depth
  trivial : n=0 → x=0

theorem Coeff.zero (v : Lens F) : Coeff v 0 0 :=
  ⟨.inl (by simp [cnt_zero]),fun _ => rfl⟩

theorem Coeff.one (v : Lens F) : Coeff v 1 1 :=
  ⟨.inl (by rw [cnt_succ,cnt_zero];simp),by simp⟩

theorem Coeff.nz (h : Coeff v n x) (hv : Units v N) (hn : 0<n) (hl : n≤N) : x≠0 :=
  fun he => hv n hn hl (by simpa only [he,zero_sub,neg_neg] using h.atOne.neg)

theorem Coeff.integral (h : Coeff v n x) : At v.place x 0 := by
  have hh := (h.atOne.lower v.nonneg).add (cnt_at v.place n)
  rwa [sub_add_cancel] at hh

theorem Coeff.add (h : Coeff v n x) (g : Coeff v m y) : Coeff v (n+m) (x+y) := by
  constructor
  · rw [cnt_add,show x+y-(cnt F n+cnt F m)=x-cnt F n+(y-cnt F m) by ring]
    exact h.atOne.add g.atOne
  intro he
  rw [h.trivial (by omega),g.trivial (by omega),zero_add]

theorem Coeff.mul (h : Coeff v n x) (g : Coeff v m y) : Coeff v (n*m) (x*y) := by
  constructor
  · rw [cnt_mul,show x*y-cnt F n*cnt F m=(x-cnt F n)*y+cnt F n*(y-cnt F m) by ring]
    simpa only [add_zero,zero_add] using (h.atOne.mul g.integral).add (by simpa only [zero_add,add_zero] using (cnt_at v.place n).mul g.atOne)
  intro he
  rcases Nat.mul_eq_zero.mp he with hn|hm
  · rw [h.trivial hn,zero_mul]
  rw [g.trivial hm,mul_zero]

structure Cone (v : Lens F) (N : ℕ) (P : ℕ → F → Prop) : Prop where
  nil : P 0 0
  collapse : ∀ {a}, P 0 a → a=0
  zero : ∀ {k}, 0<k → k≤N → ¬P k 0
  add : ∀ {n m a b}, P n a → P m b → P (n+m) (a+b)
  scale : ∀ {n m a b}, Coeff v n a → P m b → P (n*m) (a*b)

def push (v : Lens F) (P : ℕ → F → Prop) (x : F) (n : ℕ) (y : F) :=
  ∃ i j a c, i+j=n ∧ P i a ∧ Coeff v j c ∧ y=a+c*x
theorem pushed (h : Cone v N P) (x : F) : push v P x 1 x :=
  ⟨0,1,0,1,rfl,h.nil,Coeff.one _,by simp⟩

theorem included (v : Lens F) (x : F) (hy : P n y) : push v P x n y :=
  ⟨n,0,y,0,rfl,hy,Coeff.zero _,by simp⟩

def Safe (N : ℕ) (P : ℕ → F → Prop) := ∀ k, 0<k → k≤N → ¬P k 0

theorem Cone.enlarge (h : Cone v M P) (hs : Safe N (push v P x)) :
    Cone v N (push v P x) := by
  refine ⟨included v x h.nil,?_,fun {k} => hs k,?_,?_⟩
  · rintro a ⟨i,j,b,c,he,hb,hc,rfl⟩
    obtain ⟨rfl,rfl⟩ : i=0 ∧ j=0 := by omega
    rw [h.collapse hb,hc.trivial rfl,zero_mul,zero_add]
  · rintro _ _ _ _ ⟨i,j,a,c,rfl,ha,hc,rfl⟩ ⟨k,l,b,d,rfl,hb,hd,rfl⟩
    exact ⟨i+k,j+l,a+b,c+d,by omega,h.add ha hb,hc.add hd,by ring⟩
  rintro n _ a _ hc ⟨i,j,b,d,rfl,hb,hd,rfl⟩
  exact ⟨n*i,n*j,a*b,a*d,by ring,h.scale hc hb,hc.mul hd,by ring⟩

theorem Cone.obstruction (h : Cone v (N*N) P) (hv : Units v N) (hx : x≠0)
    (hs : ¬Safe N (push v P x)) :
    ∃ i j a c, 0<i ∧ 0<j ∧ i+j≤N ∧ P i a ∧ Coeff v j c ∧ a= -(c*x) := by
  unfold Safe at hs
  push Not at hs
  obtain ⟨k,hk,hl,i,j,a,c,rfl,ha,hc,he⟩ := hs
  have hj : 0<j := by
    by_contra hzero
    rw [hc.trivial (by omega),zero_mul,add_zero] at he
    rw [←he] at ha
    have hn : N≤N*N := Nat.le_mul_of_pos_right N (by omega)
    exact h.zero (by omega) (by omega) ha
  have hi : 0<i := by
    by_contra hzero
    obtain rfl : i=0 := by omega
    rw [h.collapse ha,zero_add] at he
    exact (mul_ne_zero (hc.nz hv hj (by omega)) hx) he.symm
  exact ⟨i,j,a,c,hi,hj,hl,ha,hc,by rw [eq_neg_iff_add_eq_zero]; exact he.symm⟩

theorem Cone.sign (h : Cone v (N*N) P) (hv : Units v N) (hx : x≠0) :
    Safe N (push v P x) ∨ Safe N (push v P (-x)) := by
  by_cases hs : Safe N (push v P x)
  · exact .inl hs
  right
  by_contra ht
  obtain ⟨i,j,a,c,hi,hj,hl,ha,hc,ea⟩ := h.obstruction hv hx hs
  obtain ⟨k,l,b,d,_,hl',hr,hb,hd,eb⟩ := h.obstruction hv (neg_ne_zero.mpr hx) ht
  have hi' : 0<l*i+j*k := Nat.add_pos_left (Nat.mul_pos hl' hi) _
  have hn : l*i+j*k ≤ N*N := by
    apply le_trans _ (Nat.mul_le_mul hl hr)
    rw [show (i+j)*(k+l)=l*i+j*k+(i*k+j*l) by ring]
    omega
  have hz := h.add (h.scale hd ha) (h.scale hc hb)
  rw [ea,eb,show d * -(c*x) + c * -(d * -x)=0 by ring] at hz
  exact h.zero hi' hn hz
def reserve : ℕ → ℕ → ℕ
  | 0,n => n
  | m+1,n => reserve m (n*n)

theorem reserve_le (m n : ℕ) : n≤reserve m n := by
  induction m generalizing n with
  | zero => exact le_rfl
  | succ m ih =>
    apply le_trans _ (ih (n*n))
    exact Nat.le_mul_self n

theorem reserve_mono {i j m n : ℕ} (hij : i≤j) (hmn : m≤n) : reserve i m ≤ reserve j n := by
  induction i generalizing j m n with
  | zero => exact hmn.trans (reserve_le j n)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact ih (m:=m*m) (n:=n*n) (j:=j) (by omega) (Nat.mul_le_mul hmn hmn)

theorem empty (v : Lens F) (N : ℕ) : Cone v N (fun k x => k=0 ∧ x=0) := by
  refine ⟨⟨rfl,rfl⟩,fun h => h.2,fun hh _ h => (ne_of_gt hh) h.1,?_,?_⟩
  · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    simp
  rintro _ _ _ _ _ ⟨rfl,rfl⟩
  simp

theorem orient (s : List F) (hv : Units v (reserve s.length N)) :
    ∃ P : ℕ → F → Prop, Cone v N P ∧ ∀ x∈s, x≠0 → P 1 x ∨ P 1 (-x) := by
  induction s generalizing N with
  | nil => exact ⟨_,empty v N,by simp⟩
  | cons x s ih =>
    obtain ⟨P,h,hp⟩ := ih (N:=N*N) hv
    have old (y : F) : ∀ z∈s, z≠0 → push v P y 1 z ∨ push v P y 1 (-z) :=
      fun z hz hn => (hp z hz hn).imp (included v y) (included v y)
    by_cases hx : x=0
    · have h' : Cone v N P :=
        ⟨h.nil,h.collapse,fun hi hl => h.zero hi (hl.trans (Nat.le_mul_self _)),h.add,h.scale⟩
      exact ⟨P,h',List.forall_mem_cons.mpr ⟨fun hn => False.elim (hn hx),hp⟩⟩
    rcases h.sign (hv.down (reserve_le _ _)) hx with hc|hc
    · exact ⟨_,h.enlarge hc,List.forall_mem_cons.mpr ⟨fun _ => .inl (pushed h _),old x⟩⟩
    exact ⟨_,h.enlarge hc,List.forall_mem_cons.mpr ⟨fun _ => .inr (pushed h _),old (-x)⟩⟩
open CapBinary101 (choose mem_choose sub_choose)
open Classical

def previous (s : List V) (P : ℕ → F → Prop) (f : V → F) (n : ℕ) (a : V) : List V :=
  choose s (fun x => ∃ i, 0<i ∧ i≤n ∧ P i (f a-f x))

theorem drop (s : List V) (P : ℕ → F → Prop) (f : V → F) (a : V) :
    ∃ n, (previous s P f n a).length < n :=
  ⟨s.length+1,Nat.lt_succ_of_le (sub_choose _ _).length_le⟩

def height (s : List V) (P : ℕ → F → Prop) (f : V → F) (a : V) :=
  Nat.find (drop s P f a)

theorem Cone.ascend (h : Cone v N P) {s : List V} {f : V → F} {a b : V}
    (hs : s.Nodup) (hl : s.length≤N) (ha : a∈s) (pos : P 1 (f b-f a)) :
    height s P f a < height s P f b := by
  by_contra! hk
  have hd : (previous s P f (height s P f b) b).length < height s P f b :=
    Nat.find_spec (drop s P f b)
  have hh : height s P f b ≤ s.length+1 :=
    Nat.find_min' (drop s P f b) (Nat.lt_succ_of_le (sub_choose _ _).length_le)
  obtain ⟨m,hm⟩ : ∃ m, height s P f b=m+1 := ⟨height s P f b-1,by omega⟩
  rw [hm] at hd hh hk
  have hg : m ≤ (previous s P f m a).length :=
    Nat.le_of_not_lt (Nat.find_min (drop s P f a) (show m<height s P f a by omega))
  have nd : (a :: previous s P f m a).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, (sub_choose _ _).nodup hs⟩
    intro he
    obtain ⟨_,i,hi,hi',hp⟩ := (mem_choose _ _).mp he
    rw [sub_self] at hp
    exact h.zero hi (by omega) hp
  have le : (a :: previous s P f m a).length ≤ (previous s P f (m+1) b).length := by
    apply length_sub nd
    intro x hx
    apply (mem_choose _ _).mpr
    rcases List.mem_cons.mp hx with rfl|hc
    · exact ⟨ha,1,by decide,by omega,pos⟩
    obtain ⟨hx,i,hi,hi',hp⟩ := (mem_choose _ _).mp hc
    refine ⟨hx,1+i,by omega,by omega,?_⟩
    simpa only [sub_add_sub_cancel] using h.add pos hp
  rw [List.length_cons] at le
  omega
def bound (n : ℕ) := reserve (n*n) n

theorem bound_mono (h : m≤n) : bound m ≤ bound n :=
  reserve_mono (Nat.mul_le_mul h h) h

theorem cart_len (s t : List V) : (CapRank101.cart s t).length = s.length*t.length := by
  induction t with
  | nil => simp [CapRank101.cart]
  | cons x t ih =>
    unfold CapRank101.cart at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih]
    rw [Nat.mul_succ,Nat.add_comm]

theorem cone_rank {s : List V} (hv : Units v (bound s.length)) (f : V → F) :
    ∃ P : ℕ → F → Prop, Cone v s.length P ∧
      ∀ a∈s, ∀ b∈s, f a≠f b → P 1 (f b-f a) ∨ P 1 (-(f b-f a)) := by
  obtain ⟨P,h,hp⟩ := orient (v:=v) (N:=s.length)
    ((CapRank101.cart s s).map (fun p => f p.2-f p.1))
    (by rw [List.length_map,cart_len];exact hv)
  refine ⟨P,h,?_⟩
  intro a ha b hb hn
  exact hp _ (List.mem_map.mpr ⟨(a,b),CapRank101.cart_mem ha hb,rfl⟩) (sub_ne_zero.mpr hn.symm)
end
end CapBoundedCone101
#print axioms CapBoundedCone101.orient
#print axioms CapBoundedCone101.Cone.ascend
#print axioms CapBoundedCone101.cone_rank
