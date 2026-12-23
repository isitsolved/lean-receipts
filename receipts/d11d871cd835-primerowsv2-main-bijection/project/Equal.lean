import Frames
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
noncomputable section
namespace Rows
open Finset Wheel
variable {p : ℕ} [Fact p.Prime]

section
variable {m d : ℕ} [NeZero m] [NeZero d]

def path (z : W p d) : ℕ → ZMod d := integrate (fun j => z j)
theorem path_step (z : W p d) (i : ℕ) :
    path z i - path z (i+1) = z i :=
  congrFun (readGaps (fun j => z j)) i
theorem path_carry {z : W p d} (q : total z = 1) (i : ℕ) :
    path z (i+p) = path z i - 1 := by
  induction i with
  | zero =>
    rw [zero_add]
    apply (gapCarry _ _).mp
    rw [path,readGaps, sumN]
    exact q
  | succ i ih =>
    rw [show i+1+p = i+p+1 by omega, ← sub_sub_cancel (path z (i+p)) (path z (i+p+1)),
        path_step,ih,Nat.cast_add,ZMod.natCast_self,add_zero,← path_step z i]
    ring
theorem path_stab {z : W p d} (q : total z = 1) (s : ℕ)
    (e : ∀ i, path z (s+i) = path z i) : (s : ZMod d) = 0 := by
  have a (k : ℕ) : path z (s*k) = path z 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,add_comm,e,ih]
  have b (k : ℕ) : path z (k*p) = path z 0 - (k : ZMod d) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,path_carry q,ih,Nat.cast_succ,sub_sub]
  exact sub_right_inj.mp ((b s).symm.trans ((a p).trans (sub_zero _).symm))
theorem path_turn {z z' : W p d} (s : ℕ)
    (e : ∀ i, path z (s+i) = path z' i) : turn (s : ZMod p) z = z' := by
  funext i
  have a := path_step z (s+i.val)
  rw [e,Nat.add_assoc,e,path_step,Nat.cast_add,ZMod.natCast_zmod_val] at a
  exact a.symm

def liftAt (x : BW m) (a : ZMod (period x)) : ZMod m := -(a.val : ZMod m)
theorem lift_pr (x : BW m) (a : ZMod (period x)) : pr x (liftAt x a) = -a := by
  rw [liftAt,map_neg,map_natCast,ZMod.natCast_zmod_val]
def makeRows (x : BW m) (z : W p (period x)) : Table p m :=
  fun i => turn (liftAt x (path z i.val)) x

theorem make_pattern {C : Table p m} (h : Flat C) (z : W p (period (C 0))) :
    Pattern C (makeRows (C 0) z) := by
  intro i
  rw [h i]
  exact ⟨_,rfl⟩

theorem unroll (x : BW m) {z : W p (period x)} (q : total z = 1)
    (i : ℕ) (t : ZMod m) :
    weave (makeRows x z) ((i : ZMod (p*m)) + up p t) =
       turn (liftAt x (path z i)) x t := by
  induction i using Nat.strong_induction_on generalizing t with
  | h i ih =>
    by_cases h : i < p
    · have a := congrFun (congrFun (out_weave (makeRows x z)) (i : ZMod p)) t
      change weave _ (joinD _ _) = turn (liftAt x (path z (i : ZMod p).val)) x t at a
      rw [joinD,ZMod.val_natCast_of_lt h] at a
      exact a
    · let j := i-p
      have v : j+p=i := Nat.sub_add_cancel (by omega)
      have hp := (Fact.out : p.Prime).pos
      have w : (i : ZMod (p*m)) + up p t = (j : ZMod (p*m)) + up p (1+t) := by
        change _ = _ + upH p m (1+t)
        rw [← v,Nat.cast_add,map_add,up_eq,up_eq,add_assoc]
        have e := up_nat (a:=p) (b:=m) 1
        rw [Nat.cast_one,Nat.cast_one,mul_one] at e
        rw [e]
      rw [w,ih j (by omega),← v,path_carry q]
      have r : turn (liftAt x (path z j) + 1) x = turn (liftAt x (path z j - 1)) x := by
        rw [per_eq,map_add,map_one,lift_pr,lift_pr]
        ring
      rw [← r]
      change x (_ + (1+t)) = x ((_+1)+t)
      rw [add_assoc]

theorem read_path (x : BW m) {z z' : W p (period x)}
    (q : total z = 1) (q' : total z' = 1)
    {s : ZMod (p*m)} (e : turn s (weave (makeRows x z)) = weave (makeRows x z')) :
    ∀ i, path z (s.val+i) = path z' i := by
  intro i
  have a : turn (liftAt x (path z (s.val+i))) x = turn (liftAt x (path z' i)) x := by
    funext t
    rw [← unroll x q,← unroll x q',← e,Nat.cast_add,ZMod.natCast_zmod_val,add_assoc]
    rfl
  rwa [per_eq,lift_pr,lift_pr,neg_inj] at a
end

section
variable {m : ℕ} [NeZero m]
theorem cfMul (x : BW m) : m = copies x * period x := (Nat.div_mul_cancel (per_dvd x)).symm
instance copiesNZ (x : BW m) : NeZero (copies x) := ⟨(Nat.pos_of_dvd_of_pos (show copies x ∣ m from ⟨_,cfMul x⟩) (NeZero.pos _)).ne'⟩
def character (x : BW m) := boost (cfMul x)
def digit (x : BW m) (q : ZMod m) : ZMod (period x) := ↑(q.val / copies x)
theorem digit_spec (x : BW m) (q : ZMod m) (h : (period x : ZMod m)*q = 0) :
    character x (digit x q) = q := by
  rw [character,digit,boost_nat,← Nat.cast_mul,Nat.mul_div_cancel' ((per_ann x q).mp h),
    ZMod.natCast_zmod_val]
def vector (x : BW m) (X : Table p m) : W p (period x) :=
  fun i => digit x (charges X i)
def baseShift (p : ℕ) [NeZero p] (u : ℕ) : ZMod (p*m) :=
  up p (T u : ZMod m) + boost (mul_comm p m) ((T p : ZMod p)*u)
def off (r : ZMod (p*m)) (x : BW m) := r - baseShift p (wt x)

variable {c : Codec m} {w w' : BW (p*m)} {C X X' : Table p m}
theorem vec_get (b : Frame c w C X) (h : Flat C) (i : ZMod p) :
    character (C 0) (vector (C 0) X i) = charges X i := by
  apply digit_spec
  have a := b.ann i
  rwa [sizes,h i] at a
theorem vec_flat (b : Frame c w C X) (h : Flat C)
    (e : Flat (vector (C 0) X)) : Flat X := by
  intro i
  apply b.ident (h i)
  rw [← vec_get b h i,← vec_get b h 0,e i]
theorem vec_total (b : Frame c w C X) (h : Flat C) :
    down (dvd_mul_left m p) (off (res w) (C 0)) =
    character (C 0) (total (vector (C 0) X)) := by
  rw [total,map_sum]
  simp_rw [vec_get b h]
  change _ = total (charges X)
  rw [b.total_charge,off,map_sub,baseShift,map_add,project_up,boost_val,map_mul,
      map_natCast,ZMod.natCast_self,zero_mul,add_zero]
  congr 1
  conv => rhs; arg 2; ext i; rw [h i]
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

theorem vec_const (b : Frame c w C X) (_h : Flat C) (a : Flat X) :
    off (res w) (C 0) = up p (charges X 0) := by
  rw [off,b.1.const a,baseShift, b.count,add_sub_add_right_eq_sub]
  exact (map_sub (upH p m) _ _).symm

def encodeGaps (r : ZMod (p*m)) (x : BW m) (X : Table p m) : W p (period x) :=
  (engine p (period x) (per_pos x)).code
    (aligned (character x) (off r x) (vector x X))
theorem gap_bridge (b : Frame c w C X) (h : Flat C) :
    Bridge (character (C 0)) (off (res w) (C 0)) (vector (C 0) X) (encodeGaps (res w) (C 0) X) := by
  refine ⟨vec_total b h,fun e => ?_,rfl⟩
  rw [vec_get b h]
  exact vec_const b h (vec_flat b h e)

def sameRows (w : BW (p*m)) (C X : Table p m) :=
  makeRows (C 0) (encodeGaps (res w) (C 0) X)
theorem same_read (a : Frame c w C X) (b : Frame c w' C X') (h : Flat C)
    (r : res w = res w') (e : Cyc (weave (sameRows w C X)) (weave (sameRows w' C X'))) : w=w' := by
  obtain ⟨s,hs⟩ := e
  have A := gap_bridge a h
  have B := gap_bridge b h
  have tr := path_turn _ (read_path _ (bridge_sum A) (bridge_sum B) hs)
  rw [← r] at tr B
  obtain ⟨t,ht⟩ := bridge_read (f:=character (C 0)) (boost_inj (cfMul _)) A B ⟨_,tr⟩
  apply frame_recover a b r (t:=t)
  · funext i; exact (h (t+i)).trans (h i).symm
  · funext i
    change charges X (t+i) = charges X' i
    rw [← vec_get a h,← vec_get b h]
    exact congrArg (character _) (congrFun ht i)
end

section
variable {m : ℕ} [NeZero m]

theorem pair_zero (d u b : ℕ) (e : d*u=m*b) (odd : ¬p ∣ d) :
    (T p : ZMod p)*b*((m : ZMod p) - u)=0 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl|hp
  · have hd : (d : ZMod 2) = 1 := by
      have ha := (ZMod.natCast_eq_zero_iff d 2).not.mpr odd
      generalize (d : ZMod 2) = a at *
      fin_cases a <;> first | rfl | contradiction
    have hu := congrArg (Nat.cast (R:=ZMod 2)) e
    simp only [Nat.cast_mul,hd,one_mul] at hu
    rw [hu]
    generalize (b : ZMod 2) = c
    have hh : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
      intro y; fin_cases y
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hh c with rfl|rfl <;> ring
  · have t : p ∣ T p := by
      rw [T,Nat.choose_two_right]
      have h : 2 ∣ p-1 := by omega
      obtain ⟨k,hk⟩ := h
      rw [hk,mul_comm 2 k,← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      exact dvd_mul_right _ _
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr t,zero_mul,zero_mul]

theorem sign_zero (d u : ℕ) (e : (d : ZMod m)*u=0) (odd : ¬p ∣ d) :
    (d : ZMod (p*m))*T p*u*((m : ZMod (p*m))-u)=0 := by
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at e
  obtain ⟨b,hb⟩ := e
  have t := congrArg (boost (mul_comm p m)) (pair_zero d u b hb odd)
  rw [map_zero,← Nat.cast_mul,mul_sub,← Nat.cast_mul,← Nat.cast_mul,map_sub,
    boost_nat,boost_nat,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at t
  have h : (d : ZMod (p*m))*u = m*b := by rw [← Nat.cast_mul,← Nat.cast_mul,hb]
  calc
    _ = (T p : ZMod (p*m)) * (d*u) * ((m : ZMod (p*m))-u) := by ring
    _ = _ := by rw [h,← t]; ring

theorem shift_constant (d u : ℕ) (e : (d : ZMod m)*u=0) (odd : ¬p ∣ d) :
    (d : ZMod (p*m)) * (baseShift (m:=m) p u - (T (p*u) : ZMod (p*m))) = 0 := by
  rw [baseShift,up_nat,← Nat.cast_mul (α:=ZMod p),boost_nat,Nat.cast_mul,Tmul,Nat.cast_add,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  convert sign_zero d u e odd using 1
  ring

variable {c : Codec m} {w : BW (p*m)} {C X : Table p m}
theorem fixed_ann (b : Frame c w C X) (h : Flat C) (g : Flat X)
    (odd : ¬p ∣ period (C 0)) :
    (period (C 0) : ZMod (p*m))*charge w=0 := by
  have ku : wt w = p*wt (C 0) := by
    rw [b.wt_row,wSum]
    conv => lhs; arg 2; ext i; rw [h i]
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul]
  have e := vec_const b h g
  rw [off] at e
  rw [charge,ku, ← sub_add_sub_cancel (res w) (baseShift p (wt (C 0))) _,e,
      mul_add,shift_constant _ _ (per_wt (C 0)) odd,add_zero]
  have a := smul_f (upH p m) (charges X 0) (period (C 0))
  rw [show (period (C 0) : ZMod m) * charges X 0 = 0 from b.ann 0,map_zero] at a
  exact a.symm

theorem same_ann (b : Frame c w C X) (h : Flat C) (s : ZMod (p*m))
    (e : turn s (weave (sameRows w C X)) = weave (sameRows w C X)) : s*charge w=0 := by
  have g := gap_bridge b h
  have q := bridge_sum g
  have a := read_path _ q q e
  have st := path_stab q s.val a
  rw [ZMod.natCast_eq_zero_iff] at st
  by_cases flat : Flat (encodeGaps (res w) (C 0) X)
  · have odd : ¬p ∣ period (C 0) := fun dv => no_flat_one dv q flat
    have f := bridge_flat (f:=character (C 0)) (boost_inj (cfMul _)) g flat
    simpa using annul (fixed_ann b h (vec_flat b h f) odd) st
  · have z := orbit_free flat (path_turn s.val a)
    have v := lo_zero (s:=s) (by rwa [lo,dn_val])
    rw [v] at e ⊢
    apply frame_ann b
    intro i
    have u := congrArg (fun y => outRow y i) e
    change outRow _ i = outRow _ i at u
    rw [out_up,out_weave] at u
    have ne := per_iff (sameRows w C X i) (hi s).val
    rw [ZMod.natCast_zmod_val] at ne
    rw [sizes,per_cyc (make_pattern h (encodeGaps (res w) (C 0) X) i)]
    exact ne.mp u
end

end Rows
end

