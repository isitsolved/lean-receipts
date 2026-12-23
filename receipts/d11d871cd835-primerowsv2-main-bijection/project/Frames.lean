import Split
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
noncomputable section
namespace Rows
open Finset Wheel
variable {p : ℕ} [Fact p.Prime]

section
variable {m : ℕ} [NeZero m]
theorem keys_flat_res (x : BW (p*m)) (h : Flat (initRows x)) :
    res x = up p (res (initRows x 0)) +
      boost (mul_comm p m) ((T p : ZMod p) * wt (initRows x 0)) := by
  let a := initRows x 0
  have E (i : ZMod m) : col (initRows x) i = fun _ => a i := funext fun j => congrFun (h j) i
  have F (i : ZMod m) : wt (col (initRows x) i) = p * (a i).toNat := by
    rw [E,wt,sum_const,card_univ,ZMod.card,smul_eq_mul]
  have G (i : ZMod m) : res (col (initRows x) i) = (T p : ZMod p) * (a i).toNat := by
    rw [E,res,← sum_mul,sum_all]
  rw [res_init,sum_add_distrib]
  congr 1
  · rw [res,up_sum]
    apply sum_congr rfl
    intro i _
    rw [F,Nat.cast_mul]
    change _ = up p (i*((a i).toNat : ZMod m))
    conv => rhs; arg 2; lhs; rw [← ZMod.natCast_zmod_val i]
    rw [← Nat.cast_mul (α:=ZMod m),up_nat,Nat.cast_mul]
    ring
  · rw [wt,Nat.cast_sum,mul_sum,map_sum]
    exact sum_congr rfl fun i _ => by rw [G]

structure Bundle (w : BW (p*m)) (X : Table p m) : Prop where
  setup : Cyc (prep (initRows w)) X

theorem Bundle.rotate {w : BW (p*m)} {X : Table p m} (b : Bundle w X) (t : ZMod p) :
    Bundle w (turn t X) := ⟨b.setup.trans ⟨t,rfl⟩⟩
theorem Bundle.weight {w : BW (p*m)} {X : Table p m} (b : Bundle w X) :
    wt w = wSum X := by
  obtain ⟨⟨t,rfl⟩⟩ := b
  rw [← wt_init w,← prep_wt]
  exact (turns t (fun j => wt (prep (initRows w) j))).symm
theorem Bundle.project {w : BW (p*m)} {X : Table p m} (b : Bundle w X) :
    down (dvd_mul_left m p) (res w) = rSum X := by
  obtain ⟨⟨t,rfl⟩⟩ := b
  rw [reduce_init,← prep_res]
  exact (turns t (fun j => res (prep (initRows w) j))).symm
theorem Bundle.const {w : BW (p*m)} {X : Table p m} (b : Bundle w X) (e : Flat X) :
    res w = up p (res (X 0)) + boost (mul_comm p m) ((T p : ZMod p) * wt (X 0)) := by
  have v := (b.setup.symm.eq_of_flat e).symm
  have a : initRows w = X := (prep_flat (v.symm ▸ e)).trans v
  rw [keys_flat_res w (a.symm ▸ e),a]
theorem Bundle.read {w w' : BW (p*m)} {X Y : Table p m} (b : Bundle w X) (c : Bundle w' Y)
    (r : res w = res w') (e : Cyc X Y) : w=w' :=
  prep_read r (b.setup.trans (e.trans c.setup.symm))

def outRow (w : BW (p*m)) (j : ZMod p) : BW m := fun i => w (joinD j i)
def weave (Y : Table p m) : BW (p*m) := fun i => Y (lo i) (hi i)
theorem out_weave (Y : Table p m) : outRow (weave Y) = Y := by
  funext j i
  simp [weave,outRow,lo_join,hi_join]
theorem weave_weight (Y : Table p m) : wt (weave Y) = wSum Y := by
  have a : wt (weave Y) = wSum (outRow (weave Y)) := wt_grid rfl (weave Y)
  rw [out_weave] at a
  exact a
theorem join_shift (s : ZMod (p*m)) (j : ZMod p) (i : ZMod m) :
    s + joinD j i = joinD (lo s + j) (hi (s + joinD j 0) + i) := by
  have e := join_split (s+joinD j (0:ZMod m))
  have a : lo (s+joinD j (0:ZMod m)) = lo s + j := by
    unfold lo
    rw [map_add]
    exact congrArg (_+·) (lo_join _ _)
  rw [a] at e
  have b (x : ZMod p) (y : ZMod m) : joinD x y = x.val + upH p m y := rfl
  rw [b (lo s + j),map_add,← add_assoc,← b,e,b j 0,map_zero,add_zero,b,add_assoc]
theorem out_shift (w : BW (p*m)) (s : ZMod (p*m)) (j : ZMod p) :
    outRow (turn s w) j = turn (hi (s+joinD j 0)) (outRow w (lo s + j)) := by
  funext i
  simp only [outRow,turn]
  rw [join_shift]
theorem out_up (w : BW (p*m)) (t : ZMod m) (j : ZMod p) :
    outRow (turn (up p t) w) j = turn t (outRow w j) := by
  funext i
  change w (up p t + joinD j i) = w (joinD j (t+i))
  congr 1
  change upH p m t + (j.val + upH p m i) = j.val + upH p m (t+i)
  rw [map_add,add_left_comm]
theorem lo_zero {s : ZMod (p*m)} (h : lo s = 0) : s = up p (hi s) := by
  have a := join_split s
  rw [h,joinD,ZMod.val_zero,Nat.cast_zero,zero_add] at a
  exact a.symm
end

structure Codec (n : ℕ) [NeZero n] where
  send : BW n → BW n
  norm (x) : chooseOrigin (send x) = send x
  count (x) : wt (send x) = wt x
  eligible (x) : (period (send x) : ZMod n)*charge x=0
  recover {x y} : charge x = charge y → send x = send y → x=y

section
variable {m : ℕ} [NeZero m]
def faces (c : Codec m) (X : Table p m) : Table p m := fun i => c.send (X i)
def charges (X : Table p m) : W p m := fun i => charge (X i)
def sizes (C : Table p m) := fun i => period (C i)
def Frame (c : Codec m) (w : BW (p*m)) (C X : Table p m) :=
  Bundle w X ∧ C = faces c X ∧ chooseOrigin C = C
theorem frame_exists (c : Codec m) (w : BW (p*m)) : ∃ C X, Frame c w C X := by
  let X := prep (initRows w)
  let C := faces c X
  obtain ⟨t,ht⟩ := origin_spec C
  refine ⟨turn t C,turn t X,⟨⟨t,rfl⟩⟩,rfl,?_⟩
  rw [← origin_eq (show Cyc C (turn t C) from ⟨t,rfl⟩),ht]
variable {w w' : BW (p*m)} {C C' X X' Y Y' : Table p m} {c : Codec m}
theorem Frame.face (b : Frame c w C X) (j) : C j = c.send (X j) := by rw [b.2.1]; rfl
theorem Frame.norm (b : Frame c w C X) (j) : chooseOrigin (C j) = C j := by
  rw [b.face,c.norm]
theorem Frame.count (b : Frame c w C X) (j) : wt (C j) = wt (X j) := by
  rw [b.face,c.count]
theorem Frame.ann (b : Frame c w C X) (j) : (sizes C j : ZMod m)*charges X j=0 := by
  unfold sizes charges
  rw [b.face,c.eligible]
theorem Frame.total_charge (b : Frame c w C X) :
    total (charges X) = down (dvd_mul_left m p) (res w) - ∑ j,(T (wt (C j)) : ZMod m) := by
  unfold total charges charge
  simp_rw [b.count]
  rw [sum_sub_distrib,b.1.project]
  rfl
theorem Frame.wt_row (b : Frame c w C X) : wt w = wSum C := by
  rw [b.1.weight,wSum,wSum]
  simp_rw [b.count]
theorem Frame.ident (b : Frame c w C X) {i j} (h : C i = C j) (e : charges X i = charges X j) :
    X i = X j := c.recover e ((b.face i).symm.trans (h.trans (b.face j)))

def Pattern (C Y : Table p m) : Prop := ∀ i, Cyc (C i) (Y i)
theorem frame_shift (a : Frame c w C X) (b : Frame c w' C' X') (y : Pattern C Y)
    (y' : Pattern C' Y') {s} (e : turn s (weave Y) = weave Y') : turn (lo s) C = C' := by
  funext i
  have v := out_shift (weave Y) s i
  rw [e,out_weave,out_weave] at v
  have r : Cyc (C (lo s+i)) (C' i) :=
    (y _).trans ((show Cyc (Y (lo s+i)) (Y' i) from ⟨_,v.symm⟩).trans (y' i).symm)
  exact (a.norm _).symm.trans ((origin_eq r).trans (b.norm _))

theorem frame_same (a : Frame c w C X) (b : Frame c w' C' X') (y : Pattern C Y)
    (y' : Pattern C' Y') (e : Cyc (weave Y) (weave Y')) : C=C' := by
  obtain ⟨s,h⟩ := e
  exact a.2.2.symm.trans ((origin_eq ⟨_,frame_shift a b y y' h⟩).trans b.2.2)

theorem frame_count (b : Frame c w C X) (y : Pattern C Y) : wt (weave Y) = wt w := by
  rw [weave_weight,b.wt_row]
  exact sum_congr rfl fun i _ => (wt_cyc (y i)).symm

theorem frame_recover (a : Frame c w C X) (b : Frame c w' C X') (r : res w = res w')
    {t : ZMod p} (h : turn t C = C) (e : turn t (charges X) = charges X') : w=w' := by
  apply a.1.read b.1 r
  refine ⟨t,?_⟩
  funext i
  exact c.recover (congrFun e i) ((a.face _).symm.trans ((congrFun h i).trans (b.face _)))

def distinctRows (C X : Table p m) : Table p m :=
  fun i => turn (phase (sizes C) (charges X) i) (C i)
theorem distinct_pattern (C X : Table p m) : Pattern C (distinctRows C X) := fun _ => ⟨_,rfl⟩
theorem distinct_shift (a : Frame c w C X) (b : Frame c w' C X') (h : ¬ Flat C)
    {s} (e : turn s (weave (distinctRows C X)) = weave (distinctRows C X')) :
    s = up p (hi s) ∧ ∀ i,
      phase (sizes C) (charges X) i = phase (sizes C) (charges X') i ∧
        sizes C i ∣ (hi s).val := by
  have z := lo_zero (orbit_free h (frame_shift a b (distinct_pattern _ _) (distinct_pattern _ _) e))
  refine ⟨z,sync_forward (fun i => per_dvd (C i)) _ ?_⟩
  intro i
  rw [z] at e
  have v := congrArg (fun u => outRow u i) e
  change outRow _ i = outRow _ i at v
  rw [out_up,out_weave,out_weave,distinctRows,distinctRows,turnadd,per_eq] at v
  exact v
theorem distinct_read (a : Frame c w C X) (b : Frame c w' C X') (h : ¬ Flat C)
    (r : res w = res w') (e : Cyc (weave (distinctRows C X)) (weave (distinctRows C X'))) : w=w' := by
  obtain ⟨s,hs⟩ := e
  have u := (distinct_shift a b h hs).2
  have f : total (charges X) = total (charges X') := by rw [a.total_charge,b.total_charge,r]
  have g := sync_read (fun i => per_dvd (C i)) a.ann b.ann f (fun i => (u i).1)
  exact frame_recover a b r (turn0 C) ((turn0 _).trans g)
end

section
variable {m : ℕ} [NeZero m]
theorem lift_ann (t : ZMod m) (q : ZMod (p*m))
    (h : t * down (dvd_mul_left m p) q = 0) : up p t * q = 0 := by
  have a : up p (t * down (dvd_mul_left m p) q) = up p t * q := by
    rw [dn_val]
    conv => lhs; arg 2; lhs; rw [← ZMod.natCast_zmod_val t]
    rw [← Nat.cast_mul, up_nat,Nat.cast_mul,← mul_assoc, ZMod.natCast_zmod_val]
    rfl
  rw [← a,h];simp [up]

theorem ann_sum {ι : Type} (s : Finset ι) (u : ι → ℕ) (t : ZMod m)
    (hu : ∀ i, t*(u i : ZMod m)=0) :
    t*(T (∑ i ∈ s,u i) : ZMod m) = t*∑ i ∈ s,(T (u i) : ZMod m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T]
  | insert i s e ih =>
    rw [sum_insert e,sum_insert e,Tadd,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
       mul_add,mul_add,ih,← mul_assoc,hu,zero_mul,add_zero,mul_add]
theorem frame_ann {c : Codec m} {w : BW (p*m)} {C X : Table p m} (b : Frame c w C X)
    {t : ZMod m} (h : ∀ i,sizes C i ∣ t.val) : up p t * charge w = 0 := by
  apply lift_ann
  have k (i) : t*(wt (C i) : ZMod m)=0 := by
    simpa using annul (per_wt (C i)) (h i)
  have q (i) : t*charges X i=0 := by simpa using annul (b.ann i) (h i)
  have u : t*total (charges X)=0 := by rw [total,mul_sum]; exact sum_eq_zero fun i _ => q i
  rw [b.total_charge,mul_sub] at u
  rw [charge,map_sub,map_natCast,mul_sub,b.wt_row,wSum,ann_sum univ (fun i => wt (C i)) t k]
  exact u
theorem distinct_ann {c : Codec m} {w : BW (p*m)} {C X : Table p m} (b : Frame c w C X)
    (h : ¬ Flat C) (s : ZMod (p*m))
    (e : turn s (weave (distinctRows C X)) = weave (distinctRows C X)) :
    s*charge w=0 := by
  obtain ⟨eq,a⟩ := distinct_shift b b h e
  rw [eq]
  exact frame_ann b fun i => (a i).2
end

end Rows
end

