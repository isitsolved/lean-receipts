import Origin
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
noncomputable section
namespace Rows
open Finset Wheel
variable {p : ℕ} [Fact p.Prime]

section
variable {m : ℕ} [NeZero m]
theorem dn_val {d : ℕ} (h : d ∣ m) (t : ZMod m) : down h t = (t.val : ZMod d) := by
  have e := map_natCast (down h) t.val
  rwa [ZMod.natCast_zmod_val] at e
theorem dn_zero {d : ℕ} (h : d ∣ m) (t : ZMod m) : down h t = 0 ↔ d ∣ t.val := by
  rw [dn_val,ZMod.natCast_eq_zero_iff]
theorem annul {x : ZMod m} {a b : ℕ} (e : (a : ZMod m)*x=0) (h : a ∣ b) :
    (b : ZMod m)*x=0 := by
  obtain ⟨k,rfl⟩ := h
  rw [mul_comm a k,Nat.cast_mul,mul_assoc,e,mul_zero]
theorem gcd_ann {x : ZMod m} {a b : ℕ} (ha : (a : ZMod m)*x=0)
    (hb : (b : ZMod m)*x=0) : (a.gcd b : ZMod m)*x=0 := by
  have e (k : ℕ) : (k : ZMod m)*x=0 ↔ m ∣ k*x.val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [e, ← Nat.gcd_mul_right]
  exact Nat.dvd_gcd ((e a).mp ha) ((e b).mp hb)

def prefixL (d : Vec p ℕ) (i : ZMod p) :=
  (univ.filter (fun j : ZMod p => j.val < i.val)).lcm d
def width (d : Vec p ℕ) (i : ZMod p) := Nat.gcd (prefixL d i) (d i)
def phase (d : Vec p ℕ) (x : W p m) (i : ZMod p) : ℕ := (x i).val / (m / width d i)
theorem phase_lt {d : Vec p ℕ} (h : ∀ i, d i ∣ m) (x : W p m) (i : ZMod p) :
    phase d x i < width d i := by
  have dv : width d i ∣ m := dvd_trans (Nat.gcd_dvd_right _ _) (h i)
  apply Nat.div_lt_of_lt_mul
  rw [Nat.div_mul_cancel dv]
  exact (x i).val_lt

theorem sync_forward {d : Vec p ℕ} (h : ∀ i, d i ∣ m) {x y : W p m} (t : ZMod m)
    (e : ∀ i, down (h i) ((phase d x i : ZMod m) + t) = down (h i) (phase d y i)) :
    ∀ i, phase d x i = phase d y i ∧ d i ∣ t.val := by
  suffices ∀ n : ℕ, ∀ i : ZMod p, i.val = n → phase d x i = phase d y i ∧ d i ∣ t.val
    from fun i => this i.val i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    have L : prefixL d i ∣ t.val := by
      apply Finset.lcm_dvd
      intro j hj
      exact (ih j.val ((mem_filter.mp hj).2.trans_eq hi) j rfl).2
    have a := e i
    rw [map_add,map_natCast,map_natCast,dn_val,← Nat.cast_add,ZMod.natCast_eq_natCast_iff] at a
    have q := a.of_dvd (show width d i ∣ d i from Nat.gcd_dvd_right _ _)
    have g : width d i ∣ t.val := dvd_trans (Nat.gcd_dvd_left _ _) L
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr g,
      add_zero] at q
    have he := congrArg ZMod.val q
    rw [ZMod.val_natCast_of_lt (phase_lt h x i), ZMod.val_natCast_of_lt (phase_lt h y i)] at he
    rw [he,← ZMod.natCast_eq_natCast_iff,Nat.cast_add] at a
    exact ⟨he,(ZMod.natCast_eq_zero_iff _ _).mp (add_left_cancel (a.trans (add_zero _).symm))⟩

theorem same_cell {x y : ZMod m} {g : ℕ} (dv : g ∣ m)
    (h : (g : ZMod m)*(x-y)=0) (q : x.val / (m/g) = y.val / (m/g)) : x=y := by
  rw [mul_sub,sub_eq_zero] at h
  have a : g * x.val ≡ g * y.val [MOD g*(m/g)] := by
    rw [Nat.mul_div_cancel' dv,← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,h]
  have r := Nat.ModEq.mul_left_cancel' (Nat.pos_of_dvd_of_pos dv (NeZero.pos _)).ne' a
  change x.val % (m/g) = y.val % (m/g) at r
  apply ZMod.val_injective
  calc
    _ = _ := (Nat.mod_add_div x.val (m/g)).symm
    _ = y.val := by rw [r,q,Nat.mod_add_div]

theorem sync_read {d : Vec p ℕ} (h : ∀ i, d i ∣ m) {x y : W p m}
    (hx : ∀ i, (d i : ZMod m)*x i=0) (hy : ∀ i, (d i : ZMod m)*y i=0)
    (s : total x = total y) (e : ∀ i, phase d x i = phase d y i) : x=y := by
  funext i
  suffices ∀ n : ℕ, ∀ j : ZMod p, p-j.val=n → x j=y j from this _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj
    apply same_cell (dvd_trans (Nat.gcd_dvd_right (prefixL d j) (d j)) (h j)) _ (e j)
    apply gcd_ann _ (by rw [mul_sub,hx,hy,sub_self])
    have u : ∑ l, (prefixL d j : ZMod m)*(x l-y l) = 0 := by
      rw [← mul_sum,sum_sub_distrib,show ∑ l,x l = ∑ l,y l from s,sub_self,mul_zero]
    rw [sum_eq_single j] at u
    · exact u
    · intro l _ hl
      by_cases lt : l.val < j.val
      · have dv : d l ∣ prefixL d j := dvd_lcm (mem_filter.mpr ⟨mem_univ _,lt⟩)
        rw [mul_sub,annul (hx l) dv,annul (hy l) dv,sub_self]
      · have ne : l.val ≠ j.val := fun hh : l.val = j.val => hl (ZMod.val_injective _ hh)
        have := l.val_lt
        have hlt : p - l.val < n := by omega
        rw [ih (p-l.val) hlt l rfl,sub_self,mul_zero]
    · simp
end

abbrev BW (n : ℕ) := Vec n Bool
section
variable {n : ℕ} [NeZero n]

def wt (x : BW n) := ∑ i, (x i).toNat
def res (x : BW n) := ∑ i, i*((x i).toNat : ZMod n)
def T (u : ℕ) := u.choose 2
def charge (x : BW n) := res x - (T (wt x) : ZMod n)
def period (x : BW n) := Function.minimalPeriod (turn 1) x
def copies (x : BW n) := n / period x

theorem wt_turn (x : BW n) (t : ZMod n) : wt (turn t x) = wt x :=
  turns t (fun i => (x i).toNat)
theorem wt_cyc {x y : BW n} (h : Cyc x y) : wt x = wt y := by
  obtain ⟨t,rfl⟩ := h
  exact (wt_turn x t).symm
theorem res_turn (x : BW n) (t : ZMod n) :
    res (turn t x) = res x - t * wt x := by
  apply eq_sub_iff_add_eq.mpr
  rw [← wt_turn x t,wt,Nat.cast_sum, mul_sum,res, ← sum_add_distrib]
  simp only [turn,← add_mul]
  simp_rw [add_comm _ t]
  exact Equiv.sum_comp (Equiv.addLeft t)
    (fun i : ZMod n => i*((x i).toNat : ZMod n))

theorem per_iff (x : BW n) (s : ℕ) : turn (s : ZMod n) x = x ↔ period x ∣ s := by
  have q : (turn 1)^[s] x = turn (s : ZMod n) x := by
    induction s with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih,Nat.cast_succ,turnadd]
  rw [← q]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd
theorem per_dvd (x : BW n) : period x ∣ n := (per_iff x n).mp (by simp)
theorem per_pos (x : BW n) : 0 < period x := Nat.pos_of_dvd_of_pos (per_dvd x) (NeZero.pos n)
instance per_nz (x : BW n) : NeZero (period x) := ⟨(per_pos x).ne'⟩
theorem per_cyc {x y : BW n} (h : Cyc x y) : period x = period y := by
  have aux {a b : BW n} (e : Cyc a b) : period a ∣ period b := by
    obtain ⟨t,rfl⟩ := e
    rw [← per_iff]
    have q := (per_iff (turn t a) (period (turn t a))).mpr (dvd_refl _)
    apply_fun turn (-t) at q
    rwa [turnadd, turnadd, turnadd, add_neg_cancel, turn0, add_comm t,
      add_assoc,neg_add_cancel,add_zero] at q
  exact Nat.dvd_antisymm (aux h) (aux h.symm)

def pr (x : BW n) := down (per_dvd x)
theorem per_eq (x : BW n) (s t : ZMod n) :
    turn s x = turn t x ↔ pr x s = pr x t := by
  have u := per_iff x (s-t).val
  rw [ZMod.natCast_zmod_val,← dn_zero (per_dvd x),map_sub,sub_eq_zero] at u
  rw [pr,← u]
  constructor
  · intro e
    rw [sub_eq_add_neg, ← turnadd, e,turnadd, add_neg_cancel,turn0]
  · intro e
    apply_fun turn t at e
    rwa [turnadd,sub_add_cancel] at e
theorem per_ann (x : BW n) (q : ZMod n) :
    (period x : ZMod n)*q = 0 ↔ copies x ∣ q.val := by
  have eq := Nat.mul_div_cancel' (per_dvd x)
  rw [← Nat.mul_dvd_mul_iff_left (per_pos x),show period x*copies x=n from eq,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
theorem per_wt (x : BW n) : (period x : ZMod n)*(wt x : ZMod n) = 0 := by
  have e := res_turn x (period x)
  rw [(per_iff x _).mpr (dvd_refl _)] at e
  exact (sub_right_inj.mp (e.symm.trans (sub_zero _).symm))
theorem annihilator (x : BW n) (s : ZMod n) :
    (period x : ZMod n)*s=0 ↔ ∀ t : ZMod n, turn t x = x → t*s=0 := by
  constructor
  · intro h t ht
    have e := per_iff x t.val
    rw [ZMod.natCast_zmod_val] at e
    simpa using annul h (e.mp ht)
  · intro h
    exact h _ ((per_iff _ _).mpr (dvd_refl _))
end
theorem Tsum (u : ℕ) : T u = ∑ i ∈ range u, i := by
  rw [T, Nat.choose_two_right,sum_range_id]
theorem Tadd (u v : ℕ) : T (u+v) = T u + T v + u*v := by
  rw [Tsum,Tsum,Tsum,sum_range_add]
  rw [Finset.sum_add_distrib,Finset.sum_const,card_range,smul_eq_mul]
  ring
theorem Tmul (p u : ℕ) : T (p*u) = p*T u + T p*u^2 := by
  induction p with
  | zero => simp [T]
  | succ p ih =>
    rw [Nat.succ_mul, Tadd,ih,Tadd p 1,show T 1=0 by decide]
    ring

section
variable {n a b : ℕ} [NeZero n] [NeZero a] [NeZero b]

def boost (e : n=a*b) : ZMod b →+ ZMod n := e.symm ▸ upH a b
theorem boost_val (e : n=a*b) (x : ZMod b) :
    boost e x = (a : ZMod n)*x.val := by subst n; rfl
theorem boost_inj (e : n=a*b) : Function.Injective (boost e) := by
  subst n; exact up_inj
theorem boost_nat (e : n=a*b) (k : ℕ) :
    boost e (k : ZMod b) = (a : ZMod n)*k := by subst n; exact up_nat k

def pos (e : n=a*b) (i : ZMod a) (j : ZMod b) : ZMod n := i.val + boost e j
theorem low_pos (e : n=a*b) (h : a ∣ n) (i : ZMod a) (j : ZMod b) :
    down h (pos e i j) = i := by simp [pos,boost_val]
def grid (e : n=a*b) : (ZMod a × ZMod b) ≃ ZMod n := by
  apply Equiv.ofBijective (fun w => pos e w.1 w.2)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [Fintype.card_prod,ZMod.card,ZMod.card,ZMod.card,e]⟩
  rintro ⟨i,j⟩ ⟨s,t⟩ h
  change pos e i j = pos e s t at h
  have dv : a ∣ n := ⟨_,e⟩
  have q := congrArg (down dv) h
  rw [low_pos,low_pos] at q
  subst s
  exact Prod.ext rfl (boost_inj e (add_left_cancel h))
theorem grid_sum {R : Type} [AddCommMonoid R] (e : n=a*b) (f : ZMod n → R) :
    ∑ i, f i = ∑ i : ZMod a, ∑ j : ZMod b, f (pos e i j) := by
  rw [← Equiv.sum_comp (grid e) f,Fintype.sum_prod_type]
  rfl
theorem wt_grid (e : n=a*b) (w : BW n) :
    wt w = ∑ i : ZMod a, wt (fun j => w (pos e i j)) :=
  grid_sum e (fun i => (w i).toNat)
theorem res_grid (e : n=a*b) (w : BW n) :
    res w = ∑ i : ZMod a,
      ((i.val : ZMod n)*wt (fun j => w (pos e i j)) +
        boost e (res (fun j => w (pos e i j)))) := by
  unfold res
  rw [grid_sum e]
  apply sum_congr rfl
  intro i _
  rw [wt, Nat.cast_sum,mul_sum,map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [pos,add_mul]
  congr 1
  rw [← nsmul_eq_mul',← nsmul_eq_mul',map_nsmul]
theorem sum_all : (∑ i : ZMod n, i) = (T n : ZMod n) := by
  rw [← sumN (fun i => i), Tsum,Nat.cast_sum]
end

section
variable {m : ℕ} [NeZero m]
abbrev Table (p m : ℕ) := Vec p (BW m)
def col (x : Table p m) (i : ZMod m) : BW p := fun j => x j i
def initRows (w : BW (p*m)) : Table p m :=
  fun j i => w (pos (mul_comm p m) i j)
theorem init_inj : Function.Injective (initRows (p:=p) (m:=m)) := by
  intro x y he
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := (grid (mul_comm p m)).surjective i
  exact congrFun (congrFun he b) a

def rSum (x : Table p m) := ∑ j,res (x j)
def wSum (x : Table p m) := ∑ j,wt (x j)
theorem count_cols (x : Table p m) : wSum x = ∑ i,wt (col x i) := by
  unfold wSum col wt; rw [sum_comm]
theorem residue_cols (x : Table p m) : rSum x = ∑ i,i*(wt (col x i) : ZMod m) := by
  unfold rSum res wt col
  rw [sum_comm]
  simp only [Nat.cast_sum,mul_sum]

theorem wt_init (w : BW (p*m)) : wSum (initRows w) = wt w := by
  rw [count_cols, wt_grid (mul_comm p m) w]
  rfl
theorem res_init (w : BW (p*m)) :
    res w = ∑ i : ZMod m, ((i.val : ZMod (p*m))*wt (col (initRows w) i) +
      boost (mul_comm p m) (res (col (initRows w) i))) := res_grid (mul_comm p m) w
theorem reduce_init (w : BW (p*m)) :
    down (dvd_mul_left m p) (res w) = rSum (initRows w) := by
  rw [res_init, residue_cols,map_sum]
  simp [boost_val]

theorem weight_live {x : BW p} (h : ¬ Flat x) : (wt x : ZMod p) ≠ 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨a,b,ha,hb⟩ : ∃ a b, x a = true ∧ x b = false := by
    cases e : x i <;> cases f : x 0 <;> first | exact ⟨i,0,e,f⟩ | exact ⟨0,i,f,e⟩ | simp_all
  have hpos : 0 < wt x := sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨a,mem_univ _,by simp [ha]⟩
  have hlt : wt x < ∑ _ : ZMod p, (1:ℕ) := by
    apply sum_lt_sum
    · intro j _; cases x j <;> decide
    · exact ⟨b,mem_univ _,by simp [hb]⟩
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one] at hlt
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hv => (Nat.le_of_dvd hpos hv).not_gt hlt
end

section
variable {m : ℕ} [NeZero m]
def heights (x : Table p m) : ZMod m → ℕ := fun i => wt (col x i)
def pick (f : ZMod m → ℕ) (p : ℕ) : ZMod m := by
  classical
  exact if h : ∃ i,(f i : ZMod p) ≠ 0 then h.choose else 0
def key (x : Table p m) := pick (heights x) p
def fixCol (x : BW p) := turn (res x / (wt x : ZMod p)) x
def prep (x : Table p m) : Table p m :=
  fun j i => if i = key x then fixCol (col x i) j else x j i

theorem col_key (x : Table p m) : col (prep x) (key x) = fixCol (col x (key x)) := by
  funext j; simp [col,prep]
theorem col_other (x : Table p m) {i : ZMod m} (h : i ≠ key x) :
    col (prep x) i = col x i := by
  funext j; simp [col,prep,h]
theorem col_prep (x : Table p m) (i : ZMod m) : Cyc (col x i) (col (prep x) i) := by
  by_cases e : i = key x
  · rw [e,col_key]; exact ⟨_,rfl⟩
  · rw [col_other _ e]; exact cyc_refl _
theorem prep_wt (x : Table p m) : wSum (prep x) = wSum x := by
  rw [count_cols,count_cols]
  exact sum_congr rfl fun i _ => (wt_cyc (col_prep x i)).symm
theorem prep_res (x : Table p m) : rSum (prep x) = rSum x := by
  rw [residue_cols,residue_cols]
  exact sum_congr rfl fun i _ => by rw [← wt_cyc (col_prep x i)]
theorem table_ext {x y : Table p m} (e : ∀ i, col x i = col y i) : x=y :=
  funext fun j => funext fun i => congrFun (e i) j
theorem flat_col {x : Table p m} (h : Flat x) (i : ZMod m) : Flat (col x i) :=
  fun j => congrFun (h j) i
theorem prep_flat {x : Table p m} (h : Flat (prep x)) : x = prep x :=
  table_ext fun i => ((col_prep x i).symm.eq_of_flat (flat_col h i)).symm
theorem key_dead {x : Table p m} (h : (wt (col x (key x)) : ZMod p) = 0) :
    ∀ i, Flat (col x i) := by
  intro i
  by_contra hi
  have a : ∃ j, (heights x j : ZMod p) ≠ 0 := ⟨i,weight_live hi⟩
  change (heights x (pick (heights x) p) : ZMod p) = 0 at h
  rw [pick,dif_pos a] at h
  exact a.choose_spec h
theorem fixed_res {x : BW p} (h : (wt x : ZMod p) ≠ 0) : res (fixCol x) = 0 := by
  rw [fixCol,res_turn, div_mul_cancel₀ _ h,sub_self]
theorem cyclic_in_column {x y : Table p m} (e : Cyc x y) (i : ZMod m) :
    Cyc (col x i) (col y i) := by
  obtain ⟨t,rfl⟩ := e
  exact ⟨t,rfl⟩
theorem prep_align {x y : Table p m} (e : Cyc (prep x) (prep y)) :
    key x = key y ∧ prep x = prep y := by
  have co (i) := (col_prep x i).trans ((cyclic_in_column e i).trans (col_prep y i).symm)
  have he : heights x = heights y := funext fun i => wt_cyc (co i)
  have hk : key x = key y := congrArg (fun f => pick f p) he
  refine ⟨hk,?_⟩
  by_cases dead : (wt (col x (key x)) : ZMod p) = 0
  · exact table_ext fun i => (cyclic_in_column e i).eq_of_flat
      (by rw [← (col_prep x i).eq_of_flat (key_dead dead i)]; exact key_dead dead i)
  have dead' : (wt (col y (key y)) : ZMod p) ≠ 0 := by rw [← hk,← wt_cyc (co _)]; exact dead
  obtain ⟨t,ht⟩ := e
  have m' : turn t (col (prep x) (key x)) = col (prep y) (key y) := by
    change col (turn t (prep x)) (key x) = _
    rw [ht,hk]
  rw [col_key,col_key] at m'
  have r := congrArg res m'
  rw [res_turn,fixed_res dead,fixed_res dead',zero_sub, neg_eq_zero,fixCol,wt_turn] at r
  rw [(mul_eq_zero.mp r).resolve_right dead,turn0] at ht
  exact ht
theorem col_read {x y : BW p} (e : Cyc x y) (h : res x = res y) : x=y := by
  by_cases hf : Flat x
  · exact e.eq_of_flat hf
  obtain ⟨t,rfl⟩ := e
  rw [res_turn] at h
  have e0 : t * (wt x : ZMod p) = 0 :=
    sub_right_inj.mp (h.symm.trans (sub_zero _).symm)
  rw [(mul_eq_zero.mp e0).resolve_right (weight_live hf),turn0]

theorem prep_read {x y : BW (p*m)} (r : res x = res y)
    (e : Cyc (prep (initRows x)) (prep (initRows y))) : x = y := by
  obtain ⟨hk,he⟩ := prep_align e
  have rest (i) (hi : i ≠ key (initRows x)) :
      col (initRows x) i = col (initRows y) i := by
    rw [← col_other _ hi,he,col_other _ (hk ▸ hi)]
  apply init_inj
  apply table_ext
  intro i
  by_cases hi : i = key (initRows x)
  · have c := col_prep (initRows x) i
    rw [he] at c
    have q := c.trans (col_prep (initRows y) i).symm
    apply col_read q
    let A (w : BW (p*m)) (j : ZMod m) :=
      (j.val : ZMod (p*m))*wt (col (initRows w) j) +
      boost (mul_comm p m) (res (col (initRows w) j))
    have sum : ∑ j,A x j = ∑ j,A y j := (res_init x).symm.trans (r.trans (res_init y))
    have b : ∑ j ∈ univ.erase i, A x j = ∑ j ∈ univ.erase i,A y j := by
      apply sum_congr rfl
      intro j hj
      have ne := (mem_erase.mp hj).1
      unfold A
      rw [rest j (by rwa [← hi])]
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (A y) (mem_univ i), b] at sum
    have a := add_right_cancel sum
    unfold A at a
    rw [wt_cyc q] at a
    exact boost_inj _ (add_left_cancel a)
  · exact rest i hi
end

end Rows
end

