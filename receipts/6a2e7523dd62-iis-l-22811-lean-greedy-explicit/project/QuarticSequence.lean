import QuarticBasic

namespace QuarticGreedy

/-- Scanning the positive candidates in order implements the subset-sum test
in the OEIS definition. The state after n records precisely the accepted roots. -/
def chosen : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => let A := chosen n
           if ∃ s∈A.powerset, ∑ r∈s, r^4=(n+1)^4 then A else insert (n+1) A

noncomputable def sequence (n : ℕ) : ℕ := Nat.nth (fun x => x∈chosen x) (n-1)

private theorem chosen_iff (crit : ∀ x, 0 < x → (Root x ↔ ¬SmallRep x)) (n x : ℕ) :
    x∈chosen n ↔ x ≤ n ∧ Root x := by
  induction n generalizing x with
  | zero =>
    simp only [chosen,Finset.notMem_empty,false_iff,not_and]
    intro h hp
    have := root_pos hp
    omega
  | succ n ih =>
    have equ : (∃s∈(chosen n).powerset, ∑ r∈s, r^4=(n+1)^4) ↔ SmallRep (n+1) := by
      constructor
      · rintro ⟨s,h,e⟩
        have incl := Finset.mem_powerset.mp h
        refine ⟨s,fun r hr => ?_,e⟩
        obtain ⟨l,rt⟩ := (ih r).mp (incl hr)
        exact ⟨rt,by omega⟩
      · rintro ⟨s,h,e⟩
        refine ⟨s,Finset.mem_powerset.mpr (fun r hr => ?_),e⟩
        obtain ⟨rt,l⟩ := h r hr
        exact (ih r).mpr ⟨by omega,rt⟩
    rw [chosen]
    change _ ∈ (if _ then _ else _) ↔ _
    split_ifs with can
    · have nr := fun r => (crit (n+1) (by omega)).mp r (equ.mp can)
      rw [ih]
      constructor <;> rintro ⟨h,r⟩
      · exact ⟨by omega,r⟩
      · by_cases he : x=n+1
        · subst x; exact (nr r).elim
        · exact ⟨by omega,r⟩
    · have yes := (crit (n+1) (by omega)).mpr (mt equ.mpr can)
      rw [Finset.mem_insert,ih]
      constructor
      · rintro (rfl|⟨h,r⟩)
        · exact ⟨le_rfl,yes⟩
        · exact ⟨by omega,r⟩
      · rintro ⟨h,r⟩
        by_cases he : x=n+1
        · exact Or.inl he
        · exact Or.inr ⟨by omega,r⟩

def values : Fin 12 → ℕ := ![14,16,17,18,19,20,21,22,23,24,26,27]
def slot (i : ℕ) : Fin 12 := ⟨i%12,Nat.mod_lt _ (by decide)⟩
def tail (i : ℕ) : ℕ := 2^(i/12)*values (slot i)
def formula (i : ℕ) : ℕ := if i < 13 then i+1 else tail (i-13)

private theorem values_root (i : Fin 12) : Root (values i) := by
  have cert : ∀ j : Fin 12, ∃u∈seeds, ∃ k : Fin 6, values j=u*2^k.val := by decide +kernel
  obtain ⟨u,hu,k,h⟩ := cert i
  exact ⟨u,hu,k.val,h⟩

private theorem small_root (x : ℕ) (hx : 0 < x) (h : x ≤ 13) : Root x := by
  have cert : ∀ j : Fin 14, j≠0 → ∃u∈seeds, ∃ k : Fin 6, j.val=u*2^k.val := by decide +kernel
  obtain ⟨u,hu,k,h⟩ := cert ⟨x,by omega⟩ (by intro eq; have hh := congrArg Fin.val eq; change x=0 at hh; omega)
  exact ⟨u,hu,k.val,h⟩

private theorem footer (i : ℕ) : tail (i+12)=2*tail i := by
  have h : slot (i+12)=slot i := by apply Fin.ext; simp [slot]
  simp only [tail,h,show (i+12)/12=i/12+1 by omega,pow_succ]
  ring

private theorem tail_first (j : Fin 12) : tail j.val=values j := by
  have hj := j.isLt
  simp [tail,slot, Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj]

private theorem formula_shift (i : ℕ) (hi : 13 ≤ i) : formula (i+12)=2*formula i := by
  have h : i+12-13=(i-13)+12 := by omega
  simp only [formula,if_neg (show ¬i+12 < 13 by omega),if_neg (show ¬i < 13 by omega),h,footer]

private theorem tail_mono : StrictMono tail := by
  apply strictMono_nat_of_lt_succ
  intro i
  have nice : StrictMono values := by unfold StrictMono; decide +kernel
  by_cases e : i%12=11
  · have zero : slot (i+1)=0 := by apply Fin.ext; change (i+1)%12=0; omega
    have last : slot i=11 := by apply Fin.ext; exact e
    have step : (i+1)/12=i/12+1 := by omega
    simp only [tail,step,pow_succ,zero,last,show values 0=14 by rfl,show values 11=27 by rfl]
    have : 0 < 2^(i/12) := by positivity
    omega
  · have inc : slot i < slot (i+1) := by change i%12 < (i+1)%12; omega
    have step : (i+1)/12=i/12 := by omega
    simp only [tail,step]
    exact Nat.mul_lt_mul_of_pos_left (nice inc) (by positivity)

private theorem formula_mono : StrictMono formula := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases small : i+1 < 13
  · simp [formula,small,show i < 13 by omega]
  by_cases edge : i=12
  · subst i; decide +kernel
  simp only [formula,if_neg small,if_neg (show ¬i < 13 by omega)]
  exact tail_mono (by omega)

private theorem roots_of_formula (i : ℕ) : Root (formula i) := by
  by_cases h : i < 13
  · simpa [formula,h] using small_root (i+1) (by omega) (by omega)
  obtain ⟨u,hu,k,eq⟩ := values_root (slot (i-13))
  refine ⟨u,hu, k+(i-13)/12,?_⟩
  simp only [formula,if_neg h,tail,eq,pow_add]
  ring

private theorem formula_of_roots (x : ℕ) (hx : Root x) : ∃i, formula i=x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have pos := root_pos hx
    by_cases small : x ≤ 13
    · exact ⟨x-1,by simp [formula,show x-1 < 13 by omega];omega⟩
    by_cases first : x < 28
    · have xp : x≠15 ∧ x≠25 := by
        constructor <;> rintro rfl <;>
          have h := root_odd_seed hx (by decide) <;> revert h <;> decide
      have cert : ∀ a : Fin 28, 14 ≤ a.val → a.val≠15 → a.val≠25 →
          ∃j : Fin 12, values j=a.val := by decide +kernel
      obtain ⟨j,he⟩ := cert ⟨x,first⟩ (by change 14 ≤ x; omega) xp.1 xp.2
      refine ⟨j.val+13,?_⟩
      simpa [formula,tail_first] using he
    have even : x=2*(x/2) := by
      by_contra bad
      have od : x%2=1 := by omega
      have ss := root_odd_seed hx od
      have bd : ∀a∈seeds,a ≤ 27 := by decide +kernel
      exact first (by have := bd x ss; omega)
    have halfRoot := halve_root (r:=x/2) (even ▸ hx)
    obtain ⟨j,hj⟩ := ih (x/2) (by omega) halfRoot
    have bigIdx : 13 ≤ j := by
      by_contra! sm
      simp only [formula,if_pos sm] at hj
      omega
    exact ⟨j+12,by rw [formula_shift j bigIdx,hj,←even]⟩

theorem seq_formula_of_criterion (crit : ∀ x, 0 < x → (Root x ↔ ¬SmallRep x)) (n : ℕ) :
    sequence n=formula (n-1) := by
  have eq : Set.range formula={x : ℕ | x∈chosen x} := by
    ext x
    simp only [Set.mem_range,Set.mem_setOf_eq,chosen_iff crit,le_refl,true_and]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ roots_of_formula i, formula_of_roots x⟩
  have inf : {x : ℕ | x∈chosen x}.Infinite := eq ▸ Set.infinite_range_of_injective formula_mono.injective
  have order := Nat.nth_strictMono inf
  have same : Nat.nth (fun x => x∈chosen x)=formula :=
    (order.range_inj formula_mono).mp ((Nat.range_nth_of_infinite inf).trans eq.symm)
  exact congrFun same _

theorem doubling_of_criterion (crit : ∀ x, 0 < x → (Root x ↔ ¬SmallRep x))
    (n : ℕ) (hn : 25 < n) : sequence n=2*sequence (n-12) := by
  simp only [seq_formula_of_criterion crit]
  rw [show n-1=(n-12-1)+12 by omega,formula_shift _ (by omega)]

end QuarticGreedy
