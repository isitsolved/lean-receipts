import Physics.Thermal.Spectrum

section
/-! A finite set of distinct actual modes. The events are joint projections
in the completed algebra. Their weights come from the very same state
on that algebra. No independence or factorization is assumed. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open Equilibrium.ThermalTable

def click (i : Mode) (t : Bool) : A := if t then number i else 1 - number i
def chance (b : ℝ) (i : Mode) (t : Bool) : ℝ := if t then fermi b i else 1 - fermi b i

theorem number_proj (i : Mode) : IsStarProjection (number i) := by
  rw [isStarProjection_iff']
  constructor
  · have h : lower i * number i = lower i := by
      unfold number
      rw [← mul_assoc,eq_sub_of_add_eq (mixed i),sub_mul,one_mul,number,
          mul_assoc (star _),square,mul_zero,sub_zero]
    exact (mul_assoc (star (lower i)) (lower i) (number i)).trans
      (congrArg (star (lower i) * ·) h)
  · simp [number]

theorem click_proj (i : Mode) (t : Bool) : IsStarProjection (click i t) := by
  cases t
  · exact (number_proj i).one_sub
  · exact number_proj i

theorem other {i j : Mode} (ne : i ≠ j) (v : Bool) : Commute (lower i) (click j v) := by
  have h : Commute (lower i) (number j) := by
    unfold Commute SemiconjBy number
    rw [←mul_assoc,anticomm' ne,neg_mul,mul_assoc,anticomm i j,mul_neg,neg_neg,←mul_assoc]
  cases v
  · exact (Commute.one_right _).sub_right h
  · exact h

theorem event_comm {x : A} (hx : IsStarProjection x) {i : Mode} (v : Bool)
    (h : Commute (lower i) x) : Commute x (click i v) := by
  have hs : Commute x (star (lower i)) := by
    unfold Commute SemiconjBy
    simpa only [star_mul,hx.isSelfAdjoint.star_eq] using congrArg star h.eq
  have hn : Commute x (number i) := hs.mul_right h.symm
  cases v
  · exact (Commute.one_right _).sub_right hn
  · exact hn

variable {ι : Type*} (e : ι ↪ Mode) (n : ι → Bool)

def event : List ι → A
  | [] => 1
  | j::js => event js * click (e j) (n j)

theorem commute_event {i : ι} {js : List ι} (h : i ∉ js) :
    Commute (lower (e i)) (event e n js) := by
  induction js with
  | nil => exact Commute.one_right _
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at h
    exact (ih h.2).mul_right (other (e.injective.ne h.1) _)

theorem event_proj {js : List ι} (h : js.Nodup) : IsStarProjection (event e n js) := by
  induction js with
  | nil => exact IsStarProjection.one A
  | cons j js ih =>
    obtain ⟨ne,hn⟩ := List.nodup_cons.mp h
    exact (ih hn).mul (click_proj _ _) (event_comm (ih hn) _ (commute_event e n ne))

theorem event_value (b : ℝ) {js : List ι} (h : js.Nodup) :
    state b (event e n js) = ((js.map fun j => chance b (e j) (n j)).prod : ℝ) := by
  induction js with
  | nil => simpa only [event,List.map_nil,List.prod_nil,Complex.ofReal_one] using (spec b).1
  | cons j js ih =>
    obtain ⟨ne,hn⟩ := List.nodup_cons.mp h
    rw [event,List.map_cons,List.prod_cons,Complex.ofReal_mul,← ih hn]
    have u := split b (e j) _ (commute_event e n ne).eq
    cases n j
    · simp only [chance,click,Bool.false_eq_true,ite_false,mul_sub,mul_one,map_sub,u,
        Complex.ofReal_sub,Complex.ofReal_one]
      ring
    · exact u

variable [Fintype ι]

def block : A := event e n Finset.univ.toList
def levels (e : ι ↪ Mode) (n : ι → Bool) : ℝ := ∑ j, if n j then gap (e j) else 0
def table (φ : St) (e : ι ↪ Mode) (n : ι → Bool) := (φ (block e n)).re

theorem block_proj : IsStarProjection (block e n) := event_proj e n (Finset.nodup_toList Finset.univ)

theorem factor (b : ℝ) :
    state b (block e n) = ((∏ i, chance b (e i) (n i) : ℝ) : ℂ) := by
  rw [block,event_value e n b (Finset.nodup_toList Finset.univ),Finset.prod_map_toList]

def weight (b : ℝ) (i : Mode) (t : Bool) :=
  Real.exp (-(b * (if t then gap i else 0)))

theorem chance_eq (b : ℝ) (i : Mode) (t : Bool) :
    chance b i t = weight b i t / (1 + odds b i) := by
  cases t
  · simp only [chance,weight,Bool.false_eq_true,ite_false,mul_zero,neg_zero,Real.exp_zero,odds_eq]
    have h : 0 < 1 + odds b i := by linarith [odds_pos b i]
    field_simp
    ring
  · exact odds_eq _ _

theorem weight_eq (b : ℝ) :
    Real.exp (-(b * levels e n)) = ∏ j, weight b (e j) (n j) := by
  simp only [levels,Finset.mul_sum,← Finset.sum_neg_distrib,Real.exp_sum,weight]

variable [DecidableEq ι]

theorem partition_eq (b : ℝ) : Z b (levels e) = ∏ j, (1 + odds b (e j)) := by
  unfold Z
  simp_rw [weight_eq]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i v => weight b (e i) v)]
  apply Finset.prod_congr rfl
  intro i _
  simp [weight,odds,add_comm]

theorem table_eq (b : ℝ) : table (state b) e = gibbs b (levels e) := by
  funext x
  simp only [table,factor,Complex.ofReal_re,chance_eq,Finset.prod_div_distrib,gibbs,weight_eq,
    partition_eq]

theorem block_nonzero : block e n ≠ 0 := by
  have h := (gibbs_full 1 (levels e)).1 n
  rw [← table_eq,table] at h
  intro hz
  simp [hz] at h

theorem unique_optimum (b : ℝ) (p : (ι → Bool) → ℝ) :
    Minimizes b (levels e) p ↔ p = table (state b) e := by
  rw [table_eq,optimum]

end
end Equilibrium.Heat
end

section
/-! The event operators really form a projection-valued probability
measurement on every finite list of different modes. Completeness
holds in the algebra itself, independent of the state. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {ι : Type*} (e : ι ↪ Mode)

theorem spectral_event (n : ι → Bool) {i : ι} {l : List ι} (hl : l.Nodup)
    (hi : i ∈ l) :
    event e n l * number (e i) = if n i then event e n l else 0 := by
  induction l with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
    rw [event,mul_assoc]
    rcases List.mem_cons.mp hi with rfl|ht
    · have pn := (number_proj (e i)).isIdempotentElem.eq
      cases n i <;> simp [click,sub_mul,pn]
    · have ne : j ≠ i := fun he => hn (he ▸ ht)
      have hc := event_comm (number_proj (e i)) (n j)
        (show Commute (lower (e j)) (number (e i)) from other (e.injective.ne ne) true)
      rw [← hc.eq,← mul_assoc,ih hd ht]
      cases n i <;> simp

variable [Fintype ι]

theorem disjoint {m n : ι → Bool} (ne : m ≠ n) :
    block e m * block e n = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have left (p : ι → Bool) : block e p * number (e i) = if p i then block e p else 0 :=
    spectral_event e p (Finset.nodup_toList _) (by simp)
  have right : number (e i) * block e n = if n i then block e n else 0 := by
    simpa only [star_mul,apply_ite star,star_zero,(block_proj e n).isSelfAdjoint.star_eq,
      (number_proj (e i)).isSelfAdjoint.star_eq] using congrArg star (left n)
  have eq := mul_assoc (block e m) (number (e i)) (block e n)
  rw [left,right] at eq
  cases hx : m i <;> cases hy : n i <;>
    simp [hx,hy] at hi eq <;> first | exact eq | exact eq.symm

variable [DecidableEq ι]

def toggle (i : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm (fun p j => if i = j then ! p j else p j) (by
    intro p
    funext j
    by_cases h : i = j <;> simp [h])

omit [Fintype ι] in
theorem elsewhere (i : ι) {l : List ι} (ne : i ∉ l) (p : ι → Bool) :
    event e (toggle i p) l = event e p l := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at ne
    rw [event,event,ih ne.2]
    have eq : toggle i p j = p j := ite_eq_right ne.1
    rw [eq]

theorem count_events {l : List ι} (h : l.Nodup) :
    (2:ℂ)^l.length • (∑ n : ι → Bool, event e n l) =
    (2:ℂ)^Fintype.card ι • (1:A) := by
  induction l with
  | nil =>
    simp only [List.length_nil,pow_zero,one_smul,event,Finset.sum_const,Finset.card_univ,
      Fintype.card_fun,Fintype.card_bool,← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_pow,Nat.cast_ofNat]
  | cons i js ih =>
    obtain ⟨ne,hd⟩ := List.nodup_cons.mp h
    have pair (n : ι → Bool) :
        event e n (i :: js) + event e (toggle i n) (i :: js) = event e n js := by
      have a : toggle i n i = ! n i := ite_eq_left rfl
      rw [event,event,elsewhere e i ne,a,← mul_add]
      cases n i <;> simp [click]
    rw [List.length_cons,pow_succ,mul_smul,two_smul,← ih hd]
    have sum := Equiv.sum_comp (toggle i) (fun n => event e n (i::js))
    have eq := congrArg (fun q : (ι → Bool) → A => ∑ n, q n) (funext pair)
    simp only [Finset.sum_add_distrib,sum] at eq
    rw [eq]

theorem exhaustive : (∑ n : ι → Bool, block e n) = 1 := by
  have eq := count_events e (Finset.nodup_toList Finset.univ)
  rw [Finset.length_toList,Finset.card_univ] at eq
  exact smul_right_injective A (pow_ne_zero _ (two_ne_zero : (2:ℂ) ≠ 0)) eq

end
end Equilibrium.Heat
end

section
/-! Odd words vanish for every family of nonnegative exchange odds.
Only the finitely many modes present in the word are needed. In particular
the equal-weight case has no remaining odd degree of freedom. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

theorem Cyclic.central {φ : St} {i : Mode} {r : ℝ} (h : Cyclic φ i r) (x : A) :
    φ (number i * x) = φ (x * number i) := by
  rw [number,mul_assoc,h.dual,← mul_assoc x,h,mul_assoc]

def reflection (i : Mode) : A := 1 - (number i + number i)
theorem involution (i : Mode) : reflection i * reflection i = 1 := by
  have n := (number_proj i).isIdempotentElem.eq
  simp only [reflection,sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,n]
  abel

theorem here (i : Mode) : reflection i * lower i = -(lower i * reflection i) := by
  have n : number i * lower i = 0 := by rw [number,mul_assoc,square,mul_zero]
  have m : lower i * number i = lower i := by
    rw [number,← mul_assoc,eq_sub_of_add_eq (mixed i),sub_mul,one_mul,n,sub_zero]
  simp [reflection,sub_mul,mul_sub,add_mul,mul_add,m,n]

theorem reflect_letter (i : Mode) (l : Bool × Mode) :
    reflection i * letter lower l =
      if l.2 = i then -(letter lower l * reflection i) else letter lower l * reflection i := by
  have starR : star (reflection i) = reflection i := by
    simp only [reflection,star_sub,star_add,star_one,(number_proj i).isSelfAdjoint.star_eq]
  obtain ⟨v,j⟩ := l
  by_cases eq : j = i
  · subst j
    cases v
    · simpa [letter] using here i
    · have t := congrArg star (here i)
      rw [star_mul,star_neg,star_mul,starR] at t
      simpa [letter] using (congrArg Neg.neg t).symm
  · have nc : Commute (lower j) (number i) := other eq true
    have cr : Commute (lower j) (reflection i) :=
      (Commute.one_right _).sub_right (nc.add_right nc)
    cases v
    · simpa [letter,eq] using cr.symm.eq
    · simpa [letter,eq,starR] using congrArg star cr.eq

def parity : List Mode → A
  | [] => 1
  | i :: is => reflection i * parity is

def reverseParity : List Mode → A
  | [] => 1
  | i :: is => reverseParity is * reflection i

theorem back (s : List Mode) : parity s * reverseParity s = 1 := by
  induction s with
  | nil => exact one_mul _
  | cons i is ih =>
    rw [parity,reverseParity,← mul_assoc,mul_assoc (reflection i),ih,mul_one,involution]

theorem central_parity {φ : St} {p : Mode → ℝ} (h : Fits p φ) (s : List Mode) (x : A) :
    φ (parity s * x) = φ (x * parity s) := by
  have cent (j : Mode) (y : A) : φ (reflection j * y) = φ (y * reflection j) := by
    simp only [reflection,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,map_sub,map_add,
      (h.2 j).central]
  induction s generalizing x with
  | nil => rw [parity,mul_one,one_mul]
  | cons i is ih => rw [parity,mul_assoc,cent,mul_assoc,ih,mul_assoc]

theorem sign_letter (s : List Mode) (hs : s.Nodup) (l : Bool × Mode) :
    parity s * letter lower l =
      if l.2 ∈ s then -(letter lower l * parity s) else letter lower l * parity s := by
  induction s with
  | nil => simp [parity]
  | cons i is ih =>
    obtain ⟨ne,hd⟩ := List.nodup_cons.mp hs
    rw [parity,mul_assoc,ih hd]
    by_cases a : l.2 = i
    · have b : l.2 ∉ is := a ▸ ne
      rw [ite_eq_right b,← mul_assoc,reflect_letter,ite_eq_left a,neg_mul,mul_assoc]
      exact (ite_eq_left (List.mem_cons.mpr (Or.inl a))).symm
    · by_cases b : l.2 ∈ is
      · rw [ite_eq_left b,mul_neg,← mul_assoc,reflect_letter,ite_eq_right a,mul_assoc]
        exact (ite_eq_left (List.mem_cons.mpr (Or.inr b))).symm
      · rw [ite_eq_right b,← mul_assoc,reflect_letter,ite_eq_right a,mul_assoc]
        simp [a,b]

theorem sign_word (s : List Mode) (hs : s.Nodup) (l : List (Bool × Mode))
    (hl : ∀ k ∈ l, k.2 ∈ s) :
    parity s * word lower l = (-1:ℂ)^l.length • (word lower l * parity s) := by
  induction l with
  | nil => simp [word]
  | cons k ks ih =>
    rw [word,← mul_assoc,sign_letter s hs,ite_eq_left (hl k (List.mem_cons_self ..)),neg_mul,
      mul_assoc,ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)),mul_smul_comm,
      List.length_cons,pow_succ,mul_neg,mul_one,neg_smul,mul_assoc]

theorem parity_rule {φ : St} {p : Mode → ℝ} (h : Fits p φ) (l : List (Bool × Mode)) :
    φ (word lower l) = (-1:ℂ)^l.length * φ (word lower l) := by
  let s := (l.map Prod.snd).toFinset.toList
  have hs : s.Nodup := Finset.nodup_toList _
  have hl : ∀ k ∈ l, k.2 ∈ s := fun k hk =>
    Finset.mem_toList.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨k,hk,rfl⟩))
  have e := central_parity h s (word lower l * reverseParity s)
  have flip (u : List Mode) : reverseParity u * parity u = 1 := by
    induction u with
    | nil => exact one_mul _
    | cons i is ih =>
      rw [parity,reverseParity,← mul_assoc,mul_assoc (reverseParity is),involution,mul_one,ih]
  rw [← mul_assoc,sign_word s hs l hl,smul_mul_assoc,mul_assoc,back,mul_one,map_smul,
    smul_eq_mul,mul_assoc,flip,mul_one] at e
  exact e.symm

end
end Equilibrium.Heat
end

section
/-! All nonnegative exchange odds, including exact equality, on all
modes at once. Opposite orderings control even words and finite parity
controls odd words. No infinite-volume trace assumption is needed. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

local notation "Letters" => List (Bool × Mode)

theorem rotation_zero {u v s : ℂ} {q : ℝ} (hq : 0 ≤ q)
    (m : u = s * v) (p : u = s * (-1) * u)
    (c : v = (q:ℂ) * u ∨ u = (q:ℂ) * v) : u = 0 := by
  by_contra ne
  have a : 1 = s * (-1) := mul_right_cancel₀ ne (by rw [one_mul]; exact p)
  have e : s = -1 := by linear_combination a
  rw [e,neg_one_mul] at m
  have h : (1:ℂ) + q ≠ 0 := by
    exact_mod_cast (show (1:ℝ)+q ≠ 0 by positivity)
  apply ne
  apply (mul_eq_zero.mp (show ((1:ℂ) + q) * u = 0 by
    rcases c with t|t
    · linear_combination m - t
    · linear_combination (q:ℂ) * m + t)).resolve_left h

theorem rotate_difference (φ ψ : St) (l : Bool × Mode) (ls : Letters)
    (h : ∀ w : Letters, w.length < ls.length + 1 →
      φ (word algebraMode w) = ψ (word algebraMode w)) :
    φ (word algebraMode (l::ls)) - ψ (word algebraMode (l::ls)) =
      (-1:ℂ)^ls.length * (φ (word algebraMode ls * letter algebraMode l) -
        ψ (word algebraMode ls * letter algebraMode l)) := by
  let p : Mode → Bool := fun _ => !l.1
  let a := signedAnnihilator p algebraMode
  let rest := ls.map (relabel p)
  have hl : letter algebraMode l = a l.2 := by
    cases eq : l.1 <;> simp [letter,a,signedAnnihilator,p,eq]
  have shorter (w : Letters) (hw : w.length < ls.length + 1) :
      φ (word a w) = ψ (word a w) := by
    unfold a
    rw [switch]
    exact h _ (by simpa using hw)
  have cut := contract_congr a l.2 φ ψ rest [] (ls.length+1) (by simp [rest]) shorter
  simp only [word,one_mul] at cut
  have back : word a rest = word algebraMode ls := unswitch p ls
  rw [word,hl,← back,move_to_right a (relabel_exchange p _ algebraMode_exchange),
    map_add,map_add,cut,add_sub_add_left_eq_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    ← mul_sub,show rest.length = ls.length from List.length_map _]

theorem parity_original {φ : St} {p : Mode → ℝ} (h : Fits p φ) (l : Letters) :
    φ (word algebraMode l) = (-1:ℂ)^l.length * φ (word algebraMode l) := by
  simpa only [lower,unswitch,List.length_map] using parity_rule h (l.map (relabel plus))

theorem all_odds {p : Mode → ℝ} (lo : ∀ i, 0 ≤ p i)
    {φ ψ : St} (a : Fits p φ) (b : Fits p ψ) : φ = ψ := by
  have words (ls : Letters) : φ (word algebraMode ls) = ψ (word algebraMode ls) := by
    induction hn : ls.length using Nat.strong_induction_on generalizing ls with
    | h n ih =>
      cases ls with
      | nil => rw [word,a.1,b.1]
      | cons l ls =>
        have hyp (u : Letters) (hu : u.length < ls.length+1) :
            φ (word algebraMode u) = ψ (word algebraMode u) :=
          ih u.length (by simpa [←hn] using hu) u rfl
        apply sub_eq_zero.mp
        refine rotation_zero (lo l.2) (rotate_difference φ ψ l ls hyp) ?_ ?_
        · have t := congrArg₂ (· - ·) (parity_original a (l::ls)) (parity_original b (l::ls))
          rw [List.length_cons,pow_succ,← mul_sub] at t
          exact t
        · obtain ⟨tag,i⟩ := l
          have e : letter algebraMode (tag,i) = letter lower ((relabel plus (tag,i)).1,i) := by
            rw [lower,relabel_letter]
            cases tag <;> cases pos : plus i <;> simp [relabel,pos]
          rw [word,e]
          cases (relabel plus (tag,i)).1
          · left
            simp only [letter,Bool.false_eq_true,ite_false,a.2 i (word algebraMode ls),b.2 i (word algebraMode ls),mul_sub]
          · right
            simp only [letter,ite_true,(a.2 i).dual,(b.2 i).dual,mul_sub]
  ext x
  apply closure_minimal (s := (↑(Submodule.span ℂ (Set.range (word algebraMode))) : Set A))
    (t := {y | φ y = ψ y}) _ (isClosed_eq (map_continuous φ) (map_continuous ψ)) (mode_words_dense x)
  intro y hy
  change φ y = ψ y
  change y ∈ Submodule.span ℂ (Set.range (word algebraMode)) at hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨ls,rfl⟩ := hy; exact words ls
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add,h,k]
  | smul _ _ _ h => rw [map_smul,map_smul,h]

theorem schedule (p : Mode → ℝ) (lo : ∀ i, 0 ≤ p i) : ∃! φ, Fits p φ := by
  obtain ⟨φ,hφ⟩ := exists_state p lo
  exact ⟨φ,hφ,fun _ h => all_odds lo h hφ⟩

end
end Equilibrium.Heat
end

section
namespace Equilibrium.ThermalTable
noncomputable section
open Finset
set_option maxHeartbeats 850000
variable {ι : Type*} [Fintype ι]

def mix (s : ℝ) (p g : ι → ℝ) (i : ι) := (1-s)*p i + s*g i
def left (J : ι × ι → ℝ) (i : ι) := ∑ j, J (i,j)
def right (J : ι × ι → ℝ) (i : ι) := ∑ j, J (j,i)
def swapMix (s : ℝ) (J : ι × ι → ℝ) := mix s J (fun z => J z.swap)

theorem exchange (s : ℝ) (J : ι × ι → ℝ) :
    left (swapMix s J) = mix s (left J) (right J) ∧
    right (swapMix s J) = mix s (right J) (left J) := by
  constructor <;> funext i <;>
    simp only [swapMix,left,right,mix,Prod.swap_prod_mk,sum_add_distrib,Finset.mul_sum]

theorem balance (s : ℝ) (E p g : ι → ℝ) :
    energy E (mix s p g) + energy E (mix s g p) = energy E p + energy E g := by
  unfold energy
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold mix
  ring

theorem balance_joint (s : ℝ) (E : ι → ℝ) (J : ι × ι → ℝ) :
    energy E (left (swapMix s J)) + energy E (right (swapMix s J)) =
    energy E (left J) + energy E (right J) := by
  rw [(exchange s J).1,(exchange s J).2,balance]

theorem mix_prob {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    {p g : ι → ℝ} (hp : Prob p) (hg : Prob g) : Prob (mix s p g) := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (hp.1 i))
    (mul_nonneg hs (hg.1 i)),?_⟩
  unfold mix
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp.2,hg.2]
  ring

theorem contraction {s : ℝ} (hs : 0 < s) (hu : s ≤ 1)
    {p g : ι → ℝ} (hp : Prob p) (hg : Full g) :
    KL (mix s p g) g ≤ (1-s) * KL p g := by
  unfold KL
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  let z := mix s p g i / g i
  have hz : 0 < z := div_pos
    (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) (hp.1 i))
      (mul_pos hs (hg.1 i))) (hg.1 i)
  have e : g i * z = mix s p g i := mul_div_cancel₀ _ (hg.1 i).ne'
  have a := support_line (hp.1 i) (hg.1 i) hz
  have b := support_line (hg.1 i).le (hg.1 i) hz
  rw [div_self (hg.1 i).ne',Real.log_one,mul_zero] at b
  have t := add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left b hs.le)
  rw [e,mul_zero,add_zero] at t
  apply le_trans _ t
  change mix s p g i * Real.log z ≤ _
  unfold mix
  exact le_of_eq (by ring)

theorem strict_cost [Nonempty ι] (b : ℝ) (E : ι → ℝ) {s : ℝ} (hs : 0 < s)
    (hu : s ≤ 1) {p : ι → ℝ} (hp : Prob p) (ne : p ≠ gibbs b E) :
    cost b E (mix s p (gibbs b E)) < cost b E p := by
  have hg := gibbs_full b E
  have less := (contraction hs hu hp hg).trans_lt
    (mul_lt_of_lt_one_left (KL_pos hp hg ne) (by linarith))
  rw [← free_gap hp,← free_gap (mix_prob hs.le hu hp hg.prob),
    sub_lt_sub_iff_right] at less
  exact less

end
end Equilibrium.ThermalTable

namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open Equilibrium.ThermalTable
theorem same_gap (i : Mode) (b d s : ℝ) (hs : 0 < s) :
    (1-s) * fermi b i + s * fermi d i = fermi b i ↔ b = d := by
  constructor
  · intro h
    have e : fermi b i = fermi d i := mul_left_cancel₀ hs.ne'
      (by linarith : s * fermi b i = s * fermi d i)
    apply separated i
    simp only [occupation,e]
  · rintro rfl; ring

abbrev Contact := {z : ℝ × ℝ // 0 < z.1 ∧ z.1 ≤ 1 ∧ 0 < z.2}
def after (i : Mode) (p : ℝ) : List Contact → ℝ
  | [] => p
  | c :: l => (1-c.val.1) * after i p l + c.val.1 * fermi c.val.2 i

theorem finite_contact (i : Mode) {p : ℝ} (hp : 0 ≤ p) (l : List Contact) :
    0 ≤ after i p l ∧ (l ≠ [] → 0 < after i p l) := by
  induction l with
  | nil => exact ⟨hp,fun h => False.elim (h rfl)⟩
  | cons c l ih =>
    have h : 0 < after i p (c :: l) :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr c.property.2.1) ih.1)
        (mul_pos c.property.1 (fermi_pos _ _))
    exact ⟨h.le,fun _ => h⟩

end
end Equilibrium.Heat
end

section
/-! Exactly which diagonal energy tables have the same finite readings?
No parametrization of a competitor is required in the first result.
A pair interaction is a special case. No assertion about arbitrary
interacting fields follows from this finite test. -/
namespace Equilibrium.ThermalTable
noncomputable section
open Finset
set_option maxHeartbeats 850000
variable {ι : Type*} [Fintype ι]

variable [Nonempty ι]

theorem log_mass (b : ℝ) (E : ι → ℝ) (i : ι) :
    Real.log (gibbs b E i) = -(b * E i) - Real.log (Z b E) := by
  rw [gibbs,Real.log_div (Real.exp_pos _).ne' (Z_pos b E).ne',Real.log_exp]

theorem energy_fibre (b d : ℝ) (E F : ι → ℝ) :
    gibbs b E = gibbs d F ↔ ∃ c : ℝ, ∀ i, b * E i = d * F i + c := by
  constructor
  · intro e
    refine ⟨Real.log (Z d F) - Real.log (Z b E),fun i => ?_⟩
    have t := congrArg Real.log (congrFun e i)
    rw [log_mass,log_mass] at t
    linarith
  · rintro ⟨c,e⟩
    have s : Z b E = Z d F * Real.exp (-c) := by
      unfold Z
      simp_rw [e,neg_add,Real.exp_add,Finset.sum_mul]
    funext i
    rw [gibbs,gibbs,s,e,neg_add,Real.exp_add,mul_div_mul_right _ _ (Real.exp_pos _).ne']

end
end Equilibrium.ThermalTable

namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open Equilibrium.ThermalTable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def pairCost (e : ι ↪ Mode) (i j : ι) (r : ℝ) (n : ι → Bool) : ℝ :=
  levels e n + if n i && n j then r else 0

theorem energies (e : ι ↪ Mode) (b d : ℝ) (F : (ι → Bool) → ℝ) :
    gibbs d F = table (state b) e ↔
    ∀ n, d * (F n - F (fun _ => false)) = b * levels e n := by
  rw [table_eq,energy_fibre]
  constructor
  · rintro ⟨c,h⟩ n
    have z := h (fun _ => false)
    simp [levels] at z
    rw [mul_sub,h,z,add_sub_cancel_right]
  · intro a
    refine ⟨d * F (fun _ => false),fun n => ?_⟩
    rw [← a n,mul_sub,sub_add_cancel]

theorem pair_exact (e : ι ↪ Mode) {i j : ι} (ne : i ≠ j)
    {b : ℝ} (hb : 0 < b) (d r : ℝ) :
    gibbs d (pairCost e i j r) = table (state b) e ↔ d = b ∧ r = 0 := by
  rw [energies]
  constructor
  · intro h
    have c : d = b := by
      have u := h (fun k => decide (k = i))
      simp [pairCost,levels,ne.symm] at u
      exact u.resolve_right (gap_pos (e i)).ne'
    subst d
    refine ⟨rfl,?_⟩
    have v := h (fun _ => true)
    simp only [pairCost,Bool.and_self,Bool.false_eq_true,ite_false,ite_true] at v
    have z : levels e (fun _ => false) = 0 := by simp [levels]
    rw [z,add_zero,sub_zero] at v
    exact add_left_cancel (show levels e (fun _ => true) + r =
        levels e (fun _ => true) + 0 by
      rw [add_zero]
      exact mul_left_cancel₀ hb.ne' v)
  · rintro ⟨rfl,rfl⟩ n
    simp [pairCost,levels]

end
end Equilibrium.Heat
end

section
/-! All reached finite observations of the determined tables. An embedding
lists the live cells. Cells of zero likelihood are omitted. No observation
or outcome is selected in the statement. -/
namespace Equilibrium.ThermalTable
noncomputable section
open Finset
set_option maxHeartbeats 850000
variable {ι : Type*} [Fintype ι]

variable {κ : Type*} [Fintype κ]
def evidence (g : ι → ℝ) (r : κ ↪ ι) (l : κ → ℝ) :=
  ∑ j, g (r j) * l j

def posterior (g : ι → ℝ) (r : κ ↪ ι) (l : κ → ℝ) (j : κ) :=
  g (r j) * l j / evidence g r l

def loss (g : ι → ℝ) (r : κ ↪ ι) (l p : κ → ℝ) :=
  KL p (g ∘ r) - ∑ j, p j * Real.log (l j)

def Best (g : ι → ℝ) (r : κ ↪ ι) (l p : κ → ℝ) : Prop :=
  Prob p ∧ ∀ q, Prob q → loss g r l p ≤ loss g r l q

variable [Nonempty κ] {g : ι → ℝ} {l p : κ → ℝ} (r : κ ↪ ι)

theorem evidence_pos (hg : Full g) (hl : ∀ j, 0 < l j) :
    0 < evidence g r l :=
  sum_pos (fun j _ => mul_pos (hg.1 (r j)) (hl j)) univ_nonempty

theorem live (hg : Full g) (hl : ∀ j, 0 < l j) : Full (posterior g r l) := by
  have h := evidence_pos r hg hl
  refine ⟨fun j => div_pos (mul_pos (hg.1 (r j)) (hl j)) h,?_⟩
  unfold posterior
  rw [← Finset.sum_div]
  exact div_self h.ne'

theorem bayes_gap (hg : Full g) (hl : ∀ j, 0 < l j) (hp : Prob p) :
    loss g r l p + Real.log (evidence g r l) = KL p (posterior g r l) := by
  have hz := evidence_pos r hg hl
  have a : Real.log (evidence g r l) = ∑ j, p j * Real.log (evidence g r l) := by
    rw [← Finset.sum_mul,hp.2,one_mul]
  unfold loss KL
  rw [a,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases he : p j = 0
  · simp [he]
  · have hj := (hg.1 (r j)).ne'
    have hq := (hl j).ne'
    rw [Function.comp_apply,Real.log_div he hj,Real.log_div he ((live r hg hl).1 j).ne',
      posterior,Real.log_div (mul_ne_zero hj hq) hz.ne',Real.log_mul hj hq]
    ring

theorem bayes_iff (hg : Full g) (hl : ∀ j, 0 < l j) :
    Best g r l p ↔ p = posterior g r l := by
  have hq := live r hg hl
  have base := bayes_gap r hg hl hq.prob
  rw [KL_self hq] at base
  constructor
  · rintro ⟨hp,h⟩
    apply (KL_zero hp hq).mp
    apply le_antisymm _ (KL_nonneg hp hq)
    rw [← bayes_gap r hg hl hp,← base]
    exact add_le_add_left (h _ hq.prob) _
  · rintro rfl
    refine ⟨hq.prob,fun q h => ?_⟩
    have a := KL_nonneg h hq
    rw [← bayes_gap r hg hl h] at a
    linarith

theorem event_cost (hg : Full g) :
    KL (posterior g r (fun _ => 1)) (g ∘ r) = -Real.log (∑ j, g (r j)) := by
  have h := live r hg (fun _ => zero_lt_one)
  have t := bayes_gap r hg (fun _ => zero_lt_one) h.prob
  rw [KL_self h] at t
  simpa [loss,evidence] using eq_neg_of_add_eq_zero_left t

variable {δ : Type*} [Fintype δ]

theorem successive (hg : Full g) (hl : ∀ j, 0 < l j)
    (u : δ ↪ κ) (w : δ → ℝ) :
    posterior (posterior g r l) u w =
      posterior g (u.trans r) (fun j => l (u j) * w j) := by
  have a := evidence_pos r hg hl
  have e : evidence (posterior g r l) u w =
      evidence g (u.trans r) (fun j => l (u j) * w j) / evidence g r l := by
    simp only [evidence,posterior,Finset.sum_div,div_mul_eq_mul_div,mul_assoc,
      Function.Embedding.trans_apply]
  funext j
  rw [posterior,e,posterior,div_mul_eq_mul_div,div_div_div_cancel_right₀ a.ne',mul_assoc]
  rfl

end
end Equilibrium.ThermalTable
end

section
/-! Two-measurement work on a finite set with energies E and F.
The transpose is the specified reverse protocol. The path identity is
division-free in the path probabilities, so it includes forbidden paths.
The work identity for every final spectrum tests the column sums exactly. -/
namespace Equilibrium.Work
noncomputable section
open Equilibrium.ThermalTable Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 1200000

def forward (b : ℝ) (E : ι → ℝ) (K : ι → ι → ℝ) (i j : ι) := gibbs b E i * K i j
def work (E F : ι → ℝ) (i j : ι) := F j - E i

theorem crooks (b : ℝ) (E F : ι → ℝ) (K : ι → ι → ℝ) (i j : ι) :
    forward b E K i j * Real.exp (-(b * work E F i j)) =
    (Z b F / Z b E) * forward b F (fun x y => K y x) j i := by
  have e : Real.exp (-(b * E i)) * Real.exp (-(b * work E F i j)) = Real.exp (-(b * F j)) := by
    rw [← Real.exp_add]
    unfold work
    ring_nf
  unfold forward gibbs
  have he := (Z_pos b E).ne'
  have hf := (Z_pos b F).ne'
  field_simp
  rw [← e]
  ring

def exponentialMean (b : ℝ) (E F : ι → ℝ) (K : ι → ι → ℝ) :=
  ∑ i, ∑ j, forward b E K i j * Real.exp (-(b * work E F i j))

theorem weighted_columns (b : ℝ) (E F : ι → ℝ) (K : ι → ι → ℝ) :
    exponentialMean b E F K * Z b E =
      ∑ j, Real.exp (-(b * F j)) * ∑ i, K i j := by
  unfold exponentialMean
  rw [sum_comm,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [crooks,forward,gibbs]
  have he := (Z_pos b E).ne'
  have hf := (Z_pos b F).ne'
  field_simp

theorem jarzynski (b : ℝ) (E F : ι → ℝ) {K : ι → ι → ℝ}
    (cols : ∀ j, ∑ i, K i j = 1) : exponentialMean b E F K = Z b F / Z b E := by
  rw [eq_div_iff (Z_pos _ _).ne',weighted_columns]
  simp only [cols,mul_one,Z]

/-- At a fixed nonzero inverse temperature a baseline and one perturbation
per column already detect every failure of the work identity. -/
theorem jarzynski_iff {b : ℝ} (hb : 0 < b) (E : ι → ℝ) (K : ι → ι → ℝ) :
    (∀ F, exponentialMean b E F K = Z b F / Z b E) ↔ (∀ j, ∑ i, K i j = 1) := by
  classical
  refine ⟨?_,fun cols F => jarzynski b E F cols⟩
  intro hyp j
  have eq (F : ι → ℝ) :
      ∑ k, Real.exp (-(b * F k)) * ((∑ i, K i k) - 1) = 0 := by
    have h := (eq_div_iff (Z_pos _ _).ne').mp (hyp F)
    rw [weighted_columns] at h
    simp only [mul_sub,mul_one,sum_sub_distrib,h,Z,sub_self]
  let F : ι → ℝ := fun k => if k = j then 1 else 0
  have d := congrArg₂ (fun x y : ℝ => x-y) (eq F) (eq (fun _ => 0))
  rw [← sum_sub_distrib,sum_eq_single j] at d
  · simp only [F,ite_true,mul_one,mul_zero,neg_zero,Real.exp_zero,one_mul,sub_zero] at d
    have hne : Real.exp (-b) ≠ 1 := ne_of_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (Real.exp (-b) - 1) *
      ((∑ i, K i j) - 1) = 0 by rw [sub_mul,one_mul]; exact d)).resolve_left (sub_ne_zero.mpr hne))
  · intro k _ ne
    simp [F,ne]
  · simp

theorem protocol_iff {b : ℝ} (hb : 0 < b) (E : ι → ℝ) {K : ι → ι → ℝ}
    (hk : Channel K) :
    (∀ F, exponentialMean b E F K = Z b F / Z b E) ↔ Channel (fun j i => K i j) := by
  rw [jarzynski_iff hb]
  exact ⟨fun c j => ⟨fun i => (hk i).1 j,c j⟩,fun h j => (h j).2⟩

end
end Equilibrium.Work
end
