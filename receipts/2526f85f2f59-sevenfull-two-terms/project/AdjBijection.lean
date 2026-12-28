import AdjExpand

/-! The exact multiplicative recurrence for the cardinality, via
a bijection between admissible shorter permutations with a direction
choice and admissible permutations of the original length. -/
open Finset
noncomputable section
namespace Blockwise.Adj

abbrev Good (n : ℕ) (S : Finset ℕ) := {π : P n // Accept π S}

def grow {n i : ℕ} (S : Finset ℕ) (hi : i<n) (hS : ∀ j ∈ S, j < i) :
    Good n S × Fin (ways S i) → Good (n+1) (insert i S) :=
  fun z =>
    let hr := rank_bound z.1.val z.2 hi
    ⟨addAt z.1.val (show i+1≤n from hi) hr,
      (accept_iff z.1.val S hi hr hS).mpr ⟨z.1.property,rank_allowed z.1.val z.2⟩⟩

theorem grow_inj {n i : ℕ} (S : Finset ℕ) (hi : i<n) (hS : ∀ j ∈ S, j < i) :
    Function.Injective (grow S hi hS) := by
  rintro ⟨π,d⟩ ⟨τ,e⟩ he
  have h :
      addAt π.val (show i+1≤n from hi) (rank_bound π.val d hi) =
        addAt τ.val (show i+1≤n from hi) (rank_bound τ.val e hi) :=
    congrArg Subtype.val he
  have hx := congrArg (fun σ => dropAt σ (show i+1≤n from hi)) h
  dsimp only at hx
  rw [drop_add,drop_add] at hx
  have hπτ : π=τ := Subtype.ext hx
  subst τ
  have hr := congrArg (fun σ => val σ (i+1)) h
  dsimp only at hr
  rw [val_add_here,val_add_here] at hr
  rw [rank_injective π.val hr]

theorem grow_surj {n i : ℕ} (S : Finset ℕ) (hi : i<n) (hS : ∀ j ∈ S, j < i) :
    Function.Surjective (grow S hi hS) := by
  rintro ⟨σ,hσ⟩
  let π := dropAt σ (show i+1≤n from hi)
  have hr : val σ (i+1) ≤ n := Nat.le_of_lt_succ (val_lt σ (by omega))
  have he : addAt π (show i+1≤n from hi) hr = σ := add_drop σ _
  have ha : Accept (addAt π (show i+1≤n from hi) hr) (insert i S) := by rwa [he]
  obtain ⟨hp,hallowed⟩ := (accept_iff π S hi hr hS).mp ha
  obtain ⟨d,hd⟩ := exists_rank π hallowed
  refine ⟨(⟨π,hp⟩,d),Subtype.ext ?_⟩
  change addAt π (show i+1≤n from hi) (rank_bound π d hi) = σ
  exact (show addAt π (show i+1≤n from hi) (rank_bound π d hi) =
    addAt π (show i+1≤n from hi) hr from by
      apply val_ext
      intro x hx
      rw [val_addAt _ _ _ hx,val_addAt _ _ _ hx,hd]).trans he

theorem card_good (n : ℕ) (S : Finset ℕ) [inst : Fintype (Good n S)] :
    Fintype.card (Good n S) = hitCount n S := by
  classical
  exact @Fintype.card_subtype (P n) _ (fun π : P n => ∀ i ∈ S, Hit π i) inst _

theorem recurrence {n i : ℕ} (S : Finset ℕ) (hi : i<n) (hS : ∀ j ∈ S, j < i) :
    hitCount (n+1) (insert i S) = hitCount n S * ways S i := by
  classical
  have hh := Fintype.card_congr
    (Equiv.ofBijective (grow S hi hS) ⟨grow_inj S hi hS,grow_surj S hi hS⟩)
  rw [Fintype.card_prod,Fintype.card_fin,card_good,card_good] at hh
  exact hh.symm

end Blockwise.Adj
end
#print axioms Blockwise.Adj.recurrence

