import Play
import StripCard
import SqCard
set_option autoImplicit false
namespace Grid

/-- Generate all subsets by omitting or including each point. -/
def masks : Points → List Cells
  | [] => [fun _ _ => False]
  | z::L => masks L ++ (masks L).map (cup (pt z.1 z.2))

theorem masks_spec (L : Points) (S : Cells) : S ∈ masks L ↔ Sub S (cells L) := by
  induction L generalizing S with
  | nil =>
    simp only [masks,List.mem_singleton]
    constructor
    · rintro rfl i j t; exact t.elim
    · intro s
      funext i j
      exact propext ⟨fun p => by have := s p; simp [cells] at this,False.elim⟩
  | cons z L ih =>
    rw [masks,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (a|⟨T,t,rfl⟩) i j f
      · exact List.mem_cons_of_mem _ (a f)
      rcases f with p|p
      · exact List.mem_cons.mpr (.inl (by simp [p.1,p.2]))
      · exact List.mem_cons_of_mem _ ((ih T).mp t p)
    · intro d
      by_cases a : S z.1 z.2
      · right
        let T : Cells := fun i j => S i j ∧ (i,j) ≠ z
        refine ⟨T,(ih T).mpr ?_,?_⟩
        · intro i j q
          exact (List.mem_cons.mp (d q.1)).resolve_left q.2
        · funext i j
          unfold cup pt T
          grind
      · left
        intro i j p
        exact (List.mem_cons.mp (d p)).resolve_left (by intro e; subst z; exact a p)

open Classical in
noncomputable def distinct : List Cells → List Cells
  | [] => []
  | S::L => if S ∈ L then distinct L else S::distinct L

theorem distinct_spec (L : List Cells) :
    (distinct L).Nodup ∧ ∀ S, S ∈ distinct L ↔ S ∈ L := by
  induction L with
  | nil => simp [distinct]
  | cons x L ih =>
    rw [distinct]
    split
    · exact ⟨ih.1,by intro S; rw [ih.2,List.mem_cons]; grind⟩
    · simp [List.nodup_cons,ih.1,ih.2, *]

open Classical in
noncomputable def winningSets (h w : Nat) : List Cells :=
  distinct ((masks (points h w)).filter (fun S => decide (Wins h w S)))

/-- The cardinality on a labelled h-by-w grid. No recurrence is used here. -/
noncomputable def alpha (h w : Nat) := (winningSets h w).length

open Classical in
theorem enumerates (h w : Nat) : Counts (Wins h w) (alpha h w) := by
  refine ⟨winningSets h w,(distinct_spec _).1,rfl,?_⟩
  intro S
  unfold winningSets
  rw [(distinct_spec _).2,List.mem_filter,masks_spec,points_spec,decide_eq_true_eq]
  exact ⟨fun t => t.2,fun t => ⟨t.1,t⟩⟩

theorem count_unique {P : Cells → Prop} {n m} (a : Counts P n) (b : Counts P m) : n=m := by
  obtain ⟨L,h,rfl,e⟩ := a
  obtain ⟨V,g,rfl,f⟩ := b
  exact Nat.le_antisymm (h.length_le_of_subset (fun {S} t => (f S).mpr ((e S).mp t)))
    (g.length_le_of_subset (fun {S} t => (e S).mpr ((f S).mp t)))

theorem transfer {n h w} (p : Counts (Optimal (board w h)) n) :
    alpha (h+1) (w+1) = n := by
  apply count_unique (enumerates _ _)
  have e : board w h = Arena (h+1) (w+1) := by
    funext i j; simp [board,Arena,Nat.lt_succ_iff]
  rw [e] at p
  exact p.congr (fun S => (wins_iff _ _ S).symm)

/-- Mehiri and Nadji, Conjecture 2. -/
theorem conjecture2 (k : Nat) (hk : k ≥ 1) :
    alpha 2 (2*k+1) = (k+1)*(3*k+2)*2^(k-1) :=
  transfer (strip_exact k hk)

/-- Mehiri and Nadji, Conjecture 3 including the one-cell initial value.
    Large is exactly the defining large Schroeder recurrence. -/
theorem conjecture3 : Large (fun k => alpha (2*k+1) (2*k+1)) := by
  have e : (fun k => alpha (2*k+1) (2*k+1)) = aNum :=
    funext fun k => transfer (square_exact.2 k)
  rw [e]
  exact square_exact.1

theorem conjecture3_values (k : Nat) : alpha (2*k+1) (2*k+1) = aNum k :=
  transfer (square_exact.2 k)

theorem conjecture3_unique (R : Nat → Nat) (hR : Large R) (k : Nat) :
    alpha (2*k+1) (2*k+1) = R k := congrFun (large_unique conjecture3 hR) k
/-- A006318 defined independently of the grids and of the cut counts. -/
def schroederNumber : Nat → Nat
  | 0 => 1
  | n+1 => schroederNumber n + ((List.range (n+1)).attach.map fun i =>
      schroederNumber i.val * schroederNumber (n-i.val)).sum
termination_by n => n
decreasing_by
  all_goals first | omega | have := List.mem_range.mp i.property; omega

theorem schroeder_spec : Large schroederNumber := by
  refine ⟨by rw [schroederNumber],fun n => ?_⟩
  rw [schroederNumber]
  unfold cuts
  exact congrArg (fun s => schroederNumber n + List.sum s)
    (List.attach_map_val (l:=List.range (n+1))
      (f:=fun i => schroederNumber i * schroederNumber (n-i)))

theorem conjecture3_eq (k : Nat) :
    alpha (2*k+1) (2*k+1) = schroederNumber k :=
  conjecture3_unique _ schroeder_spec k

theorem both (k : Nat) (hk : k ≥ 1) :
    alpha 2 (2*k+1) = (k+1)*(3*k+2)*2^(k-1) ∧
    alpha (2*k+1) (2*k+1) = schroederNumber k :=
  ⟨conjecture2 k hk, conjecture3_eq k⟩
#print axioms conjecture2
#print axioms conjecture3
#print axioms conjecture3_values
end Grid

