import Path

/-!
# Convex oriented paths in ASM threshold posets

The word has N edges, so an indexed path has N + 1 vertices.
The ambient order n is two more than the mass m. Finite index types
eliminate any choices at unused positions of the functions in Path.
-/

namespace ASMPath
set_option maxHeartbeats 4000000

variable {N : Nat} {m : Int} {w : Nat → Bool} {p q : Nat → V}

/-- Use disjoint pairs for upward and downward edges. -/
def disjointColors (w : Nat → Bool) (i : Nat) : Color :=
  if w i then .ab else .dc

def disjointTrack (w : Nat → Bool) := track w (disjointColors w)

theorem disjoint_stats (w : Nat → Bool) (i : Nat) :
    let v := disjointTrack w i
    v.a = -v.b ∧ v.c = -v.d ∧ v.b + v.d = i := by
  induction i with
  | zero => simp [disjointTrack,track]
  | succ i ih =>
    simp only [disjointTrack,track] at ih ⊢
    cases hi : w i <;> simp [disjointColors,hi,move,offset] <;> omega

theorem disjoint_mono (w : Nat → Bool) {i j : Nat} (h : i ≤ j) :
    (disjointTrack w i).b ≤ (disjointTrack w j).b ∧
    (disjointTrack w i).d ≤ (disjointTrack w j).d := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact ⟨Int.le_refl _, Int.le_refl _⟩
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]; exact ⟨Int.le_refl _, Int.le_refl _⟩
    specialize ih (by omega)
    simp only [disjointTrack,track] at ih ⊢
    cases hj : w j <;> simp [disjointColors,hj,move,offset] <;> omega

theorem disjoint_admissible (N : Nat) (w : Nat → Bool) :
    Admissible N w (disjointColors w) (track w (disjointColors w)) := by
  constructor
  · intro i _ hi
    simp [disjointColors,hi]
  intro i j _ _ s hg k hik hkj
  have h₁ := disjoint_mono w hik
  have h₂ := disjoint_mono w (show k+1 ≤ j by omega)
  simp only [disjointTrack,track] at h₁ h₂
  cases s <;> cases hk : w k <;> simp [Goes,LEp,disjointColors,hk,move,offset] at hg h₂ ⊢ <;> omega

theorem disjoint_whole_runs (N : Nat) (w : Nat → Bool) :
    WholeRuns N w (disjointColors w) :=
  (tests_iff _ _ _).mpr (disjoint_admissible N w)

theorem base_valid (N : Nat) (w : Nat → Bool) (c : Nat → Color) :
    ∀ i, i ≤ N → Valid (mass (base N w c)) (walk w c (base N w c) i) :=
  (valid_iff _ _ _ _ _).mpr ⟨rfl, by simp [Dom]⟩

theorem base_nonneg (N : Nat) (w : Nat → Bool) (c : Nat → Color) :
    0 ≤ mass (base N w c) := by
  have h := base_valid N w c 0 (by omega)
  rw [walk_start] at h
  simp only [Valid,mass] at h ⊢
  omega

theorem disjoint_mass (N : Nat) (w : Nat → Bool) :
    mass (base N w (disjointColors w)) = N := by
  let c := disjointColors w
  let v := disjointTrack w N
  let x : V := ⟨v.b,0,v.d,0⟩
  have st := disjoint_stats w N
  have hx : Dom (base N w c) x := by
    refine ((valid_iff N (mass x) w c x).mp ?_).2
    intro i hi
    refine ⟨walk_mass _ _ _ _,?_⟩
    have h₁ := disjoint_mono w (show 0 ≤ i by omega)
    have h₂ := disjoint_mono w hi
    have h₃ := disjoint_stats w i
    simp only [x,v,c,walk,add,disjointTrack,track] at h₁ h₂ h₃ ⊢
    omega
  have h₀ := base_valid N w c 0 (by omega)
  rw [walk_start] at h₀
  have hN := base_valid N w c N (by omega)
  simp only [Valid,Dom,mass,walk,add,x,v,c,disjointTrack] at st hx h₀ hN ⊢
  omega

theorem every_word_embeds (N : Nat) (w : Nat → Bool) :
    ∃ p, Embedded N (N:Int) w p :=
  (minimum_whole_runs _ _ _).mpr
    ⟨disjointColors w, disjoint_whole_runs N w, by have := disjoint_mass N w; omega⟩

/-! ## Finite indexed paths and the parametrization -/

def extendColors (c : Fin N → Color) (i : Nat) : Color :=
  if hi : i < N then c ⟨i,hi⟩ else .ab

def extendPath (f : Fin (N+1) → V) (i : Nat) : V :=
  if hi : i < N+1 then f ⟨i,hi⟩ else ⟨0,0,0,0⟩

theorem restrict_steps {c : Nat → Color} (st : Steps N w c p) :
    Steps N w (extendColors (N:=N) (fun i => c i.val)) p := by
  intro i hi
  simpa [extendColors,hi] using st i hi

theorem embedded_congr (hp : Embedded N m w p) (h : ∀ i, i ≤ N → p i = q i) :
    Embedded N m w q := by
  constructor
  · intro i hi; rw [←h i hi]; exact hp.valid _ hi
  · intro i j hij hj s
    rw [←h i (by omega),←h j hj]
    exact hp.induced i j hij hj s
  · intro i j hij hj s z hz hb
    rw [←h i (by omega),←h j hj] at hb
    obtain ⟨l,hl,hl',el⟩ := hp.convex _ _ hij hj s z hz hb
    exact ⟨l,hl,hl',(h _ (by omega)).symm.trans el⟩

theorem translate_embedding (N m w c z) :
    Embedded N m w (walk w c (add (base N w c) z)) ↔
      WholeRuns N w c ∧ Valid (m - mass (base N w c)) z := by
  rw [classification,tests_iff]
  constructor
  · rintro ⟨h,ha⟩
    refine ⟨ha,?_⟩
    simp only [Valid,mass,Dom,add] at h ⊢
    omega
  · rintro ⟨ha,h⟩
    refine ⟨?_,ha⟩
    simp only [Valid,mass,Dom,add] at h ⊢
    omega

def minus (x y : V) : V := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩

theorem recover (x y : V) : add x (minus y x) = y := by
  apply ext <;> simp [minus,add] <;> omega

theorem cancel (x y z : V) (h : add x y = add x z) : y = z := by
  have ha := congrArg V.a h
  have hb := congrArg V.b h
  have hc := congrArg V.c h
  have hd := congrArg V.d h
  simp only [add] at ha hb hc hd
  apply ext <;> omega

/-- One color per active edge. Rigidity makes these precisely run colorings. -/
def Coloring (N : Nat) (w : Nat → Bool) :=
  {c : Fin N → Color // WholeRuns N w (extendColors c)}

def cost (c : Coloring N w) : Int := mass (base N w (extendColors c.val))

/-- A run coloring together with a nonnegative translation of the remaining mass. -/
def Parameters (N : Nat) (m : Int) (w : Nat → Bool) :=
  {t : Coloring N w × V // Valid (m - cost t.1) t.2}

def Indexed (N : Nat) (m : Int) (w : Nat → Bool) :=
  {f : Fin (N+1) → V // Embedded N m w (extendPath f)}

def start (t : Parameters N m w) : V :=
  add (base N w (extendColors t.val.1.val)) t.val.2

def encode (t : Parameters N m w) : Indexed N m w := by
  let c := extendColors t.val.1.val
  let p := walk w c (start t)
  have h : Embedded N m w p :=
    (translate_embedding N m w c t.val.2).mpr ⟨t.val.1.property,t.property⟩
  refine ⟨fun i => p i.val, embedded_congr h ?_⟩
  intro i hi
  simp [extendPath,show i < N+1 by omega]

theorem encode_at (t : Parameters N m w) (i : Fin (N+1)) :
    (encode t).val i = walk w (extendColors t.val.1.val) (start t) i.val := rfl

theorem encode_injective (t u : Parameters N m w) (h : encode t = encode u) : t = u := by
  let c := extendColors t.val.1.val
  let d := extendColors u.val.1.val
  have e (i : Nat) (hi : i ≤ N) : walk w c (start t) i = walk w d (start u) i :=
    congrArg (fun f : Indexed N m w => f.val ⟨i,by omega⟩) h
  have es := e 0 (by omega)
  rw [walk_start,walk_start] at es
  have eqc : t.val.1 = u.val.1 := by
    apply Subtype.ext
    funext i
    have hs := e (i.val+1) i.isLt
    rw [walk_steps N _ _ _ i.val i.isLt,walk_steps N _ d _ i.val i.isLt,
      e i.val (by omega)] at hs
    have hc := same_move _ _ _ _ hs
    simpa [c,d,extendColors,i.isLt] using hc
  unfold start at es
  rw [eqc] at es
  exact Subtype.ext (Prod.ext eqc (cancel _ _ _ es))

theorem encode_surjective (f : Indexed N m w) : ∃ t : Parameters N m w, encode t = f := by
  obtain ⟨c,st,_,_⟩ := every_embedding f.property
  let d : Fin N → Color := fun i => c i.val
  let b := base N w (extendColors d)
  let z := minus (extendPath f.val 0) b
  have hz : add b z = extendPath f.val 0 := recover _ _
  have hs := restrict_steps st
  have he : Embedded N m w (walk w (extendColors d) (add b z)) := by
    rw [hz]
    exact embedded_congr f.property (realize hs)
  obtain ⟨hc,hv⟩ := (translate_embedding _ _ _ _ _).mp he
  let t : Parameters N m w := ⟨(⟨d,hc⟩,z),hv⟩
  refine ⟨t,Subtype.ext ?_⟩
  funext i
  change walk w (extendColors d) (add b z) i.val = f.val i
  rw [hz,← realize hs i.val (by omega)]
  simp [extendPath,i.isLt]

theorem path_bijection (N m w) :
    (∀ t u : Parameters N m w, encode t = encode u → t = u) ∧
    (∀ f : Indexed N m w, ∃ t : Parameters N m w, encode t = f) :=
  ⟨encode_injective,encode_surjective⟩

/-! ## Attainment and exact minimum -/

/-- The minimum criterion with only finitely many active colors. -/
theorem finite_minimum_criterion (N m w) :
    (∃ p, Embedded N m w p) ↔ ∃ c : Coloring N w, cost c ≤ m := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨c,st,_,_⟩ := every_embedding h
    let d : Fin N → Color := fun i => c i.val
    have he : Embedded N m w (walk w (extendColors d) (p 0)) :=
      embedded_congr h (realize (restrict_steps st))
    obtain ⟨⟨hm,hd⟩,ha⟩ := (classification _ _ _ _ _).mp he
    refine ⟨⟨d,(tests_iff _ _ _).mpr ha⟩,?_⟩
    change mass (base N w (extendColors d)) ≤ m
    simp only [Dom,mass] at hd hm ⊢
    omega
  · rintro ⟨c,hc⟩
    exact (minimum_whole_runs N m w).mpr ⟨_,c.property,hc⟩

theorem exists_coloring (N : Nat) (w : Nat → Bool) :
    ∃ c : Coloring N w, cost c ≤ (N:Int) :=
  (finite_minimum_criterion _ _ _).mp (every_word_embeds N w)

private theorem least_nat (P : Nat → Prop) (k : Nat) (hk : P k) :
    ∃ t, P t ∧ ∀ j, P j → t ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ P j
    · obtain ⟨j,hj,hj'⟩ := h
      exact ih j hj hj'
    · refine ⟨k,hk,?_⟩
      intro j hj
      by_cases e : j < k
      · exact False.elim (h ⟨j,e,hj⟩)
      · omega

theorem cost_nonneg (c : Coloring N w) : 0 ≤ cost c := base_nonneg _ _ _

theorem exists_minimizer (N : Nat) (w : Nat → Bool) :
    ∃ c : Coloring N w, ∀ d : Coloring N w, cost c ≤ cost d := by
  obtain ⟨c,_⟩ := exists_coloring N w
  let P := fun k : Nat => ∃ d : Coloring N w, (cost d).toNat = k
  obtain ⟨k,⟨d,hd⟩,h⟩ := least_nat P (cost c).toNat ⟨c,rfl⟩
  refine ⟨d,?_⟩
  intro e
  have h₀ := cost_nonneg d
  have h₁ := cost_nonneg e
  have h₂ := h (cost e).toNat ⟨e,rfl⟩
  omega

/-- The minimum of the coloring costs, witnessed by an actual finite coloring. -/
noncomputable def minCost (N : Nat) (w : Nat → Bool) :=
  cost (Classical.choose (exists_minimizer N w))

theorem minCost_spec (N : Nat) (w : Nat → Bool) :
    (∃ c : Coloring N w, cost c = minCost N w) ∧
    ∀ c : Coloring N w, minCost N w ≤ cost c :=
  ⟨⟨_,rfl⟩,Classical.choose_spec (exists_minimizer N w)⟩

theorem embedded_iff_min (N m w) :
    (∃ p, Embedded N m w p) ↔ minCost N w ≤ m := by
  rw [finite_minimum_criterion]
  obtain ⟨⟨c,hc⟩,hl⟩ := minCost_spec N w
  constructor
  · rintro ⟨d,hd⟩
    exact Int.le_trans (hl d) hd
  · intro h
    exact ⟨c,by omega⟩

def LeastFeasibleMass (N : Nat) (w : Nat → Bool) (m : Int) :=
  (∃ p, Embedded N m w p) ∧ ∀ k, (∃ p, Embedded N k w p) → m ≤ k

theorem least_mass_iff (N m w) :
    LeastFeasibleMass N w m ↔ m = minCost N w := by
  simp only [LeastFeasibleMass,embedded_iff_min]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact Int.le_antisymm (h₂ _ (Int.le_refl _)) h₁
  · rintro rfl
    exact ⟨Int.le_refl _,fun _ h => h⟩

/-- The order is defined independently, using existence of embeddings only. -/
def LeastOrder (N : Nat) (w : Nat → Bool) (n : Int) :=
  2 ≤ n ∧ (∃ p, Embedded N (n-2) w p) ∧
  ∀ r : Int, 2 ≤ r → (∃ p, Embedded N (r-2) w p) → n ≤ r

theorem exact_minimum (N : Nat) (w : Nat → Bool) (n : Int) :
    LeastOrder N w n ↔ n = 2 + minCost N w := by
  obtain ⟨⟨c,hc⟩,_⟩ := minCost_spec N w
  have hp := cost_nonneg c
  simp only [LeastOrder,embedded_iff_min]
  constructor
  · rintro ⟨_,h₁,h₂⟩
    have h := h₂ (2 + minCost N w) (by omega) (by omega)
    omega
  · intro h
    exact ⟨by omega,by omega,fun r _ hr => by omega⟩

theorem order_exists (N : Nat) (w : Nat → Bool) : ∃ n, LeastOrder N w n :=
  ⟨_,(exact_minimum N w _).mpr rfl⟩

noncomputable def minimumOrder (N : Nat) (w : Nat → Bool) :=
  Classical.choose (order_exists N w)

theorem minimum_formula (N : Nat) (w : Nat → Bool) :
    minimumOrder N w = 2 + minCost N w :=
  (exact_minimum _ _ _).mp (Classical.choose_spec (order_exists N w))

theorem minimum_range (N : Nat) (w : Nat → Bool) :
    2 ≤ minimumOrder N w ∧ minimumOrder N w ≤ N + (2:Int) := by
  obtain ⟨c,hc⟩ := exists_coloring N w
  have hl := (minCost_spec N w).2 c
  have hp := (Classical.choose_spec (order_exists N w)).1
  change 2 ≤ minimumOrder N w at hp
  have hh := minimum_formula N w
  omega

#print axioms disjoint_admissible
#print axioms disjoint_mass
#print axioms path_bijection
#print axioms least_mass_iff
#print axioms minimum_formula
#print axioms minimum_range

end ASMPath
