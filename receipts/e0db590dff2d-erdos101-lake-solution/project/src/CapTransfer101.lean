import CapGauge101

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α ω : Type} [Field F]
  {v : ω → Place F} {V S : List α} {X : α → XYZ → F}
  {E G : List (Quad α)} {σ f : α → F} {s : List Nat} {U : α → Nat → F}
  {J K B C T H M D L : Nat}

/-- Ordinary surjectivity of the restriction of the scalar kernel, with
no arithmetic condition on an extension map. -/
def Extends (X : α → XYZ → F) (E : List (Quad α)) (S : List α) (G : List (Quad α)) :=
  ∀ f, Solution X G (fun _ => 1) f →
    ∃ g, Solution X E (fun _ => 1) g ∧ ∀ i ∈ S, g i=f i

theorem extends_scaled (ext : Extends X E S G) (hn : ∀ i, σ i ≠ 0)
    (h : Solution X G σ f) :
    ∃ g, Solution X E σ g ∧ ∀ i ∈ S, g i=f i := by
  have hs : Solution X G (fun _ => 1) (fun i => σ i*f i) := by
    intro e he a b c hac hbc r t hr
    have := h e he a b c hac hbc r t hr
    grind
  obtain ⟨g,hg,he⟩ := ext _ hs
  refine ⟨fun i => g i/σ i,?_,?_⟩
  · intro e he' a b c hac hbc r t hr
    have h' := hg e he' a b c hac hbc r t hr
    have := hn a; have := hn b; have := hn c
    simp only at h'
    grind
  · intro i hi
    have := hn i
    change g i/σ i = f i
    rw [he i hi]
    grind

theorem extend_frame (ext : Extends X E S G) (hn : ∀ i, σ i ≠ 0)
    (h : ∀ k ∈ s, Solution X G σ (fun i => U i k)) :
    ∃ W : α → Nat → F, (∀ k ∈ s, Solution X E σ (fun i => W i k)) ∧
      (∀ i ∈ S, ∀ k ∈ s, W i k = U i k) := by
  have hex : ∀ k, ∃ g : α → F, k ∈ s →
      Solution X E σ g ∧ (∀ i ∈ S, g i=U i k) := by
    intro k
    by_cases hk : k ∈ s
    · obtain ⟨g,hg⟩ := extends_scaled ext hn (h _ hk)
      exact ⟨g,fun _ => hg⟩
    · exact ⟨fun _ => 0,fun h' => False.elim (hk h')⟩
  exact ⟨fun i k => Classical.choose (hex k) i,
    fun k hk => ((Classical.choose_spec (hex k)) hk).1,
    fun i hi k hk => ((Classical.choose_spec (hex k)) hk).2 i hi⟩

def Spans (X : α → XYZ → F) (S : List α) (G : List (Quad α)) (σ : α → F)
    (s : List Nat) (U : α → Nat → F) :=
  ∀ f, Solution X G σ f → ∃ w : Nat → F, ∀ i ∈ S, f i = fs s (fun k => w k * U i k)

theorem spanning_coordinates (hn : ∀ i, σ i ≠ 0)
    (span : Spans X S G σ s U) (restore : Backed V S E X)
    {W : α → Nat → F} (full : ∀ k ∈ s, Solution X E σ (fun i => W i k))
    (he : ∀ i ∈ S, ∀ k ∈ s, W i k = U i k) :
    ∃ π : XYZ → Nat → F, ∀ i ∈ V, ∀ j, X i j=σ i * Project s π W i j := by
  have hspan (j : XYZ) : ∃ w : Nat → F, ∀ i ∈ S, X i j/σ i = fs s (fun k => w k * U i k) := by
    apply span (fun i => X i j/σ i)
    intro e _ a b c _ _ r t hrel
    have := hrel j
    have := hn a; have := hn b; have := hn c
    grind
  let π := fun j => Classical.choose (hspan j)
  have hx : ∀ i ∈ S, ∀ j, X i j = σ i * Project s π W i j := by
    intro i hi j
    have h₁ : X i j/σ i=Project s π W i j := by
      rw [(Classical.choose_spec (hspan j)) i hi]
      exact fs_congr (fun k hk => by rw [he i hi k hk])
    have := hn i
    grind
  refine ⟨π,?_⟩
  intro i hi j
  by_cases hm : i ∈ S
  · exact hx i hm j
  obtain ⟨a,ha,b,hb,c,_,y,_,⟨e,he',hab,hib,r,t,_,hr⟩,_⟩ := restore i hi hm
  have h₁ := project_solution full π j e he' a i b hab hib r t hr
  rw [hr j,hx a ha j,hx b hb j]
  exact h₁.symm

/-- Raw IX input on the *survivors only*, with no estimate on any
original or minimizing point and no hypothesis on a discarded row. -/
def LowFrame (d : Divisors v) (X : α → XYZ → F) (S : List α) (G : List (Quad α))
    (σ : α → F) (B L : Nat) :=
  ∃ s : List Nat, ∃ U : α → Nat → F, s.length ≤ B ∧
    (∀ k ∈ s, Solution X G σ (fun i => U i k)) ∧
    Spans X S G σ s U ∧ (∀ i ∈ S, ∀ k ∈ s, sizeH d (U i k) ≤ L)

theorem frame_to_minimum [IsCharP F 0] (d : Divisors v) (u : DistinctPoints V X)
    (minimal : Minimal d V E X H) (hs : ∀ i ∈ S, i ∈ V)
    (restore : Backed V S E X) (ext : Extends X E S G)
    (hn : ∀ i, σ i ≠ 0) (h : LowFrame d X S G σ B L) :
    H ≤ 12*(B*L) := by
  obtain ⟨s,U,hs',sol,span,low⟩ := h
  obtain ⟨W,full,he⟩ := extend_frame ext hn sol
  obtain ⟨π,hπ⟩ := spanning_coordinates hn span restore full he
  have hW : ∀ i ∈ S, ∀ k ∈ s, sizeH d (W i k) ≤ L := by
    intro i hi k hk; rw [he i hi k hk]; exact low i hi k hk
  exact Nat.le_trans (minimal_reinsert d u minimal hs restore (fun i _ => hn i) full hπ hW)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hs'))


/-- No hypothesis on a full realization. For a dense triple system of
small entries in one gauge, IX must furnish a bounded spanning family. -/
def BasisIX (d : Divisors v) (α : Type) (J B C : Nat) :=
  ∀ (X : α → XYZ → F) (S : List α) (G : List (Quad α)),
    GeometryGraph S G X → CollinearRows X G → S.Nodup → G.Nodup → UniquePairs G →
    Degree S G J → ∀ σ, (∀ i, σ i ≠ 0) → ∀ T,
    SmallGains d X G σ T → LowFrame d X S G σ B (C*(1+T))

/-- The scalar-kernel stability required before the mean cut. K is an
inverse deletion fraction and J an inverse minimum degree fraction. -/
def StableCore (V : List α) (E : List (Quad α)) (X : α → XYZ → F) (K J : Nat) :=
  ∀ B : List (Quad α), B.Sublist E → K*B.length ≤ E.length →
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      (∀ e ∈ G, e ∉ B) ∧ (∀ e ∈ G, e.a ∈ S ∧ e.b ∈ S ∧ e.c ∈ S ∧ e.d ∈ S) ∧
      Degree S G J ∧ Backed V S E X ∧ Extends X E S G

def transferCost (K J B C : Nat) := 12*B*C*(1+(6*J+1)*K)

theorem transfer_estimate {n A : Nat}
    (h₁ : n*T ≤ K*A) (h₂ : H ≤ 12*(B*(C*(1+(6*J+1)*T)))) :
    n*H ≤ transferCost K J B C * (n+A) := by
  have h₃ := Nat.mul_le_mul_left (12*B*C*(6*J+1)) h₁
  have h₄ := Nat.mul_le_mul_left n h₂
  unfold transferCost
  grind

theorem homogeneous_transfer [IsCharP F 0] (d : Divisors v)
    (g : GeometryGraph V E X) (hc : CollinearRows X E)
    (nv : V.Nodup) (nd : E.Nodup) (uq : UniquePairs E) (ne : 0<E.length)
    (core : StableCore V E X K J) (ix : BasisIX d α J B C)
    (minimal : Minimal d V E X H) :
    E.length*H ≤ transferCost K J B C * (E.length + aggregate d V X E) := by
  obtain ⟨T,Z,hz,hbudget,hmean,hsmall⟩ := marked_cut d V X nd ne K
  obtain ⟨S,G,hs,hg,hoff,hv,hdeg,hback,hext⟩ := core Z hz hbudget
  obtain ⟨σ,hn,hgain⟩ := marked_gauge d g hc nd uq hg (fun _ h => hs.subset h) hv hdeg
    (fun e he => hsmall e (hg.subset he) (hoff e he))
  have u : DistinctPoints S X :=
    ⟨fun i hi => g.points.nz i (hs.subset hi),
     fun i hi j hj => g.points.distinct i (hs.subset hi) j (hs.subset hj)⟩
  have g' : GeometryGraph S G X := ⟨u,fun _ he => g.properE _ (hg.subset he),hv⟩
  have col : CollinearRows X G := fun _ he => hc _ (hg.subset he)
  have uq' : UniquePairs G := fun _ he _ hf => uq _ (hg.subset he) _ (hg.subset hf)
  have fr := ix X S G g' col (nv.sublist hs) (nd.sublist hg) uq' hdeg σ hn _ hgain
  exact transfer_estimate hmean
    (frame_to_minimum d g.points minimal (fun _ h => hs.subset h) hback hext hn fr)


variable {Y : α → XYZ → F}

/-- Fixed gains are unique by one nonzero wedge minor. -/
theorem unique_relation (u : DistinctPoints V Y) {a b c : α}
    (ha : a ∈ V) (hc : c ∈ V) (hne : a ≠ c)
    {r t r' t' : F} (h : ∀ j, Y b j=r*Y a j + t*Y c j)
    (h' : ∀ j, Y b j=r'*Y a j + t'*Y c j) : r=r' ∧ t=t' := by
  obtain ⟨i,j,hm⟩ := u.distinct _ ha _ hc hne
  have hh := gain_minor h i j
  have hh' := gain_minor h' i j
  have he : r=r' := by grind
  obtain ⟨k,hk⟩ := u.nz _ hc
  have := h k
  have := h' k
  grind

theorem refined_collinear (g : GeometryGraph V E X) (hc : CollinearRows X E)
    (ref : Refines V E X Y) : CollinearRows Y E := by
  obtain ⟨σ,hn,sol⟩ := ref.scale
  intro e he z hz
  have hp := g.properE e he
  have hv := g.vertices e he
  have hzv : z ∈ V := by unfold attends at hz; grind
  by_cases hzb : z=e.b
  · subst z; exact ⟨0,1,by intro i; grind⟩
  have h₁ : inner e e.a e.b := by simp [inner,edges]
  have h₂ := inner_of_attends hz (show attends e e.b from Or.inr (Or.inl rfl)) hzb
  obtain ⟨r,t,hrel⟩ := hc e he z hz
  exact ⟨_,_,solution_relation sol he h₁ h₂ (hn z hzv) hrel⟩

theorem refined_extends (g : GeometryGraph V E X) (hc : CollinearRows X E)
    (ref : Refines V E X Y) (sub : G.Sublist E) (ext : Extends X E S G)
    (hs : S.Sublist V) : Extends Y E S G := by
  obtain ⟨σ,hn,sol⟩ := ref.scale
  intro f hf
  have hsol : Solution X G (fun _ => 1) (fun i => σ i * f i) := by
    intro e he a b c hac hbc r t hr
    have hm := sub.subset he
    have hnb := hn b (inner_data (g.properE _ hm) (g.vertices _ hm) hbc).1
    have hrel := solution_relation sol hm hac hbc hnb hr
    have hh := hf e he a b c hac hbc _ _ hrel
    simp only at hh
    grind
  obtain ⟨w,hw,heq⟩ := ext _ hsol
  refine ⟨fun i => w i/σ i,?_,?_⟩
  · intro e he a b c hac hbc r t hr
    obtain ⟨ha,hc',hne⟩ := inner_data (g.properE _ he) (g.vertices _ he) hac
    have hna := hn a ha
    have hnc := hn c hc'
    have hnb := hn b (inner_data (g.properE _ he) (g.vertices _ he) hbc).1
    obtain ⟨r',t',ht⟩ := collinear_span g hc he hac (inner_attends hbc).1
    obtain ⟨h₁,h₂⟩ := unique_relation (ref.tests.distinct g.points) ha hc' hne hr
      (solution_relation sol he hac hbc hnb ht)
    have hh := hw e he a b c hac hbc r' t' ht
    simp only at hh
    grind
  · intro i hi
    have h := heq i hi
    have := hn i (hs.subset hi)
    grind

theorem refined_backed (ref : Refines V E X Y) (hs : S.Sublist V)
    (h : Backed V S E X) : Backed V S E Y := by
  obtain ⟨σ,hn,sol⟩ := ref.scale
  intro i hi hnot
  obtain ⟨a,ha,b,hb,c,hc,j,hj,⟨e,he,hab,hib,r,t,ht,h₁⟩,
    ⟨f,hf,hcj,hij,u,w,h₂⟩,hne⟩ := h i hi hnot
  have hni := hn i hi
  have hnb := hn b (hs.subset hb)
  refine ⟨a,ha,b,hb,c,hc,j,hj,⟨e,he,hab,hib,_,_,?_,
      solution_relation sol he hab hib hni h₁⟩,⟨f,hf,hcj,hij,_,_,
      solution_relation sol hf hcj hij hni h₂⟩,
      ref.tests.three _ (hs.subset ha) _ (hs.subset hc) _ (hs.subset hj) hne⟩
  grind

theorem refined_core (g : GeometryGraph V E X) (hc : CollinearRows X E)
    (ref : Refines V E X Y) (core : StableCore V E X K J) : StableCore V E Y K J := by
  intro Z hz hle
  obtain ⟨S,G,hs,hg,hoff,hv,hdeg,hback,hext⟩ := core Z hz hle
  exact ⟨S,G,hs,hg,hoff,hv,hdeg,refined_backed ref hs hback,
    refined_extends g hc ref hg hext hs⟩


/-- The fixed-field conclusion on the **original** realization, before
the stable-core extraction loss. The uniform incidence estimates are
only called at the chosen minimizing realization. -/
theorem fixed_field_cycles [IsCharP F 0] (d : Divisors v)
    (g : GeometryGraph V E X) (hc : CollinearRows X E)
    (nv : V.Nodup) (nd : E.Nodup) (uq : UniquePairs E) (ne : 0<E.length)
    (core : StableCore V E X K J) (ix : BasisIX d α J B C)
    (hB : 0<B) (hC : 0<C)
    (hd : 2≤D) (hn : D^10 ≤ V.length) (hdense : V.length^2 ≤ M*E.length)
    (ht : 336*M*((L+1)*transferCost K J B C) ≤ D)
    (curve : ∀ Y, Preserves V X Y → ∀ q : Atom V Y plane D,
      pop E (doubleZero (zeros Y q.1)) ≤ V.length^2 / D^5)
    (support : ∀ Y, Preserves V X Y → CollinearRows Y E → ∀ w,
      pop E (fun e => 0 < R (distance Y v w) e) ≤ V.length^2 / D^21)
    (isConstant : F → Prop)
    (kernel : ∀ z : F, z ≠ 0 → (∀ w, (v w).ord z = 0) → isConstant z) :
    ∃ A : List (Quad α), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
      ∀ {a : α} {z : F} {t}, Walk X A a a z t → isConstant z := by
  obtain ⟨Y,H,ref,hH,hmin⟩ := minimal_exists d X g.properE g.vertices
  have g' : GeometryGraph V E Y :=
    ⟨ref.tests.distinct g.points,g.properE,g.vertices⟩
  have col := refined_collinear g hc ref
  have hcore := refined_core g hc ref core
  have htrans := homogeneous_transfer d g' col nv nd uq ne hcore ix hmin
  have di : DispersionInput V Y E (chosen d V Y) (distance Y v) .six M D :=
    ⟨hd,hn,nv,nd,g.properE,g.vertices,uq,hdense,curve Y ref.tests,
      fun w _ => support Y ref.tests col w⟩
  have pos : 0 < transferCost K J B C :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hB) hC) (by omega)
  obtain ⟨A,hA,hL,hgood⟩ := constant_cycles d g'.points hH di _ L pos ht htrans isConstant kernel
  exact ⟨A,hA,hL,fun walk => hgood (ref.cycles g.properE g.vertices
    (fun _ he => hA.subset he) walk)⟩


end
end CapVal101
#print axioms CapVal101.frame_to_minimum
#print axioms CapVal101.homogeneous_transfer
#print axioms CapVal101.refined_core
#print axioms CapVal101.fixed_field_cycles
