import A1Extract104

/-! A simultaneous multiplier packet. -/

namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

open UnitCircleNetwork Chords
variable {D : Allow F} {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

def includeWin (D : Allow F) (I : Type) : (I → win D) →ₗ[ℂ] (I→F) :=
  LinearMap.pi fun i => (win D).subtype.comp (LinearMap.proj i)

omit [Fintype I] in
theorem includeWin_inj : Function.Injective (includeWin D I) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

omit [Fintype I] in
theorem include_dim (U : Submodule ℂ (I → win D)) :
    finrank ℂ (U.map (includeWin D I)) = finrank ℂ U :=
  (Submodule.equivMapOfInjective _ includeWin_inj U).finrank_eq.symm

def step (I : Type) (D : Allow F) (x : F) :
    (I → pass D x) →ₗ[ℂ] (I → win D) :=
  LinearMap.pi fun i => (Submodule.inclusion (show pass D x ≤ win D from inf_le_left)).comp
    (LinearMap.proj i)

theorem step_dim (I : Type) [Fintype I] (D : Allow F) (x : F) :
    finrank ℂ (step I D x).range + Fintype.card I * loss D x = Fintype.card I * dim D := by
  have i : Function.Injective (step I D x) := fun _ _ h =>
    funext fun t => Subtype.ext (congrArg (fun z:win D => z.val) (congrFun h t))
  rw [LinearMap.finrank_range_of_inj i,pi_dim I ↥(pass D x),←mul_add,add_comm,loss_eq]

theorem common_step (U : Submodule ℂ (I → win D)) (s : Finset F) :
    ∃ W : Submodule ℂ (I → win D), W ≤ U ∧
      finrank ℂ U ≤ finrank ℂ W + Fintype.card I * ∑ x∈s, loss D x ∧
      ∀ x∈s, ∀ y∈W, ∀ i:I, x*(y i).val ∈ win D := by
  induction s using Finset.induction_on with
  | empty => exact ⟨U,le_rfl,by simp,by simp⟩
  | insert x s nx ih =>
    obtain ⟨W,a,b,c⟩ := ih
    let T := (step I D x).range
    refine ⟨W⊓T,inf_le_left.trans a,?_,?_⟩
    · have l := Submodule.finrank_le (W⊔T)
      rw [pi_dim I ↥(win D)] at l
      have e := Submodule.finrank_sup_add_finrank_inf_eq W T
      have k : finrank ℂ T + Fintype.card I * loss D x = Fintype.card I * dim D :=
        step_dim I D x
      rw [sum_insert nx,mul_add]
      change finrank ℂ ↥(W⊔T) ≤ Fintype.card I * dim D at l
      omega
    intro z hz y hy i
    rcases mem_insert.mp hz with rfl|r
    · obtain ⟨t,ht⟩ := hy.2
      subst y
      exact (pass_iff.mp (t i).property).2
    exact c z r y hy.1 i

omit [Fintype T] in
theorem transport {p : T ↪ Spot F} {hp : ∀ t,D (p t)=0}
    {y : T × I → ℂ} {x : F} (v : ∀ t, x∈reg (p t)) {u : I → win D}
    (hu : u∈(sample (fun t => atWin (hp t)) y).ker)
    (r : ∀ i,x*(u i).val∈win D) :
    x • (includeWin D I u) ∈
      (sample (fun t => atWin (hp t)) y).ker.map (includeWin D I) := by
  let w : I → win D := fun i => ⟨_,r i⟩
  refine ⟨w,?_,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext t
  have e := congrFun (LinearMap.mem_ker.mp hu) t
  rw [sample_at,Pi.zero_apply] at e
  rw [sample_at,Pi.zero_apply]
  have q (i:I) : atWin (hp t) (w i) = atPoint (p t) ⟨x,v t⟩ * atWin (hp t) (u i) :=
    atWin_mul (hp t) (v t) rfl
  simp only [q,mul_left_comm (y (t,_)) (atPoint _ _),←mul_sum,e,mul_zero]

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

open UnitCircleNetwork Chords
variable {D : Allow F} {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

def Clear (A : Finset F) (p : Spot F) := ∀ x∈A,x∈reg p

theorem fresh (D : Allow F) (A : Finset F) (n : ℕ) :
    ∃ p : Fin n ↪ Spot F, (∀ i, D (p i)=0) ∧ (∀ i, Clear A (p i)) := by
  let s := D.support ∪ A.biUnion (fun x => (burden x).support)
  let : Infinite (Spot F) := Infinite.of_injective
    (fun z:ℂ => ((some z,IsAlgClosed.lift) : Spot F)) (fun _ _ h =>
      Option.some.inj (congrArg Prod.fst h))
  let : Infinite ↥(↑s : Set (Spot F))ᶜ := Set.infinite_coe_iff.mpr s.finite_toSet.infinite_compl
  let q : Fin n ↪ ↥(↑s : Set (Spot F))ᶜ := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let p : Fin n ↪ Spot F := q.trans (Function.Embedding.subtype _)
  have h (i) : p i ∉ s := (q i).property
  refine ⟨p,fun i => Finsupp.notMem_support_iff.mp (fun g => h i (mem_union_left _ g)),?_⟩
  intro i x hx
  have e : burden x (p i) = 0 := Finsupp.notMem_support_iff.mp fun g =>
    h i (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,g⟩))
  exact regular e ⟨x,win_iff.mpr le_rfl⟩

structure Packet (V : Submodule ℂ (I → F)) (A : Finset F) (K L B : ℕ) : Prop where
  finite : FiniteDimensional ℂ V
  pos : 0 < finrank ℂ V
  preservation : ∀ s ⊆ A, s.card ≤ K → (∀ x∈s,height x ≤ B) →
    ∃ W : Submodule ℂ (I → F), W ≤ V ∧ finrank ℂ V ≤ 2*finrank ℂ W ∧
      ∀ x∈s, ∀ u∈W, x • u ∈ V
  separates : ∀ (J : Type) [Fintype J] (U : Submodule F (J → F)),
    Fintype.card J ≤ L → (∀ c∈U, (∀ j,height (c j) ≤ 48*(L*K)*B) → c=0) →
    ∀ X : I → J → F, (∀ j,(fun i => X i j) ∈ V) → (∀ i, X i∈U) → X=0

variable {A : Finset F} {K L B M : ℕ}

theorem packet_from {p : T ↪ Spot F} {hp : ∀ t,D (p t)=0}
    (clear : ∀ t, Clear A (p t))
    {y : T × I → ℂ} (free : Moving (fun t => atWin (hp t)) y)
    (hn : 0 < Fintype.card I) (hk : 0<K)
    (many : L^2*(Finsupp.degree D + dim D)<Fintype.card I)
    (count : Fintype.card T = Fintype.card I * (dim D-K*M))
    (rg : K*M ≤ dim D) (w : Window D B (L*K) M) :
    Packet ((sample (fun t => atWin (hp t)) y).ker.map (includeWin D I)) A K L B := by
  let R := sample (fun t => atWin (hp t)) y
  have lower : Fintype.card I * (K*M) ≤ finrank ℂ R.ker := by
    have q := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=I→win D) (V₂:=T→ℂ) R
    rw [pi_dim I] at q
    have r := Submodule.finrank_le R.range
    rw [finrank_pi,count] at r
    have c := congrArg (fun x => Fintype.card I*x) (Nat.sub_add_cancel rg)
    rw [mul_add] at c
    unfold dim at *
    omega
  change Packet (R.ker.map _) _ _ _ _
  refine ⟨inferInstance,?_,?_,?_⟩
  · rw [include_dim]
    exact lt_of_lt_of_le (Nat.mul_pos hn (Nat.mul_pos hk w.pos)) lower
  · intro s hs k b
    obtain ⟨W,a,l,c⟩ := common_step R.ker s
    refine ⟨W.map (includeWin D I),Submodule.map_mono a,?_,?_⟩
    · rw [include_dim,include_dim]
      have m : 2*∑ x∈s,loss D x ≤ K*M := by
        rw [mul_sum]
        calc
          _ ≤ ∑ _∈s,M := sum_le_sum fun x e => w.upper x (b x e)
          _ = s.card*M := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ k
      have nz := (Nat.mul_le_mul_left (Fintype.card I) m).trans lower
      rw [mul_left_comm] at nz
      omega
    rintro x hx _ ⟨u,hu,rfl⟩
    exact transport (p:=p) (hp:=hp) (y:=y) (fun t => clear t x (hs hx)) (a hu) (c x hx u hu)
  intro J _ U j no X k m
  choose v hv ev using fun j:J =>
    (show ∃ v∈R.ker,includeWin D I v = fun i => X i j from k j)
  let Y : I→J→win D := fun i j => v j i
  have eq : unpack Y=X := funext fun i => funext fun j => congrFun (ev j) i
  by_contra n
  have nz : Y≠0 := by
    intro h
    rw [h] at eq
    exact n eq.symm
  obtain ⟨x,t,u,r⟩ := extract (Y:=Y) p hp free hv nz j many count
  have sub : carrier Y ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [eq]
    exact m i
  exact u (no x (sub t) (fun j => w.lower _ (by rw [mul_assoc];exact r j)))

theorem packet (A : Finset F) (K L B : ℕ) (hk : 0<K) (hl : 0<L)
    (z : F) (hz : 0 < height z) (bz : height z ≤ B) :
    ∃ u : ℕ, ∃ V : Submodule ℂ (Fin u → F), Packet V A K L B := by
  obtain ⟨D,M,w⟩ := window B (L*K) z hz bz
  let u := L^2*(Finsupp.degree D+dim D)+1
  let n := u*(dim D-K*M)
  obtain ⟨p,hp,c⟩ := fresh D A n
  obtain ⟨y,f⟩ := moving (I:=Fin u) (fun t => atWin (hp t))
  have r : K*M ≤ dim D := by
    refine le_trans ?_ w.wide
    rw [←mul_assoc 2]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  exact ⟨u,_,packet_from c f (by rw [Fintype.card_fin];exact Nat.succ_pos _)
    hk (by rw [Fintype.card_fin];exact Nat.lt_succ_self _)
    (by rw [Fintype.card_fin,Fintype.card_fin]) r w⟩

end
end Erdos104.A1
#print axioms Erdos104.A1.packet
