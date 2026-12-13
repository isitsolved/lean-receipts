import CapProtectRank101

/- Preserve Veronese rank tests on every sublist before
minimization. This transfers the two-on-curve cap from any original
backing field via finite-parameter coordinate correspondences. -/
namespace CapProtect101
open Lean.Grind Classical CapVal101 CapAD101
noncomputable section
set_option maxHeartbeats 1400000
variable {F K V I ω : Type} [Field F] [Field K] {n m : Nat}
    {f g : F → F} {s : List I} {C : List Nat} {j : Nat}
    {A : V → Nat → F} {S T : List V}

variable {W : Type} [Field W] {D : Nat} {E : List (Quad V)}
    {X Y : V → XYZ → F} {U : V → XYZ → K} {J : V → XYZ → W}


def ver (X : V → XYZ → F) (n : Nat) (a : V) (k : Nat) :=
  word (X a) ((plane n).mon k)

def Keeps (D : Nat) (S : List V) (X : V → XYZ → F) (U : V → XYZ → K) :=
  ∀ n≤D, ∀ T, T.Sublist S → Full (plane n).cols (ver X n) T → Full (plane n).cols (ver U n) T

theorem Keeps.refl (D : Nat) (S : List V) (X : V → XYZ → F) :
    Keeps D S X X := fun _ _ _ _ h => h

theorem Keeps.trans (h : Keeps D S X U) (h' : Keeps D S U J) : Keeps D S X J :=
  fun n hn T ht p => h' n hn T ht (h n hn T ht p)

theorem Keeps.restrict (h : Keeps D S X U) (sub : T.Sublist S) : Keeps D T X U :=
  fun n hn s hs p => h n hn s (hs.trans sub) p

theorem word_rel (ρ : CopyRel F K) {x : XYZ → F} {y : XYZ → K}
    (h : ∀ j, ρ.rel (x j) (y j)) (l : List XYZ) : ρ.rel (word x l) (word y l) := by
  unfold word
  induction l with
  | nil => exact ρ.one
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact ρ.mul (h _) ih

theorem Keeps.copy (ρ : CopyRel F K)
    (h : ∀ i∈S, ∀ j, ρ.rel (X i j) (U i j)) (D : Nat) : Keeps D S X U :=
  fun n _ _ sub full => full.copy ρ (plane n).nd
    (fun i hi _ _ => word_rel ρ (h i (sub.subset hi)) _)

theorem word_scale {x y : XYZ → F} {σ : F}
    (h : ∀ j, x j=σ*y j) (l : List XYZ) : word x l=σ^l.length*word y l := by
  unfold word
  induction l with
  | nil => simp only [List.map_nil,List.prod_nil,List.length_nil,Semiring.pow_zero]; grind
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,List.length_cons,
      Semiring.pow_succ,ih,h a]
    grind

theorem Keeps.scale {σ : V → F} (h : ∀ i∈S, ∀ j, X i j=σ i*Y i j) (D : Nat) :
    Keeps D S X Y := by
  intro n _ T sub full c zeros
  apply full c
  intro i hi
  have hm : line (plane n).cols (ver X n) c i=
      σ i^n*line (plane n).cols (ver Y n) c i := by
    unfold line
    rw [←fs_mul]
    apply fs_congr
    intro j hj
    unfold ver
    rw [word_scale (h i (sub.subset hi)),(plane n).degree j hj]
    grind
  rw [hm,zeros i hi]
  grind

theorem Poly.word {p : F → XYZ → F} (h : ∀ j, Poly (fun x => p x j)) (l : List XYZ) :
    Poly (fun x => CapVal101.word (p x) l) := by
  unfold CapVal101.word
  induction l with
  | nil => exact lit _
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (h a).mul ih

theorem stable_keepers [IsCharP F 0] (S : List V) (D : Nat) {B : F → V → XYZ → F}
    (a : F) (h : ∀ i j, Poly (fun x => B x i j)) :
    ForBig (fun k => Keeps D S (B a) (B (cn F k))) := by
  let P := fun n t k => Full (plane n).cols (ver (B a) n) t →
    Full (plane n).cols (ver (B (cn F k)) n) t
  have all (n) : ForBig (fun k => ∀ t, t.Sublist S → P n t k) := by
    apply ForBig.subs
    intro t _
    by_cases full : Full (plane n).cols (ver (B a) n) t
    · obtain ⟨N,hN⟩ := Full.stable (B:=fun x => ver (B x) n) (a:=a) (plane n).nd full
        (fun i j => Poly.word (p:=fun x => B x i) (h i) _)
      exact ⟨N,fun k hk _ => hN k hk⟩
    exact ⟨0,fun _ _ hf => False.elim (full hf)⟩
  obtain ⟨N,hN⟩ := ForBig.all (P:=fun n k => ∀ t, t.Sublist S → P n t k)
    (List.range (D+1)) (fun n _ => all n)
  exact ⟨N,fun k hk n hn => hN k hk n (List.mem_range.mpr (by omega))⟩


theorem nonfull (h : ¬ Full C A S) : ∃ c, (∃ j∈C, c j≠(0:F)) ∧ ∀ i∈S, line C A c i=0 := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro c hz j hj
  exact Classical.byContradiction (fun he => hn ⟨c,⟨j,hj,he⟩,hz⟩)

theorem edge_mem (hm : ∀ e∈E, e.a∈S ∧ e.b∈S ∧ e.c∈S ∧ e.d∈S) {e : Quad V} (he : e∈E)
    {p : V × V} (hp : p∈edges e) : p.1∈S ∧ p.2∈S := by
  obtain ⟨ha,hb,hc,hd⟩ := hm e he
  simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

theorem double_mono (hm : ∀ e∈E, e.a∈S ∧ e.b∈S ∧ e.c∈S ∧ e.d∈S)
    {p q : V → Prop} (sub : ∀ a∈S, p a → q a) : pop E (doubleZero p)≤pop E (doubleZero q) := by
  apply mass_mono
  intro e he
  by_cases hz : doubleZero p e
  · have hq : doubleZero q e := by
      obtain ⟨x,hx,h₁,h₂⟩ := hz
      obtain ⟨ha,hb⟩ := edge_mem hm he hx
      exact ⟨x,hx,sub _ ha h₁,sub _ hb h₂⟩
    rw [tick_true hz,tick_true hq]; omega
  rw [tick_false hz]
  omega

theorem Keeps.curve (h : Keeps D S X U)
    (hm : ∀ e∈E, e.a∈S ∧ e.b∈S ∧ e.c∈S ∧ e.d∈S)
    (bound : CurveBound S X E D) : CurveBound S U E D := by
  intro n hn hd c nz
  let T := S.filter (fun i => decide (poly101 n c (U i)=0))
  have hp : ¬Full (plane n).cols (ver U n) T := by
    intro full
    obtain ⟨j,hj,hne⟩ := nz
    apply hne
    exact full c (fun i hi => of_decide_eq_true ((List.mem_filter.mp hi).2)) j hj
  have ht : ¬Full (plane n).cols (ver X n) T :=
    fun h₀ => hp (h n hd T List.filter_sublist h₀)
  obtain ⟨f,hf,hz⟩ := nonfull ht
  apply Nat.le_trans _ (bound n hn hd f hf)
  apply double_mono hm
  intro a ha h₀
  exact hz _ (List.mem_filter.mpr ⟨ha,decide_eq_true h₀⟩)


variable {v : ω → Place F}

theorem protect_many [IsCharP F 0] (d : Divisors v) (D : Nat) (S : List V) (s : List I)
    (π : XYZ → I → F) (U : V → I → F) (T : List (Test V)) (slots : List (XYZ × I)) :
    ∃ π' : XYZ → I → F, (∀ p ∈ slots, sizeH d (π' p.1 p.2)=0) ∧
      Keeps D S (Project s π U) (Project s π' U) ∧
      ∀ t ∈ T, test (Project s π U) t ≠ 0 → test (Project s π' U) t ≠ 0 := by
  induction slots with
  | nil => exact ⟨π,by simp,Keeps.refl _ _ _,fun _ _ h => h⟩
  | cons p slots ih =>
    obtain ⟨φ,hφ,hk,hp⟩ := ih
    obtain ⟨n,hn⟩ := test_avoid s φ U p.1 p.2 T
    let B := fun x => Project s (put φ p.1 p.2 x) U
    obtain ⟨m,hm⟩ := stable_keepers (B:=B) S D (φ p.1 p.2)
      (fun i j => Poly.pencil (projected_pencil s φ U p.1 p.2 i j))
    have h₁ := hm (n+m) (by omega)
    unfold B at h₁
    rw [put_old] at h₁
    refine ⟨put φ p.1 p.2 (cn F (n+m)),?_,hk.trans h₁,
      fun t ht h => hn (n+m) (by omega) t ht (hp t ht h)⟩
    intro q hq
    by_cases he : q=p
    · subst q
      simp [put,cn_size]
    · have hne : ¬(q.1=p.1 ∧ q.2=p.2) := fun h => he (Prod.ext h.1 h.2)
      simp only [put,if_neg hne]
      exact hφ q ((List.mem_cons.mp hq).resolve_left he)

theorem protected_projection [IsCharP F 0] (d : Divisors v) (D : Nat) (S : List V) (s : List I)
    (π : XYZ → I → F) (U : V → I → F) :
    ∃ π' : XYZ → I → F, (∀ j, ∀ k ∈ s, sizeH d (π' j k)=0) ∧
       Keeps D S (Project s π U) (Project s π' U) ∧
       Preserves S (Project s π U) (Project s π' U) := by
  obtain ⟨φ,hφ,hk,ht⟩ := protect_many d D S s π U (allTests S) (coordList.flatMap fun j =>
    s.map (fun k => (j,k)))
  refine ⟨φ,?_,hk,⟨?_,?_,?_⟩⟩
  · intro j k hk
    exact hφ (j,k) (List.mem_flatMap.mpr ⟨j,coord_mem j,List.mem_map.mpr ⟨k,hk,rfl⟩⟩)
  · intro a ha j
    exact ht (.one a j) (List.mem_flatMap.mpr ⟨a,ha,
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j,coord_mem j,rfl⟩))⟩)
  · intro a ha b hb j k
    exact ht (.two a b j k) (List.mem_flatMap.mpr ⟨a,ha,List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨b,hb,List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
        ⟨j,coord_mem j,List.mem_map.mpr ⟨k,coord_mem k,rfl⟩⟩))⟩))⟩)
  · intro a ha b hb c hc
    exact ht (.three a b c) (List.mem_flatMap.mpr ⟨a,ha,List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨b,hb,List.mem_append.mpr (Or.inr (List.mem_map.mpr
        ⟨c,hc,rfl⟩))⟩))⟩)

end
end CapProtect101
#print axioms CapProtect101.Keeps.copy
#print axioms CapProtect101.Keeps.scale
#print axioms CapProtect101.stable_keepers
#print axioms CapProtect101.Keeps.curve
#print axioms CapProtect101.protected_projection
