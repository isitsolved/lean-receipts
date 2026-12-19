import CapReinsert101

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 2200000
variable {F α ι ω : Type} [Field F]
  {v : ω → Place F} {V : List α} {a b c j i : α} {X : α → XYZ → F} {L H : Nat}

def orient3 (A B C : XYZ → F) :=
  A 0*wedge B C 1 2 - A 1*wedge B C 0 2 + A 2*wedge B C 0 1

theorem orient3_at (w : Place F) (A B C : XYZ → F) {x y z : Int}
    (ha : ∀ t, At w (A t) x) (hb : ∀ t, At w (B t) y) (hc : ∀ t, At w (C t) z) :
    At w (orient3 A B C) (x+(y+z)) := by
  have hw (p q : XYZ) : At w (wedge B C p q) (y+z) :=
    ((hb p).mul (hc q)).sub ((hb q).mul (hc p))
  exact (((ha 0).mul (hw 1 2)).sub ((ha 1).mul (hw 0 2))).add ((ha 2).mul (hw 0 1))

def meet (A B C D : XYZ → F) (t : XYZ) :=
  B t*orient3 A C D - A t*orient3 B C D

theorem meet_at (w : Place F) (A B C D : XYZ → F) {a b c d : Int}
    (ha : ∀ t, At w (A t) a) (hb : ∀ t, At w (B t) b)
    (hc : ∀ t, At w (C t) c) (hd : ∀ t, At w (D t) d) (t : XYZ) :
    At w (meet A B C D t) (a+b+(c+d)) := by
  exact (((hb t).mul (orient3_at w A C D ha hc hd)).lower (by omega)).sub
    (((ha t).mul (orient3_at w B C D hb hc hd)).lower (by omega))

theorem meet_eq (A B C D X : XYZ → F)
    (h₁ : ∃ r s, s ≠ 0 ∧ ∀ t, X t = r*A t + s*B t)
    (h₂ : ∃ r s, ∀ t, X t = r*C t + s*D t)
    (hn : orient3 A C D ≠ 0) : ∃ k : F, k ≠ 0 ∧ ∀ t, meet A B C D t = k * X t := by
  obtain ⟨r,s,hs,h₁⟩ := h₁
  obtain ⟨u,w,h₂⟩ := h₂
  have hz : orient3 X C D = 0 := by
    unfold orient3 wedge
    rw [h₂,h₂,h₂]
    grind
  have he : r*orient3 A C D + s*orient3 B C D=0 := by
    conv => rhs; rw [←hz]
    unfold orient3
    rw [h₁,h₁,h₁]
    grind
  let k := orient3 A C D / s
  have hk : k*s=orient3 A C D := by unfold k; grind
  refine ⟨k,by grind,?_⟩
  intro t
  have hm : k*r + orient3 B C D = 0 := by
    have hz' : (k*r + orient3 B C D)*s=0 := by grind
    grind
  unfold meet
  rw [h₁]
  grind

theorem scaled_min (w : Place F) (k : F) (hk : k ≠ 0) (Y : XYZ → F)
    (t : Int) (hy : ∀ j, At w (k * Y j) t)
    {j : XYZ} (hn : Y j ≠ 0) : t ≤ w.ord k + w.ord (Y j) := by
  have ht := (hy j).resolve_left (by grind)
  rw [w.prod _ _ hk hn] at ht
  exact ht

theorem height_from_meet (d : Divisors v) (u : DistinctPoints V X)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hj : j ∈ V) (hi : i ∈ V)
    (h₁ : ∃ r s, s ≠ 0 ∧ ∀ t, X i t = r*X a t + s*X b t)
    (h₂ : ∃ r s, ∀ t, X i t = r*X c t + s*X j t)
    (hn : orient3 (X a) (X c) (X j) ≠ 0) :
    pointHeight d V X i ≤ pointHeight d V X a + pointHeight d V X b +
                          (pointHeight d V X c + pointHeight d V X j) := by
  obtain ⟨k,hk,hrel⟩ := meet_eq _ _ _ _ _ h₁ h₂ hn
  let f := fun y w => floorOrd X v w y
  have hf (w : ω) : f a w + f b w + (f c w + f j w) ≤ (v w).ord k + f i w := by
    obtain ⟨t,ht,he⟩ := (coordinate_min u hi v w).1
    change _ ≤ _ + floorOrd X v w i
    rw [←he]
    apply scaled_min (v w) k hk (X i) _ _ ht
    intro p
    rw [←hrel]
    exact meet_at (v w) _ _ _ _ (coordinate_min u ha v w).2
      (coordinate_min u hb v w).2 (coordinate_min u hc v w).2 (coordinate_min u hj v w).2 p
  let P := chosen d V X
  have hcs := chosen_support d V X
  have hreg : (regularAway P v).ok k := by
    intro w hw
    have h := hf w
    unfold f at h
    rw [outside_floor hcs u ha hw,outside_floor hcs u hb hw,outside_floor hcs u hc hw,
      outside_floor hcs u hj hw,outside_floor hcs u hi hw] at h
    exact Or.inr (by omega)
  have hu := regular_bound d hcs.1 hreg hk
  have ht := zsum_mono (s:=P) (fun w _ => hf w)
  simp only [zsum_add] at ht
  unfold pointHeight
  unfold f P at ht
  omega


theorem height_entries (d : Divisors v) (u : DistinctPoints V X)
    (hi : i ∈ V) (h : ∀ t, sizeH d (X i t) ≤ L) : pointHeight d V X i ≤ 3*L := by
  let P := chosen d V X
  let f := fun (w : ω) (t : XYZ) => debt (v w) (X i t)
  have h₁ : mass P (fun w => mass coordList (f w)) ≤ 3*L := by
    rw [mass_comm]
    have hl : coordList.length=3 := rfl
    rw [←hl,←mass_const]
    apply mass_mono
    intro t _
    exact Nat.le_trans (debt_le d (chosen_support d V X).1 _) (h t)
  have h₂ : zsum P (fun w => 0) ≤
      zsum P (fun w => floorOrd X v w i + (mass coordList (f w):Int)) := by
    apply zsum_mono
    intro w _
    obtain ⟨j,hj,he⟩ := (coordinate_min u hi v w).1
    have hm := mass_elem (coord_mem j) (f w)
    have h' : -(f w j:Int) ≤ floorOrd X v w i := by
      rw [←he]; exact (debt_at _ _).resolve_left hj
    omega
  rw [zsum_zero,zsum_add,←mass_cast] at h₂
  change (-(zsum P (fun w => floorOrd X v w i))).toNat ≤ _
  omega

variable {U : α → ι → F} {s : List ι} {π : XYZ → ι → F} {S : List α}

theorem linear_entry (d : Divisors v) {u : ι → F}
    (hp : ∀ j, ∀ k ∈ s, sizeH d (π j k)=0)
    (hu : ∀ k ∈ s, sizeH d (u k) ≤ L) (j : XYZ) :
    sizeH d (projectRows s π u j) ≤ s.length * L := by
  rw [←mass_const]
  apply Nat.le_trans (sizeH_sum d s _)
  apply mass_mono
  intro k hk
  exact Nat.le_trans (sizeH_mul d _ _) (by rw [hp j k hk,Nat.zero_add]; exact hu k hk)

/-- Each omitted point is the intersection of two distinct witnessed
survivor lines. No arithmetic bound on the omitted rows is assumed. -/
def Reinserts (V S : List α) (X : α → XYZ → F) :=
  ∀ i ∈ V, i ∉ S → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ j ∈ S,
    (∃ r s, s ≠ 0 ∧ ∀ t, X i t = r*X a t + s*X b t) ∧
    (∃ r s, ∀ t, X i t = r*X c t + s*X j t) ∧ orient3 (X a) (X c) (X j) ≠ 0

theorem homogeneous_reinsert (d : Divisors v) (u : DistinctPoints V X)
    (hs : ∀ i ∈ S, i ∈ V) (restore : Reinserts V S X)
    (proj : ∀ i ∈ S, ∀ j, X i j=projectRows s π (U i) j)
    (hp : ∀ j, ∀ k ∈ s, sizeH d (π j k)=0)
    (hu : ∀ i ∈ S, ∀ k ∈ s, sizeH d (U i k) ≤ L) :
    ∀ i ∈ V, pointHeight d V X i ≤ 12 * (s.length * L) := by
  have h₁ : ∀ i ∈ S, pointHeight d V X i ≤ 3 * (s.length * L) := by
    intro i hi
    apply height_entries d u (hs i hi)
    intro j
    rw [proj i hi j]
    exact linear_entry d hp (hu i hi) j
  intro i hi
  by_cases hm : i ∈ S
  · have := h₁ i hm; omega
  obtain ⟨a,ha,b,hb,c,hc,j,hj,h',h'',hn⟩ := restore i hi hm
  apply Nat.le_trans (height_from_meet d u (hs a ha) (hs b hb) (hs c hc) (hs j hj)
    hi h' h'' hn)
  have := h₁ a ha; have := h₁ b hb; have := h₁ c hc; have := h₁ j hj
  omega


def Project (s : List ι) (π : XYZ → ι → F) (U : α → ι → F) := fun i => projectRows s π (U i)

def put (π : XYZ → ι → F) (j : XYZ) (k : ι) (z : F) :=
  fun t i => if t=j ∧ i=k then z else π t i

omit [Field F] in
theorem put_old (π : XYZ → ι → F) (j : XYZ) (k : ι) : put π j k (π j k) = π := by
  funext t i
  by_cases h : t=j ∧ i=k
  · simp [put,h.1,h.2]
  · simp [put,h]

def Pencil (f : F → F) := ∀ x, f x = f 0 + x*(f 1 - f 0)

theorem pencil_const (x : F) : Pencil (fun _ : F => x) := by
  intro y
  grind

theorem projected_pencil (s : List ι) (π : XYZ → ι → F) (U : α → ι → F)
    (j : XYZ) (k : ι) (a : α) (t : XYZ) :
    Pencil (fun x => Project s (put π j k x) U a t) := by
  intro x
  unfold Project projectRows
  rw [←fs_sub,←fs_mul,←fs_add]
  apply fs_congr
  intro i _
  by_cases h : t=j ∧ i=k
  · simp only [put,if_pos h]; grind
  · simp only [put,if_neg h]; grind

theorem projected_off (s : List ι) (π : XYZ → ι → F) (U : α → ι → F)
    {j t : XYZ} (ht : t ≠ j) (k : ι) (a : α) (x : F) :
    Project s (put π j k x) U a t=Project s π U a t := by
  unfold Project projectRows
  simp [put,ht]

inductive Test (α : Type) where
  | one (a : α) (j : XYZ)
  | two (a b : α) (j k : XYZ)
  | three (a b c : α)

def test (X : α → XYZ → F) : Test α → F
  | .one a j => X a j
  | .two a b j k => wedge (X a) (X b) j k
  | .three a b c => orient3 (X a) (X b) (X c)

theorem test_pencil (s : List ι) (π : XYZ → ι → F) (U : α → ι → F)
    (j : XYZ) (k : ι) (t : Test α) :
    Pencil (fun x => test (Project s (put π j k x) U) t) := by
  have hp (a : α) (x : F) := projected_pencil s π U j k a j x
  simp only at hp
  have ho {i : XYZ} (h : i ≠ j) (a : α) (x : F) := projected_off s π U h k a x
  cases t with
  | one a t => exact projected_pencil s π U j k a t
  | two a b i l =>
    intro x
    simp only [test,wedge]
    by_cases hi : i = j <;> by_cases hl : l = j
    · subst i l; grind
    · subst i; simp only [ho hl]; rw [hp a x,hp b x]; grind
    · subst l; simp only [ho hi]; rw [hp b x,hp a x]; grind
    · simp only [ho hi,ho hl]; grind
  | three a b c =>
    intro x
    simp only [test,orient3,wedge]
    have hm := coord_mem j
    simp only [coordList,List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl|rfl|rfl
    · simp only [ho (show (1:XYZ) ≠ 0 by decide),ho (show (2:XYZ) ≠ 0 by decide)]
      rw [hp a x,hp b x,hp c x]; grind
    · simp only [ho (show (0:XYZ) ≠ 1 by decide),ho (show (2:XYZ) ≠ 1 by decide)]
      rw [hp a x,hp b x,hp c x]; grind
    · simp only [ho (show (0:XYZ) ≠ 2 by decide),ho (show (1:XYZ) ≠ 2 by decide)]
      rw [hp a x,hp b x,hp c x]; grind

def cn (F : Type) [Field F] (n : Nat) : F := OfNat.ofNat n

theorem cn_size (d : Divisors v) (n : Nat) : sizeH d (cn F n) = 0 := by
  induction n with
  | zero => exact sizeH_zero d
  | succ n ih =>
    have he : cn F (n+1)=cn F n+1 := Semiring.ofNat_add n 1
    rw [he]
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (sizeH_add d _ _) (by simp [ih]))

theorem pencil_avoid [IsCharP F 0] {f : F → F} (hp : Pencil f) {u : F} (hu : f u ≠ 0) :
    ∃ N : Nat, ∀ n ≥ N, f (cn F n) ≠ 0 := by
  by_cases h : ∃ n, f (cn F n) = 0
  · obtain ⟨m,hm⟩ := h
    refine ⟨m+1,?_⟩
    intro n hn h'
    have hn' : cn F n ≠ cn F m := by
      intro he
      rw [cn,cn,IsCharP.ofNat_ext_iff 0] at he
      simp at he
      omega
    rw [hp u] at hu
    rw [hp (cn F m)] at hm
    rw [hp (cn F n)] at h'
    have hz : (cn F n-cn F m)*(f 1-f 0)=0 := by grind
    grind
  · exact ⟨0,fun n _ h' => h ⟨n,h'⟩⟩


theorem test_avoid [IsCharP F 0] (s : List ι) (π : XYZ → ι → F)
    (U : α → ι → F) (j : XYZ) (k : ι) (T : List (Test α)) :
    ∃ N : Nat, ∀ n ≥ N, ∀ t ∈ T, test (Project s π U) t ≠ 0 →
        test (Project s (put π j k (cn F n)) U) t ≠ 0 := by
  induction T with
  | nil => exact ⟨0,by simp⟩
  | cons t T ih =>
    obtain ⟨m,hm⟩ := ih
    by_cases h : test (Project s π U) t ≠ 0
    · obtain ⟨l,hl⟩ := pencil_avoid (test_pencil s π U j k t) (u:=π j k)
        (by rw [put_old]; exact h)
      refine ⟨l+m,?_⟩
      intro n hn t' ht h'
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hl n (by omega)
      · exact hm n (by omega) t' ht h'
    · refine ⟨m,?_⟩
      intro n hn t' ht h'
      rcases List.mem_cons.mp ht with rfl|ht
      · contradiction
      · exact hm n hn t' ht h'

theorem avoid_many [IsCharP F 0] (d : Divisors v) (s : List ι)
    (π : XYZ → ι → F) (U : α → ι → F) (T : List (Test α)) (slots : List (XYZ × ι)) :
    ∃ π' : XYZ → ι → F, (∀ p ∈ slots, sizeH d (π' p.1 p.2)=0) ∧
      ∀ t ∈ T, test (Project s π U) t ≠ 0 → test (Project s π' U) t ≠ 0 := by
  induction slots with
  | nil => exact ⟨π,by simp⟩
  | cons p slots ih =>
    obtain ⟨φ,hφ,hp⟩ := ih
    obtain ⟨n,hn⟩ := test_avoid s φ U p.1 p.2 T
    refine ⟨put φ p.1 p.2 (cn F n),?_,fun t ht h => hn n (Nat.le_refl n) t ht (hp t ht h)⟩
    intro q hq
    by_cases he : q=p
    · subst q
      simp [put,cn_size]
    · have hne : ¬(q.1=p.1 ∧ q.2=p.2) := fun h => he (Prod.ext h.1 h.2)
      simp only [put,if_neg hne]
      exact hφ q ((List.mem_cons.mp hq).resolve_left he)

def allTests (V : List α) : List (Test α) :=
  V.flatMap fun a => coordList.map (Test.one a) ++ V.flatMap fun b =>
    (coordList.flatMap fun j => coordList.map (Test.two a b j)) ++ V.map (Test.three a b)

structure Preserves (V : List α) (X Y : α → XYZ → F) : Prop where
  one : ∀ a ∈ V, ∀ j, X a j ≠ 0 → Y a j ≠ 0
  two : ∀ a ∈ V, ∀ b ∈ V, ∀ j k, wedge (X a) (X b) j k ≠ 0 → wedge (Y a) (Y b) j k ≠ 0
  three : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V,
       orient3 (X a) (X b) (X c) ≠ 0 → orient3 (Y a) (Y b) (Y c) ≠ 0

theorem Preserves.distinct {Y : α → XYZ → F} (h : Preserves V X Y) (u : DistinctPoints V X) :
    DistinctPoints V Y := by
  refine ⟨?_,?_⟩
  · intro a ha
    obtain ⟨j,hj⟩ := u.nz a ha
    exact ⟨j,h.one a ha j hj⟩
  · intro a ha b hb hn
    obtain ⟨j,k,hjk⟩ := u.distinct a ha b hb hn
    exact ⟨j,k,h.two a ha b hb j k hjk⟩

theorem Preserves.trans {Y Z : α → XYZ → F} (h : Preserves V X Y) (g : Preserves V Y Z) :
    Preserves V X Z :=
  ⟨fun a ha j hj => g.one a ha j (h.one a ha j hj),
   fun a ha b hb j k hjk => g.two a ha b hb j k (h.two a ha b hb j k hjk),
   fun a ha b hb c hc ht => g.three a ha b hb c hc (h.three a ha b hb c hc ht)⟩

theorem constant_projection [IsCharP F 0] (d : Divisors v) (V : List α) (s : List ι)
    (π : XYZ → ι → F) (U : α → ι → F) :
    ∃ π' : XYZ → ι → F, (∀ j, ∀ k ∈ s, sizeH d (π' j k)=0) ∧
       Preserves V (Project s π U) (Project s π' U) := by
  obtain ⟨φ,hφ,ht⟩ := avoid_many d s π U (allTests V) (coordList.flatMap fun j =>
    s.map (fun k => (j,k)))
  refine ⟨φ,?_,⟨?_,?_,?_⟩⟩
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


variable {E : List (Quad α)} {σ : α → F}

def Solution (X : α → XYZ → F) (E : List (Quad α)) (σ f : α → F) :=
  ∀ e ∈ E, ∀ a b c, inner e a c → inner e b c →
    ∀ r t : F, (∀ j, X b j = r * X a j + t * X c j) →
      σ b * f b = r * (σ a * f a) + t * (σ c * f c)

theorem project_solution (h : ∀ k ∈ s, Solution X E σ (fun i => U i k))
    (π : XYZ → ι → F) (j : XYZ) : Solution X E σ (fun i => Project s π U i j) := by
  intro e he a b c hac hbc r t hr
  unfold Project projectRows
  rw [←fs_mul,←fs_mul,←fs_mul,←fs_mul,←fs_mul,←fs_add]
  apply fs_congr
  intro k hk
  have hh := h k hk e he a b c hac hbc r t hr
  simp only at hh
  grind

/-- A vertex lost by pruning has two old marks through survivors, not
necessarily retained marks. The two displayed lines really are distinct. -/
def Backed (V S : List α) (E : List (Quad α)) (X : α → XYZ → F) :=
  ∀ i ∈ V, i ∉ S → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ j ∈ S,
    (∃ e ∈ E, inner e a b ∧ inner e i b ∧ ∃ r t,
      t ≠ 0 ∧ ∀ k, X i k = r*X a k + t*X b k) ∧
    (∃ e ∈ E, inner e c j ∧ inner e i j ∧ ∃ r t,
      ∀ k, X i k = r*X c k + t*X j k) ∧ orient3 (X a) (X c) (X j) ≠ 0

theorem backed_reinsert {Y : α → XYZ → F} (hs : ∀ i ∈ S, i ∈ V)
    (h : Backed V S E X) (p : Preserves V X Y)
    (hn : ∀ i ∈ V, σ i ≠ 0) (hu : ∀ j, Solution X E σ (fun i => Y i j)) :
    Reinserts V S Y := by
  intro i hi hm
  obtain ⟨a,ha,b,hb,c,hc,j,hj,⟨e,he,hab,hib,r,t,ht,h₁⟩,
    ⟨f,hf,hcj,hij,u,w,h₂⟩,hne⟩ := h i hi hm
  have hni := hn i hi
  have hnb := hn b (hs b hb)
  refine ⟨a,ha,b,hb,c,hc,j,hj,⟨r*σ a/σ i,t*σ b/σ i,by grind,?_⟩,
    ⟨u*σ c/σ i,w*σ j/σ i,?_⟩,p.three _ (hs _ ha) _ (hs _ hc) _ (hs _ hj) hne⟩
  · intro k
    have hh := hu k e he a i b hab hib r t h₁
    simp only at hh
    grind
  · intro k
    have hh := hu k f hf c i j hcj hij u w h₂
    simp only at hh
    grind

theorem preserves_scaled {Y : α → XYZ → F} (h : ∀ i ∈ V, ∀ j, X i j = σ i * Y i j) :
    Preserves V X Y := by
  constructor
  · intro a ha j hj h'
    rw [h a ha j,h'] at hj
    grind
  · intro a ha b hb j k hjk h'
    have he : wedge (X a) (X b) j k = σ a * σ b * wedge (Y a) (Y b) j k := by
      unfold wedge
      rw [h a ha j,h b hb k,h a ha k,h b hb j]
      grind
    rw [he,h'] at hjk
    grind
  · intro a ha b hb c hc ht h'
    have he : orient3 (X a) (X b) (X c) =
        σ a * σ b * σ c * orient3 (Y a) (Y b) (Y c) := by
      unfold orient3 wedge
      simp only [h a ha,h b hb,h c hc]
      grind
    rw [he,h'] at ht
    grind

/-- Minimality in the gauge class, requiring only old nonvanishing
coordinate/point/triple minors. This is for the direct characteristic-zero
incidence input, not the alternate high-degree rank transfer. -/
def Minimal (d : Divisors v) (V : List α) (E : List (Quad α))
    (X : α → XYZ → F) (H : Nat) :=
  ∀ (Y : α → XYZ → F) (σ : α → F), (∀ i ∈ V, σ i ≠ 0) →
    Preserves V X Y → (∀ j, Solution X E σ (fun i => Y i j)) →
    ∀ L, (∀ i ∈ V, pointHeight d V Y i ≤ L) → H ≤ L

theorem minimal_reinsert [IsCharP F 0] (d : Divisors v) (u : DistinctPoints V X)
    (minimal : Minimal d V E X H) (hs : ∀ i ∈ S, i ∈ V)
    (restore : Backed V S E X) (hn : ∀ i ∈ V, σ i ≠ 0)
    (basis : ∀ k ∈ s, Solution X E σ (fun i => U i k))
    (span : ∀ i ∈ V, ∀ j, X i j = σ i * Project s π U i j)
    (low : ∀ i ∈ S, ∀ k ∈ s, sizeH d (U i k) ≤ L) :
    H ≤ 12 * (s.length * L) := by
  obtain ⟨φ,hφ,hp⟩ := constant_projection d V s π U
  have h := (preserves_scaled span).trans hp
  have sol := project_solution basis φ
  have re := backed_reinsert hs restore h hn sol
  exact minimal _ σ hn h sol _ (homogeneous_reinsert d (h.distinct u) hs re
    (π:=φ) (U:=U) (fun _ _ _ => rfl) hφ low)


structure Refines (V : List α) (E : List (Quad α)) (X Y : α → XYZ → F) : Prop where
  tests : Preserves V X Y
  scale : ∃ σ : α → F, (∀ i ∈ V, σ i ≠ 0) ∧ ∀ j, Solution X E σ (fun i => Y i j)

variable {Y Z : α → XYZ → F} {f τ : α → F}

theorem Refines.refl (V : List α) (E : List (Quad α)) (X : α → XYZ → F) : Refines V E X X := by
  refine ⟨⟨fun _ _ _ => id,fun _ _ _ _ _ _ => id,fun _ _ _ _ _ _ => id⟩,
     ⟨fun _ => 1,fun _ _ => by grind,?_⟩⟩
  intro j e _ a b c _ _ r t h
  have := h j
  grind

theorem solution_relation {e : Quad α} (sol : ∀ j, Solution X E σ (fun i => Y i j))
    (he : e ∈ E) (hac : inner e a c) (hbc : inner e b c)
    (hnb : σ b ≠ 0) {r t : F} (h : ∀ j, X b j=r*X a j+t*X c j) :
    ∀ j, Y b j=(r*σ a/σ b)*Y a j+(t*σ c/σ b)*Y c j := by
  intro j
  have hh := sol j e he a b c hac hbc r t h
  simp only at hh
  grind

theorem solution_trans (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    (hn : ∀ i ∈ V, σ i ≠ 0) (h : ∀ j, Solution X E σ (fun i => Y i j))
    (g : Solution Y E τ f) : Solution X E (fun i => σ i * τ i) f := by
  intro e he a b c hac hbc r t ht
  have hnb := hn b (inner_data (hp e he) (hv e he) hbc).1
  have heq := solution_relation h he hac hbc hnb ht
  have hsol := g e he a b c hac hbc _ _ heq
  grind

theorem Refines.trans (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    (h : Refines V E X Y) (g : Refines V E Y Z) : Refines V E X Z := by
  obtain ⟨σ,hn,hs⟩ := h.scale
  obtain ⟨τ,hn',hs'⟩ := g.scale
  refine ⟨h.tests.trans g.tests,⟨_,?_,fun j => solution_trans hp hv hn hs (hs' j)⟩⟩
  intro i hi
  have := hn i hi; have := hn' i hi
  grind

theorem leastNat101 {p : Nat → Prop} (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hh : ∃ m, m<n ∧ p m
    · obtain ⟨m,hm,h'⟩ := hh
      exact ih m hm h'
    · refine ⟨n,hn,?_⟩
      intro m hm
      exact Nat.le_of_not_gt fun hlt => hh ⟨m,hlt,hm⟩

theorem minimal_exists (d : Divisors v) (X : α → XYZ → F)
    (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V) :
    ∃ Y H, Refines V E X Y ∧ (∀ i ∈ V, pointHeight d V Y i ≤ H) ∧ Minimal d V E Y H := by
  let p := fun H => ∃ Y, Refines V E X Y ∧ (∀ i ∈ V, pointHeight d V Y i ≤ H)
  have hex : ∃ n, p n :=
    ⟨mass V (pointHeight d V X),X,Refines.refl V E X,fun _ hi => mass_elem hi _⟩
  obtain ⟨H,⟨Y,hy,hh⟩,hm⟩ := leastNat101 hex
  refine ⟨Y,H,hy,hh,?_⟩
  intro Z τ ht hpres hsol L hl
  exact hm L ⟨Z,Refines.trans hp hv hy ⟨hpres,τ,ht,hsol⟩,hl⟩

theorem solution_walk (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    (hn : ∀ i ∈ V, σ i ≠ 0) (h : ∀ j, Solution X E σ (fun i => Y i j))
    {z : F} {t : List (Quad α)} {G : List (Quad α)}
    (sub : ∀ e ∈ G, e ∈ E) (walk : Walk X G a b z t) :
    ∃ z', Walk Y G a b z' t ∧ z' * σ b = z * σ a := by
  induction walk with
  | nil a => exact ⟨1,.nil a,rfl⟩
  | @cons a b c y r s z e t he hac hbc rel _ ih =>
    have hnb := hn b (inner_data (hp e (sub e he)) (hv e (sub e he)) hbc).1
    have h' := solution_relation h (sub e he) hac hbc hnb rel
    obtain ⟨z',hw,hh⟩ := ih
    refine ⟨_,.cons he hac hbc h' hw,?_⟩
    grind

theorem Refines.cycles (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    (h : Refines V E X Y) {z : F} {t : List (Quad α)} {G : List (Quad α)}
    (sub : ∀ e ∈ G, e ∈ E) (walk : Walk X G a a z t) : Walk Y G a a z t := by
  obtain ⟨σ,hn,hs⟩ := h.scale
  obtain ⟨z',hw,hh⟩ := solution_walk hp hv hn hs sub walk
  by_cases ha : a ∈ V
  · have := hn _ ha
    have heq : z' = z := by grind
    rwa [←heq]
  · cases walk with
    | nil => exact .nil _
    | @cons a b c y r s z e _ he hac _ _ _ =>
      exact False.elim (ha (inner_data (hp e (sub e he)) (hv e (sub e he)) hac).1)


end
end CapVal101
#print axioms CapVal101.height_from_meet
#print axioms CapVal101.homogeneous_reinsert
#print axioms CapVal101.constant_projection
#print axioms CapVal101.minimal_reinsert
#print axioms CapVal101.minimal_exists
#print axioms CapVal101.Refines.cycles
