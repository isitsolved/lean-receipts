import CapCircuit101

namespace CapDetector101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101 CapWord101
  CapGermAlg101 CapChart101 CapDefects101 CapRoutes101 CapReturn101
  CapVal101 CapQuad101 CapViewAD101 CapChosen101 CapCircuit101 CapProtect101 Classical

variable {ν : Code} {a b c p : Ref} {L M : Ref → Prop} {q d D h m : ℕ}
  {V I : Type} {F : Series V I ℝ} {w : Word} {t : List Ref}
  {S : List (CapAD101.Quad Ref)} {s r : Site}

def Deletes {tests : ℕ → Tests I} (T : Model F tests ν L M) :=
  ∀ N J : ℕ, 0<N → 0<J → ∃ n₀ : ℕ, ∀ (W : List Ref) (R : List (CapAD101.Quad Ref)),
    n₀≤W.length → FrameGraph W R (positions T) → W.length^2≤N*R.length →
    (∀ P : ℕ, ∃ Y : Ref → XYZ → ℝ, FrameGraph W R Y ∧
      ThinLines W Y ∧ Keeps P W Y (positions T)) →
    ∃ A : List (CapAD101.Quad Ref), A.Sublist R ∧ J*(R.length-A.length)≤R.length ∧ Quiet T A

def Cuts (K : IntermediateField ℚ G) :=
  ∀ N J : ℕ, 0<N → 0<J → ∃ n₀ : ℕ, ∀ (W : List Ref) (R : List (CapAD101.Quad Ref))
    (X : Ref → XYZ → K),
    n₀≤W.length → FrameGraph W R X → W.length^2≤N*R.length →
    (∀ P : ℕ, ∃ Y : Ref → XYZ → ℝ, FrameGraph W R Y ∧
      ThinLines W Y ∧ Keeps P W Y X) →
    ∃ A : List (CapAD101.Quad Ref), A.Sublist R ∧ J*(R.length-A.length)≤R.length ∧
      ∀ {a : Ref} {z : K} {t}, Walk X A a a z t → IsAlgebraic ℚ z

theorem deletes {tests : ℕ → Tests I} (T : Model F tests ν L M) (hc : Cuts T.K) :
    Deletes T := by
  intro N J hn hj
  obtain ⟨n₀,h⟩ := hc N J hn hj
  exact ⟨n₀,fun W R => h W R (positions T)⟩

abbrev Global (F : Series V I ℝ) (ν : Code) (q : ℕ) :=
  Model F (scan F) ν (Lines q ν) (Marks q ν)

abbrev zone (q : ℕ) (ν : Code) (d D : ℕ) := B ν (Lines q ν) d D
abbrev edges (q : ℕ) (ν : Code) (d D : ℕ) := quads ν (Lines q ν) (Marks q ν) d D

theorem move_inj (p : Ref) : Function.Injective (fun s => moveRef s p) := by
  intro s r he
  have h₁ := congrArg (fun x : Ref => x.1.1) he
  have h₂ := congrArg (fun x : Ref => x.1.2) he
  simp only [moveRef,plus] at h₁ h₂
  exact Prod.ext (by omega) (by omega)

theorem radius (t : List Ref) : ∃ m : ℕ,∀ p∈t,p.1∈square zero m := by
  induction t with
  | nil => exact ⟨0,by simp⟩
  | cons a t ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨a.1.1.natAbs + a.1.2.natAbs + m,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · rw [mem_square];dsimp only [zero];omega
    have hh := h p hp
    rw [mem_square] at hh ⊢
    omega

theorem sits (C : Core ν L M h) (hd : 1024≤d) (hm : m+2≤D)
    (hs : s∈square zero D) (hp : p.1∈square zero m) (hx : M (moveRef s p)) :
    E ν (moveRef s p) ∈ quads ν L M d D := by
  refine List.mem_map.mpr ⟨_,Finset.mem_toList.mpr
    (CapRobust101.inside_square (r:=(s,0)) C hx hm ?_ ?_),rfl⟩
  · have hl : D ≤ 12*d*D := Nat.le_mul_of_pos_left _ (by omega)
    rw [mem_square] at hs ⊢
    dsimp only
    omega
  rw [mem_square] at hp ⊢
  dsimp only [zero,moveRef,plus] at hp ⊢
  omega

theorem blank {tests : ℕ → Tests I} (T : Model F tests ν L M) : Quiet T [] := by
  intro x z t ht
  cases ht with
  | nil => exact isAlgebraic_one
  | cons he => exact False.elim (List.not_mem_nil he)

theorem centers_le (H : Snapshot F (scan F) ν d q) (T : Global F ν q)
    (hm : m+2≤D) (ht : ∀ p∈t,p.1∈square zero m)
    (hs : S.Sublist (edges q ν d D)) (hq : Quiet T S) :
    (centers (Bad q (w,t)) ν D).card ≤ t.length*((edges q ν d D).length-S.length) := by
  let X := centers (Bad q (w,t)) ν D
  let Y := (edges q ν d D).toFinset \ S.toFinset
  have C := core H
  have find (s : Site) (hs : s∈X) :
      ∃ p∈t, E ν (moveRef s p)∈Y ∧ hasMark ν (moveRef s p) := by
    obtain ⟨ha,hb⟩ := centers_mem.mp hs
    have hh := bad_move H.limit s hb
    obtain ⟨r,hr,he⟩ := deletion_hits T C (fun _ h => h) hq hh
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,hx⟩ := hh.1
    have hz := marked hx _ hr
    exact ⟨p,hp,Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (sits C H.d_large hm ha (ht _ hp) hz),
        fun he' => he (List.mem_toFinset.mp he')⟩,hz.1⟩
  have bound : X.card ≤ (t.toFinset ×ˢ Y).card := by
    let f : X → (t.toFinset ×ˢ Y) := fun s =>
      ⟨((find s.1 s.2).choose,E ν (moveRef s.1 (find s.1 s.2).choose)),
        Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (find s.1 s.2).choose_spec.1,
        (find s.1 s.2).choose_spec.2.1⟩⟩
    apply Finset.card_le_card_of_injective (f:=f)
    intro a b he
    have hp : (find a.1 a.2).choose=(find b.1 b.2).choose :=
      congrArg (fun z => z.val.1) he
    have hh : E ν (moveRef a.1 (find a.1 a.2).choose)=E ν (moveRef b.1 (find b.1 b.2).choose) :=
      congrArg (fun z => z.val.2) he
    rw [hp] at hh
    have ha := (find a.1 a.2).choose_spec.2.2
    rw [hp] at ha
    exact Subtype.ext (move_inj _ (CapQuad101.injective H.limit ha (find b.1 b.2).choose_spec.2.2 hh))
  have sub : S.toFinset ⊆ (edges q ν d D).toFinset :=
    fun _ h => List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp h))
  have nd : (edges q ν d D).Nodup := quad_nodup C
  rw [Finset.card_product,Finset.card_sdiff_of_subset sub,List.toFinset_card_of_nodup nd,
    List.toFinset_card_of_nodup (hs.nodup nd)] at bound
  exact bound.trans (Nat.mul_le_mul_right _ (List.toFinset_card_le _))

end
end CapDetector101

#print axioms CapDetector101.deletes
#print axioms CapDetector101.radius
#print axioms CapDetector101.sits
#print axioms CapDetector101.blank
#print axioms CapDetector101.centers_le
