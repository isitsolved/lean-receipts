import CapChasles101

noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 900000

variable {W Z : Space} {s t : Finset Pt} {p q l : Form} {x y : Pt}


variable {a b c d e f g i j : Pt}

def eight (p : Form) (a b c d e f g i j : Pt) : Prop :=
  (duo p a b c ∧ full p d e f ∧ full p g i j) ∨
  (full p a b c ∧ duo p d e f ∧ full p g i j) ∨
  (full p a b c ∧ full p d e f ∧ duo p g i j)

def nine (p : Form) (a b c d e f g i j : Pt) : Prop :=
  full p a b c ∧ full p d e f ∧ full p g i j

theorem weave (h : Geo s) (r : Row s a b c) (u : Row s d e f) (v : Row s g i j)
    (x : Row s a e j) (y : Row s d i c) (z : Row s g b f)
    (ru : off r.l d e f) (rv : off r.l g i j) (ur : off u.l a b c)
    (uv : off u.l g i j) (vr : off v.l a b c) (vu : off v.l d e f)
    (xb : x.l b ≠ 0) (xd : x.l d ≠ 0)
    (ya : y.l a ≠ 0) (ye : y.l e ≠ 0)
    (za : z.l a ≠ 0) (zd : z.l d ≠ 0)
    (hp : p ∈ C) (he : eight p a b c d e f g i j) : nine p a b c d e f g i j := by
  let q := x.l * y.l * z.l
  have hq : q ∈ C := mulQ (mulL x.hl y.hl) z.hl
  have qr : full q a b c := by simp [full,q,x.hₐ,y.h𝒸,z.hᵦ]
  have qu : full q d e f := by simp [full,q,x.hᵦ,y.hₐ,z.h𝒸]
  have qv : full q g i j := by simp [full,q,x.h𝒸,y.hᵦ,z.hₐ]
  have hd : q r.d ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (r.spare h x.hl (.inl x.hₐ) (fun t => xb t.2.1))
      (r.spare h y.hl (.inr (.inr y.h𝒸)) (fun t => ya t.1)))
      (r.spare h z.hl (.inr (.inl z.hᵦ)) (fun t => za t.1))
  have hd' : q u.d ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (u.spare h x.hl (.inr (.inl x.hᵦ)) (fun t => xd t.1))
      (u.spare h y.hl (.inl y.hₐ) (fun t => ye t.2.1)))
      (u.spare h z.hl (.inr (.inr z.h𝒸)) (fun t => zd t.1))
  rcases he with ⟨pr,pu,pv⟩|⟨pr,pu,pv⟩|⟨pr,pu,pv⟩
  · exact ⟨chasles h u v r uv ur vr hp hq hd' qu qv qr pu pv pr,pu,pv⟩
  · exact ⟨pr,chasles h r v u rv ru vu hp hq hd qr qv qu pr pv pu,pv⟩
  exact ⟨pr,pu,chasles h r u v ru rv uv hp hq hd qr qu qv pr pu pv⟩

structure Tile (s : Finset Pt) (X Y T : ℕ → Pt) (a b c : ℕ)
    extends Row s (X a) (Y b) (T c) where
  nx : ∀ u < 40, u ≠ a → l (X u) ≠ 0
  ny : ∀ u < 40, u ≠ b → l (Y u) ≠ 0
  nt : ∀ u, 1 ≤ u → u ≤ 40 → u ≠ c → l (T u) ≠ 0

structure Patch (s : Finset Pt) (X Y T : ℕ → Pt) : Prop where
  geo : Geo s
  few : Few L s 4
  ix : Set.InjOn X {u | u < 40}
  iy : Set.InjOn Y {u | u < 40}
  it : Set.InjOn T {u | 1 ≤ u ∧ u ≤ 40}
  cell : ∀ a b c : ℕ, a < 40 → b < 40 → 1 ≤ c → c ≤ 40 → a+b = c →
    Nonempty (Tile s X Y T a b c)

variable {X Y T : ℕ → Pt}

theorem Tile.away {a b c : ℕ} (r : Tile s X Y T a b c) {u v w : ℕ}
    (hu : u < 40) (hv : v < 40) (hw : 1 ≤ w) (hw' : w ≤ 40)
    (ha : u ≠ a) (hb : v ≠ b) (hc : w ≠ c) : off r.l (X u) (Y v) (T w) :=
  ⟨r.nx _ hu ha,r.ny _ hv hb,r.nt _ hw hw' hc⟩

theorem Patch.step (h : Patch s X Y T) (hp : p ∈ C)
    (u v w : ℕ) (hw : u+v = w) (hw' : w+3 ≤ 40)
    (he : eight p (X u) (Y (v+1)) (T (w+1))
        (X (u+1)) (Y (v+2)) (T (w+3))
        (X (u+2)) (Y v) (T (w+2))) :
    nine p (X u) (Y (v+1)) (T (w+1))
        (X (u+1)) (Y (v+2)) (T (w+3))
        (X (u+2)) (Y v) (T (w+2)) := by
  obtain ⟨r⟩ := h.cell u (v+1) (w+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u'⟩ := h.cell (u+1) (v+2) (w+3) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v'⟩ := h.cell (u+2) v (w+2) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨x⟩ := h.cell u (v+2) (w+2) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨y⟩ := h.cell (u+1) v (w+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨z⟩ := h.cell (u+2) (v+1) (w+3) (by omega) (by omega) (by omega) (by omega) (by omega)
  apply weave h.geo r.toRow u'.toRow v'.toRow x.toRow y.toRow z.toRow _ _ _ _ _ _ _ _ _ _ _ _ hp he
  · apply r.away <;> omega
  · apply r.away <;> omega
  · apply u'.away <;> omega
  · apply u'.away <;> omega
  · apply v'.away <;> omega
  · apply v'.away <;> omega
  · apply x.ny <;> omega
  · apply x.nx <;> omega
  · apply y.nx <;> omega
  · apply y.ny <;> omega
  · apply z.nx <;> omega
  · apply z.nx <;> omega

def Grown (p : Form) (X Y T : ℕ → Pt) (n : ℕ) : Prop :=
  (∀ u < n, p (X u) = 0) ∧ (∀ u < n, p (Y u) = 0) ∧ (∀ u, 1 ≤ u → u ≤ n → p (T u) = 0)

theorem Patch.next (h : Patch s X Y T) (hp : p ∈ C) (h3 : p (X 3) = 0)
    {m : ℕ} (hm : m+4 ≤ 40) (old : Grown p X Y T (m+3)) : Grown p X Y T (m+4) := by
  obtain ⟨hx,hy,ht⟩ := old
  have ht' : p (T (m+4)) = 0 := by
    have he := h.step hp 1 m (m+1) (by omega) hm
      (.inr (.inl ⟨⟨hx 1 (by omega),hy _ (by omega),ht _ (by omega) (by omega)⟩,
        .inl ⟨hx 2 (by omega),hy _ (by omega)⟩,h3,hy _ (by omega),ht _ (by omega) (by omega)⟩))
    exact he.2.1.2.2
  have hy' : p (Y (m+3)) = 0 := by
    have he := h.step hp 0 (m+1) (m+1) (by omega) hm
      (.inr (.inl ⟨⟨hx 0 (by omega),hy _ (by omega),ht _ (by omega) (by omega)⟩,
        .inr (.inl ⟨hx 1 (by omega),ht'⟩),
        hx 2 (by omega),hy _ (by omega),ht _ (by omega) (by omega)⟩))
    exact he.2.1.2.1
  have hx' : p (X (m+3)) = 0 := by
    have he := h.step hp (m+1) 0 (m+1) (by omega) hm
      (.inr (.inr ⟨⟨hx _ (by omega),hy 1 (by omega),ht _ (by omega) (by omega)⟩,
        ⟨hx _ (by omega),hy 2 (by omega),ht'⟩,
        .inr (.inr ⟨hy 0 (by omega),ht _ (by omega) (by omega)⟩)⟩))
    exact he.2.2.1
  refine ⟨fun u hu => ?_,fun u hu => ?_,fun u hu hu' => ?_⟩
  · by_cases e : u = m+3
    · exact e ▸ hx'
    exact hx _ (by omega)
  · by_cases e : u = m+3
    · exact e ▸ hy'
    exact hy _ (by omega)
  by_cases e : u = m+4
  · exact e ▸ ht'
  exact ht _ hu (by omega)

theorem Patch.through (h : Patch s X Y T) : ∃ p ∈ C, p ≠ 0 ∧ Grown p X Y T 40 := by
  let t : Finset Pt := {X 0,X 1,X 2,X 3,Y 0,Y 1,Y 2,T 2,T 3}
  have hc : t.card < finrank ℝ C := by
    rw [dimC]
    dsimp only [t]
    repeat' apply lt_of_le_of_lt (Finset.card_insert_le _ _) <;> apply Nat.succ_lt_succ
    simp
  obtain ⟨p,hp,np⟩ := CapCub101.through C t hc
  have h3 : p (X 3) = 0 := hp.2 _ (by simp [t])
  have h1 : p (T 1) = 0 := by
    have he := h.step hp.1 0 0 0 rfl (by decide)
      (.inl ⟨.inl ⟨hp.2 _ (by simp [t]),hp.2 _ (by simp [t])⟩,
        ⟨hp.2 _ (by simp [t]),hp.2 _ (by simp [t]),hp.2 _ (by simp [t])⟩,
        hp.2 _ (by simp [t]),hp.2 _ (by simp [t]),hp.2 _ (by simp [t])⟩)
    exact he.1.2.2
  have start : Grown p X Y T 3 := by
    refine ⟨fun u hu => ?_,fun u hu => ?_,fun u hu hu' => ?_⟩
    · rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl|rfl|rfl <;>
        apply hp.2 <;> simp [t]
    · rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl|rfl|rfl <;>
        apply hp.2 <;> simp [t]
    rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl|rfl|rfl
    · exact h1
    · exact hp.2 _ (by simp [t])
    exact hp.2 _ (by simp [t])
  have all (m : ℕ) (hm : m+3 ≤ 40) : Grown p X Y T (m+3) := by
    induction m with
    | zero => exact start
    | succ n ih => exact h.next hp.1 h3 hm (ih (by omega))
  exact ⟨p,hp.1,np,all 37 le_rfl⟩

end CapCub101

