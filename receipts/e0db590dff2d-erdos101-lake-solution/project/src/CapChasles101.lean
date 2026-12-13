import CapDivide101

noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 900000

variable {W Z : Space} {s t : Finset Pt} {p q l : Form} {x y : Pt}


variable {a b c d e f g i j : Pt}

def full (p : Form) (a b c : Pt) := p a = 0 ∧ p b = 0 ∧ p c = 0

def duo (p : Form) (a b c : Pt) :=
  (p a = 0 ∧ p b = 0) ∨ (p a = 0 ∧ p c = 0) ∨ (p b = 0 ∧ p c = 0)

structure Row (s : Finset Pt) (a b c : Pt) where
  l : Form
  d : Pt
  hl : l ∈ L
  nl : l ≠ 0
  h₁ : a ∈ s
  h₂ : b ∈ s
  h₃ : c ∈ s
  h₄ : d ∈ s
  xy : a ≠ b
  xz : a ≠ c
  yz : b ≠ c
  xd : a ≠ d
  yd : b ≠ d
  zd : c ≠ d
  hₐ : l a = 0
  hᵦ : l b = 0
  h𝒸 : l c = 0
  hd : l d = 0

def off (l : Form) (a b c : Pt) := l a ≠ 0 ∧ l b ≠ 0 ∧ l c ≠ 0

theorem duo.grow (h : Geo s) (r : Row s a b c) (hl : l ∈ L)
    (hz : duo l a b c) : full l a b c := by
  have aux {u v w : Pt} (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v)
      (h₁ : r.l u = 0) (h₂ : r.l v = 0) (h₃ : r.l w = 0)
      (he : l u = 0 ∧ l v = 0) : l w = 0 := by
    exact linethird (h.sub (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)))
      (Finset.card_eq_two.mpr ⟨u,v,hne,rfl⟩)
      ⟨r.hl,by simp [h₁,h₂]⟩ r.nl h₃ ⟨hl,by simp [he]⟩
  rcases hz with hab|hac|hbc
  · exact ⟨hab.1,hab.2,aux r.h₁ r.h₂ r.xy r.hₐ r.hᵦ r.h𝒸 hab⟩
  · exact ⟨hac.1,aux r.h₁ r.h₃ r.xz r.hₐ r.h𝒸 r.hᵦ hac,hac.2⟩
  · exact ⟨aux r.h₂ r.h₃ r.yz r.hᵦ r.h𝒸 r.hₐ hbc,hbc.1,hbc.2⟩

theorem Row.spare (r : Row s a b c) (h : Geo s) (hl : l ∈ L)
    (hy : l a = 0 ∨ l b = 0 ∨ l c = 0) (hn : ¬full l a b c) : l r.d ≠ 0 := by
  intro hz
  apply hn
  have aux {u : Pt} (hu : u ∈ s) (hne : u ≠ r.d) (h₁ : r.l u = 0)
      (he : l u = 0) : full l a b c := by
    have h' {w} (hw : r.l w = 0) : l w = 0 :=
      linethird (h.sub (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr r.h₄)))
        (Finset.card_eq_two.mpr ⟨u,r.d,hne,rfl⟩)
        ⟨r.hl,by simp [h₁,r.hd]⟩ r.nl hw ⟨hl,by simp [he,hz]⟩
    exact ⟨h' r.hₐ,h' r.hᵦ,h' r.h𝒸⟩
  rcases hy with h₁|h₁|h₁
  · exact aux r.h₁ r.xd r.hₐ h₁
  · exact aux r.h₂ r.yd r.hᵦ h₁
  exact aux r.h₃ r.zd r.h𝒸 h₁

theorem Row.factorQ (r : Row s a b c) (h : Geo s) (hp : p ∈ Q) (hz : full p a b c) :
    ∃ l ∈ L, r.l * l = p := by
  exact factorL (h.sub (Finset.insert_subset r.h₁
    (Finset.insert_subset r.h₂ (Finset.singleton_subset_iff.mpr r.h₃))))
    (Finset.card_eq_three.mpr ⟨a,b,c,r.xy,r.xz,r.yz,rfl⟩)
    ⟨r.hl,by simp [r.hₐ,r.hᵦ,r.h𝒸]⟩ r.nl ⟨hp,by simp [hz.1,hz.2.1,hz.2.2]⟩

theorem Row.factorC (r : Row s a b c) (h : Geo s) (hp : p ∈ C)
    (hz : full p a b c) (hd : p r.d = 0) : ∃ q ∈ Q, r.l * q = p := by
  have hsub : {a,b,c,r.d} ⊆ s := Finset.insert_subset r.h₁
    (Finset.insert_subset r.h₂ (Finset.insert_subset r.h₃ (Finset.singleton_subset_iff.mpr r.h₄)))
  have card : ({a,b,c,r.d} : Finset Pt).card = 4 := by
    simp [r.xy,r.xz,r.yz,r.xd,r.yd,r.zd]
  exact CapCub101.factorQ (h.sub hsub) card
    ⟨r.hl,by simp [r.hₐ,r.hᵦ,r.h𝒸,r.hd]⟩ r.nl ⟨hp,by simp [hz.1,hz.2.1,hz.2.2,hd]⟩

theorem full.combo (hp : full p a b c) (hq : full q a b c) (v : ℝ) :
    full (p-v • q) a b c := by
  simp [full,hp.1,hp.2.1,hp.2.2,hq.1,hq.2.1,hq.2.2]

theorem full.cancel (hp : full (l*p) a b c) (ho : off l a b c) : full p a b c :=
  ⟨(mul_eq_zero.mp hp.1).resolve_left ho.1,
   (mul_eq_zero.mp hp.2.1).resolve_left ho.2.1,
   (mul_eq_zero.mp hp.2.2).resolve_left ho.2.2⟩

theorem duo.combo (hp : duo p a b c) (hq : full q a b c) (v : ℝ) :
    duo (p-v • q) a b c := by
  simp [duo,hq.1,hq.2.1,hq.2.2]
  exact hp

theorem duo.cancel (hp : duo (l*p) a b c) (ho : off l a b c) : duo p a b c := by
  simpa [duo,ho.1,ho.2.1,ho.2.2] using hp

theorem chasles (h : Geo s) (r : Row s a b c) (u : Row s d e f) (v : Row s g i j)
    (hu : off r.l d e f) (hv : off r.l g i j) (huv : off u.l g i j)
    (hp : p ∈ C) (hq : q ∈ C) (hst : q r.d ≠ 0)
    (qr : full q a b c) (qu : full q d e f) (qv : full q g i j)
    (pr : full p a b c) (pu : full p d e f) (pv : duo p g i j) : full p g i j := by
  let α := p r.d / q r.d
  have h0 : (p-α • q) r.d = 0 := by
    simp [α,div_mul_cancel₀ _ hst]
  obtain ⟨w,hw,he⟩ := r.factorC h (C.sub_mem hp (C.smul_mem α hq)) (pr.combo qr α) h0
  have hw' := pu.combo qu α
  have hv' := pv.combo qv α
  rw [←he] at hw' hv'
  obtain ⟨l,hl,hl'⟩ := u.factorQ h hw (hw'.cancel hu)
  have hv'' := hv'.cancel hv
  rw [←hl'] at hv''
  have hlast := (hv''.cancel huv).grow h v hl
  have hfinal : full (p-α • q) g i j := by
    rw [←he,←hl']
    simp [full,hlast.1,hlast.2.1,hlast.2.2]
  simpa [full,qv.1,qv.2.1,qv.2.2] using hfinal

end CapCub101

