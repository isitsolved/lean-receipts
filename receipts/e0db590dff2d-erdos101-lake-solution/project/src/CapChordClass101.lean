import CapChordSplit101

namespace CapChordLabels101
noncomputable section
open Classical Finset CapChordData101
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {ι : Type} {n J D : ℕ} {E F : Finset ι} {X Z P b : ι → ℂ} {Y : ℂ → ℂ}


variable {S T : Finset ℂ} {u v w z c d e f : ℂ}

def lin (Y : ℂ → ℂ) (u v x : ℂ) := u*x + v*Y x

def Para (Y : ℂ → ℂ) (T : Finset ℂ) :=
  ∃ u v w z c : ℂ, u*z-v*w ≠ 0 ∧ ∀ x ∈ T, (lin Y u v x)^2 + lin Y w z x + c = 0

def Hyper (Y : ℂ → ℂ) (T : Finset ℂ) :=
  ∃ u v w z α β c : ℂ, u*z-v*w ≠ 0 ∧ c ≠ 0 ∧
    ∀ x ∈ T, (lin Y u v x+α)*(lin Y w z x+β) = c

theorem manyX (hn : 2*D*J < n) (dense : n^2 ≤ J*E.card)
    (rec₀ : Record D n E X Z P b Y) : 2*D < (E.image X).card := by
  have bound := card_le_card_of_injOn (s:=E) (t:=(E.image X) ×ˢ (E.image Z))
    (fun i => (X i,Z i))
    (fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩) rec₀.xz
  rw [card_product] at bound
  by_contra! small
  have hbad : n^2 < n^2 := calc
    _ ≤ J * E.card := dense
    _ ≤ J * (2 * D * n) := Nat.mul_le_mul_left J (bound.trans (Nat.mul_le_mul small rec₀.nz))
    _ = 2*D*J*n := by ring
    _ < n*n := Nat.mul_lt_mul_of_pos_right hn (by omega)
    _ = _ := (sq _).symm
  exact hbad.false

theorem level (hd : 2 ≤ D) (thin : Thin D Y S) (h : u ≠ 0 ∨ v ≠ 0) (c : ℂ) :
    (S.filter fun x => lin Y u v x = c).card ≤ D := by
  by_cases hv : v = 0
  · have hu := h.resolve_right (not_not.mpr hv)
    apply le_trans (b:=1) _ (by omega)
    rw [card_le_one]
    intro x hx y hy
    have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    apply mul_left_cancel₀ hu
    simpa [lin,hv] using eq
  apply le_trans _ (thin (-u/v) (c/v))
  apply card_le_card
  intro x hx
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx',?_⟩
  unfold lin at he
  field_simp
  linear_combination he

theorem parallel (hd : 2 ≤ D) (thin : Thin D Y S) (hs : 2*D < S.card)
    (huv : u ≠ 0 ∨ v ≠ 0) (ht : S ⊆ T)
    (eq : ∀ x ∈ T, (lin Y u v x)^2 + lin Y w z x + c = 0) : Para Y T := by
  by_cases hn : u*z-v*w ≠ 0
  · exact ⟨u,v,w,z,c,hn,eq⟩
  have he := not_not.mp hn
  have mul : ∃ r : ℂ, w = r*u ∧ z = r*v := by
    rcases huv with hu|hv
    · refine ⟨w/u, by field_simp,?_⟩
      field_simp
      linear_combination he
    refine ⟨z/v,?_,by field_simp⟩
    field_simp
    linear_combination -he
  obtain ⟨r,rfl,rfl⟩ := mul
  obtain ⟨t,ht'⟩ := sq_exists (r^2/4-c)
  have cover : S ⊆ (S.filter fun x => lin Y u v x = -r/2+t) ∪
        (S.filter fun x => lin Y u v x = -r/2-t) := by
    intro x hx
    have h0 := eq _ (ht hx)
    have h1 : (lin Y u v x - (-r/2+t)) * (lin Y u v x - (-r/2-t)) = 0 := by
      unfold lin at *
      linear_combination h0 - ht'
    rw [mul_eq_zero,sub_eq_zero,sub_eq_zero] at h1
    exact mem_union.mpr (h1.imp (fun h => mem_filter.mpr ⟨hx,h⟩) (fun h => mem_filter.mpr ⟨hx,h⟩))
  have hsmall := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (level hd thin huv _) (level hd thin huv _)))
  omega

theorem cross (hd : 2 ≤ D) (thin : Thin D Y S) (hs : 2*D < S.card)
    (det : u*z-v*w ≠ 0) (ht : S ⊆ T)
    (eq : ∀ x ∈ T, lin Y u v x * lin Y w z x + lin Y d e x + f = 0) : Hyper Y T := by
  let α := (u*e-v*d)/(u*z-v*w)
  let β := (z*d-w*e)/(u*z-v*w)
  have h1 : α*w+β*u=d := by
    dsimp [α,β]
    field_simp
    ring
  have h2 : α*z+β*v=e := by
    dsimp [α,β]
    field_simp
    ring
  have h (x) (hx : x ∈ T) :
      (lin Y u v x + α)*(lin Y w z x + β) = α*β-f := by
    have he := eq _ hx
    unfold lin at he ⊢
    linear_combination he + x*h1 + Y x*h2
  refine ⟨u,v,w,z,α,β,α*β-f,det,?_,h⟩
  intro hz
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hn
    exact det (by simp [hn.1,hn.2])
  have hwz : w ≠ 0 ∨ z ≠ 0 := by
    by_contra! hn
    exact det (by simp [hn.1,hn.2])
  have cover : S ⊆ (S.filter fun x => lin Y u v x = -α) ∪
        (S.filter fun x => lin Y w z x = -β) := by
    intro x hx
    have h₀ := (h _ (ht hx)).trans hz
    rw [mul_eq_zero,add_eq_zero_iff_eq_neg,add_eq_zero_iff_eq_neg] at h₀
    exact mem_union.mpr (h₀.imp (fun h => mem_filter.mpr ⟨hx,h⟩) (fun h => mem_filter.mpr ⟨hx,h⟩))
  have hsmall := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (level hd thin huv _) (level hd thin hwz _)))
  omega

theorem not_linear (hd : 2 ≤ D) (thin : Thin D Y S) (hs : 2*D < S.card)
    (hn : d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) (ht : S ⊆ T)
    (eq : ∀ x ∈ T, d*x+e*Y x+f=0) : False := by
  have hde : d ≠ 0 ∨ e ≠ 0 := by
    by_contra! h0
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have := eq _ (ht hx)
    simp [h0.1,h0.2] at this
    exact (by simp [h0.1,h0.2,this] at hn)
  have he : (S.filter fun x => lin Y d e x = -f) = S :=
    filter_true_of_mem (fun _ hx => add_eq_zero_iff_eq_neg.mp (eq _ (ht hx)))
  have := level hd thin hde (-f)
  rw [he] at this
  omega

theorem classify (hd : 2 ≤ D) (thin : Thin D Y (E.image X)) (hs : 2*D < (E.image X).card)
    (h : OnConic E X Z Y) :
    Para Y (E.image X ∪ E.image Z) ∨ Hyper Y (E.image X ∪ E.image Z) := by
  obtain ⟨a,b,c,d,e,f,hn,eq⟩ := h
  let T := E.image X ∪ E.image Z
  have ht : E.image X ⊆ T := subset_union_left
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · subst b
      by_cases ha : a = 0
      · subst a
        exact (not_linear (d:=d) (e:=e) (f:=f) hd thin hs (by simpa using hn) ht
          (fun x hx => by simpa using eq _ hx)).elim
      left
      apply parallel (u:=1) (v:=0) (w:=d/a) (z:=e/a) (c:=f/a)
        hd thin hs (.inl one_ne_zero) ht
      intro x hx
      unfold lin
      field_simp
      linear_combination eq _ hx
    right
    apply cross (u:=1) (v:=0) (w:=a) (z:=b) (d:=d) (e:=e) (f:=f)
      hd thin hs (by simpa using hb) ht
    intro x hx
    unfold lin
    linear_combination eq _ hx
  let m := b/(2*c)
  have h₁ : 2*m = b/c := by unfold m; field_simp
  let k := m^2-a/c
  have h₂ : m^2-k = a/c := by unfold k; ring
  have h₃ (x : ℂ) (hx : x ∈ T) :
      (lin Y m 1 x)^2 - k*x^2 + lin Y (d/c) (e/c) x + f/c = 0 := by
    have div : a/c*x^2+b/c*x*Y x+(Y x)^2+d/c*x+e/c*Y x+f/c=0 := by
      field_simp
      linear_combination eq _ hx
    unfold lin
    linear_combination div + (x*Y x)*h₁ + (x^2)*h₂
  by_cases hk : k = 0
  · left
    apply parallel (u:=m) (v:=1) (w:=d/c) (z:=e/c) (c:=f/c)
      hd thin hs (.inr one_ne_zero) ht
    intro x hx
    simpa [hk] using h₃ _ hx
  right
  obtain ⟨t,ht'⟩ := sq_exists k
  have det : (m+t)*1-1*(m-t) ≠ 0 := by
    intro he
    have : t = 0 := by linear_combination he / 2
    exact hk (by rw [←ht',this]; norm_num)
  apply cross (u:=m+t) (v:=1) (w:=m-t) (z:=1) (d:=d/c) (e:=e/c) (f:=f/c)
    hd thin hs det ht
  intro x hx
  have hh := h₃ _ hx
  unfold lin at hh ⊢
  linear_combination hh - (x^2)*ht'

end
end CapChordLabels101

