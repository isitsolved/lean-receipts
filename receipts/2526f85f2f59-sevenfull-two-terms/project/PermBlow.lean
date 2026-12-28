import PermBand
namespace Blockwise
noncomputable section
set_option maxHeartbeats 850000
variable {n j k : ℕ}

def inner (size : n+1=j+k) (i : Fin j) (t : Fin k) : Fin n :=
  ⟨i.val+t.val,by omega⟩
def offset (i : Fin j) (x : Fin n) (h : i.val ≤ x.val ∧ x.val < i.val+k) : Fin k :=
  ⟨x.val-i.val,by omega⟩
def repl (size : n+1=j+k) (hk : 0 < k) (σ : P j) (i : Fin j) (α : P k) (x : Fin n) : Fin n :=
  if h : collapse size hk i x = i then inner size (σ i) (α (offset i x ((collapsed size hk i x).mp h)))
  else loc size hk (σ i) (σ (collapse size hk i x))

variable (size : n+1=j+k) (hk : 0 < k)
include size
lemma inner_inj (i : Fin j) : Function.Injective (inner size i) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

include hk
@[simp] lemma pin_inner (i : Fin j) (t : Fin k) : collapse size hk i (inner size i t) = i := by
  rw [collapsed]
  change i.val ≤ i.val+t.val ∧ i.val+t.val < i.val+k
  omega

lemma pin_exists (i : Fin j) (x : Fin n) (h : collapse size hk i x = i) :
    ∃ t, x = inner size i t := by
  have he := (collapsed size hk i x).mp h
  exact ⟨offset i x he,Fin.ext (show x.val = i.val+(x.val-i.val) by omega)⟩

variable (σ : P j) (i : Fin j) (α : P k)
@[simp] theorem repl_inner (t : Fin k) :
    repl size hk σ i α (inner size i t) = inner size (σ i) (α t) := by
  rw [repl,dif_pos (pin_inner _ _ _ _)]
  congr 2
  apply Fin.ext
  exact Nat.add_sub_cancel_left i.val t.val

theorem repl_pin (x : Fin n) :
    σ (collapse size hk i x) = collapse size hk (σ i) (repl size hk σ i α x) := by
  rw [repl]
  split
  · rename_i h
    rw [h,pin_inner]
  · rw [collapse_loc]

theorem repl_inj : Function.Injective (repl size hk σ i α) := by
  intro x y he
  have h := σ.injective ((repl_pin size hk σ i α x).trans
    ((congrArg (collapse size hk (σ i)) he).trans (repl_pin size hk σ i α y).symm))
  by_cases hc : collapse size hk i x = i
  · obtain ⟨u,rfl⟩ := pin_exists size hk i x hc
    obtain ⟨v,rfl⟩ := pin_exists size hk i y (h.symm.trans hc)
    rw [repl_inner,repl_inner] at he
    rw [α.injective (inner_inj size _ he)]
  · exact (loc_collapsed size hk i x hc).symm.trans
      ((congrArg (loc size hk i) h).trans (loc_collapsed size hk i y (h ▸ hc)))
end
end Blockwise

namespace Blockwise
noncomputable section
variable {n j k : ℕ}
def blow (size : n+1=j+k) (hk : 0 < k) (σ : P j) (i : Fin j) (α : P k) : P n :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (repl_inj size hk σ i α))

variable (size : n+1=j+k) (hk : 0 < k)
include size hk
variable (σ : P j) (i : Fin j) (α : P k)

theorem blow_pin (x : Fin n) : σ (collapse size hk i x) =
    collapse size hk (σ i) (blow size hk σ i α x) := repl_pin size hk σ i α x
@[simp] theorem blow_inner (t : Fin k) :
    blow size hk σ i α (inner size i t) = inner size (σ i) (α t) :=
  repl_inner size hk σ i α t

theorem blow_band : band (blow size hk σ i α) i.val (σ i).val k := by
  intro x
  rw [←collapsed size hk,←collapsed size hk,←blow_pin,σ.injective.eq_iff]

theorem blow_unique (π : P n)
    (hc : ∀ x, σ (collapse size hk i x) = collapse size hk (σ i) (π x))
    (hi : ∀ t, π (inner size i t) = inner size (σ i) (α t)) :
    π = blow size hk σ i α := by
  apply Equiv.ext
  intro x
  by_cases he : collapse size hk i x = i
  · obtain ⟨t,rfl⟩ := pin_exists size hk i x he
    rw [hi,blow_inner]
  · change π x = repl size hk σ i α x
    rw [repl,dif_neg he,hc]
    exact (loc_collapsed size hk _ _ (by rw [←hc,ne_eq,σ.injective.eq_iff]; exact he)).symm

theorem recover (π : P n) (b : Fin j)
    (hi : ∀ t, π (inner size i t) = inner size b (α t)) :
    ∃ τ : P j, τ i = b ∧ π = blow size hk τ i α := by
  let f := fun y => collapse size hk b (π (loc size hk i y))
  have hc (x : Fin n) : f (collapse size hk i x) = collapse size hk b (π x) := by
    by_cases h : collapse size hk i x = i
    · obtain ⟨t,rfl⟩ := pin_exists size hk i x h
      rw [pin_inner,hi,pin_inner]
      unfold f
      have he : loc size hk i i = inner size i ⟨0,hk⟩ := by
        apply Fin.ext; simp [loc,liftAt,inner]
      rw [he,hi,pin_inner]
    · unfold f
      rw [loc_collapsed _ _ _ _ h]
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := π.surjective (loc size hk b y)
    exact ⟨collapse size hk i x,by rw [hc,hx,collapse_loc]⟩
  let τ : P j := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp sur)
  have he : τ i = b := by
    have h := hc (inner size i ⟨0,hk⟩)
    rw [pin_inner,hi,pin_inner] at h
    exact h
  exact ⟨τ,he,blow_unique size hk τ i α π (by rw [he]; exact hc) (by rw [he]; exact hi)⟩

end
end Blockwise
