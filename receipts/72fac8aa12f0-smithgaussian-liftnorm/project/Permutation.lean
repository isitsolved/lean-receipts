import Std
namespace SmithPerm
set_option autoImplicit false

variable {X A : Type} [Zero A] [Add A]

structure Laws (A : Type) [Zero A] [Add A] : Prop where
  assoc : ∀ a b c : A, (a+b)+c=a+(b+c)
  comm : ∀ a b : A, a+b=b+a
  zero : ∀ a : A, a+0=a
  twice : ∀ a : A, a+a=0

def norm (τ : X → X) (f : X → A) (x : X) := f x + f (τ x)

private theorem choose_eq {p q : X → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x)
    (e : p = q) : Classical.choose hp = Classical.choose hq := by
  cases e
  rfl

theorem image (L : Laws A) (τ : X → X) (inv : ∀ x, τ (τ x)=x) (g : X → A) :
    (∃ f, norm τ f = g) ↔
      (∀ x, g (τ x) = g x) ∧ (∀ x, τ x=x → g x=0) := by
  classical
  constructor
  · rintro ⟨f,rfl⟩
    constructor
    · intro x
      unfold norm
      rw [inv, L.comm]
    · intro x hx
      unfold norm
      rw [hx, L.twice]
  · rintro ⟨hg,hz⟩
    have H (x : X) : ∃ y, y=x ∨ y=τ x := ⟨x,Or.inl rfl⟩
    let r := fun x => Classical.choose (H x)
    have er (x : X) : r (τ x) = r x := by
      apply choose_eq
      funext y
      apply propext
      rw [inv, or_comm]
    refine ⟨fun x => if r x=x then g x else 0, ?_⟩
    funext x
    unfold norm
    by_cases h : τ x=x
    · simp [h,hz x h,L.twice]
    simp only [er x,hg x]
    rcases Classical.choose_spec (H x) with ha|ha
    · change r x=x at ha
      rw [ha, if_pos rfl, if_neg (Ne.symm h), L.zero]
    · change r x=τ x at ha
      rw [ha, if_neg h, if_pos rfl, L.comm, L.zero]

def total (f : X → A) : List X → A
  | [] => 0
  | x::xs => f x + total f xs

private theorem permTotal (L : Laws A) (f : X → A) {xs ys : List X}
    (h : xs.Perm ys) : total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]
  | swap x y l => rw [total, total, total, total, ←L.assoc, L.comm (f y), L.assoc]
  | trans _ _ i j => exact i.trans j

private theorem mapped (τ : X → X) (inv : ∀ x, τ (τ x)=x)
    (xs : List X) (nd : xs.Nodup) : (xs.map τ).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_,ih ht⟩
    intro h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    have he := congrArg τ eq
    rw [inv,inv] at he
    exact hn (he ▸ hy)

private theorem additive (L : Laws A) (f g : X → A) (xs : List X) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp only [total, L.zero]
  | cons x xs ih =>
    simp only [total, ih]
    rw [L.assoc, ← L.assoc (g x), L.comm (g x) (total f xs),
        L.assoc (total f xs), ← L.assoc]

theorem totalNorm (L : Laws A) (τ : X → X) (inv : ∀ x, τ (τ x)=x)
    (xs : List X) (nd : xs.Nodup) (closed : ∀ x, x ∈ xs → τ x ∈ xs)
    (f : X → A) : total (norm τ f) xs = 0 := by
  have hp : (xs.map τ).Perm xs := by
    apply (List.perm_ext_iff_of_nodup (mapped τ inv xs nd) nd).mpr
    intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact closed y hy
    · intro h
      exact ⟨τ x,closed x h,inv x⟩
  have hm (ys : List X) : total (fun x => f (τ x)) ys = total f (ys.map τ) := by
    induction ys with
    | nil => rfl
    | cons x ys ih => simp only [List.map_cons,total,ih]
  unfold norm
  rw [additive L f (fun x => f (τ x)), hm, permTotal L f hp, L.twice]

theorem fixedSum [DecidableEq X] (L : Laws A) (τ : X → X) (inv : ∀ x, τ (τ x)=x)
    (xs : List X) (nd : xs.Nodup) (closed : ∀ x, x ∈ xs → τ x ∈ xs)
    (g : X → A) (hg : ∀ x, g (τ x)=g x) :
    total g xs = total g (xs.filter (fun x => decide (τ x=x))) := by
  let h := fun x => if τ x=x then 0 else g x
  have hi (x : X) : h (τ x)=h x := by
    unfold h
    rw [inv,hg]
    by_cases e : τ x=x
    · simp [e]
    · simp [e,Ne.symm e]
  have hz (x : X) (e : τ x=x) : h x=0 := by simp [h,e]
  obtain ⟨f,hf⟩ := (image L τ inv h).mpr ⟨hi,hz⟩
  have H (ys : List X) :
      total g ys = total h ys + total g (ys.filter (fun x => decide (τ x=x))) := by
    induction ys with
    | nil => simp only [total,List.filter_nil,L.zero]
    | cons x ys ih =>
      by_cases e : τ x=x
      · simp only [total, ih, List.filter_cons, decide_eq_true e, if_true, hz x e]
        rw [L.comm (0:A), L.zero, ←L.assoc, L.comm (g x), L.assoc]
      · simp [total, ih, h, e, L.assoc]
  rw [H xs, ←hf, totalNorm L τ inv xs nd closed, L.comm, L.zero]

noncomputable def fixedPart (τ : X → X) (f : X → A) (x : X) : A := by
  classical
  exact if τ x=x then f x else 0

theorem finiteLift (L : Laws A) (τ : X → X) (inv : ∀ x, τ (τ x)=x)
    (xs : List X) (f : X → A) (hf : ∀ x, f (τ x)=f x)
    (supp : ∀ x, x ∉ xs → f x=0) :
    ∃ g : X → A, (∀ x, x ∉ xs → g x=0) ∧ (∀ x, f x=0 → g x=0) ∧
      norm τ g = (fun x => f x + fixedPart τ f x) := by
  classical
  let t := fun x => f x + fixedPart τ f x
  have hi (x : X) : t (τ x)=t x := by
    unfold t fixedPart
    rw [inv, hf]
    by_cases h : τ x=x
    · simp [h]
    · simp [h, Ne.symm h]
  have hz (x : X) (h : τ x=x) : t x=0 := by
    simp [t, fixedPart, h, L.twice]
  obtain ⟨k,hk⟩ := (image L τ inv t).mpr ⟨hi,hz⟩
  let g := fun x => if f x=0 then (0:A) else k x
  have vanish (x : X) (h : f x=0) : g x=0 := by simp [g,h]
  refine ⟨g,fun x hx => vanish x (supp x hx),vanish,?_⟩
  funext x
  by_cases h : f x=0
  · simp [norm, g, hf, h, fixedPart, L.zero]
  · change norm τ g x = t x
    rw [← hk]
    simp [norm, g, hf, h]

#print axioms image
#print axioms finiteLift
#print axioms totalNorm
#print axioms fixedSum
end SmithPerm
