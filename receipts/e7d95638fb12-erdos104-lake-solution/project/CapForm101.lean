import CapQBound101
import CapFieldAD101

/-!
# Generic integral linear projections at one place

For any finite system of projective vectors, construct two integral
functionals preserving all point valuations and pair wedge distances.
No bound or enumeration of the ambient coordinate type is needed.
-/

namespace CapForm101
open Lean.Grind CapVal101 CapResidue101 CapWide101
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {F V I J : Type} [Field F] {v : Place F} {k : Int} {u w : F}


theorem eventually_free (s : List V) (bad : V → Nat → Prop)
    (single : ∀ z ∈ s, ∀ a b, a<b → bad z a → bad z b → False) :
    ∃ n, ∀ m, n≤m → ∀ z∈s, ¬bad z m := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons x s ih =>
    obtain ⟨n,h⟩ := ih (fun z hz => single z (List.mem_cons_of_mem _ hz))
    by_cases ha : ∃ a, bad x a
    · obtain ⟨a,ha⟩ := ha
      refine ⟨n+a+1,?_⟩
      intro m hm z hz
      rcases List.mem_cons.mp hz with rfl|h'
      · exact single _ List.mem_cons_self a m (by omega) ha
      · exact h m (by omega) z h'
    · exact ⟨n,by intro m hm z hz; simp at hz; grind⟩

theorem two_bad (hv : ResidueZero v) (h : Precise v u k ∨ Precise v w k)
    {a b : Nat} (hab : a<b)
    (ha : At v (u+cnt F a*w) (k+1)) (hb : At v (u+cnt F b*w) (k+1)) : False := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hab)
  have hp : 0 < d := by omega
  rw [hd,cnt_add] at hb
  have hh := hb.sub ha
  rw [show u+(cnt F a+cnt F d)*w-(u+cnt F a*w)=w*cnt F d by grind] at hh
  have hw := cancel_at hh (hv d hp)
  rw [Int.sub_zero] at hw
  rcases h with h|h
  · have hh' := (cnt_at v a).mul hw
    rw [Int.zero_add] at hh'
    have ht := ha.sub hh'
    rw [show u+cnt F a*w-cnt F a*w=u by grind] at ht
    exact h.notMore ht
  · exact h.notMore hw

theorem combine_many (hv : ResidueZero v) (s : List V)
    (a b : V → F) (h : V → Int) (ha : ∀ i∈s, At v (a i) (h i))
    (hb : ∀ i∈s, At v (b i) (h i))
    (ht : ∀ i∈s, Precise v (a i) (h i) ∨ Precise v (b i) (h i)) :
    ∃ n : Nat, ∀ i∈s, Precise v (a i+cnt F n*b i) (h i) := by
  obtain ⟨n,hn⟩ := eventually_free s
    (fun i r => At v (a i+cnt F r*b i) (h i+1))
    (fun i hi _ _ h => two_bad hv (ht i hi) h)
  refine ⟨n,?_⟩
  intro i hi
  have hh := (cnt_at v n).mul (hb i hi)
  rw [Int.zero_add] at hh
  exact precise_of_gap ((ha i hi).add hh) (hn n (Nat.le_refl n) i hi)

structure Form (v : Place F) (I : Type) where
  eval : (I → F) → F
  combo : ∀ (U W : I → F) (a b : F),
    eval (fun i => a*U i+b*W i)=a*eval U+b*eval W
  bound : ∀ (U : I → F) (k : Int), (∀ i, At v (U i) k) → At v (eval U) k

def zero (v : Place F) (I : Type) : Form v I where
  eval := fun _ => 0
  combo := by intros; grind
  bound := fun _ _ _ => At.zero _ _

def enlarge (f : Form v I) (j : I) (n : Nat) : Form v I where
  eval := fun U => f.eval U+cnt F n*U j
  combo := by
    intro U W a b
    rw [f.combo]
    grind
  bound := by
    intro U k h
    have hh := (cnt_at v n).mul (h j)
    rw [Int.zero_add] at hh
    exact (f.bound U k h).add hh

theorem generic (hv : ResidueZero v) (s : List V) (X : V → I → F) (h : V → Int)
    (ha : ∀ a ∈ s, ∀ i, At v (X a i) (h a))
    (hb : ∀ a ∈ s, ∃ i, Precise v (X a i) (h a)) :
    ∃ f : Form v I, ∀ a ∈ s, Precise v (f.eval (X a)) (h a) := by
  induction s with
  | nil => exact ⟨zero v I,by simp⟩
  | cons a s ih =>
    obtain ⟨j,hj⟩ := hb a List.mem_cons_self
    obtain ⟨f,hf⟩ := ih (fun b h => ha b (List.mem_cons_of_mem _ h))
      (fun b h => hb b (List.mem_cons_of_mem _ h))
    obtain ⟨n,hn⟩ := combine_many hv (a::s) (fun b => f.eval (X b))
      (fun b => X b j) h (fun b h' => f.bound _ _ (ha b h'))
      (fun b h' => ha b h' j) (by
        intro b h'
        rcases List.mem_cons.mp h' with rfl|h'
        · exact .inr hj
        · exact .inl (hf b h'))
    exact ⟨enlarge f j n, hn⟩

def residual (f : Form v I) (U W : I → F) :=
  fun i => f.eval W*U i+(-f.eval U)*W i

theorem residual_bound (f : Form v I) (U W : I → F)
    (hl : ∀ i j, At v (wedge U W i j) k) (i : I) :
    At v (residual f U W i) k := by
  have hb := f.bound (fun j => U i*W j+(-W i)*U j) k (fun j => by
    rw [show U i*W j+(-W i)*U j=wedge U W i j by unfold wedge; grind]
    exact hl i j)
  rw [f.combo] at hb
  unfold residual
  rw [show f.eval W*U i+ -f.eval U*W i=U i*f.eval W+ -W i*f.eval U by grind]
  exact hb

theorem residual_min (f : Form v I) (U W : I → F) (b : Int)
    (hu : Precise v (f.eval U) b) (hl : ∀ i, At v (U i) b)
    (hx : ∀ i j, At v (wedge U W i j) k)
    (he : ∃ i j, Precise v (wedge U W i j) k) :
    ∃ i, Precise v (residual f U W i) k := by
  apply Classical.byContradiction
  intro h
  have deep (i : I) : At v (residual f U W i) (k+1) := by
    apply Classical.byContradiction
    intro hf
    exact h ⟨i,precise_of_gap (residual_bound f U W hx i) hf⟩
  obtain ⟨i,j,hij⟩ := he
  have hh := ((hl j).mul (deep i)).sub ((hl i).mul (deep j))
  rw [show U j*residual f U W i-U i*residual f U W j=f.eval U*wedge U W i j by
    unfold residual wedge; grind] at hh
  apply (hu.mul hij).notMore
  exact hh.lower (by omega)

def ordered (s : List V) : List (V × V) :=
  s.flatMap (fun a => (s.filter (fun b => decide (a≠b))).map (fun b => (a,b)))

theorem mem_ordered {a b : V} {s : List V} :
    (a,b) ∈ ordered s ↔ a∈s ∧ b∈s ∧ a≠b := by simp [ordered]

structure Data (s : List V) (X : V → I → F) (v : Place F)
    (h : V → Int) (g : V → V → Nat) : Prop where
  coord : ∀ a ∈ s, ∀ i, At v (X a i) (h a)
  pivot : ∀ a ∈ s, ∃ i, Precise v (X a i) (h a)
  lower : ∀ a ∈ s, ∀ b ∈ s, ∀ i j, At v (wedge (X a) (X b) i j)
    ((g a b : Int)+h a+h b)
  attain : ∀ a ∈ s, ∀ b ∈ s, a≠b → ∃ i j, Precise v (wedge (X a) (X b) i j)
    ((g a b : Int)+h a+h b)

variable {s : List V} {X : V → I → F} {h : V → Int} {g : V → V → Nat}

theorem data_of_points {P : List J} {v₀ : J → Place F} {h₀ : J → V → Int}
    {g₀ : J → V → V → Nat} {H : Nat} (p : Points s X P v₀ h₀ g₀ H)
    (w : J) (hw : w ∈ P) : Data s X (v₀ w) (h₀ w) (g₀ w) := by
  refine ⟨p.coord w hw,?_,p.lower w hw,?_⟩
  · intro a ha
    obtain ⟨i,h₁,h₂⟩ := p.pivot w hw a ha
    exact ⟨i,h₁,h₂⟩
  · intro a ha b hb he
    obtain ⟨i,j,h₁,h₂⟩ := p.attain w hw a ha b hb he
    exact ⟨i,j,h₁,h₂⟩

theorem Data.two (p : Data s X v h g) (hv : ResidueZero v) :
    ∃ f u : Form v I, (∀ a ∈ s, Precise v (f.eval (X a)) (h a)) ∧
      ∀ a ∈ s, ∀ b ∈ s, a≠b →
        Precise v (u.eval (residual f (X a) (X b))) ((g a b : Int)+h a+h b) := by
  obtain ⟨f,hf⟩ := generic hv s X h p.coord p.pivot
  obtain ⟨u,hu⟩ := generic hv (ordered s)
    (fun e => residual f (X e.1) (X e.2))
    (fun e => (g e.1 e.2 : Int)+h e.1+h e.2) (by
      rintro ⟨a,b⟩ he
      obtain ⟨ha,hb,_⟩ := mem_ordered.mp he
      exact residual_bound f _ _ (p.lower a ha b hb)) (by
      rintro ⟨a,b⟩ he
      obtain ⟨ha,hb,hn⟩ := mem_ordered.mp he
      exact residual_min f _ _ _ (hf a ha) (p.coord a ha) (p.lower a ha b hb)
        (p.attain a ha b hb hn))
  refine ⟨f,u,hf,?_⟩
  exact fun a ha b hb he => hu (a,b) (mem_ordered.mpr ⟨ha,hb,he⟩)

def scalar (X : V → I → F) (f u : Form v I) (a : V) :=
  u.eval (X a)/f.eval (X a)

theorem Data.scalar_preserves (p : Data s X v h g) (hv : ResidueZero v) :
    ∃ f u : Form v I, (∀ a ∈ s, f.eval (X a) ≠ 0) ∧
      ∀ a ∈ s, ∀ b ∈ s, a≠b →
        Precise v (scalar X f u a-scalar X f u b) (g a b : Int) := by
  obtain ⟨f,u,hf,hu⟩ := p.two hv
  refine ⟨f,u,fun a ha => (hf a ha).nz,?_⟩
  intro a ha b hb hn
  have ht := (hu a ha b hb hn).div ((hf a ha).mul (hf b hb))
  have hr : scalar X f u a*f.eval (X a)=u.eval (X a) :=
    Field.div_mul_cancel (hf a ha).nz
  have hr' : scalar X f u b*f.eval (X b)=u.eval (X b) :=
    Field.div_mul_cancel (hf b hb).nz
  have he : u.eval (residual f (X a) (X b)) /
      (f.eval (X a)*f.eval (X b))=scalar X f u a-scalar X f u b := by
    unfold residual
    rw [u.combo]
    have hx := ((hf a ha).mul (hf b hb)).nz
    have hh : (f.eval (X b)*u.eval (X a)+ -f.eval (X a)*u.eval (X b)) /
        (f.eval (X a)*f.eval (X b)) * (f.eval (X a)*f.eval (X b)) =
        f.eval (X b)*u.eval (X a)+ -f.eval (X a)*u.eval (X b) :=
      Field.div_mul_cancel hx
    grind
  rw [he,show (g a b : Int)+h a+h b-(h a+h b)=(g a b : Int) by omega] at ht
  exact ht

theorem shift_nonzero (hv : ResidueZero v) (s : List V) (x : V → F)
    {d : F} (hd : Precise v d k) :
    ∃ r : F, At v r k ∧ ∀ a ∈ s, x a+r≠0 := by
  obtain ⟨n,hn⟩ := eventually_free s (fun a n => x a+cnt F n*d=0)
    (fun _ _ _ _ he hu hw => two_bad hv (.inr hd) he (.inl hu) (.inl hw))
  have h := (cnt_at v n).mul hd.atLeast
  rw [Int.zero_add] at h
  exact ⟨_,h,hn n (Nat.le_refl n)⟩

open CapBall101 CapOrient101

def axis (X : V → I → F) (f u : Form v I) (c : F) (a : V) :=
  scalar X f u a+c

theorem Data.build_axis (p : Data s X v h g) (hv : ResidueZero v)
    {z : V} (hz : z∈s) {k : Nat}
    (hi : ∃ a ∈ s, z≠a ∧ k≤g z a) :
    ∃ (f u : Form v I) (c : F), (∀ a ∈ s, f.eval (X a)≠0) ∧
      (∀ a ∈ s, axis X f u c a≠0) ∧ Separates s (axis X f u c) ∧
      ∀ a ∈ s, At v (axis X f u c a) (k:Int) ↔ Inside g z k a := by
  obtain ⟨f,u,hf,hx⟩ := p.scalar_preserves hv
  obtain ⟨a,ha,he,hk⟩ := hi
  obtain ⟨r,hr,hn⟩ := shift_nonzero hv s (fun b => scalar X f u b-scalar X f u z)
    (hx z hz a ha he)
  have hrt := hr.lower (by omega : (k:Int) ≤ g z a)
  let c := r-scalar X f u z
  have eq (b : V) : axis X f u c b=scalar X f u b-scalar X f u z+r := by
    unfold axis c; grind
  refine ⟨f,u,c,hf,fun b hb => by rw [eq]; exact hn b hb,?_,?_⟩
  · intro a ha b hb hn'
    have := (hx a ha b hb hn').nz
    rw [eq,eq]
    grind
  · intro b hb
    rw [eq]
    by_cases he' : z=b
    · subst b
      rw [show scalar X f u z-scalar X f u z+r=r by grind]
      exact ⟨fun _ => .inl rfl,fun _ => hrt⟩
    have hh := hx z hz b hb he'
    constructor
    · intro h'
      have hl := (h'.sub hrt).neg
      rw [show -(scalar X f u b-scalar X f u z+r-r)=scalar X f u z-scalar X f u b
        by grind] at hl
      have he := hl.resolve_left hh.nz
      rw [hh.value] at he
      exact .inr (by omega)
    · intro h'
      have he := Or.resolve_left h' he'
      have hl := (hh.atLeast.lower (by omega : (k:Int)≤g z b)).neg
      rw [show -(scalar X f u z-scalar X f u b)=scalar X f u b-scalar X f u z by grind] at hl
      exact hl.add hrt

end
end CapForm101

#print axioms CapForm101.Data.build_axis
#print axioms CapForm101.data_of_points

