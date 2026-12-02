import PolyCount

namespace CubeCells
noncomputable section
open Classical

def bary (S : Finset Pt) (i : Fin 3) : ℚ := (∑x∈S,x i)/(S.card:ℚ)

def centered (S : Finset Pt) : Finset Pt := S.image fun x => x-bary S

theorem card_centered (S : Finset Pt) : (centered S).card = S.card :=
  Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

theorem centered_poly {S : Finset Pt} (hp : Polycube S) : Polycube (centered S) := by
  obtain ⟨v,hv,hr⟩ := hp
  refine ⟨v-bary S,Finset.mem_image_of_mem _ hv,?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  have path := hr w hw
  clear hw hz
  induction path with
  | same => exact .same
  | @step a b _ hb ha ih =>
    apply Reach.step ih (Finset.mem_image_of_mem _ hb)
    obtain ⟨i,h1,h2⟩ := ha
    refine ⟨i,?_,fun k hk => ?_⟩
    · change |(b i-bary S i)-(a i-bary S i)|=1
      rwa [show (b i-bary S i)-(a i-bary S i)=b i-a i by ring]
    · change b k-bary S k=a k-bary S k
      rw [h2 k hk]

theorem act_sub (g : Sym) (x y : Pt) : act g (x-y)=act g x-act g y := by
  funext i; simp only [act,Pi.sub_apply,mul_sub]

/-- The translation of every affine lattice symmetry is determined by the
barycenter. It is important to retain reflections about nonintegral centers. -/
theorem fixes_bary {S : Finset Pt} (hs : S.Nonempty) (g : Sym) (t : Pt)
    (hm : ∀z∈S, act g z+t∈S) : act g (bary S)+t=bary S := by
  let f := fun x : Pt => act g x+t
  have hf : Function.Injective f := by
    intro a b he
    have he' : act g a=act g b := add_right_cancel he
    simpa only [act_inv] using congrArg (act (invSym g)) he'
  have e : S.image f = S := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hm) ((Finset.card_image_of_injective S hf).ge)
  have hcn : (S.card:ℚ)≠0 := by exact_mod_cast hs.card_pos.ne'
  funext i
  have hsum : (∑z∈S,(f z) i) = ∑z∈S,z i := by
    calc
      _ = ∑ z∈S.image f,z i := by rw [Finset.sum_image hf.injOn]
      _ = _ := by rw [e]
  simp only [f,Pi.add_apply,act,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hsum
  change sign (g.2 i)*((∑z∈S,z (g.1 i))/(S.card:ℚ))+t i = (∑z∈S,z i)/(S.card:ℚ)
  field_simp [hcn]
  linarith

theorem centered_full {S : Finset Pt} (hf : Full S) (hs : S.Nonempty) : centered S = S := by
  let g : Sym := (Equiv.refl _, fun _ => true)
  have hg : ∀x, act g x = -x := by intro x; funext i; simp [act,g,sign]
  have hm := fixes_bary hs g 0 (by simpa only [add_zero] using hf g)
  rw [hg,add_zero] at hm
  have hz : bary S=0 := by
    funext i
    have hi := congrFun hm i
    change -(bary S i)=bary S i at hi
    change bary S i=0; linarith
  simp [centered,hz]

/-- Two cells are equivalent exactly when some signed coordinate permutation,
followed by translation, carries one to the other while preserving the polycube. -/
def AffineEquivalent (S : Finset Pt) (x y : Pt) : Prop :=
  ∃g : Sym, ∃ t : Pt, (∀ z∈S, act g z+t∈S) ∧ act g x+t=y

theorem affine_iff_class {S : Finset Pt} (hs : S.Nonempty) (x y : Pt) :
    AffineEquivalent S x y ↔ y-bary S ∈ cellClass (centered S) (x-bary S) := by
  rw [mem_class]
  constructor
  · rintro ⟨g,t,hg,he⟩
    have hfix := fixes_bary hs g t hg
    have calc_act (z : Pt) : act g (z-bary S) = (act g z+t)-bary S := by
      rw [act_sub]
      nth_rewrite 2 [← hfix]
      abel
    refine ⟨g,?_,by rw [calc_act,he]⟩
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    rw [calc_act]
    exact Finset.mem_image_of_mem _ (hg w hw)
  · rintro ⟨g,hg,he⟩
    let t := bary S-act g (bary S)
    have calc_act (z : Pt) : act g z+t=act g (z-bary S)+bary S := by
      rw [act_sub]; dsimp [t]; abel
    refine ⟨g,t,?_,by rw [calc_act,he]; abel⟩
    intro z hz
    have h := hg _ (Finset.mem_image_of_mem _ hz)
    obtain ⟨w,hw,he'⟩ := Finset.mem_image.mp h
    change w-bary S=act g (z-bary S) at he'
    rwa [calc_act,← he',sub_add_cancel]

end
end CubeCells
