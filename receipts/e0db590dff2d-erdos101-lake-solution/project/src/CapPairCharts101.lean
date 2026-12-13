import CapBoundedForm101
import CapActualMixed101

namespace CapPairCharts101
open CapAD101 CapVal101 CapResidue101 CapWide101 CapForm101 CapBoundedForm101
open CapBoundedCone101 (Units first)
open CapOrient101 (Separates)
open CapAffineProject101 (Exact)
open CapAnchorForms101 (Rows)
noncomputable section
open Classical
set_option autoImplicit false
variable {F V I : Type} [Field F] {v : Place F} {k : ℤ} {u w : F} {N : ℕ}
    {s : List V} {E : List (Quad V)} {X : V → I → F} {x : V → F}
    {f g : Form v I} {a b c : V} {χ : V → Prop}
structure Chart (s : List V) (X : V → I → F) (v : Place F) (f g : Form v I) : Prop where
  denom : ∀ a∈s, f.eval (X a)≠0
  sep : Separates s (scalar X f g)
  integral : ∀ a∈s, At v (scalar X f g a) 0

def Colour (s : List V) (x : V → F) (v : Place F) (χ : V → Prop) :=
  ∃ k : ℤ, ∀ a∈s, χ a ↔ At v (x a) k

theorem first_chart [Fintype I] [CharZero F] (h : Rows s E X F)
    (hv : Units (first v) (s.length+s.length*s.length))
    (π : F) (hn : π≠0) (hp : At v π 1) {z : I → F} (hz : CapLattice101.primitive v z) :
    ∃ f g : Form v I, Chart s X v f g ∧ (∀ a∈s, g.eval (X a)≠0) ∧
      (∀ a∈s, CapLattice101.inside v X z a ↔ At v (scalar X f g a) 1) := by
  obtain ⟨f,g,hf,hg,sep,err⟩ := distinguish hv h.nz h.apart π hn hp (dot v z hz)
  refine ⟨f,g,⟨fun _ ha => (hf _ ha).nz,sep,?_⟩,hg,?_⟩
  · intro a ha
    have hw := g.bound _ _ (CapLattice101.height_at v (X a))
    simpa only [scalar,sub_self] using div_at hw (hf a ha)
  intro a ha
  have near : At v (g.eval (X a)-dotProduct z (X a)) (CapLattice101.height v (X a)+1) :=
    err (X a)
  constructor
  · intro hi
    have hw := near.add hi
    rw [sub_add_cancel] at hw
    simpa only [scalar,add_sub_cancel_left] using div_at hw (hf a ha)
  intro ht
  have hw := ht.mul (hf a ha).atLeast
  have hx : scalar X f g a*f.eval (X a)=g.eval (X a) := div_mul_cancel₀ _ (hf a ha).nz
  rw [hx,add_comm] at hw
  have hi := hw.sub near
  rwa [sub_sub_cancel] at hi

theorem other_chart (h : Chart s X v f g) (nz : ∀ a∈s, g.eval (X a)≠0)
    (hs : s≠[]) (hc : ∀ a∈s, χ a ↔ At v (scalar X f g a) 1) :
    ∃ u : Form v I, Chart s X v g u ∧ Colour s (scalar X g u) v (fun a => ¬χ a) := by
  let x := scalar X f g
  have xn : ∀ a∈s, x a≠0 := fun a ha => div_ne_zero (nz a ha) (h.denom a ha)
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil s hs
  obtain ⟨a,ha,_,maximal⟩ := CapHalves101.minimize s (fun c => -v.ord (x c))
    (fun _ => True) ⟨b,hb,trivial⟩
  let u := times _ (h.integral a ha) f
  have eq (b : V) (_hb : b∈s) : scalar X g u b=x a/x b := by
    change (x a*f.eval (X b))/g.eval (X b) = x a/(g.eval (X b)/f.eval (X b))
    rw [div_div_eq_mul_div]
  have ex (b : V) (hb : b∈s) :
      Precise v (scalar X g u b) (v.ord (x a)-v.ord (x b)) := by
    rw [eq b hb]
    exact Precise.div ⟨xn _ ha,rfl⟩ ⟨xn _ hb,rfl⟩
  refine ⟨u,⟨nz,?_,?_⟩,v.ord (x a),?_⟩
  · intro i hi j hj ne he
    rw [eq _ hi,eq _ hj] at he
    have hp := (div_eq_div_iff (xn i hi) (xn j hj)).mp he
    exact h.sep _ hi _ hj ne (mul_left_cancel₀ (xn _ ha) hp.symm)
  · intro i hi
    have hmax := maximal i hi trivial
    exact (ex i hi).atLeast.lower (by omega)
  intro i hi
  have h0 : 0≤v.ord (x i) := (h.integral i hi).resolve_left (xn i hi)
  simp only [hc i hi]
  constructor
  · intro ho
    have hh : v.ord (x i)<1 := lt_of_not_ge (fun hh => ho (.inr hh))
    exact (ex i hi).atLeast.lower (by omega)
  intro ho ht
  have hv := ho.resolve_left (ex i hi).nz
  rw [(ex i hi).value] at hv
  have hi' : 1≤v.ord (x i) := ht.resolve_left (xn i hi)
  omega
def distance (v : Place F) (x : V → F) (a b : V) : ℕ :=
  if a=b then 0 else (v.ord (x a-x b)).toNat

theorem Chart.exact (H : Chart s X v f g) :
    Exact s (scalar X f g) v (distance v (scalar X f g)) := by
  intro a ha b hb ne
  have hn := sub_ne_zero.mpr (H.sep _ ha _ hb ne)
  refine ⟨hn,?_⟩
  rw [distance,if_neg ne,Int.toNat_of_nonneg ((H.integral _ ha).sub (H.integral _ hb) |>.resolve_left hn)]

theorem exact_close {G : V → V → ℕ} (hx : Exact s x v G)
    (diag : ∀ a∈s,G a a=0) : Close s G := by
  refine ⟨?_,diag,?_⟩
  · intro a ha b hb
    by_cases he : a=b
    · rw [he]
    have h := (hx a ha b hb he).neg.value
    rw [neg_sub,(hx b hb a ha (Ne.symm he)).value] at h
    omega
  intro a ha b hb c hc ne t low₁ low₂
  by_cases h : b=a
  · subst b
    exact low₂
  by_cases h' : b=c
  · subst b
    have ht := (hx c hc a ha h).neg.value
    rw [neg_sub,(hx a ha c hc ne).value] at ht
    omega
  have l := (hx b hb a ha h).atLeast.lower (by omega : (t:ℤ)≤G b a)
  have m := (hx b hb c hc h').atLeast.lower (by omega : (t:ℤ)≤G b c)
  have h₃ := m.sub l
  rw [sub_sub_sub_cancel_left] at h₃
  have hr := h₃.resolve_left (hx a ha c hc ne).nz
  rw [(hx a ha c hc ne).value] at hr
  omega

theorem Chart.close (h : Chart s X v f g) : Close s (distance v (scalar X f g)) :=
  exact_close h.exact (by intro a _;simp [distance])

def Fork (χ : V → Prop) (e : Quad V) :=
  ∃ a b c, attends e a ∧ attends e b ∧ attends e c ∧ a≠b ∧ χ a ∧ χ b ∧ ¬χ c

theorem dichotomy {e : Quad V} (hp : proper e) (cut : CapAnchorForms101.Cut χ e) :
    Fork χ e ∨ Fork (fun a => ¬χ a) e := by
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := cut
  have hc : ∃ c, attends e c ∧ c≠a ∧ c≠b := by
    have hd := CapBall101.convert_distinct hp
    simp only [CapBall101.convert,CapRoles101.Quad.Distinct] at hd
    by_contra! hz
    have x := hz e.a (.inl rfl)
    have y := hz e.b (.inr (.inl rfl))
    have z := hz e.c (.inr (.inr (.inl rfl)))
    rcases ha with rfl|rfl|rfl|rfl <;> grind
  obtain ⟨c,hc,ne,nf⟩ := hc
  by_cases h : χ c
  · exact .inl ⟨c,a,b,hc,ha,hb,ne,h,h₁,h₂⟩
  exact .inr ⟨c,b,a,hc,hb,ha,nf,h,h₂,not_not.mpr h₁⟩

theorem contrast {e : Quad V} {G : V → V → ℕ} (hx : Exact s x v G)
    (hc : Close s G) (hc' : Colour s x v χ) (hm : ∀ z, attends e z → z∈s)
    (fork : Fork χ e) : 0<R G e := by
  obtain ⟨k,hk⟩ := hc'
  obtain ⟨a,b,c,ha,hb,hc',ne,h₁,h₂,h₃⟩ := fork
  have hn : a≠c := by intro h;exact h₃ (h ▸ h₁)
  have f := (hk _ (hm _ ha)).mp h₁
  have g := (hk _ (hm _ hb)).mp h₂
  have h : ¬ At v (x a - x c) k := by
    intro bad
    apply h₃
    apply (hk _ (hm _ hc')).mpr
    simpa only [sub_sub_cancel] using f.sub bad
  have small : (G a c : ℤ)<k := by
    by_contra! hn'
    exact h ((hx _ (hm _ ha) _ (hm _ hc') hn).atLeast.lower hn')
  have large := (f.sub g).resolve_left (hx _ (hm _ ha) _ (hm _ hb) ne).nz
  rw [(hx _ (hm _ ha) _ (hm _ hb) ne).value] at large
  have hl := (inner_range hc (hm _ ha) (hm _ hc') (inner_of_attends ha hc' hn)).1
  have hu := (inner_range hc (hm _ ha) (hm _ hb) (inner_of_attends ha hb ne)).2
  change 0 < hi G e - lo G e
  omega
def cost (v : Place F) (X : V → I → F) (f g : Form v I) (e : Quad V) :=
  0 < R (distance v (scalar X f g)) e

theorem pair_budget [Fintype I] [CharZero F] {Y : V → XYZ → ℝ}
    (real : FrameGraph s E Y) (h : Rows s E X F)
    (hv : Units (first v) (s.length+s.length*s.length)) (hs : s≠[])
    (π : F) (hn : π≠0) (hp : At v π 1) {z : I → F} (hz : CapLattice101.primitive v z) :
    ∃ f g u : Form v I, Chart s X v f g ∧ Chart s X v g u ∧
      pop E (CapAnchorForms101.Cut (CapLattice101.inside v X z)) ≤
        pop E (cost v X f g) + pop E (cost v X g u) := by
  obtain ⟨f,g,fg,ng,cut⟩ := first_chart h hv π hn hp hz
  obtain ⟨u,gu,cut'⟩ := other_chart fg ng hs cut
  refine ⟨f,g,u,fg,gu,?_⟩
  unfold pop
  rw [←mass_add]
  apply mass_mono
  intro e he
  by_cases hit : CapAnchorForms101.Cut (CapLattice101.inside v X z) e
  · rw [tick_true hit]
    rcases dichotomy (real.g.properE e he) hit with hf|hg
    · have yes : cost v X f g e := contrast fg.exact fg.close ⟨1,cut⟩
        (fun _ => incident_mem real he) hf
      rw [tick_true yes]
      omega
    · have yes : cost v X g u e := contrast gu.exact gu.close cut'
        (fun _ => incident_mem real he) hg
      rw [tick_true yes]
      omega
  rw [tick_false hit]
  exact Nat.zero_le _
end
end CapPairCharts101
#print axioms CapPairCharts101.Chart.close
#print axioms CapPairCharts101.pair_budget
