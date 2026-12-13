import CapBoundedCone101
import Mathlib.Data.Real.Basic

namespace CapBoundedCone101
open CapVal101 CapBall101 CapChart101 CapRoles101 CapSlope101 CapHalves101
open CapLabels101 CapWide101 CapOrient101
open CapResidue101 (Precise cancel_at)
noncomputable section
set_option autoImplicit false
variable {F V I : Type} [Field F] {v : Place F} {t : ℤ} {x y l : V → F}
  {s : List V} {L : List I} {q : I → Four V} {P : ℕ → F → Prop} {d : V → Bool}
  {a b c e : V} {u w M : F} {N : ℕ}
theorem factor_close (hu : ¬At v (u-w) t) (hm : At v (M-u) t) :
    Coeff (first v) 1 (factor u w M) := by
  have hx : Precise v (u-w) (v.ord (u-w)) := ⟨separator_pos hu,rfl⟩
  have ht : v.ord (u-w) < t := by
    by_cases h : t ≤ v.ord (u-w)
    · exact False.elim (hu (.inr h))
    · omega
  have he : factor u w M*(u-w)=M+M-(u+w) := div_mul_cancel₀ _ hx.nz
  have hh := hm.add hm
  rw [show M-u+(M-u)=(factor u w M-1)*(u-w) by rw [sub_mul,he,one_mul];ring] at hh
  refine ⟨?_,by simp⟩
  rw [cnt_succ,cnt_zero,zero_add]
  exact (cancel_at hh hx).lower (show (1:ℤ) ≤ t-v.ord (u-w) by omega)

theorem sign_step (hp : Cone (first v) N P) (hn : Oriented (P 1) d x a b)
    (hu : ¬At v (u-w) t) (hm : At v (M-u) t) (he : y b-y a=M*(x b-x a)) :
    P 1 (sample x y u w d b-sample x y u w d a) := by
  obtain ⟨hd,h₁⟩ := hn
  have h₂ := hp.scale (factor_close hu hm) h₁
  have h₃ := probe_change hu he
  unfold sample
  rw [← hd]
  unfold signed at *
  split <;> grind

theorem sign_back (hp : Cone (first v) N P) (hn : Oriented (P 1) d x a b)
    (hu : ¬At v (u-w) t) (hm : At v (M-w) t) (he : y b-y a=M*(x b-x a)) :
    P 1 (sample x y u w d a-sample x y u w d b) := by
  have hneg : ¬At v (w-u) t := by
    intro h
    have hh := h.neg
    rw [show -(w-u)=u-w by grind] at hh
    exact hu hh
  have hh := sign_step hp hn hneg hm he
  rw [sample_neg hu,sample_neg hu,show -sample x y u w d b - -sample x y u w d a=
    sample x y u w d a-sample x y u w d b by grind] at hh
  exact hh


def rank (s : List V) (P : ℕ → F → Prop) (f : V → F) (x : V) : ℝ :=
  height s P f x

theorem Cone.rise {ε : Lens F} (h : Cone ε N P) {f : V → F}
    (hd : s.Nodup) (hl : s.length≤N) (ha : a∈s) (pos : P 1 (f b-f a)) :
    rank s P f a < rank s P f b :=
  Nat.cast_lt.mpr (h.ascend hd hl ha pos)

theorem opposite (hm : Model v s L q x y l t) (hp : Cone (first v) N P)
    (nd : s.Nodup) (hl : s.length≤N)
    (hi : ∀ i ∈ L, (q i).InList s) (hs : ∀ i ∈ L, SignData (P 1) d x (q i))
    {u w u' w' : V} (hd : (same v t l u u' ∧ ¬same v t l w w') ∨
      (¬same v t l u u' ∧ same v t l w w')) :
    Opposite ℝ (Edges L q) (same v t l) u w u' w' := by
  have hsep := separated hd
  let f := sample x y (l u+l w) (l u'+l w') d
  refine ⟨rank s P f,?_,?_⟩
  · intro a b c e h ha hc
    obtain ⟨i,he,hq⟩ := h
    obtain ⟨hA,_,hC,_⟩ := (show a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ e ∈ s by
      have := hi i he; rw [hq] at this; exact this)
    have hor := hs i he
    have hent := hm.entry i he
    rw [hq] at hor hent
    obtain ⟨_,_,M,hM,h₁,h₂⟩ := hent
    have hnear := slope_near hM ha hc
    exact ⟨hp.rise nd hl hA (sign_step hp hor.1 hsep hnear h₁),
      hp.rise nd hl hC (sign_step hp hor.2 hsep hnear h₂)⟩
  · intro a b c e h ha hc
    obtain ⟨i,he,hq⟩ := h
    obtain ⟨_,hB,_,hD⟩ := (show a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ e ∈ s by
      have := hi i he; rw [hq] at this; exact this)
    have hor := hs i he
    have hent := hm.entry i he
    rw [hq] at hor hent
    obtain ⟨_,_,M,hM,h₁,h₂⟩ := hent
    have hnear := slope_near hM ha hc
    have hba : rank s P f b < rank s P f a :=
      hp.rise nd hl hB (sign_back hp hor.1 hsep hnear h₁)
    have hec : rank s P f e < rank s P f c :=
      hp.rise nd hl hD (sign_back hp hor.2 hsep hnear h₂)
    grind

theorem split (hm : Model v s L q x y l t) (hp : Cone (first v) N P)
    (nd : s.Nodup) (hl : s.length≤N)
    (hi : ∀ i ∈ L, (q i).InList s) (hs : ∀ i ∈ L, SignData (P 1) d x (q i))
    {role : V → Role} (hr : ∀ i ∈ L, (q i).Aligned role) :
    Split ℝ s role (Edges L q) (same v t l) := by
  refine ⟨fun _ _ => refl _ _ _ _,fun _ _ _ _ h => sym h,
    fun _ _ _ _ _ _ h h' => pair h h',hm.changed hi hr,?_,?_⟩
  · intro a b c e h
    obtain ⟨i,he,hq⟩ := h
    have hh := hm.entry i he
    rw [hq] at hh
    exact ⟨hh.1,hh.2.1⟩
  · intro _ _ _ _ _ _ _ _ hd
    exact opposite hm hp nd hl hi hs hd

variable {role : V → Role} {k : ℤ}
theorem orient_signs (hv : Units (first v) (bound s.length)) (ht : Family s L q)
    (hr : ∀ i ∈ L, (q i).Aligned role) (hx : Separates s x) :
    ∃ r : List I, r.Sublist L ∧ L.length ≤ 4*r.length ∧
      ∃ (P : ℕ → F → Prop) (d : V → Bool), Cone (first v) s.length P ∧ ∀ i ∈ r, SignData (P 1) d x (q i) := by
  obtain ⟨P,hp,hsg⟩ := cone_rank hv x
  have sign {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hn : a≠b) :
      P 1 (x b-x a) ∨ P 1 (-(x b-x a)) := by
    exact hsg _ ha _ hb (hx _ ha _ hb hn)
  obtain ⟨r₁,h₁,sz₁,b₁,hb₁⟩ := orient_bit L (P 1) (fun i => x (q i).b-x (q i).a)
    (fun i hi => sign (ht.member i hi).1 (ht.member i hi).2.1 (ht.distinct i hi).1)
  have ht' := ht.sub h₁
  obtain ⟨r₂,h₂,sz₂,b₂,hb₂⟩ := orient_bit r₁ (P 1) (fun i => x (q i).d-x (q i).c)
    (fun i hi => sign (ht'.member i hi).2.2.1 (ht'.member i hi).2.2.2
      (ht'.distinct i hi).2.2.2.2.2)
  refine ⟨r₂,h₂.trans h₁,by omega,P,way role b₁ b₂,hp,?_⟩
  intro i hi
  obtain ⟨ha,hb,hc,hd⟩ := hr i (h₁.subset (h₂.subset hi))
  unfold SignData Oriented way
  rw [ha,hb,hc,hd]
  exact ⟨⟨rfl,hb₁ i (h₂.subset hi)⟩,⟨rfl,hb₂ i hi⟩⟩

theorem thinning (hv : Units (first v) (bound s.length)) (ht : Family s L q) (hw : Witness v k s L q x) :
    ∃ (role : V → Role) (r : List I), r.Sublist L ∧ L.length ≤ 4096*r.length ∧
      (∀ i ∈ r, (q i).Aligned role) ∧ Hereditary ℝ s r q role := by
  obtain ⟨role,u,h₀,sz₀,hu⟩ := coherent_roles s L q ht.member ht.distinct
  obtain ⟨b,h₁,sz₁,P,d,hp,hb⟩ := orient_signs hv (ht.sub h₀) hu hw.sep
  have hb' : ∀ i ∈ b, (q i).Aligned role := fun i h => hu i (h₁.subset h)
  obtain ⟨r,h₂,sz₂,Q,g,hq,hr⟩ := orient_signs hv ((ht.sub h₀).sub h₁) hb'
    (inv_separates hw.nz hw.sep)
  have hsub := h₂.trans (h₁.trans h₀)
  have halign : ∀ i ∈ r, (q i).Aligned role := fun i h => hb' i (h₂.subset h)
  refine ⟨role,r,hsub,by omega,halign,?_⟩
  intro t hts htnd _ l hlr hl hrich hm _
  have hall : ∀ i ∈ l, (q i).Aligned role := fun i h => halign i (hlr h)
  have hs : l ⊆ L := fun _ h => hsub.subset (hlr h)
  obtain ⟨y,ha,hy,he⟩ := hw.nonflat t hts l hs hl (rich_noCommon hall hrich) hm
  rcases labels (fun _ h => hw.nz _ (hts h)) hm
    (fun i h => hw.cross i (hs h)) he ha hy with ⟨l',k',h⟩|⟨l',k',h⟩
  · exact ⟨_,split h hp htnd (CapAD101.length_sub htnd (fun _ hz => hts hz)) hm (fun i hi => hb i (h₂.subset (hlr hi))) hall⟩
  · exact ⟨_,split h hq htnd (CapAD101.length_sub htnd (fun _ hz => hts hz)) hm (fun i hi => hr i (hlr hi)) hall⟩

open CapAD101 CapQBound101 CapRank101
theorem uniform_Q (hn : PositiveRoots ℝ) (ha : Accumulates ℝ)
    {B : Nat} (hB : 0<B) :
    ∃ m₀ : Nat, 1 ≤ m₀ ∧
    ∀ {V F : Type} [Field F] {s : List V} {E : List (CapAD101.Quad V)}
      {v : Place F} {g : V → V → Nat},
    m₀ ≤ s.length → s.Nodup → E.Nodup →
    (∀ e ∈ E, proper e) →
    (∀ e ∈ E, e.a ∈ s ∧ e.b ∈ s ∧ e.c ∈ s ∧ e.d ∈ s) →
    (∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f) →
    Units (first v) (bound s.length) → Close s g → Projectible s E v g →
    pop E (fun e => 0 < cost .complementary g e) ≤ s.length^2 / B := by
  let C := B^4*(256^4*8)
  have hC := Nat.mul_pos (Nat.pow_pos hB : 0<B^4) (by decide : 0<256^4*8)
  obtain ⟨m₀,h₀,ht⟩ := threshold_split hn ha
    (Nat.mul_pos hC (by decide : 0<4096))
  refine ⟨m₀,h₀,?_⟩
  intro V F _ s E v g hsz hd he hp hm hu hv hc hw
  have hs : 0<s.length := by omega
  obtain ⟨z,hz,k,hk,L,hL,hs₁,q,hf,hgood⟩ := support_ball hc hd hs he hp hm hu
  apply transfer hB hs₁
  by_cases hne : L=[]
  · rw [hne,List.length_nil,Nat.mul_zero]
    exact Nat.pow_pos hs
  obtain ⟨x,hx⟩ := hw z hz k hk L hL hne q hf (fun i h => (hgood i h).2)
  obtain ⟨role,r,hr,hsz',ha',hd'⟩ := thinning hv hf hx
  have he' := ht hsz hd (hf.sub hr) ha' hd'
  rw [Nat.mul_assoc] at he'
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C hsz') he'

end
end CapBoundedCone101
#print axioms CapBoundedCone101.split
#print axioms CapBoundedCone101.thinning
#print axioms CapBoundedCone101.uniform_Q
