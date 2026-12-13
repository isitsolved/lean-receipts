import CapDivide101

noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 900000

variable {W Z : Space} {s t : Finset Pt} {p q l : Form} {x y : Pt}


theorem van_sep (h : Geo s) (hs : separates Q s) : separates C s := by
  intro x hx
  obtain ⟨p,hp,hn,he⟩ := hs _ hx
  obtain ⟨l,hl,hn'⟩ := h.1 _ hx
  exact ⟨p*l,mulQ hp hl,mul_ne_zero hn hn',fun y hy hyx => by simp [he y hy hyx]⟩

theorem spread (h : Geo s) (few : Few L s 4) (fq : Few Q s 8) (hs : 16 < s.card)
    (ht : t ⊆ s) (ht' : t.card = 6) (ht'' : separates Q t)
    (hbig : 2 ≤ finrank ℝ (van C s))
    (hp : p ∈ Q) (hpx : p x ≠ 0) (hpz : ∀ z ∈ t, z ≠ x → p z = 0)
    (hq : q ∈ Q) (hqz : ∀ z ∈ t, z ≠ y → q z = 0)
    (hl : l ∈ L) (hly : l y = 0) :
    ∃ g ∈ L, g x = 0 ∧ ∀ z ∈ s, q z * l z = p z * g z := by
  let U := mixed p (van L {x})
  have hn : p ≠ 0 := fun he => hpx (by rw [he]; rfl)
  have hu : U ≤ van C t := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_mixed.mp hf
    refine ⟨mulQ hp hg.1,fun z hz => ?_⟩
    by_cases e : z = x
    · simp [e,hg.2 x (by simp)]
    simp [hpz z hz e]
  have hr : U ⊓ van C s = ⊥ := by
    by_contra hr'
    obtain ⟨f,⟨hf,hf'⟩,hnf⟩ := (Submodule.ne_bot_iff _).mp hr'
    obtain ⟨g,hg,rfl⟩ := mem_mixed.mp hf
    have ng : g ≠ 0 := fun he => hnf (by rw [he,mul_zero])
    have := fq.product few hp hn hg.1 ng hf'.2
    omega
  have hd : 2 ≤ finrank ℝ U := by
    have hd' := nullity L {x}
    rw [dimL,Finset.card_singleton] at hd'
    dsimp [U]
    rw [dim_mix (fun g (hg : g ∈ van L {x}) => noZeroQ hp hg.1 hn)]
    omega
  have hw := sep_dim (van_sep (h.sub ht) ht'')
  rw [ht',dimC] at hw
  have he := saturated hu (van_anti (W:=C) ht) hr (by omega)
  have hq' : q*l ∈ van C t := by
    refine ⟨mulQ hq hl,fun z hz => ?_⟩
    by_cases e : z = y
    · simp [e,hly]
    simp [hqz z hz e]
  rw [he] at hq'
  obtain ⟨g,hg,f,hf,hgf⟩ := Submodule.mem_sup.mp hq'
  obtain ⟨w,hw',rfl⟩ := mem_mixed.mp hg
  refine ⟨w,hw'.1,hw'.2 _ (by simp),fun z hz => ?_⟩
  have hsum := congrFun hgf z
  simpa [hf.2 z hz] using hsum.symm

theorem unique (h : Geo s) (few : Few L s 4) (fq : Few Q s 8) (hs : 16 < s.card) :
    finrank ℝ (van C s) ≤ 1 := by
  by_contra! bad
  obtain ⟨t,ht,nt,sep⟩ := minimal Q s (fq.large (Finset.Subset.refl _) (by omega))
  rw [dimQ] at nt
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  obtain ⟨p,hp,hpx,hpz⟩ := sep x hx
  obtain ⟨q,hq,hqy,hqz⟩ := sep y hy
  obtain ⟨l,hl,hlx,hly⟩ := h.2 _ (ht hx) _ (ht hy) hxy.symm
  obtain ⟨m,hm,nm,hmx,hmy⟩ := lineThrough x y
  obtain ⟨u,hu,hux,hu'⟩ := spread h few fq hs ht nt sep bad hp hpx hpz hq hqz hl hly
  obtain ⟨v,hv,hvx,hv'⟩ := spread h few fq hs ht nt sep bad hp hpx hpz hq hqz hm hmy
  have np : p ≠ 0 := fun he => hpx (by rw [he]; rfl)
  have nq : q ≠ 0 := fun he => hqy (by rw [he]; rfl)
  have hprod : l*v-m*u = 0 := by
    have hps := fq.avoid hp np
    have hh : l*v-m*u ∈ van Q (s.filter fun z => p z ≠ 0) := by
      refine ⟨Q.sub_mem (mulL hl hv) (mulL hm hu),fun z hz => ?_⟩
      obtain ⟨hz',nz⟩ := Finset.mem_filter.mp hz
      simp only [Pi.sub_apply,Pi.mul_apply]
      apply (mul_eq_zero.mp ?_).resolve_left nz
      calc
        p z * (l z * v z - m z * u z) = l z * (p z * v z) - m z * (p z * u z) := by ring
        _ = 0 := by rw [←hv' _ hz',←hu' _ hz']; ring
    rw [fq.large (Finset.filter_subset _ _) (by omega)] at hh
    exact (Submodule.mem_bot ℝ).mp hh
  have vm : v = 0 := by
    ext z
    have a := congrFun hprod z
    have b := congrFun hprod (z+x)
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.zero_apply,addL hl,addL hv,addL hm,addL hu,
      hvx,hmx,hux,add_zero] at a b
    exact (mul_eq_zero.mp (show l x * v z = 0 by linarith)).resolve_left hlx
  have htiny := fq.product few hq nq hm nm (fun z hz => by simpa [vm] using hv' _ hz)
  omega

theorem uniqueThrough (h : Geo s) (few : Few L s 4) (hs : 16 < s.card)
    (hp : p ∈ van C s) (np : p ≠ 0) (nd : ¬∃ q ∈ Q, ∃ l ∈ L, q * l = p)
    (hq : q ∈ van C s) : ∃ c : ℝ, c • p = q :=
  dictated (unique h few (fewQ h few hp nd) hs) hp np hq

end CapCub101

