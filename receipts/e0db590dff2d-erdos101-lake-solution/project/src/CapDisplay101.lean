import CapMarkedRows101

noncomputable section
namespace CapNoAdd101
open Classical CapCub101 CapVal101 CapChart101 CapDiagonal101 CapNet101
open CapAD101 (Quad pop proper doubleZero)
open CapBall101 (Four Reorder convert)
set_option maxHeartbeats 1400000
variable {V : Type} {S : List V} {E : List (Quad V)} {Y : V → Pt}
  {q : Quad V → Four V} {role : V → Role} {label : V → ℂ × ℂ}
  {e f : Quad V} {i j : V}

theorem zero_on (H : Data S E Y q role) (he : e ∈ E) {l : Form} (hl : l ∈ L)
    (ha : l (Y e.a) = 0) (hb : l (Y e.b) = 0) (hi : (q e).Uses i) : l (Y i) = 0 := by
  obtain ⟨u,v,h⟩ := H.h.col _ he i ((H.ord _ he).2 _ hi)
  obtain ⟨f,rfl⟩ := hl
  change line f _ = _ at ha hb ⊢
  unfold line at ha hb ⊢
  simp only [h]
  linear_combination u*ha+v*hb

theorem covered {s : Finset Pt} {a b c z : Pt} (r : Row s a b c) (h : Few L s 4)
    (hz : z ∈ s) (he : r.l z = 0) : z = a ∨ z = b ∨ z = c ∨ z = r.d := by
  let t : Finset Pt := {a,b,c,r.d}
  have hs : t ⊆ s := Finset.insert_subset r.h₁
    (Finset.insert_subset r.h₂ (Finset.insert_subset r.h₃ (Finset.singleton_subset_iff.mpr r.h₄)))
  have hc : t.card = 4 := by simp [t,r.xy,r.xz,r.yz,r.xd,r.yd,r.zd]
  have hu := h _ (Finset.insert_subset hz hs) _ ⟨r.hl,by simp [t,he,r.hₐ,r.hᵦ,r.h𝒸,r.hd]⟩ r.nl
  have hzt : z ∈ t := by
    by_contra hn
    rw [Finset.card_insert_of_notMem hn,hc] at hu
    contradiction
  simpa [t] using hzt

theorem Data.display (H : Data S E Y q role) :
    Display (points S Y) E.toFinset
      (fun e => Y (q e).a) (fun e => Y (q e).b) (fun e => Y (q e).c) := by
  have hgeo := geo H.h.g.points
  have hfew := few H.h.g.points H.thin
  refine ⟨hgeo,hfew,?_⟩
  intro e he
  have he' := List.mem_toFinset.mp he
  have me := H.mem he'
  have ne := (H.ord _ he').1
  obtain ⟨l,hl,nl,h1,h2⟩ := lineThrough (Y e.a) (Y e.b)
  have hz := fun {i} => zero_on (i:=i) H he' hl h1 h2
  have dist {i j : V} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
      Y i ≠ Y j := fun eq => hne (inj H.h.g.points hi hj eq)
  let r : Row (points S Y) (Y (q e).a) (Y (q e).b) (Y (q e).c) :=
    ⟨l,Y (q e).d,hl,nl,in_points me.1,in_points me.2.1,in_points me.2.2.1,in_points me.2.2.2,
      dist me.1 me.2.1 ne.1,dist me.1 me.2.2.1 ne.2.1,
      dist me.2.1 me.2.2.1 ne.2.2.2.1,dist me.1 me.2.2.2 ne.2.2.1,
      dist me.2.1 me.2.2.2 ne.2.2.2.2.1,dist me.2.2.1 me.2.2.2 ne.2.2.2.2.2,
      hz (.inl rfl),hz (.inr (.inl rfl)),hz (.inr (.inr (.inl rfl))),hz (.inr (.inr (.inr rfl)))⟩
  refine ⟨r,fun f hf => ?_⟩
  have mf := H.mem (List.mem_toFinset.mp hf)
  have hv (i : V) (hi : i ∈ S) (hi' : r.l (Y i) = 0) :
      i = (q e).a ∨ i = (q e).b ∨ i = (q e).c ∨ i = (q e).d := by
    rcases covered r hfew (in_points hi) hi' with a|b|c|d
    · exact .inl (inj H.h.g.points hi me.1 a)
    · exact .inr (.inl (inj H.h.g.points hi me.2.1 b))
    · exact .inr (.inr (.inl (inj H.h.g.points hi me.2.2.1 c)))
    exact .inr (.inr (.inr (inj H.h.g.points hi me.2.2.2 d)))
  obtain ⟨ha,hb,hc,hd⟩ := H.roles _ he'
  obtain ⟨ha',hb',hc',_⟩ := H.roles _ (List.mem_toFinset.mp hf)
  refine ⟨fun hfa => ?_,fun hfb => ?_,fun hfc => ?_⟩
  · have := hv _ mf.1 hfa
    exact congrArg Y (show (q f).a = (q e).a by grind)
  · have := hv _ mf.2.1 hfb
    exact congrArg Y (show (q f).b = (q e).b by grind)
  have := hv _ mf.2.2.1 hfc
  exact congrArg Y (show (q f).c = (q e).c by grind)

theorem Data.double (H : Data S E Y q role) (he : e ∈ E) {p : Form}
    (hz : p (Y (q e).a) = 0 ∧ p (Y (q e).b) = 0) :
    doubleZero (fun i => p (Y i) = 0) e := by
  have h1 : attends e (q e).a := (H.ord _ he).2 _ (.inl rfl)
  have h2 : attends e (q e).b := (H.ord _ he).2 _ (.inr (.inl rfl))
  rcases inner_of_attends h1 h2 (H.ord _ he).1.1 with h|h
  · exact ⟨_,h,hz⟩
  exact ⟨_,h,hz.2,hz.1⟩

theorem many (J : ℕ) :
    ∃ B M : ℕ, 0 < B ∧ ∀ {S : List V} {E : List (Quad V)} {Y : V → Pt}
        {q : Quad V → Four V} {role : V → Role} {label : V → ℂ × ℂ},
      Data S E Y q role → Additive S E q role label → M ≤ S.length →
      S.length^2 ≤ J * E.length →
      ∃ p ∈ C, p ≠ 0 ∧ S.length^2 ≤ B^2 * pop E (doubleZero (fun i => p (Y i) = 0)) := by
  obtain ⟨B,M,hb,pack⟩ := patches (E:=Quad V) (V:=V) (U:=ℂ × ℂ) 40 J
  refine ⟨B,M+1,hb,?_⟩
  intro S E Y q role label H add size dense
  have hv := List.toFinset_card_of_nodup H.h.nv
  have he := List.toFinset_card_of_nodup H.h.nd
  obtain ⟨P,hP⟩ := pack H.family (H.labels add) (by omega) (by rwa [he,hv])
  have hs : 0 < S.toFinset.card := by omega
  let _ : NeZero (128*S.toFinset.card) := ⟨by positivity⟩
  obtain ⟨R,hR⟩ := promote (Y:=Y) P H.family
    (fun _ hi _ hj => inj H.h.g.points (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj))
  obtain ⟨p,hp,np,large⟩ := cover R H.display B (by rwa [hR])
  refine ⟨p,hp,np,?_⟩
  rw [pop_filter]
  apply le_trans (Nat.pow_le_pow_left (show S.length ≤ 128 * S.toFinset.card by omega) _)
  apply large.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro e hx
  obtain ⟨hx',hx''⟩ := Finset.mem_filter.mp hx
  have e' := List.mem_toFinset.mp hx'
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨e',decide_eq_true (H.double e' hx'')⟩)

end CapNoAdd101

