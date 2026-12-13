import CapChar101
import CapBin101

namespace CapNet101
open Classical CapBin101 CapHJGrid101
noncomputable section
variable {V E U : Type} {p n : ℕ}
set_option maxHeartbeats 800000

structure Family (L : Finset E) (S : Finset V) (a b c : E → V) : Prop where
  va : ∀ e ∈ L, a e ∈ S
  vb : ∀ e ∈ L, b e ∈ S
  vc : ∀ e ∈ L, c e ∈ S
  pair : ∀ e ∈ L, ∀ f ∈ L, a e = a f → b e = b f → e = f

variable {L : Finset E} {S : Finset V} {a b c : E → V}

structure Labels [Add U] (L : Finset E) (a b c : E → V) (x : V → U) : Prop where
  ia : ∀ e ∈ L, ∀ f ∈ L, x (a e) = x (a f) → a e = a f
  ib : ∀ e ∈ L, ∀ f ∈ L, x (b e) = x (b f) → b e = b f
  ic : ∀ e ∈ L, ∀ f ∈ L, x (c e) = x (c f) → c e = c f
  add : ∀ e ∈ L, x (a e) + x (b e) = x (c e)

structure Board (L : Finset E) (a b c : E → V) (n : ℕ) where
  nodes : Finset (Torus n)
  edge : Torus n → E
  mem : ∀ x ∈ nodes, edge x ∈ L
  ra : ∀ x ∈ nodes, ∀ y ∈ nodes, a (edge x) = a (edge y) ↔ x.1 = y.1
  rb : ∀ x ∈ nodes, ∀ y ∈ nodes, b (edge x) = b (edge y) ↔ x.2 = y.2
  rc : ∀ x ∈ nodes, ∀ y ∈ nodes, c (edge x) = c (edge y) ↔ x.1 + x.2 = y.1 + y.2

theorem reduce [AddCommGroup U] [Module ℚ U] {x : V → U}
    (H : Family L S a b c) (h : Labels L a b c x) (n : ℕ) :
    ∃ p : ℕ, n ≤ p ∧ p.Prime ∧ ∃ w : V → ZMod p, Labels L a b c w := by
  obtain ⟨p,hp,hq,w,hi,ha⟩ := CapChar101.labels S x n
  exact ⟨p,hp,hq,w,fun i h1 j h2 he => h.ia _ h1 _ h2 (hi _ (H.va i h1) _ (H.va j h2) he),
    fun i h1 j h2 he => h.ib _ h1 _ h2 (hi _ (H.vb i h1) _ (H.vb j h2) he),
    fun i h1 j h2 he => h.ic _ h1 _ h2 (hi _ (H.vc i h1) _ (H.vc j h2) he),
    fun e he => ha _ (H.va e he) _ (H.vb e he) _ (H.vc e he) (h.add e he)⟩

theorem split (L : Finset E) (Q : E → Fin 2 → Prop) (h : ∀ e ∈ L, ∃ i, Q e i) :
    ∃ i : Fin 2, ∃ T : Finset E, T ⊆ L ∧ L.card ≤ 2 * T.card ∧ ∀ e ∈ T, Q e i := by
  let S := L.filter (fun e => Q e 0)
  let T := L.filter (fun e => Q e 1)
  have sub : L ⊆ S ∪ T := by
    intro e he
    obtain ⟨i,hi⟩ := h e he
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨he,hi⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨he,hi⟩))
  have h' := (Finset.card_le_card sub).trans (Finset.card_union_le S T)
  by_cases hS : L.card ≤ 2 * S.card
  · exact ⟨0,S,Finset.filter_subset _ _,hS,fun _ he => (Finset.mem_filter.mp he).2⟩
  · exact ⟨1,T,Finset.filter_subset _ _,by omega,fun _ he => (Finset.mem_filter.mp he).2⟩

theorem board_of_bins [Nonempty E] (H : Family L S a b c)
    (F : Finset E) (hF : F ⊆ L) (g : V → ZMod n) (r : ZMod n)
    (ia : ∀ i ∈ F, ∀ j ∈ F, g (a i) = g (a j) → a i = a j)
    (ib : ∀ i ∈ F, ∀ j ∈ F, g (b i) = g (b j) → b i = b j)
    (ic : ∀ i ∈ F, ∀ j ∈ F, g (c i) = g (c j) → c i = c j)
    (hc : ∀ e ∈ F, g (c e) = g (a e) + g (b e) + r) :
    ∃ B : Board L a b c n, F.card = B.nodes.card := by
  let φ : E → Torus n := fun e => (g (a e),g (b e))
  have inj : Set.InjOn φ F := by
    intro i hi j hj he
    exact H.pair i (hF hi) j (hF hj) (ia i hi j hj (congrArg Prod.fst he))
      (ib i hi j hj (congrArg Prod.snd he))
  have ex (x : Torus n) : ∃ e, x ∈ F.image φ → e ∈ F ∧ φ e = x := by
    by_cases hx : x ∈ F.image φ
    · obtain ⟨e,he,h⟩ := Finset.mem_image.mp hx
      exact ⟨e,fun _ => ⟨he,h⟩⟩
    · exact ⟨Classical.arbitrary E,fun h => (hx h).elim⟩
  choose f hf using ex
  have jx (x y) (hx : x ∈ F.image φ) (hy : y ∈ F.image φ) :
      f x ∈ F ∧ f y ∈ F ∧ φ (f x) = x ∧ φ (f y) = y :=
    ⟨(hf x hx).1, (hf y hy).1, (hf x hx).2, (hf y hy).2⟩
  refine ⟨⟨F.image φ, f, fun x hx => hF (hf x hx).1, ?_, ?_, ?_⟩,
    (Finset.card_image_iff.mpr inj).symm⟩
  · intro x hx y hy
    obtain ⟨ha,hb,hx',hy'⟩ := jx x y hx hy
    rw [← show g (a (f x)) = x.1 from congrArg Prod.fst hx',
      ← show g (a (f y)) = y.1 from congrArg Prod.fst hy']
    exact ⟨congrArg g, ia _ ha _ hb⟩
  · intro x hx y hy
    obtain ⟨ha,hb,hx',hy'⟩ := jx x y hx hy
    rw [← show g (b (f x)) = x.2 from congrArg Prod.snd hx',
      ← show g (b (f y)) = y.2 from congrArg Prod.snd hy']
    exact ⟨congrArg g, ib _ ha _ hb⟩
  · intro x hx y hy
    obtain ⟨ha,hb,hx',hy'⟩ := jx x y hx hy
    have t (z) (hz : z ∈ F.image φ) : g (c (f z)) = z.1 + z.2 + r := by
      rw [hc _ (hf z hz).1]
      exact congrArg (fun w : Torus n => w.1+w.2+r) (hf z hz).2
    exact ⟨fun e => add_right_cancel ((t _ hx).symm.trans ((congrArg g e).trans (t _ hy))),
      fun e => ic _ ha _ hb ((t _ hx).trans ((congrArg (fun z => z+r) e).trans (t _ hy).symm))⟩

theorem board [Nonempty E] [AddCommGroup U] [Module ℚ U] [NeZero n] {x : V → U}
    (H : Family L S a b c) (h : Labels L a b c x) (hn : 128 * S.card ≤ n) :
    ∃ B : Board L a b c n, L.card ≤ 4 * B.nodes.card := by
  obtain ⟨p,hp,hpr,w,hW⟩ := reduce H h n
  let _ : Fact p.Prime := ⟨hpr⟩
  obtain ⟨k,F,hF,hL,hM⟩ := survive S L w a b c hn hp
  let g := fun z => bin n (k * w z)
  have add (e) (he : e ∈ F) : ∃ i : Fin 2, g (c e) = g (a e) + g (b e) + ↑i.val := by
    unfold g
    rw [← hW.add e (hF he), mul_add]
    exact carry _ _ _
  obtain ⟨i,T,hT,ht,he⟩ := split F _ add
  have iso (u v) (hu : sealed n S w k u) (hv : v ∈ S) (eq : g u = g v) : w u = w v :=
    hu v hv 0 0 (congrArg (fun z : ZMod n => z - ↑(0 : Fin 2).val) eq)
  obtain ⟨B,hB⟩ := board_of_bins H T (hT.trans hF) g (↑i.val)
    (fun _ hu _ hv eq => hW.ia _ (hF (hT hu)) _ (hF (hT hv))
      (iso _ _ (hM _ (hT hu)).1 (H.va _ (hF (hT hv))) eq))
    (fun _ hu _ hv eq => hW.ib _ (hF (hT hu)) _ (hF (hT hv))
      (iso _ _ (hM _ (hT hu)).2.1 (H.vb _ (hF (hT hv))) eq))
    (fun _ hu _ hv eq => hW.ic _ (hF (hT hu)) _ (hF (hT hv))
      (iso _ _ (hM _ (hT hu)).2.2 (H.vc _ (hF (hT hv))) eq)) he
  exact ⟨B, by omega⟩

def spot (g : Torus n) (k i j : ℕ) : Torus n := (advance g.1 k i, advance g.2 k j)

structure Patches (L : Finset E) (a b c : E → V) (t n : ℕ) extends Board L a b c n where
  anchors : Finset (Torus n)
  k : ℕ
  pos : 0 < k
  nowrap : 4 * k * t < n
  valid : ∀ g ∈ anchors, ∀ i j : Fin t, spot g k i.val j.val ∈ nodes

theorem patches [AddCommGroup U] [Module ℚ U] (t J : ℕ) [NeZero t] :
    ∃ B M : ℕ, 0 < B ∧ ∀ {L : Finset E} {S : Finset V} {a b c : E → V} {x : V → U},
      Family L S a b c → Labels L a b c x → M ≤ S.card → S.card^2 ≤ J * L.card →
      ∃ P : Patches L a b c t (128*S.card), (128*S.card)^2 ≤ B * P.anchors.card := by
  obtain ⟨m,B,hB,hm⟩ := abundance t (128^2 * (J+1) * 4) (by positivity)
  refine ⟨B, 4*m*t+1, hB, ?_⟩
  intro L S a b c x H h hS hL
  have hs : 0 < S.card := by omega
  let _ : NeZero (128*S.card) := ⟨by positivity⟩
  have hl : 0 < L.card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.mul_zero] at hL
    exact (Nat.not_le.mpr (pow_pos hs _)) hL
  let _ : Nonempty E := ⟨(Finset.card_pos.mp hl).choose⟩
  obtain ⟨Z,hZ⟩ := board (n:=128*S.card) H h (le_refl _)
  have hb : (128*S.card)^2 ≤ 128^2 * (J+1) * 4 * Z.nodes.card := calc
    _ = 128^2 * S.card^2 := mul_pow _ _ _
    _ ≤ 128^2 * ((J+1) * (4 * Z.nodes.card)) :=
      Nat.mul_le_mul_left _ (hL.trans (Nat.mul_le_mul (by omega) hZ))
    _ = _ := by ring
  let Q := fun g => g ∈ Z.nodes
  have hz : Finset.univ.filter Q = Z.nodes := by ext; simp [Q]
  obtain ⟨k,hk,hk',G,hG,hh⟩ := hm (128*S.card) inferInstance Q inferInstance (by rwa [hz])
  refine ⟨⟨Z,G,k,hk,?_,hh⟩,hG⟩
  have := Nat.mul_le_mul_right t (Nat.mul_le_mul_left 4 hk')
  omega

theorem diag (g : Torus n) (k i j : ℕ) :
    (spot g k i j).1 + (spot g k i j).2 = advance (g.1 + g.2) k (i+j) := by
  simp only [spot,advance,Nat.cast_mul,Nat.cast_add]
  ring

theorem advance_eq [NeZero n] (z : ZMod n) {k t i j : ℕ} (hp : 0 < k)
    (h : 4 * k * t < n) (hi : i ≤ 2*t) (hj : j ≤ 2*t) :
    advance z k i = advance z k j ↔ i = j := by
  have le {v} (hv : v ≤ 2*t) : 2 * k * v < n := calc
    _ ≤ 2 * k * (2 * t) := Nat.mul_le_mul_left _ hv
    _ = 4 * k * t := by ring
    _ < n := h
  refine ⟨fun e => ?_,by rintro rfl; rfl⟩
  have u := congrArg ZMod.val (add_left_cancel e)
  rw [ZMod.val_natCast_of_lt (le hi), ZMod.val_natCast_of_lt (le hj)] at u
  exact Nat.eq_of_mul_eq_mul_left (by positivity) u

end
end CapNet101

