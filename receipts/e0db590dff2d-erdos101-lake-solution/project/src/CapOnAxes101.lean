import CapNet101
import CapRecover101

noncomputable section
namespace CapCub101
open Classical CapNet101 CapHJGrid101
set_option maxHeartbeats 1200000
variable {E : Type} {M : Finset E} {n : ℕ} {a b c : E → Pt} {s : Finset Pt}

structure Display (s : Finset Pt) (M : Finset E) (a b c : E → Pt) : Prop where
  geo : Geo s
  few : Few L s 4
  line : ∀ e ∈ M, ∃ r : Row s (a e) (b e) (c e),
    ∀ f ∈ M, (r.l (a f) = 0 → a f = a e) ∧
      (r.l (b f) = 0 → b f = b e) ∧ (r.l (c f) = 0 → c f = c e)

variable (P : Patches M a b c 40 n) (g : Torus n)

def node (P : Patches M a b c 40 n) (g : Torus n) (i j : ℕ) : E :=
  P.edge (spot g P.k i j)
def ax (P : Patches M a b c 40 n) (g : Torus n) (i : ℕ) : Pt := a (node P g i 0)
def byy (P : Patches M a b c 40 n) (g : Torus n) (i : ℕ) : Pt := b (node P g 0 i)
def diagC (P : Patches M a b c 40 n) (g : Torus n) (i : ℕ) : Pt := c (node P g (i-1) 1)

theorem node_in (hg : g ∈ P.anchors) (i j : ℕ) (hi : i < 40) (hj : j < 40) :
    spot g P.k i j ∈ P.nodes := P.valid g hg ⟨i,hi⟩ ⟨j,hj⟩

theorem x_same {g' : Torus n} (hg : g ∈ P.anchors) (hg' : g' ∈ P.anchors)
    (he : g.1 = g'.1) (i : ℕ) (hi : i < 40) : ax P g i = ax P g' i := by
  exact (P.ra _ (node_in P g hg _ _ hi (by decide : 0 < 40))
    _ (node_in P g' hg' _ _ hi (by decide : 0 < 40))).mpr
    (congrArg (fun z => advance z P.k i) he)

theorem y_same {g' : Torus n} (hg : g ∈ P.anchors) (hg' : g' ∈ P.anchors)
    (he : g.2 = g'.2) (i : ℕ) (hi : i < 40) : byy P g i = byy P g' i := by
  exact (P.rb _ (node_in P g hg _ _ (by decide : 0 < 40) hi)
    _ (node_in P g' hg' _ _ (by decide : 0 < 40) hi)).mpr
    (congrArg (fun z => advance z P.k i) he)

variable [NeZero n]

theorem x_inj (hg : g ∈ P.anchors) : Set.InjOn (ax P g) {u | u < 40} := by
  intro i hi j hj he
  have eq := (P.ra _ (node_in P g hg _ _ hi (by decide : 0 < 40))
    _ (node_in P g hg _ _ hj (by decide : 0 < 40))).mp he
  change i < 40 at hi
  change j < 40 at hj
  exact (advance_eq g.1 (i:=i) (j:=j) P.pos P.nowrap (by omega) (by omega)).mp eq

theorem y_inj (hg : g ∈ P.anchors) : Set.InjOn (byy P g) {u | u < 40} := by
  intro i hi j hj he
  have eq := (P.rb _ (node_in P g hg _ _ (by decide : 0 < 40) hi)
    _ (node_in P g hg _ _ (by decide : 0 < 40) hj)).mp he
  change i < 40 at hi
  change j < 40 at hj
  exact (advance_eq g.2 (i:=i) (j:=j) P.pos P.nowrap (by omega) (by omega)).mp eq

theorem diag_inj (hg : g ∈ P.anchors) :
    Set.InjOn (diagC P g) {u | 1 ≤ u ∧ u ≤ 40} := by
  intro i hi j hj he
  change 1 ≤ i ∧ i ≤ 40 at hi
  change 1 ≤ j ∧ j ≤ 40 at hj
  have eq := (P.rc _ (node_in P g hg (i-1) 1 (by omega) (by decide))
    _ (node_in P g hg (j-1) 1 (by omega) (by decide))).mp he
  rw [diag,diag,Nat.sub_add_cancel hi.1,Nat.sub_add_cancel hj.1] at eq
  exact (advance_eq _ (i:=i) (j:=j) P.pos P.nowrap (by omega) (by omega)).mp eq

theorem patch (hg : g ∈ P.anchors) (h : Display s M a b c) :
    Patch s (ax P g) (byy P g) (diagC P g) := by
  refine ⟨h.geo,h.few,x_inj P g hg,y_inj P g hg,diag_inj P g hg,?_⟩
  intro i j k hi hj hk hk' hs
  have nh := node_in P g hg i j hi hj
  have mem : node P g i j ∈ M := P.mem _ nh
  have hrow := h.line _ mem
  have ha : a (node P g i j) = ax P g i :=
    (P.ra _ nh _ (node_in P g hg i 0 hi (by decide))).mpr rfl
  have hb : b (node P g i j) = byy P g j :=
    (P.rb _ nh _ (node_in P g hg 0 j (by decide) hj)).mpr rfl
  have hc : c (node P g i j) = diagC P g k := by
    apply (P.rc _ nh _ (node_in P g hg (k-1) 1 (by omega) (by decide))).mpr
    rw [diag,diag,Nat.sub_add_cancel hk,hs]
  rw [ha,hb,hc] at hrow
  obtain ⟨r,hr⟩ := hrow
  refine ⟨⟨r,?_,?_,?_⟩⟩
  · intro u hu hne hz
    have hm : node P g u 0 ∈ M := P.mem _ (node_in P g hg u 0 hu (by decide))
    exact hne (x_inj P g hg hu hi ((hr _ hm).1 hz))
  · intro u hu hne hz
    have hm : node P g 0 u ∈ M := P.mem _ (node_in P g hg 0 u (by decide) hu)
    exact hne (y_inj P g hg hu hj ((hr _ hm).2.1 hz))
  intro u hu hu' hne hz
  have hm : node P g (u-1) 1 ∈ M := P.mem _ (node_in P g hg (u-1) 1 (by omega) (by decide))
  exact hne (diag_inj P g hg ⟨hu,hu'⟩ ⟨hk,hk'⟩ ((hr _ hm).2.2 hz))

theorem spread_axes (hg : g ∈ P.anchors) (h : Display s M a b c)
    {p : Form} (hp : p ∈ C) (hz : Grown p (ax P g) (byy P g) (diagC P g) 40)
    {g' : Torus n} (hg' : g' ∈ P.anchors) (overlap : g.1 = g'.1 ∨ g.2 = g'.2) :
    Grown p (ax P g') (byy P g') (diagC P g') 40 := by
  have hh := patch P g' hg' h
  obtain ⟨q,hq,nq,hgq⟩ := hh.through
  have he : (∀ u < 40, p (ax P g' u) = 0) ∨ (∀ u < 40, p (byy P g' u) = 0) := by
    rcases overlap with h1|h2
    · exact .inl fun u hu => by rw [←x_same P g hg hg' h1 u hu]; exact hz.1 u hu
    exact .inr fun u hu => by rw [←y_same P g hg hg' h2 u hu]; exact hz.2.1 u hu
  obtain ⟨z,rfl⟩ := hh.recover hq nq hgq hp he
  exact ⟨fun u hu => by simp [hgq.1 u hu],fun u hu => by simp [hgq.2.1 u hu],
    fun u hu hu' => by simp [hgq.2.2 u hu hu']⟩

theorem on_axes (h : Display s M a b c) (hg : g ∈ P.anchors) :
    ∃ p ∈ C, p ≠ 0 ∧ ∀ g' ∈ P.anchors,
      (g.1,g'.2) ∈ P.anchors → p (a (P.edge g')) = 0 ∧ p (b (P.edge g')) = 0 := by
  obtain ⟨p,hp,np,hg0⟩ := (patch P g hg h).through
  refine ⟨p,hp,np,fun g' hg' hg'' => ?_⟩
  have h' := spread_axes P g hg h hp hg0 hg'' (.inl rfl)
  have h'' := spread_axes P _ hg'' h hp h' hg' (.inr rfl)
  have he : spot g' P.k 0 0 = g' := by simp [spot,advance]
  exact ⟨by simpa [ax,node,he] using h''.1 0 (by decide),
    by simpa [byy,node,he] using h''.2.1 0 (by decide)⟩

end CapCub101

