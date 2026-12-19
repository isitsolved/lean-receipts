import SignedDom104
import D3Tests104

/-! The mixed T, QR and normalization inputs to D3.G2.mass are proved
for arbitrary layer masks whose two weights sum to one at each signed cell. -/
namespace Erdos104.Anchor.Roster
open A0 A1 Finset Erdos104.Sampling Erdos104Valuation
open Erdos104C4.Link (Seats meters)
open Erdos104C4.FourEdge (edges)
open scoped Classical
noncomputable section
variable {α E X Y Z:Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {H:X→Y→Z→Prop} {l:Seats V A s H} {γ:ℝ}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  (r:Roster l) {d:Frame V A s P C k h γ}
  {T:Finset (Spot d.K)} {lo hi:Spot d.K→ℤ}

private theorem weights {ι:Type} {L:Finset ι} {u v:ι→ℝ}
    (total:∀t∈L,u t+v t=1) (f:ι→ℝ) :
    ∑t∈L,(u t+v t)*f t=∑t∈L,f t :=
  sum_congr rfl fun t ht=>by rw [total t ht,one_mul]

private theorem average {ι:Type} {L:Finset ι} {u v:ι→ℝ} (μ:Law A)
    (total:∀t∈L,u t+v t=1) (f:ι→A→ℝ) :
    ∑t∈L,(u t+v t)*μ.avg (f t)= μ.avg (fun e=>∑ t∈L,f t e) := by
  rw [weights total (fun t=>μ.avg (f t))]
  exact (μ.avg_sum L (fun e t=>f t e)).symm

theorem mixed (w:Frame.Window d T lo hi) (μ:Law A)
    {u v:d.Site→ℝ} (total:∀t∈cells T lo hi,u t+v t=1) :
    (∑t∈cells T lo hi,(u t+v t)*μ.avg (D3.T (r.primary d t) (r.secondary d t)))=0 ∧
    (∑t∈cells T lo hi,(u t+v t)*μ.avg (D3.qr (r.primary d t) (r.secondary d t)))=0 := by
  constructor
  · rw [average μ total (fun t=>D3.T (r.primary d t) (r.secondary d t))]
    apply Eq.trans _ (μ.avg_const 0)
    apply μ.avg_congr
    intro e
    obtain ⟨p,q,u⟩:=r.live e
    obtain ⟨a,b,c⟩:=r.apart e e
    change (∑ t∈cells T lo hi, (d.pair t (r.p e) (r.q e) +
      d.pair t (r.p e) (r.u e) + d.pair t (r.q e) (r.u e))/3)=0
    rw [←sum_div,sum_add_distrib,sum_add_distrib,w.zero p q a,w.zero p u b,w.zero q u c]
    norm_num
  rw [average μ total (fun t=>D3.qr (r.primary d t) (r.secondary d t))]
  apply Eq.trans _ (μ.avg_const 0)
  exact μ.avg_congr fun e=>w.zero (r.live e).2.1 (r.live e).2.2 (r.apart e e).2.2

def rawCoincidence (d:Frame V A s P C k h γ) (T:Finset (Spot d.K)) (l:Seats V A s H)
    [Fintype X] [Fintype Y] [Fintype Z] :=
  (∑x∈univ, ∑a∈edges H x univ univ, ∑p∈T,
    max (((ordAt p).ord (chord (d.p (l.q a.1)) (d.p (l.r a.2)))):ℝ) 0) / (2*(A.card:ℝ))

theorem coincidence [Fintype X] [Fintype Y] [Fintype Z]
    (w:Frame.Window d T lo hi) (ha:A.Nonempty)
    {u v:d.Site→ℝ} (total:∀t∈cells T lo hi,u t+v t=1) :
    ∑t∈cells T lo hi,(u t+v t)*(flat A ha).mass
      (D3.both (r.primary d t) (r.secondary d t))=2*rawCoincidence d T l := by
  simp_rw [←Law.avg_yes]
  rw [average (flat A ha) total
    (fun t=>Law.yes (D3.both (r.primary d t) (r.secondary d t))),flat_avg]
  have eq (e:A) :
      (∑t∈cells T lo hi,Law.yes (D3.both (r.primary d t) (r.secondary d t)) e)=
        ∑p∈T,max (((ordAt p).ord (chord (d.p (r.q e)) (d.p (r.u e)))):ℝ) 0 := by
    rw [← w.both (r.live e).2.1 (r.live e).2.2 (r.apart e e).2.2]
    apply sum_congr rfl
    intro t _
    exact congrArg D3.bit (propext (d.middle t (r.live e).2.1 (r.u e)))
  have full:=r.total_eq (fun _ y z=>∑p∈T,
    max (((ordAt p).ord (chord (d.p (l.q y)) (d.p (l.r z)))):ℝ) 0)
  unfold rawCoincidence
  rw [←full]
  simp_rw [eq]
  unfold Roster.q Roster.u
  ring

theorem joint (d:Frame V A s P C k h γ) (μ:Law A) (t:d.Site)
    {ε z:ℝ} (he:0≤ε) (left:(t.2:ℝ)<z) (right:z<(t.2:ℝ)+1)
    (clean:¬atypical μ (meters d.K t.1) (fun e=>(d.p (r.q e)).1)
      (fun e=>(d.p (r.q e)).2) ((d.m t.1:ℝ)+z) (-((d.m t.1:ℝ)+z)) ε) :
    D3.Joint μ (r.primary d t) (r.secondary d t) ε := by
  have law : D3.Joint μ (r.useName (d.left t)) (r.useName (d.right t)) ε :=
    D3.joint_of_disks he clean
      (fun i j=>(d.disks t (r.live i).2.1 (r.q j) left right).1)
      (fun i j=>(d.disks t (r.live i).2.1 (r.q j) left right).2)
  unfold primary secondary Frame.major Frame.minorLabel
  split
  · exact law.flip
  exact law

theorem calibrated [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq α]
    (D:Design A s V γ) (w:Frame.Window d T lo hi)
    {u v:d.Site→ℝ} (total:∀t∈cells T lo hi,u t+v t=1)
    (keep:∀t∈cells T lo hi,0≤u t) (drop:∀t∈cells T lo hi,0≤v t)
    {δ ε M:ℝ} (he:0<ε) (hd:0≤δ) (cut:D3.Works (1/γ^2) δ ε)
    (cost:M≤ε*d.S/192)
    (short:δ*(∑t∈cells T lo hi,u t)≤d.S/8)
    (key:d.Site→Frame.Name V)
    (omission:(∑t∈cells T lo hi,v t*(flat A D.links).avg
      (D3.J (r.primary d t) (r.secondary d t) (key t)))≤d.S/8)
    {c₁ c₂:d.Site→Frame.Name V→ℝ}
    (g₁:D3.G2 (flat A D.links) (cells T lo hi) u (r.primary d) (r.secondary d) c₁ M)
    (g₂:D3.G2 (flat A D.links) (cells T lo hi) u (r.secondary d) (r.primary d) c₂ M)
    (bad:d.Site→Prop) (few:(∑t∈cells T lo hi,u t*D3.bit (bad t)) ≤ d.S/32)
    (g₃:∀t∈cells T lo hi,0<u t → ¬bad t →
      D3.Joint (flat A D.links) (r.primary d t) (r.secondary d t) ε) :
    ε/32*d.S ≤ rawCoincidence d T l := by
  obtain ⟨zero,qr⟩:=r.mixed w (flat A D.links) total
  refine g₁.mass g₂ he cost bad g₃ few cut hd key v keep drop
    (fun t _=>r.cross d t) ?_ zero qr ?_ (r.coincidence w D.links total).le short omission
  · intro t _ _
    refine ⟨r.bounds D d t,?_⟩
    rw [r.norm d D t]
    exact (d.med.range D t).2
  rw [weights total (fun t=>D3.incidence (flat A D.links) (r.secondary d t))]
  simp_rw [r.norm d D]
  exact (w.volume D).1

end
end Erdos104.Anchor.Roster
#print axioms Erdos104.Anchor.Roster.mixed
#print axioms Erdos104.Anchor.Roster.coincidence
#print axioms Erdos104.Anchor.Roster.joint
#print axioms Erdos104.Anchor.Roster.calibrated
