import CapShortGauge101
/-!
# A dense survivor with short, simultaneous gauges

Delete labels below a degree threshold fixed in units of the original
list size. This avoids losses at integer cutoffs. The deletion is adapted
from CapPrune101.heavy_trim, with arbitrary row index and no off-line
or reinsertion requirements.
-/
namespace CapShortGauge101
open Classical CapAD101
open CapVal101 (attends UniquePairs Degree Walk)
noncomputable section
variable {F α ι : Type} [Field F]
  {V S W : List α} {a b c : α} {X : α → ι → F}
  {E G Z : List (Quad α)} {e f : Quad α} {m k r n u J N : Nat}

structure Marked (V : List α) (E : List (Quad α)) (X : α → ι → F) : Prop where
  g : GeometryGraph V E X
  col : CollinearRows X E
  nv : V.Nodup
  nd : E.Nodup
  uq : UniquePairs E

theorem Marked.restrict (h : Marked V E X) (hs : S.Sublist V)
    (hg : G.Sublist E) (hv : ∀ e ∈ G, e.a ∈ S ∧ e.b ∈ S ∧ e.c ∈ S ∧ e.d ∈ S) :
    Marked S G X :=
  ⟨⟨fun _ ha _ hb => h.g.apart _ (hs.subset ha) _ (hs.subset hb),
    fun _ he => h.g.properE _ (hg.subset he),hv⟩,
    fun _ he => h.col _ (hg.subset he),h.nv.sublist hs,h.nd.sublist hg,
    fun _ he _ hf => h.uq _ (hg.subset he) _ (hg.subset hf)⟩

theorem Marked.sub (h : Marked V E X) (hg : G.Sublist E) :
    Marked V G X :=
  h.restrict (List.Sublist.refl V) hg (fun e he => h.g.vertices e (hg.subset he))

def Threshold (V : List α) (E : List (Quad α)) (J N : Nat) :=
  ∀ a ∈ V, N ≤ J*pop E (fun e => attends e a)

theorem heavy_trim (h : Marked V E X) (J N : Nat) :
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      Marked S G X ∧ Threshold S G J N ∧ J * E.length ≤ J * G.length + N * V.length := by
  induction hv : V.length using Nat.strongRecOn generalizing V E with
  | ind n ih =>
    by_cases hdeg : Threshold V E J N
    · exact ⟨V,E,List.Sublist.refl _,List.Sublist.refl _,h,hdeg,by omega⟩
    have hex : ∃ a ∈ V, J * pop E (fun e => attends e a) < N := by
      apply Classical.byContradiction; intro hx
      exact hdeg (fun a ha => Nat.le_of_not_gt fun hl => hx ⟨a,ha,hl⟩)
    obtain ⟨a,ha,hl⟩ := hex
    let S := V.erase a
    let G := E.filter (fun e => decide (¬ attends e a))
    have hs : S.Sublist V := List.erase_sublist
    have hg : G.Sublist E := List.filter_sublist
    have hr : Marked S G X := by
      apply h.restrict hs hg
      intro e he
      obtain ⟨he',hh⟩ := List.mem_filter.mp he
      have hne : ¬ attends e a := of_decide_eq_true hh
      have := h.g.vertices _ he'
      simp only [S,h.nv.mem_erase_iff]
      unfold attends at hne
      grind
    have len : S.length+1=n := by
      have := List.length_pos_of_mem ha
      rw [show S=V.erase a from rfl,List.length_erase_of_mem ha]
      omega
    obtain ⟨U,H,hU,hH,hh,hd,hbound⟩ := ih S.length (by omega) hr rfl
    refine ⟨U,H,hU.trans hs,hH.trans hg,hh,hd,?_⟩
    have hcost : pop E (fun e => attends e a)+G.length=E.length :=
      pop_complement E (fun e => attends e a)
    rw [←len,Nat.mul_succ,←hcost,Nat.mul_add]
    omega



theorem dense_trim (h:Marked V E X) (hd:V.length^2 ≤ J*E.length) :
    ∃S:List α,∃G:List (Quad α),S.Sublist V ∧ G.Sublist E ∧ Marked S G X ∧
      Degree S G (2*J) ∧ V.length^2 ≤ (2*J)*G.length := by
  obtain ⟨S,G,hs,hg,hm,ht,hb⟩ := heavy_trim h (2*J) V.length
  refine ⟨S,G,hs,hg,hm,fun a ha => hs.length_le.trans (ht a ha),?_⟩
  rw [Nat.mul_assoc 2 J E.length,←sq] at hb
  omega

theorem dense_gauge (h:Marked V E X) (hd:V.length^2 ≤ J*E.length) :
    ∃S:List α,∃G:List (Quad α),S.Sublist V ∧ G.Sublist E ∧ Marked S G X ∧
      V.length^2 ≤ (2*J)*G.length ∧ ∃σ:α→F,ShortGauge X G σ (12*J+1) := by
  obtain ⟨S,G,hs,hg,hm,deg,hb⟩ := dense_trim h hd
  refine ⟨S,G,hs,hg,hm,hb,?_⟩
  rw [show 12*J+1=6*(2*J)+1 by omega]
  exact short_gauge hm.g hm.col hm.nd hm.uq deg

/-- An arbitrary set of bad marks can be excluded once before trimming.
All estimates on the output still refer to the initial list size. -/
theorem clean_gauge {U:List (Quad α)} {bad:Quad α→Prop}
    (h:Marked V E X) (hd:V.length^2 ≤ J*E.length) (hE:E.Sublist U)
    (hb:2*pop U bad ≤ E.length) :
    ∃S:List α,∃G:List (Quad α),S.Sublist V ∧ G.Sublist E ∧ Marked S G X ∧
      (∀e∈G,¬bad e) ∧ V.length^2 ≤ (4*J)*G.length ∧
      ∃σ:α→F,ShortGauge X G σ (24*J+1) := by
  let Z := E.filter (fun e => decide (¬bad e))
  have hz : Z.Sublist E := List.filter_sublist
  have hp : pop E bad ≤ pop U bad := mass_subset h.nd (fun _ ha => hE.subset ha) _
  have ht : pop E bad+Z.length=E.length := pop_complement E bad
  have hd' : V.length^2 ≤ (2*J)*Z.length := by
    apply hd.trans
    rw [mul_comm 2 J,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨S,G,hs,hg,hm,hn,σ,hσ⟩ := dense_gauge (h.sub hz) hd'
  refine ⟨S,G,hs,hg.trans hz,hm,?_,?_,σ,?_⟩
  · exact fun e he => of_decide_eq_true (List.mem_filter.mp (hg.subset he)).2
  · rw [show 4*J=2*(2*J) by omega]
    exact hn
  · rw [show 24*J=12*(2*J) by omega]
    exact hσ

end
end CapShortGauge101

