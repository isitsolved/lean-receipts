module
public import Localisation_I_CellLimit_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : Spec} (μ : Law d)

theorem one_entry (nd : siteRandom μ.P) (i : Index d) (good : Base d → Prop)
    (hg : ∀ᵐ w ∂μ.P, good w) :
    ∀ᵐ w ∂μ.P, ∃ η, good η ∧ η.2 = w.2 ∧ diffSite i w.1 η.1 := by
  let rebuild := fun z : Base d × ℝ => (Function.update z.1.1 i z.2, z.1.2)
  have mr : Measurable rebuild :=
    (measurable_update'.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      measurable_fst.snd
  have mx : Measurable (rest (β := Hop d) i) :=
    (measurable_update'.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ))))).prodMk
      measurable_snd
  have back : ∀ w, rebuild (rest i w,w.1 i) = w := by
    intro w; simp [rebuild,rest,Function.update_idem]
  have he := refreshConditional mx (Y := fun ω => ω.1 i) (by fun_prop) mr back (nd i) hg
  filter_upwards [he] with ω hw
  obtain ⟨a,ha,g⟩ := hw
  refine ⟨rebuild (rest i ω,a),g,rfl,by simpa [rebuild,rest] using ha,?_⟩
  intro k hk; simp [rebuild,rest,Function.update_of_ne hk]

def worldD (w : World d) := domainAt (readWorld w)
def worldH (w : World d) := operatorAt Hop.L (readWorld w)

theorem partners (nd : siteRandom μ.P) :
    Partners (liftLaw μ).P (Perturbs worldD worldH site) := by
  intro i good hg
  apply (all_orbitals μ _).mpr
  intro b
  let a : Index d := (0,b)
  have e := one_entry μ nd (i+a) (fun w => good (w,b)) ((all_orbitals μ good).mp hg b)
  filter_upwards [e] with w hw
  obtain ⟨η,hη,hL,hΔ⟩ := hw
  refine ⟨(η,b),hη,?_⟩
  have h : diffSite i (readWorld (w,b)).1 (readWorld (η,b)).1 :=
    ⟨hΔ.1,fun k hk => hΔ.2 (k+a) (fun eq => hk (add_right_cancel eq))⟩
  have same : (readWorld (η,b)).2 = (readWorld (w,b)).2 := congrArg (translate a) hL
  have p := changeHam (readWorld (w,b)).2.L one_ne_zero i _ _ h
  unfold Perturbs worldD worldH domainAt operatorAt
  rw [same]
  exact p

theorem lifted (nd : siteRandom μ.P) :
    (∀ j : Fin d.dim, (ensModelAction (liftLaw μ) 1 j).Q = 0) ∧
    (∀ᵐ ω ∂(liftLaw μ).P, (∀ j : Fin d.dim,
      Strong (avg 1 j ω) 0 ∧ ZeroTransport (pos j) (flow 1 ω)) ∧
      Radial pos (flow 1 ω)) := by
  let ν := liftLaw μ
  choose W h using fun j : Fin d.dim => ensProjection_field ν 1 j
  let trace := fun j => ensRealise ν 1 j (W j) (h j).1 (h j).2
  have iv := ae_all_iff.mpr fun j => (trace j).invariant (X := pos j) (B := speed j)
    (Eventually.of_forall fun ω => ⟨motion 1 j ω,group 1 ω,avgBound 1 j ω⟩)
  have out : Conclusion ν.P pos (flow 1) (avg 1) (fun j => (W j).val) := by
    apply conditionalOfTrace (B := fun j => speed j + speed j) (partners μ nd)
      (fun t x i => meas_at ((regularU d 1 t).meas x) i) (fun j => (trace j).columns)
    filter_upwards [iv] with ω hw
    refine ⟨domDense _,solves 1 ω,?_,fun j => ⟨motion 1 j ω,hw j⟩⟩
    intro x hx y hy
    unfold worldH worldD domainAt operatorAt at *
    rw [ham,ham,inner_add_left,inner_add_right,(readWorld ω).2.real.sym,diagSymm _ x hx y hy]
  exact ⟨fun j => (trace j).projection 0 (out.1.mono fun _ hh => (hh.1 j).1),
    out.1.mono fun ω hh => ⟨fun j => (hh.1 j).2,hh.2⟩⟩

#print axioms partners
#print axioms lifted
end Ballistic.Cell
