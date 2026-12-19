import CapPeriphery101

/-!
# From a real projective frame to the original parametrized affine input

The choice of a chart preserves every mark, its full four-element incidence list
as a set, and the exclusion of five collinear physical points. The diagram's
complex affine coordinates are not used to realize the physical frame.
-/
namespace CapRealify101
open Classical CapPeriphery101 CapVal101 CapPlane101 CapRecords101 CapSupply101
open CapAD101 (Quad pop proper)
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type} {S:List V} {E:List (Quad V)} {Y:V→XYZ→ℝ}
  {a b c:V} {e:Quad V} {u v:ℝ}

def weight (Y:V→XYZ→ℝ) (u v:ℝ) (a:V) := Y a 0 + u*Y a 1 + v*Y a 2

theorem choose_chart (h:DistinctPoints S Y) :
    ∃ u v:ℝ,∀ a∈S,weight Y u v a≠0 := by
  obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset
    (S.map (fun a => (-Y a 0)/Y a 1)).toFinset
  obtain ⟨v,hv⟩ := Infinite.exists_notMem_finset
    (S.map (fun a => -(Y a 0+u*Y a 1)/Y a 2)).toFinset
  refine ⟨u,v,?_⟩
  intro a ha hz
  unfold weight at hz
  by_cases h2:Y a 2≠0
  · apply hv
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,(div_eq_iff h2).mpr (by linarith)⟩)
  push Not at h2
  rw [h2,mul_zero,add_zero] at hz
  by_cases h1:Y a 1≠0
  · apply hu
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,(div_eq_iff h1).mpr (by linarith)⟩)
  push Not at h1
  rw [h1,mul_zero,add_zero] at hz
  obtain ⟨i,hi⟩ := h.nz _ ha
  have h3 := CapVal101.coord_mem i
  simp [CapVal101.coordList] at h3
  rcases h3 with rfl|rfl|rfl <;> contradiction

structure Chart (Y:V→XYZ→ℝ) (S:List V) where
  s : ℝ
  t : ℝ
  good : ∀a∈S,weight Y s t a≠0

namespace Chart
variable (w:Chart Y S)
def x (w:Chart Y S) (a:V) := Y a 1/weight Y w.s w.t a
def y (w:Chart Y S) (a:V) := Y a 2/weight Y w.s w.t a

theorem points (h:DistinctPoints S Y) : Points S w.x w.y := by
  intro a ha b hb hx hy
  have h1 := (div_eq_div_iff (w.good a ha) (w.good b hb)).mp hx
  have h2 := (div_eq_div_iff (w.good a ha) (w.good b hb)).mp hy
  by_contra hne
  obtain ⟨i,j,hij⟩ := h.distinct a ha b hb hne
  have all (k:XYZ) : Y a k * weight Y w.s w.t b = Y b k * weight Y w.s w.t a := by
    have h3 := coord_mem k
    simp [coordList] at h3
    rcases h3 with rfl|rfl|rfl
    · unfold weight at *
      linear_combination -w.s*h1-w.t*h2
    · exact h1
    · exact h2
  apply hij
  apply mul_right_cancel₀ (w.good _ hb)
  unfold wedge
  linear_combination Y b j*all i - Y b i*all j

theorem zero_iff (ha:a∈S) (hb:b∈S) (hc:c∈S) :
    orient3 (Y c) (Y a) (Y b)=0 ↔
     (w.x b-w.x a)*(w.y c-w.y a)-(w.y b-w.y a)*(w.x c-w.x a)=0 := by
  have h₁ := w.good a ha
  have h₂ := w.good b hb
  have h₃ := w.good c hc
  have eq : orient3 (Y c) (Y a) (Y b)=
      weight Y w.s w.t a * weight Y w.s w.t b * weight Y w.s w.t c *
      ((w.x b-w.x a)*(w.y c-w.y a)-(w.y b-w.y a)*(w.x c-w.x a)) := by
    unfold x y
    field_simp
    unfold weight orient3 wedge
    ring
  rw [eq,mul_eq_zero,or_iff_right (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)]

theorem nofive (hn:S.Nodup) (h:ThinLines S Y) {U:List V} (hs:U.Sublist S) (hu:U.length=5) :
    ¬Parametric w.x w.y U := by
  rintro ⟨X,Z,dx,dy,inc⟩
  have ex : ∃a∈U,∃b∈U,a≠b := by
    have nd := hn.sublist hs
    obtain _|⟨a,_|⟨b,l⟩⟩ := U
    · simp at hu
    · simp at hu
    exact ⟨a,by simp,b,by simp,(List.nodup_cons.mp nd).1 ∘ (fun e => List.mem_cons.mpr (.inl e))⟩
  obtain ⟨a,ha,b,hb,ne⟩ := ex
  have th := h a (hs.subset ha) b (hs.subset hb) ne
  rw [pop_filter] at th
  have le : U.length≤4 := by
    refine le_trans (CapAD101.length_sub (hn.sublist hs) ?_) th
    intro z hz
    refine List.mem_filter.mpr ⟨hs.subset hz,decide_eq_true ?_⟩
    apply (w.zero_iff (hs.subset ha) (hs.subset hb) (hs.subset hz)).mpr
    obtain ⟨r,ra,rb⟩ := inc a ha
    obtain ⟨s,sa,sb⟩ := inc b hb
    obtain ⟨t,ta,tb⟩ := inc z hz
    rw [ra,rb,sa,sb,ta,tb]
    ring
  omega

def line (w:Chart Y S) (e:Quad V) : ParamLine ℝ :=
  if ne:w.x e.a≠w.x e.b ∨ w.y e.a≠w.y e.b then
    ParamLine.ofPair w.x w.y e.a e.b ne
  else ⟨0,0,1,0,.inl (by norm_num)⟩

theorem line_iff (h:FrameGraph S E Y) (he:e∈E) (hc:c∈S) :
    (w.line e).atPoint w.x w.y c ↔ orient3 (Y c) (Y e.a) (Y e.b)=0 := by
  have hv := h.g.vertices e he
  have hp := h.g.properE e he
  have ne : w.x e.a≠w.x e.b ∨ w.y e.a≠w.y e.b := by
    by_contra! eq
    have hh := w.points h.g.points _ hv.1 _ hv.2.1 eq.1 eq.2
    simp [proper,hh] at hp
  rw [ParamLine.atPoint_iff, line,dif_pos ne,w.zero_iff hv.1 hv.2.1 hc]
  simp only [On,ParamLine.equation,ParamLine.ofPair]
  constructor <;> intro hz <;> linarith

theorem mem_inc (h:FrameGraph S E Y) (he:e∈E) (hc:attends e c) :
    c∈S ∧ (w.line e).atPoint w.x w.y c := by
  have hv := h.g.vertices e he
  have mem : c∈S := by
    rcases hc with rfl|rfl|rfl|rfl <;> tauto
  obtain ⟨r,t,ht⟩ := h.col e he c hc
  exact ⟨mem,(w.line_iff h he mem).mpr (span_orient_zero ht)⟩

theorem lines (h:FrameGraph S E Y) : Lines E w.line := by
  intro e he f hf hsame
  by_contra ne
  obtain ⟨z,hz,nz⟩ := h.apart e he f hf ne
  obtain ⟨mz,inc⟩ := w.mem_inc h he hz
  exact nz ((w.line_iff h hf mz).mp ((hsame (w.x z) (w.y z)).mp inc))

theorem upper (h:FrameGraph S E Y) (thin:ThinLines S Y) (he:e∈E) :
    (lineHits S w.x w.y (w.line e)).length ≤ 4 := by
  have hv := h.g.vertices e he
  have ne : e.a≠e.b := by
    have hp := h.g.properE e he
    intro eq
    simp [proper,eq] at hp
  have hh := thin _ hv.1 _ hv.2.1 ne
  rw [pop_filter] at hh
  refine le_trans (CapAD101.length_sub (h.nv.filter _) ?_) hh
  intro z hz
  obtain ⟨mz,inc⟩ := List.mem_filter.mp hz
  exact List.mem_filter.mpr ⟨mz,decide_eq_true ((w.line_iff h he mz).mp (of_decide_eq_true inc))⟩

theorem hit (h:FrameGraph S E Y) (he:e∈E) (hc:c∈[e.a,e.b,e.c,e.d]) :
    c∈lineHits S w.x w.y (w.line e) := by
  obtain ⟨mem,inc⟩ := w.mem_inc h he (by simpa [attends] using hc)
  exact List.mem_filter.mpr ⟨mem,decide_eq_true inc⟩

theorem four (h:FrameGraph S E Y) (thin:ThinLines S Y) (he:e∈E) :
    (lineHits S w.x w.y (w.line e)).length = 4 :=
  le_antisymm (w.upper h thin he) (CapAD101.length_sub (h.g.properE e he) (fun _ hv => w.hit h he hv))

theorem hits (h:FrameGraph S E Y) (thin:ThinLines S Y) (he:e∈E) (z:V) :
    z∈lineHits S w.x w.y (w.line e) ↔ attends e z := by
  refine ⟨fun hz => ?_,fun ha => w.hit h he (by simpa [attends] using ha)⟩
  by_contra hn
  have nd : [z,e.a,e.b,e.c,e.d].Nodup :=
    List.nodup_cons.mpr ⟨by simpa [attends] using hn, h.g.properE e he⟩
  have bad := le_trans (CapAD101.length_sub nd (fun c hc =>
    (List.mem_cons.mp hc).elim (fun hcz => hcz.symm ▸ hz) (fun hce => w.hit h he hce))) (w.upper h thin he)
  contradiction

end Chart

theorem original (h:FrameGraph S E Y) (thin:ThinLines S Y) :
    ∃o:Original V (Quad V) ℝ, o.s=S ∧ o.lines=E ∧
      ∀e∈E, ∀z, z∈lineHits o.s o.x o.y (o.L e) ↔ attends e z := by
  obtain ⟨s,t,good⟩ := choose_chart h.g.points
  let w : Chart Y S := ⟨s,t,good⟩
  refine ⟨⟨S,E,w.line,w.x,w.y,⟨h.nv,w.points h.g.points,fun _ hs hu => w.nofive h.nv thin hs hu,
    h.nd,w.lines h,fun _ he => w.four h thin he⟩⟩,rfl,rfl,?_⟩
  exact fun _ he z => w.hits h thin he z

end
end CapRealify101

