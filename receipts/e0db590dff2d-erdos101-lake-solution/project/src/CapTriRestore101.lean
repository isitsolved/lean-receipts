import CapTriRows101
import CapStable101
namespace CapTriRestore101
open Classical Lean.Grind CapAD101 CapVal101 CapTriRows101
noncomputable section

set_option maxHeartbeats 1500000
variable {F R α ω:Type} [Field F] [Field R] {v:ω→Place F} {d:Divisors v}
  {E G:List (Quad α)} {V S:List α} {Y:α→XYZ→R}
  {ρ:Quad α→F} {i:α} {e:Quad α} {f:α→F} {T H n J:Nat}


variable {W:List α} {f':Quad α} {a b:α} {u r:Nat} {Z:List (Quad α)}

def Adj (E:List (Quad α)) (S:List α) (i:α) (e:Quad α) :=
  e∈E ∧ attends e i ∧ ∀b,attends e b → b≠i → b∈S

def Restored (V S:List α) (E:List (Quad α)) :=
  ∀i∈V,i∉S → ∃e f,Adj E S i e ∧ Adj E S i f ∧ e≠f

theorem determines (h:FrameGraph V E Y) (cheap:Cheap d ρ E T) (hr:Restored V S E) :
    Determines (Sol ρ E) V S := by
  intro f hf h₀ i hi
  by_cases hs:i∈S
  · exact h₀ i hs
  obtain ⟨e,_,⟨he,hat,old⟩,_⟩ := hr i hi hs
  obtain ⟨a,c,ha,na,hc,nc,r,t,_,_,hl⟩ := row (h.g.properE _ he) cheap he hat
  rw [hl _ hf,h₀ a (old a ha na),h₀ c (old c hc nc)]
  grind

theorem distinct (h:FrameGraph V E Y) (he:e∈E) (hf:f'∈E) (hn:e≠f')
    (ha:attends e a) (ha':attends f' a) (hb:attends e b) (hb':attends f' b) : a=b := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨c,hc,_,off⟩ := off_survivor h he hf hn ha' (inner_of_attends ha' hb' ne)
  obtain ⟨_,_,eq⟩ := collinear_span h.g h.col he (inner_of_attends ha hb ne) hc
  exact off (span_orient_zero eq)

theorem clean_adj (h:FrameGraph V E Y) (he:e∈E) (ha:attends e a)
    (h₀:¬∃b∈W,inner e a b) (hs:∀i∈V,i∉W → i∈S) : Adj E S a e := by
  refine ⟨he,ha,?_⟩
  intro b hb ne
  exact hs b (incident_mem h he hb) (fun hw=>h₀ ⟨b,hw,inner_of_attends ha hb ne.symm⟩)

theorem restore (h:FrameGraph V E Y) (hs:∀i∈V,i∉W → i∈S)
    (deg:minDeg V E r) (hr:2*W.length+2≤r) : Restored V S E := by
  intro i hi _
  obtain ⟨e,he,f,hf,ne,⟨ha,h₁⟩,hb,h₂⟩ := two_good_lines h W i (Nat.le_trans hr (deg _ hi))
  exact ⟨e,f,clean_adj h he ha h₁ hs,clean_adj h hf hb h₂ hs,ne⟩
theorem trim (h : FrameGraph V E Y) (hv : V.length ≤ n)
    (hu : 0<u) (hun : u≤n) (deg : minDeg V E (r+2*u)) (hr : 2≤r)
    (hz : 16*Z.length ≤ u*u) :
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      FrameGraph S G Y ∧ minDeg S G r ∧ Restored V S E ∧
      (∀ e ∈ G, e ∉ Z) ∧ E.length ≤ G.length+n*u := by
  let Heavy := fun a => u ≤ pop Z (fun e => attends e a)
  let W := V.filter (fun a => decide (Heavy a))
  let S := V.filter (fun a => decide (¬ Heavy a))
  let G := prune E W Z
  have hw (i : α) : i ∈ W ↔ i ∈ V ∧ Heavy i := by simp [W]
  have hs (i : α) : i ∈ S ↔ i ∈ V ∧ ¬Heavy i := by simp [S]
  have hmg : G.Sublist E := List.filter_sublist
  have hms : S.Sublist V := List.filter_sublist
  have part (i : α) (hi : i ∈ V) (hn : i ∉ W) : i ∈ S :=
    (hs i).mpr ⟨hi,fun hh => hn ((hw i).mpr ⟨hi,hh⟩)⟩
  have hu₁ : W.length*u ≤ 4*Z.length :=
    overloaded_few (h.nv.filter _) (fun _ ha => ((hw _).mp ha).2)
  have hwu : 4*W.length ≤ u := by
    apply Nat.le_of_mul_le_mul_right _ hu
    rw [Nat.mul_assoc]
    omega
  have mem (e : Quad α) (he : e ∈ G) (a : α) (ha : attends e a) : a ∈ S := by
    obtain ⟨he',_,hkeep⟩ := mem_prune.mp he
    exact part a (incident_mem h he' ha) (fun hmem => hkeep _ hmem ha)
  have hg : FrameGraph S G Y :=
    h.restrict hms hmg (fun e he =>
      ⟨mem _ he _ (Or.inl rfl),mem _ he _ (Or.inr (Or.inl rfl)),
       mem _ he _ (Or.inr (Or.inr (Or.inl rfl))),mem _ he _ (Or.inr (Or.inr (Or.inr rfl)))⟩)
  refine ⟨S,G,hms,hmg,hg,?_,restore h part deg (by omega),
    fun _ he => (mem_prune.mp he).2.1,?_⟩
  · intro a ha
    obtain ⟨hav,hnt⟩ := (hs _).mp ha
    have han : a ∉ W := fun h' => hnt ((hw a).mp h').2
    have h₀ := prune_local h Z han
    have h₁ := deg _ hav
    unfold Heavy at hnt
    unfold G
    omega
  · have hz' := Nat.mul_le_mul_left u hun
    have hwt := Nat.mul_le_mul_right n hwu
    rw [Nat.mul_assoc] at hwt
    have hw' := Nat.mul_le_mul_left W.length hv
    have ht := prune_total h Z W
    rw [Nat.mul_comm n u]
    unfold G
    omega


end
end CapTriRestore101
#print axioms CapTriRestore101.determines
#print axioms CapTriRestore101.distinct
#print axioms CapTriRestore101.restore
#print axioms CapTriRestore101.trim
