import CapTriRows101
namespace CapTriKill101
open Classical Lean.Grind CapAD101 CapVal101 CapTriRows101
noncomputable section

set_option maxHeartbeats 1500000
variable {F R α ω:Type} [Field F] [Field R] {v:ω→Place F} {d:Divisors v}
  {E G:List (Quad α)} {V S:List α} {Y:α→XYZ→R}
  {ρ:Quad α→F} {i:α} {e:Quad α} {f:α→F} {T H n J:Nat}

variable {a b c:α} {r t z:F} {s:List Nat} {k L B:Nat} {U:α→Nat→F}

def Equation (d:Divisors v) (V:List α) (E:List (Quad α)) (ρ:Quad α→F) (T:Nat)
    (a b c:α) (r t:F) :=
  a∈V ∧ b∈V ∧ c∈V ∧ sizeH d r≤T ∧ sizeH d t≤T ∧
    ∀f,Sol ρ E f → f b=r*f a+t*f c

theorem detect (d:Divisors v) (g:GeometryGraph V E Y) (h:Cheap d ρ E T)
    (bad:¬Sol ρ E f) :
    ∃a b c,∃r t:F,Equation d V E ρ T a b c r t ∧ f b≠r*f a+t*f c := by
  apply Classical.byContradiction
  intro hn
  apply bad
  intro e he
  obtain ⟨ha,hb,hc,hd⟩ := g.vertices _ he
  have ht := (h _ he).2.2
  have hs : sizeH d (1-ρ e)≤T := by
    have := sizeH_sub d 1 (ρ e)
    rw [sizeH_one] at this
    omega
  constructor
  · exact Classical.byContradiction fun hm=>hn ⟨_,_,_,_,_,⟨ha,hc,hb,hs,ht,
      fun _ hf=>(hf _ he).1⟩,hm⟩
  · apply Classical.byContradiction
    intro hm
    exact hn ⟨_,_,_,0,0,⟨ha,hd,hb,by simp,by simp,fun _ hf=>by
      have := (hf _ he).2;grind⟩,by grind⟩

def Frame (d:Divisors v) (V:List α) (E:List (Quad α)) (ρ:Quad α→F) (B L:Nat) :=
  ∃s:List Nat,∃U:α→Nat→F,s.length≤B ∧ (∀k∈s,Sol ρ E (fun i=>U i k)) ∧
    Span ρ V E s U ∧ EntryBound d V s U L

/- Sparse-column elimination from CapKernelIX101 with the actual affine rows. -/
theorem remove_span (d : Divisors v) {a b c : α} {r t : F}
    (row : Equation d V E ρ T a b c r t)
    (sp : Span ρ V E s U) (hk : k ∈ s)
    (hn : rowResidual a b c r t U k ≠ 0) :
    Span ρ V E (s.erase k) (killColumn U (rowResidual a b c r t U) k) := by
  obtain ⟨ha,hb,hc,_,_,hrow⟩ := row
  intro f hf
  obtain ⟨w,hw⟩ := sp _ hf
  have he (i : α) (hi : i∈V) : f i=Combination s U w i := hw _ hi
  have hz : fs s (fun j => w j*rowResidual a b c r t U j) = 0 := by
    rw [residual_sum,←he _ ha,←he _ hb,←he _ hc,hrow _ hf]
    grind
  exact ⟨w,fun i hi => (he _ hi).trans (cut_combination _ _ _ hk hn hz i)⟩

theorem remove_height (d : Divisors v) {a b c : α} {r t : F}
    (row : Equation d V E ρ T a b c r t)
    (h : EntryBound d V s U L) (ht : T≤L) (hk : k ∈ s)
    (hn : rowResidual a b c r t U k ≠ 0) :
    EntryBound d V (s.erase k) (killColumn U (rowResidual a b c r t U) k) (12*L) := by
  obtain ⟨ha,hb,hc,hr,ht',_⟩ := row
  have hres (j : Nat) (hj : j∈s) : sizeH d (rowResidual a b c r t U j) ≤ 5*L := by
    unfold rowResidual
    apply Nat.le_trans (sizeH_sub d _ _)
    apply Nat.le_trans (Nat.add_le_add (h _ hb j hj) (sizeH_add d _ _))
    apply Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add
      (sizeH_mul d _ _) (sizeH_mul d _ _)))
    have := h _ ha j hj; have := h _ hc j hj
    omega
  intro i hi j hj'
  have hj := List.mem_of_mem_erase hj'
  let p := rowResidual a b c r t U
  have hd : sizeH d (U i k / p k) ≤ sizeH d (U i k) + sizeH d (p k) :=
    sizeH_solve d hn (by unfold p; grind)
  unfold killColumn
  apply Nat.le_trans (sizeH_sub d _ _)
  apply Nat.le_trans (Nat.add_le_add (h _ hi _ hj) (sizeH_mul d _ _))
  unfold p at hd
  have := hres k hk; have := hres j hj; have := h _ hi _ hk
  omega

/-- A low-height ambient spanning matrix need not itself consist of
solutions. Each violated row eliminates one column at bounded height
cost. No matrix inversion of unbounded dimension occurs. -/
theorem eliminate (d : Divisors v) (g : GeometryGraph V E Y)
    (hcost : Cheap d ρ E T)
    (sp : Span ρ V E s U) (hs : s.length≤B)
    (h : EntryBound d V s U L) (ht : T≤L) :
    Frame d V E ρ B (12^B*L) := by
  induction B generalizing L U s with
  | zero =>
    have he : s=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨s,U,hs,by simp [he],sp,by simp [EntryBound,he]⟩
  | succ B ih =>
    by_cases ok : ∀ k ∈ s, Sol ρ E (fun i => U i k)
    · have hpos : 0<12^(B+1) := Nat.pow_pos (by decide)
      have hmul : L≤12^(B+1)*L := by
        simpa using Nat.mul_le_mul_right L (show 1 ≤ 12^(B+1) from hpos)
      exact ⟨s,U,hs,ok,sp,fun i hi k hk => Nat.le_trans (h _ hi _ hk) hmul⟩
    have hx : ∃ k ∈ s, ¬ Sol ρ E (fun i => U i k) := by
      apply Classical.byContradiction; intro hh
      exact ok (fun k hk => Classical.byContradiction fun hb => hh ⟨k,hk,hb⟩)
    obtain ⟨k,hk,hbad⟩ := hx
    obtain ⟨a,b,c,r,t,row,hne⟩ := detect d g hcost hbad
    have hp : rowResidual a b c r t U k ≠ 0 := by unfold rowResidual; grind
    have hs' : (s.erase k).length ≤ B := by rw [List.length_erase_of_mem hk]; omega
    have fr := ih (remove_span d row sp hk hp) hs' (remove_height d row h ht hk hp) (by omega)
    obtain ⟨t,W,h₁,h₂,h₃,h₄⟩ := fr
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact ⟨t,W,by omega,h₂,h₃,h₄⟩


def anchor (J h:Nat) := 12^(width J)*(4+8*CapWindowIX101.windowRate J*h)

theorem px (a b m T:Nat) :
    m*(2*(2*T+2*(a*(1+2*T)*b))) ≤ m*(4+8*a*b)*(1+T) := by
  rw [Nat.mul_assoc m]
  apply Nat.mul_le_mul_left
  grind

theorem small_frame (res:CapWindowIX101.ConstantResidue d) (hz:0<sizeH d z)
    (place:CapWindowIX101.Placement d α) (h:FrameGraph V E Y)
    (deg:Degree V E J) (cheap:Cheap d ρ E T) :
    Frame d V E ρ (width J) (anchor J (sizeH d z)*(1+T)) := by
  obtain ⟨s,U,hs,sp,low⟩ := span_all res hz place h deg cheap
  obtain ⟨r,W,hr,sol,span,hw⟩ := eliminate d h.g cheap sp hs low (by unfold price;omega)
  refine ⟨r,W,hr,sol,span,?_⟩
  intro i hi k hk
  apply Nat.le_trans (hw _ hi _ hk)
  exact px _ _ _ _


end
end CapTriKill101
#print axioms CapTriKill101.detect
#print axioms CapTriKill101.eliminate
#print axioms CapTriKill101.small_frame
