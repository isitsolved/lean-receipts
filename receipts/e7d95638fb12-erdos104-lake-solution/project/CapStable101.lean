import CapPrune101

/- Stable core extraction. No stability or uniform rank hypothesis remains
in stable_from_IX; the arithmetic survivor frame (IX) is still an input. -/

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α : Type} [Field F]
  {V S : List α} {X : α → XYZ → F} {E G : List (Quad α)}
  {B C J K M L T n u r j z : Nat}

def pruneBudget (T : Nat) := 64*T*T

def RankBound (X : α → XYZ → F) (J B : Nat) :=
  ∀ S G, FrameGraph S G X → Degree S G J → solrank X G S ≤ B

theorem prune_small (hT : 0<T) (hto : n ≤ 2*T*u)
    (hz : pruneBudget T*z ≤ n*n) : 16*z ≤ u*u := by
  have h₁ := Nat.le_trans hz (Nat.mul_le_mul hto hto)
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*T*T from
    Nat.mul_pos (Nat.mul_pos (by decide) hT) hT)
  unfold pruneBudget at h₁
  grind

theorem degree_by_size (hd : minDeg S G r) (hs : S.length ≤ n)
    (hr : n ≤ J*r) : Degree S G J :=
  fun _ ha => Nat.le_trans hs (Nat.le_trans hr (Nat.mul_le_mul_left _ (hd _ ha)))

/-- If stability fails, a simultaneous cut increases the actual scalar
kernel rank, while costing at most nu marks. -/
theorem stable_or_growth (h : FrameGraph V E X) (hv : V.length ≤ n)
    (hu : 0<u) (hun : u≤n) (deg : minDeg V E (r+2*u)) (hr : 2≤r)
    (hd : n ≤ J*r) (hT : 0<T) (hto : n ≤ 2*T*u)
    (bad : ¬ StableCore V E X (pruneBudget T) J) :
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      FrameGraph S G X ∧ minDeg S G r ∧ E.length ≤ G.length+n*u ∧
      solrank X E V < solrank X G S := by
  apply Classical.byContradiction; intro hno
  apply bad
  intro Z _ hz
  have hsize := Nat.le_trans hz (Nat.le_trans (count_marks h) (Nat.mul_le_mul hv hv))
  obtain ⟨S,G,hs,hg,h',md,back,off,loss⟩ :=
    static_pruning h hv hu hun deg hr (prune_small hT hto hsize)
  refine ⟨S,G,hs,hg,off,h'.g.vertices,degree_by_size md (Nat.le_trans hs.length_le hv) hd,
    back,?_⟩
  exact Classical.byContradiction fun hn => hno ⟨S,G,hs,hg,h',md,loss,
    rank_increase hs.subset hg.subset back hn⟩

theorem stable_descent (bound : RankBound X J B)
    (h : FrameGraph V E X) (hv : V.length ≤ n)
    (hu : 0<u) (hun : u≤n) (hr : 2≤r) (hd : n ≤ J*r)
    (hT : 0<T) (hto : n ≤ 2*T*u)
    (deg : minDeg V E (r+2*(j+1)*u))
    (rank : B ≤ solrank X E V + j) :
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      FrameGraph S G X ∧ StableCore S G X (pruneBudget T) J ∧
      E.length ≤ G.length+j*(n*u) := by
  induction j using Nat.strongRecOn generalizing V E with
  | ind j ih =>
    by_cases core : StableCore V E X (pruneBudget T) J
    · exact ⟨V,E,List.Sublist.refl _,List.Sublist.refl _,h,core,by omega⟩
    have d : minDeg V E (r+2*j*u+2*u) := by
      rw [show r+2*j*u+2*u=r+2*(j+1)*u by grind]
      exact deg
    have hd' := Nat.le_trans hd (Nat.mul_le_mul_left J (Nat.le_add_right r (2*j*u)))
    obtain ⟨S,G,hs,hg,h',md,loss,hgrow⟩ :=
      stable_or_growth h hv hu hun d (by omega) hd' hT hto core
    have hs' := Nat.le_trans hs.length_le hv
    have hrk := bound S G h' (degree_by_size md hs' hd')
    have hj : (j-1)+1=j := by omega
    obtain ⟨U,A,hU,hA,h'',st,hc⟩ := ih (j-1) (by omega) h' hs' (by rwa [hj]) (by omega)
    refine ⟨U,A,hU.trans hs,hA.trans hg,h'',st,?_⟩
    have hup : j*(n*u)=(j-1)*(n*u)+n*u := by
      rw [←Nat.succ_mul,show (j-1).succ=j from hj]
    omega

def pruneJ (M L : Nat) := 8*M*L
def pruneScale (M L B : Nat) := pruneJ M L*(B+1)
def pruneK (M L B : Nat) := pruneBudget (pruneScale M L B)

theorem floor_scale (hT : 0<T) (hn : T≤n) :
    0<n/T ∧ n/T≤n ∧ T*(n/T)≤n ∧ n≤2*T*(n/T) := by
  have h₀ := Nat.div_pos hn hT
  have h₁ := Nat.mul_div_le n T
  have h₂ := Nat.lt_mul_div_succ n hT
  have h₃ := Nat.mul_le_mul_left T (show n/T+1 ≤ 2*(n/T) by omega)
  refine ⟨h₀,Nat.div_le_self _ _,h₁,?_⟩
  rw [show 2*T*(n/T) = T*(2*(n/T)) by grind]
  omega

theorem stable_loss {e a g : Nat} (hM : 0<M) (hdense : n*n ≤ M*e)
    (hu : pruneScale M L B*u ≤ n)
    (h₀ : e ≤ g + (2*(B+1)*u + 2*(B+1)*u)*n)
    (h₁ : g ≤ a + B*(n*u)) :
    L*(e-a) ≤ e := by
  have hδ : e-a ≤ 8*(B+1)*u*n := by
    have h₀' : (2*(B+1)*u + 2*(B+1)*u)*n + B*(n*u) + (3*B+4)*u*n =
        8*(B+1)*u*n := by grind
    omega
  have h₂ := Nat.le_trans (Nat.mul_le_mul_right n hu) hdense
  apply Nat.le_of_mul_le_mul_left _ hM
  apply Nat.le_trans (Nat.mul_le_mul_left M (Nat.mul_le_mul_left L hδ))
  unfold pruneScale pruneJ at h₂
  grind

/-- Constants are chosen without circularity: J depends on density and
accuracy only. The rank bound B at this J then fixes the scale and
inverse deletion fraction K. -/
theorem extract_from_rank (h : FrameGraph V E X) (hM : 0<M) (hL : 0<L)
    (hdense : V.length^2 ≤ M*E.length)
    (hn : pruneScale M L B ≤ V.length) (bound : RankBound X (pruneJ M L) B) :
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      FrameGraph S G X ∧ StableCore S G X (pruneK M L B) (pruneJ M L) ∧
      L*(E.length-G.length) ≤ E.length := by
  let T := pruneScale M L B
  let u := V.length/T
  let r := 2*(B+1)*u
  have hT : 0<T := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hM) hL) (by omega)
  obtain ⟨hu,hun,hlo,hhi⟩ := floor_scale hT hn
  have hr : 2≤r := by
    have hp : 0 < (B+1)*u := Nat.mul_pos (by omega) hu
    unfold r
    rw [Nat.mul_assoc]
    omega
  have hd : V.length ≤ pruneJ M L*r := by
    rw [show pruneJ M L*r=2*T*u by unfold T r pruneScale; grind]
    exact hhi
  obtain ⟨S,G,hs,hg,h',deg,h₀⟩ := heavy_trim h (r+2*(B+1)*u)
  obtain ⟨U,A,hU,hA,h'',st,h₁⟩ := stable_descent (j:=B) bound h' hs.length_le hu hun
    hr hd hT hhi deg (by omega)
  rw [Nat.pow_two] at hdense
  exact ⟨U,A,hU.trans hs,hA.trans hg,h'',st,stable_loss hM hdense hlo h₀ h₁⟩

variable {ω : Type} {v : ω → Place F}

theorem stable_from_IX (d : Divisors v) (h : FrameGraph V E X)
    (hM : 0<M) (hL : 0<L) (hdense : V.length^2 ≤ M*E.length)
    (hn : pruneScale M L B ≤ V.length) (ix : BasisIX d α (pruneJ M L) B C) :
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      FrameGraph S G X ∧ StableCore S G X (pruneK M L B) (pruneJ M L) ∧
      L*(E.length-G.length) ≤ E.length := by
  apply extract_from_rank h hM hL hdense hn
  intro S G h' hdeg
  exact rank_of_IX d ix h'.g h'.col h'.nv h'.nd h'.uq hdeg

end
end CapVal101
#print axioms CapVal101.stable_descent
#print axioms CapVal101.extract_from_rank
#print axioms CapVal101.stable_from_IX
