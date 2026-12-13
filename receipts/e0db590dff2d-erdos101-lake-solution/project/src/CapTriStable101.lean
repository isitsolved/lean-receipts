import CapTriRestore101
import CapTriKill101
namespace CapTriStable101
open Classical Lean.Grind CapAD101 CapVal101 CapTriRows101 CapTriRestore101
noncomputable section

set_option maxHeartbeats 1500000
variable {F R α ω:Type} [Field F] [Field R] {v:ω→Place F} {d:Divisors v}
  {E G:List (Quad α)} {V S:List α} {Y:α→XYZ→R}
  {ρ:Quad α→F} {i:α} {e:Quad α} {f:α→F} {T H n J:Nat}


variable {W:List α} {f':Quad α} {a b:α} {u r:Nat} {Z:List (Quad α)}

variable {j B K M L:Nat} {z:F} {a₀:Nat}

def Ext (ρ:Quad α→F) (E:List (Quad α)) (S:List α) (G:List (Quad α)) :=
  ∀ f, Sol ρ G f → ∃ g, Sol ρ E g ∧ ∀ i ∈ S, g i=f i

def Core (V:List α) (E:List (Quad α)) (Y:α→XYZ→R) (ρ:Quad α→F) (K J:Nat) :=
  ∀ Z : List (Quad α), Z.Sublist E → K*Z.length ≤ E.length →
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      (∀ e ∈ G, e ∉ Z) ∧ FrameGraph S G Y ∧ Degree S G J ∧
      Restored V S E ∧ Ext ρ E S G

structure Theory (d:Divisors v) (α:Type) (z:F) : Prop where
  res : CapWindowIX101.ConstantResidue d
  nz : 0<sizeH d z
  place : CapWindowIX101.Placement d α
theorem increase (cheap:Cheap d ρ E a₀) (h : FrameGraph V E Y) (hv : V.length ≤ n)
    (hu : 0<u) (hun : u≤n) (deg : minDeg V E (r+2*u)) (hr : 2≤r)
    (hd : n ≤ J*r) (hT : 0<T) (hto : n ≤ 2*T*u)
    (bad : ¬ Core V E Y ρ (pruneBudget T) J) :
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      FrameGraph S G Y ∧ minDeg S G r ∧ E.length ≤ G.length+n*u ∧
      dim101 (Sol ρ E) V < dim101 (Sol ρ G) S := by
  apply Classical.byContradiction; intro hno
  apply bad
  intro Z _ hz
  have hsize := Nat.le_trans hz (Nat.le_trans (count_marks h) (Nat.mul_le_mul hv hv))
  obtain ⟨S,G,hs,hg,h',md,back,off,loss⟩ :=
    trim h hv hu hun deg hr (prune_small hT hto hsize)
  refine ⟨S,G,hs,hg,off,h',degree_by_size md (Nat.le_trans hs.length_le hv) hd,
    back,?_⟩
  exact Classical.byContradiction fun hn => hno ⟨S,G,hs,hg,h',md,loss,
    rank_growth (kernel _ _) (kernel _ _) hs.subset (fun _=>sol_mono hg.subset)
      (determines h cheap back) hn⟩

theorem descent (th:Theory d α z) (cheap:Cheap d ρ E a₀)
    (h : FrameGraph V E Y) (hv : V.length ≤ n)
    (hu : 0<u) (hun : u≤n) (hr : 2≤r) (hd : n ≤ J*r)
    (hT : 0<T) (hto : n ≤ 2*T*u)
    (deg : minDeg V E (r+2*(j+1)*u))
    (rank : width J ≤ dim101 (Sol ρ E) V + j) :
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      FrameGraph S G Y ∧ Core S G Y ρ (pruneBudget T) J ∧
      E.length ≤ G.length+j*(n*u) := by
  induction j using Nat.strongRecOn generalizing V E with
  | ind j ih =>
    by_cases core : Core V E Y ρ (pruneBudget T) J
    · exact ⟨V,E,List.Sublist.refl _,List.Sublist.refl _,h,core,by omega⟩
    have d : minDeg V E (r+2*j*u+2*u) := by
      rw [show r+2*j*u+2*u=r+2*(j+1)*u by grind]
      exact deg
    have hd' := Nat.le_trans hd (Nat.mul_le_mul_left J (Nat.le_add_right r (2*j*u)))
    obtain ⟨S,G,hs,hg,h',md,loss,hgrow⟩ :=
      increase cheap h hv hu hun d (by omega) hd' hT hto core
    have hs' := Nat.le_trans hs.length_le hv
    have sm := cheap_mono hg.subset cheap
    have hrk := CapTriRows101.rank th.res th.nz th.place h' (degree_by_size md hs' hd') sm
    have hj : (j-1)+1=j := by omega
    obtain ⟨U,A,hU,hA,h'',st,hc⟩ := ih (j-1) (by omega) sm h' hs' (by rwa [hj]) (by omega)
    refine ⟨U,A,hU.trans hs,hA.trans hg,h'',st,?_⟩
    have hup : j*(n*u)=(j-1)*(n*u)+n*u := by
      rw [←Nat.succ_mul,show (j-1).succ=j from hj]
    omega

theorem extract (th:Theory d α z) (cheap:Cheap d ρ E a₀) (h : FrameGraph V E Y) (hM : 0<M) (hL : 0<L)
    (hdense : V.length^2 ≤ M*E.length)
    (hn : pruneScale M L B ≤ V.length) (eqB:B=width (pruneJ M L)) :
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      FrameGraph S G Y ∧ Core S G Y ρ (pruneK M L B) (pruneJ M L) ∧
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
  obtain ⟨U,A,hU,hA,h'',st,h₁⟩ := descent (j:=B) th (cheap_mono hg.subset cheap) h' hs.length_le hu hun
    hr hd hT hhi deg (by omega)
  rw [Nat.pow_two] at hdense
  exact ⟨U,A,hU.trans hs,hA.trans hg,h'',st,stable_loss hM hdense hlo h₀ h₁⟩


theorem extension {s:List Nat} {U:α→Nat→F}
    (ext:Ext ρ E S G) (rest:Determines (Sol ρ E) V S)
    (sub:G⊆E) (sol:∀ k∈s,Sol ρ G (fun i=>U i k))
    (sp:Span ρ S G s U) :
    ∃W:α→Nat→F,(∀ k∈s,Sol ρ E (fun i=>W i k)) ∧
      (∀i∈S,∀k∈s,W i k=U i k) ∧ Span ρ V E s W := by
  have hex (k:Nat) : ∃g:α→F,k∈s → Sol ρ E g ∧ ∀i∈S,g i=U i k := by
    by_cases hk:k∈s
    · obtain ⟨g,hg,eq⟩ := ext _ (sol _ hk)
      exact ⟨g,fun _=>⟨hg,eq⟩⟩
    exact ⟨fun _=>0,fun h=>(hk h).elim⟩
  let W (i:α) (k:Nat) := Classical.choose (hex k) i
  have sl (k:Nat) (hk:k∈s) : Sol ρ E (fun i=>W i k) :=
    ((Classical.choose_spec (hex k)) hk).1
  have eq (i) (hi:i∈S) (k) (hk:k∈s) : W i k=U i k :=
    ((Classical.choose_spec (hex k)) hk).2 _ hi
  refine ⟨W,sl,eq,?_⟩
  intro f hf
  obtain ⟨w,hw⟩ := sp _ (sol_mono sub hf)
  have combo (l:List Nat) (hl:l⊆s) : Sol ρ E (fun i=>fs l (fun k=>w k*W i k)) := by
    induction l with
    | nil => exact (kernel _ _).zero
    | cons a l ih =>
      have h₁ := sl a (hl (by simp))
      have h₂ := ih (fun _ hm=>hl (List.mem_cons_of_mem _ hm))
      have h₃ := (kernel _ _).addmul _ h₂ _ h₁ (w a)
      intro e he
      simp only [fs_cons]
      have := h₃ e he
      grind
  have diff := (kernel _ _).addmul _ hf _ (combo s (List.Subset.refl _)) (-1)
  have zero (i:α) (hi:i∈S) : f i+(-1)*fs s (fun k=>w k*W i k)=0 := by
    have he : f i=fs s (fun k=>w k*W i k) :=
      (hw _ hi).trans (fs_congr fun k hk=>by rw [eq _ hi _ hk])
    grind
  refine ⟨w,?_⟩
  intro i hi
  have := rest _ diff zero i hi
  grind

theorem cut (th:Theory d α z) (cheap:Cheap d ρ E a₀)
    (h:FrameGraph V E Y) (ne:0<E.length) (st:Core V E Y ρ K J) :
    ∃T:Nat,∃S:List α,∃s:List Nat,∃W:α→Nat→F,
      E.length*T ≤ K*mass E (fun e=>sizeH d (ρ e)) ∧
      S.Sublist V ∧ Restored V S E ∧ s.length≤width J ∧
      (∀k∈s,Sol ρ E (fun i=>W i k)) ∧ Span ρ V E s W ∧
      EntryBound d S s W (CapTriKill101.anchor J (sizeH d z)*(1+T)) := by
  obtain ⟨T,Z,hz,bud,lo,small⟩ := count_cut E h.nd ne (fun e=>sizeH d (ρ e)) K
  obtain ⟨S,G,hs,hg,off,h',deg,restore,ext⟩ := st Z hz bud
  have hc : Cheap d ρ G T := by
    intro e he
    have hm := hg.subset he
    exact ⟨(cheap _ hm).1,(cheap _ hm).2.1,small _ hm (off _ he)⟩
  obtain ⟨s,U,ht,sol,sp,low⟩ :=
    CapTriKill101.small_frame th.res th.nz th.place h' deg hc
  obtain ⟨W,sl,eq,hw⟩ := extension ext (determines h cheap restore) hg.subset sol sp
  refine ⟨T,S,s,W,lo,hs,restore,ht,sl,hw,?_⟩
  intro i hi k hk
  rw [eq _ hi _ hk]
  exact low _ hi _ hk


end
end CapTriStable101
#print axioms CapTriStable101.increase
#print axioms CapTriStable101.descent
#print axioms CapTriStable101.extract
#print axioms CapTriStable101.extension
#print axioms CapTriStable101.cut
