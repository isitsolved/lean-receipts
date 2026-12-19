import CapPixel101
/-!
# Uniform integrability on arbitrary sets of integer sites

A nonzero site charge has a whole assigned dyadic pixel to pay it.
A row pixel never pays two sites, regardless of the ordering of the query.
-/
namespace CapLoad101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapProduct101
  CapSquare101 CapSite101 CapInteger101
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A : R} {D d m m₀ k : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v} {e : Entry V I R}
  {a b root : Tag} {T U : Tile R} {x : V} {z : Site} {i j : Role}

open CapOwners101 CapPixel101

def burden (B : Board V I) (K : Nat) (z : Site) :=
  if K<(B.marksAt z).length then (B.marksAt z).length else 0

def LimitUI (B : Nat → Board V I) (S : Nat → Nat) :=
  ∀ q:Nat,∃ K:Nat,∀ j:Nat,∀ s:List Site,s.Nodup →
    q*(s.map (burden (B j) K)).sum ≤ S j*S j

structure Bounds (B : Board V I) (S K : Nat) : Prop where
  pos : 0<S
  valid : B.Valid
  lines : B.lines.length≤K*S
  pairs : B.pairs.length≤K*(S*S)
  marks : B.marks.length≤K*(S*S)
  dense : S*S≤K*B.marks.length
  inside : ∀ e∈B.marks, (0≤(B.mark e).1 ∧ (B.mark e).1<(S:Int)) ∧
    (0≤(B.mark e).2 ∧ (B.mark e).2<(S:Int))

theorem charge {α β : Type} {X : List α} {Y : List β} {f : α→Nat} {g : β→Nat}
    {rel : β→α→Prop} (hx : X.Nodup)
    (he : ∀ y∈Y,∀ u v, rel y u → rel y v → u=v)
    (hp : ∀ x∈X,0<f x → ∃ y∈Y,rel y x ∧ f x≤g y) :
    (X.map f).sum ≤ (Y.map g).sum := by
  induction X generalizing Y with
  | nil => simp
  | cons x X ih =>
    rw [List.map_cons,List.sum_cons]
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hx
    by_cases hu : f x=0
    · rw [hu,Nat.zero_add]
      exact ih ht he (fun v hv => hp v (List.mem_cons.mpr (.inr hv)))
    obtain ⟨y,hy,hr,hl⟩ := hp x List.mem_cons_self (by omega)
    have huniq := he y hy
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hy
    have hsub : s++t ⊆ s++y::t := by
      intro z hz
      simpa only [List.mem_append,List.mem_cons] using
        (show z∈s ∨ z=y ∨ z∈t by
          rcases List.mem_append.mp hz with h|h
          · exact .inl h
          · exact .inr (.inr h))
    have hq := ih (Y:=s++t) ht (fun z hz => he z (hsub hz)) (by
      intro v hv hpos
      obtain ⟨w,hw,hvw,hg⟩ := hp v (List.mem_cons.mpr (.inr hv)) hpos
      refine ⟨w,?_,hvw,hg⟩
      rcases List.mem_append.mp hw with hh|hh
      · exact List.mem_append.mpr (.inl hh)
      rcases List.mem_cons.mp hh with hh|hh
      · subst w
        have := huniq x v hr hvw
        exact False.elim (hn (this ▸ hv))
      exact List.mem_append.mpr (.inr hh))
    rw [List.map_append,List.sum_append] at hq
    rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega

theorem receipt (ha : Accumulates R) (he : p.Admissible m e)
    (k K : Nat) (s : List Site) (hs : s.Nodup) :
    (s.map (burden (board p e k) K)).sum ≤ overload p K k e.2 := by
  apply charge (rel:=Covers p.J e.2 k) hs
  · intro b hb _ _ h h'
    exact CapPixel101.exclusive ha p.gauge.pos hb h h'
  intro z _ hu
  unfold burden at hu ⊢
  split
  · rename_i hK
    obtain ⟨a,hb,hc⟩ := site_cover he (show 0<((board p e k).marksAt z).length by omega)
    have hl := marks_cap ha he hb hc
    exact ⟨a,hb,hc,by rw [contribution,if_pos (by omega : K<p.H a)];exact hl⟩
  grind

theorem depth {H : Nat} (hh : 0<H) : ∃ k : Nat,4^k≤H ∧ H≤4*4^k := by
  have ht (n : Nat) : H≤4^n → ∃ k : Nat,4^k≤H ∧ H≤4*4^k := by
    induction n with
    | zero =>
      rw [Nat.pow_zero]
      intro he
      exact ⟨0,by rw [Nat.pow_zero];omega,by rw [Nat.pow_zero];omega⟩
    | succ n ih =>
      rw [Nat.pow_succ]
      intro hn
      by_cases h : H≤4^n
      · exact ih h
      exact ⟨n,by omega,by omega⟩
  exact ht H (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<4)))

theorem side_id (k : Nat) : 4^k=2^k*2^k := Nat.mul_pow 2 2 k

def lineK (D d : Nat) := 3072*D*d+16
def K (D d : Nat) := lineK D d*lineK D d

theorem kpos (D d : Nat) : 0<K D d := by
  apply Nat.mul_pos <;> unfold lineK <;> omega

theorem linear_size {S n H : Nat} (hn : n≤16*m) (hm : m*m≤12*D*d*H)
    (hh : H≤4*(S*S)) : n≤lineK D d*S := by
  let C := 48*D*d+1
  have hp : 0<C := Nat.zero_lt_succ _
  have h₁ : m*m≤C*(S*S) := by
    calc
      m*m ≤ 12*D*d*H := hm
      _ ≤ 12*D*d*(4*(S*S)) := Nat.mul_le_mul_left _ hh
      _ = (48*D*d)*(S*S) := by grind
      _ ≤ C*(S*S) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h₂ := Nat.le_mul_of_pos_left C hp
  have h₃ : m≤C*S := Nat.mul_self_le_mul_self_iff.mp (by
    calc
      m*m ≤ C*(S*S) := h₁
      _ ≤ C*C*(S*S) := Nat.mul_le_mul_right _ h₂
      _ = C*S*(C*S) := by grind)
  have h₄ : 16*C ≤ lineK D d := by
    have he : 16*C=768*(D*d)+16 := by unfold C;grind
    have hf : lineK D d=3072*(D*d)+16 := by unfold lineK;grind
    omega
  exact Nat.le_trans hn (Nat.le_trans (Nat.mul_le_mul_left 16 h₃)
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ h₄))

theorem marks_pairs {B : Board V I} (h : B.Valid) :
    B.marks.length≤B.pairs.length := by
  have hp := h.unique .A .B trivial
  have hu : B.marks.map (markPair B.quad .A .B) ⊆ B.pairs := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    exact h.pair_of_mark he trivial
  have := hp.length_le_of_subset hu
  rwa [List.length_map] at this

theorem bounds (ha : Accumulates R) (he : p.Admissible m e)
    (hl : 4^k≤p.H e.2) (hu : p.H e.2≤4*4^k) :
    Bounds (board p e k) (2^k) (K D d) := by
  rw [side_id] at hl hu
  have h₀ := valid ha he k
  have hx := linear_size (D:=D) (d:=d) (line_bound he k) he.bounds.lower hu
  have h₁ : lineK D d ≤ K D d :=
    Nat.le_mul_of_pos_left _ (by unfold lineK;omega)
  have h₂ : (board p e k).pairs.length ≤ K D d*(2^k*2^k) := by
    calc
      _ ≤ _ := Board.pair_bound _
      _ ≤ _ := Nat.mul_self_le_mul_self hx
      _ = K D d*(2^k*2^k) := by unfold K;grind
  have h₃ := Nat.le_trans (by unfold lineK;omega : 3072*D*d ≤ lineK D d) h₁
  exact ⟨Nat.pow_pos (by decide : 0<2),h₀,
    Nat.le_trans hx (Nat.mul_le_mul_right _ h₁),h₂,
    Nat.le_trans (marks_pairs h₀) h₂,
    Nat.le_trans hl (Nat.le_trans (marks_bound he k) (Nat.mul_le_mul_right _ h₃)),
    fun _ ht => mark_site ha he k ht⟩

end
end CapLoad101
