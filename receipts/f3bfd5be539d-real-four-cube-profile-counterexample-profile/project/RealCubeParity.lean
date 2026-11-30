import RealCubeCoverage

namespace RealCube
noncomputable section
open scoped Classical

abbrev Mask (d : ℕ) := Fin d → Bool
def flip {d : ℕ} (p : Mask d) : Mask d := fun i => !(p i)
def bit (h x : ℝ) : Bool := decide ((⌊x/h⌋ : ℤ) % 2 = 0)
def color (d : ℕ) (h : ℝ) (x : Point d) : Mask d := fun i => bit h (coords d x i)

theorem bit_shift {h : ℝ} (hh : 0<h) (x : ℝ) : bit h (x+h) = !(bit h x) := by
  unfold bit
  rw [add_div,div_self hh.ne',Int.floor_add_one]
  by_cases e : ⌊x/h⌋ % 2=0
  · have ne : (⌊x/h⌋+1)%2 ≠ 0 := by omega
    simp [e,ne]
  · have he : (⌊x/h⌋+1)%2 = 0 := by omega
    simp [e,he]

theorem double_color {d : ℕ} {h : ℝ} (hh : 0<h) {x a : Point d}
    (hx : x∈vertices d (2*h) a) : color d h x = color d h a := by
  funext i
  change bit h (coords d x i) = bit h (coords d a i)
  rcases member_coord hx i with eq|eq
  · simp [color,eq]
  · rw [show coords d x i = (coords d a i+h)+h by linarith]
    <;> simp only [bit_shift hh,Bool.not_not]

def pickCoord (h x : ℝ) (p : Bool) : ℝ := if bit h x=p then x else x+h
def pick : (d : ℕ) → ℝ → Point d → Mask d → Point d
  | 0,_,_,_ => ()
  | d+1,h,a,p => (pickCoord h a.1 (p 0),pick d h a.2 (fun i => p i.succ))

theorem pick_member (d : ℕ) (h : ℝ) (a : Point d) (p : Mask d) : pick d h a p ∈ vertices d h a := by
  induction d with
  | zero => simp [pick,vertices]
  | succ d ih =>
    apply Finset.mem_product.mpr
    exact ⟨by change pickCoord h a.1 (p 0) ∈ ({a.1,a.1+h}:Finset ℝ); unfold pickCoord; split <;> simp,
      ih a.2 _⟩

theorem coord_pick (d : ℕ) (h : ℝ) (a : Point d) (p : Mask d) (i : Fin d) :
    coords d (pick d h a p) i = pickCoord h (coords d a i) (p i) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih => exact Fin.cases rfl (fun j => ih a.2 (fun u => p u.succ) j) i

theorem pick_color (d : ℕ) {h : ℝ} (hh : 0<h) (a : Point d) (p : Mask d) :
    color d h (pick d h a p) = p := by
  funext i
  change bit h (coords d (pick d h a p) i) = p i
  rw [coord_pick,pickCoord]
  split
  · assumption
  · rw [bit_shift hh]
    cases e : bit h (coords d a i) <;> cases f : p i <;> simp_all

theorem pick_inj (d : ℕ) {h : ℝ} (hh : 0<h) (p : Mask d) :
    Function.Injective (fun a : Point d => (pick d h a p,pick d h a (flip p))) := by
  have min_rec (x : ℝ) (v : Bool) : min (pickCoord h x v) (pickCoord h x (!v)) = x := by
    have this : x≤x+h := by linarith
    cases q : bit h x <;> cases v <;> simp [pickCoord,q,this]
  intro a b eq
  apply coords_inj; funext i
  have t := congrArg (fun q : Point d × Point d => min (coords d q.1 i) (coords d q.2 i)) eq
  change min (coords d (pick d h a p) i) (coords d (pick d h a (flip p)) i) =
    min (coords d (pick d h b p) i) (coords d (pick d h b (flip p)) i) at t
  simpa only [coord_pick,flip,min_rec] using t

def colorCell (S : Host) (h : ℝ) (p : Mask 4) := S.filter (fun x => color 4 h x=p)

theorem color_pair_capacity {S A : Host} {h : ℝ} (hh : 0<h)
    (inside : expansion 4 h A ⊆ S) (p : Mask 4) :
    A.card ≤ (colorCell S h p).card*(colorCell S h (flip p)).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun a => (pick 4 h a p,pick 4 h a (flip p)))
  · intro a ha
    have mem (q : Mask 4) : pick 4 h a q ∈ colorCell S h q :=
      Finset.mem_filter.mpr ⟨inside (Finset.mem_biUnion.mpr ⟨a,ha,pick_member 4 h a q⟩),pick_color 4 hh a q⟩
    exact Finset.mem_product.mpr ⟨mem p,mem _⟩
  · exact (pick_inj 4 hh p).injOn

theorem color_cost {S B : Host} {h : ℝ} (hh : 0<h) (inside : expansion 4 (2*h) B ⊆ S)
    (hb : B.card ≤ 18) (p : Mask 4) :
    price 4 (colorCell B h p).card ≤ (colorCell S h p).card := by
  have sub : colorCell B h p ⊆ B := Finset.filter_subset _ _
  have cap := fixed_scale_bound 4 (by decide) (show 0<2*h by linarith) (colorCell B h p)
    ((Finset.card_le_card sub).trans hb)
  apply cap.trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨b,hm,v⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hB,col⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨inside (Finset.mem_biUnion.mpr ⟨b,hB,v⟩),(double_color hh v).trans col⟩

end
end RealCube
