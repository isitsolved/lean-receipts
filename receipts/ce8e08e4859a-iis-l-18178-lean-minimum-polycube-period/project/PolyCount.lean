import PolyExtend

namespace CubeCells
noncomputable section
open Classical

def symmetries (S : Finset Pt) : Finset Sym :=
  Finset.univ.filter fun g => ∀x∈S, act g x ∈ S

def cellClass (S : Finset Pt) (x : Pt) : Finset Pt :=
  (symmetries S).image fun g => act g x

def classes (S : Finset Pt) : Finset (Finset Pt) := S.image (cellClass S)

def nclasses (S : Finset Pt) : ℕ := (classes S).card

theorem mem_class {S : Finset Pt} {x y : Pt} :
    y ∈ cellClass S x ↔ ∃g : Sym, (∀v∈S, act g v∈S) ∧ act g x=y := by
  simp [cellClass,symmetries]

theorem self_mem_class (S : Finset Pt) (x : Pt) : x∈cellClass S x :=
  mem_class.mpr ⟨idSym,by simp [act_id],act_id x⟩

private theorem class_cover (S : Finset Pt) (k : ℕ) (hk : ∀x∈S,(cellClass S x).card≤k) :
    S.card ≤ k*nclasses S := by
  have cover : S ⊆ (classes S).biUnion id := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨cellClass S x,Finset.mem_image_of_mem _ hx,self_mem_class S x⟩
  refine (Finset.card_le_card cover).trans ?_
  rw [Nat.mul_comm]
  apply Finset.card_biUnion_le_card_mul
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  exact hk x hx

theorem size_bound (S : Finset Pt) : S.card≤48*nclasses S := by
  apply class_cover
  intro x hx
  calc
    (cellClass S x).card ≤ (symmetries S).card := Finset.card_image_le
    _ ≤ Fintype.card Sym := Finset.card_le_univ _
    _ = 48 := sym_card

theorem class_full {S : Finset Pt} (h : Full S) (x : Pt) : cellClass S x=orbit x := by
  ext y
  simp only [mem_class,mem_orbit]
  constructor
  · rintro ⟨g,_,he⟩; exact ⟨g,he⟩
  · rintro ⟨g,he⟩; exact ⟨g,h g,he⟩

theorem high_symmetry {S : Finset Pt} (h : 47*nclasses S < S.card) :
    Full S ∧ ∃x∈S, Free x := by
  obtain ⟨x,hx,hbig⟩ : ∃x∈S, 47 < (cellClass S x).card := by
    by_contra! bad
    exact h.not_ge (class_cover S 47 bad)
  have h1 : (cellClass S x).card≤(symmetries S).card := Finset.card_image_le
  have h2 : (symmetries S).card ≤ 48 := by simpa only [sym_card] using Finset.card_le_univ (symmetries S)
  have hall : symmetries S=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_univ,sym_card]; omega)
  have hfull : Full S := by
    intro g
    have hg : g∈symmetries S := hall ▸ Finset.mem_univ g
    exact (Finset.mem_filter.mp hg).2
  refine ⟨hfull,x,hx,?_⟩
  rw [class_full hfull] at hbig h1
  have hinj : Set.InjOn (fun g : Sym => act g x) (Finset.univ : Finset Sym) :=
    Finset.card_image_iff.mp (show (orbit x).card = Finset.univ.card by
      rw [Finset.card_univ,sym_card]; omega)
  exact fun g k he => hinj (Finset.mem_univ g) (Finset.mem_univ k) he

theorem grow_count {S : Finset Pt} (hp : Polycube S) (hfull : Full S) (hfree : ∃ x∈S, Free x) :
    ∃ T : Finset Pt, Polycube T ∧ Full T ∧ (∃x∈T, Free x) ∧
       T.card=S.card+48 ∧ nclasses T=nclasses S+1 := by
  obtain ⟨y,hyf,hd,hp',hf'⟩ := grow S hp hfull hfree
  let T := S ∪ orbit y
  refine ⟨T,hp',hf',⟨y,Finset.mem_union_right _ (self_mem_orbit y),hyf⟩,?_,?_⟩
  · rw [Finset.card_union_of_disjoint hd,card_orbit hyf]
  · have hi : (orbit y).image orbit = {orbit y} := by
      ext a
      simp only [Finset.mem_image,Finset.mem_singleton]
      constructor
      · rintro ⟨z,hz,rfl⟩
        obtain ⟨g,rfl⟩ := mem_orbit.mp hz
        exact orbit_act g y
      · rintro rfl; exact ⟨y,self_mem_orbit y,rfl⟩
    have hn : orbit y∉S.image orbit := by
      intro bad
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp bad
      exact Finset.disjoint_left.mp hd hz (he ▸ self_mem_orbit z)
    simp only [nclasses,classes,T,funext (class_full hf'),funext (class_full hfull),Finset.image_union,hi,
      Finset.union_singleton,Finset.card_insert_of_notMem hn]

end
end CubeCells
