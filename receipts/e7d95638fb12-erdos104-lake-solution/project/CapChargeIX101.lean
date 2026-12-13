import CapImageIX101

/- The simultaneous savings argument: apply saturation once to complex
hulls and once to complex cores, for an arbitrary real flag kernel. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {K R ω ι α γ : Type} [Field K] [Field R] {v : ω → Place K} {d : Divisors v}
  {k : Scalars d R} {X Y : ι → K} {U W D : List (ι → K)}
  {t : List γ} {x y : γ → R} {S B : List (γ → R)} {Z : (γ → R) → ι → K}

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
  {P : K → Prop} {s : List K} {b : Basis d P s} {A : α → ι → K} {V : List α}
  {p : Nat} {L M : α → List (γ → R)}


theorem Atlas.blocks (h : Atlas k t W Z)
    (rep : ∀ i∈V, ∀ X∈packet s (A i), ∃ x y, VSpan d W (fun j => X j-Z x j) ∧
      VSpan d W (fun j => k.I*X j-Z y j)) :
    ∃ L : α → List (γ → R), ∀ i∈V,
      0<vol t (L i) ∧ Image d t W Z (L i)=VSpan d (packet s (A i)++W) := by
  apply Classical.axiomOfChoice (r:=fun i L => i∈V → 0<vol t L ∧
    Image d t W Z L=VSpan d (packet s (A i)++W))
  intro i
  by_cases hi : i∈V
  · obtain ⟨S,hs⟩ := h.choose (rep i hi)
    exact ⟨S,fun _ => hs⟩
  exact ⟨[],fun hm => (hi hm).elim⟩

theorem Atlas.coords (h : Atlas k t W Z) (b₀ : Basis d P s)
    (block : ∀ i∈V, 0<vol t (L i) ∧ Image d t W Z (L i)=VSpan d (packet s (A i)++W)) :
    Coordinates b₀ A V W 2 t (axes R t) L := by
  refine ⟨init_axes h.nd (fun i hi => (block i hi).1),by decide,
    fun i hi => h.dim b₀ (block i hi).1 (block i hi).2,?_⟩
  intro T ht C hc
  obtain ⟨B,sub,hv,cover⟩ := real_basis t (T.flatMap L)
  refine ⟨B,h.rank hv ?_,cover⟩
  intro X hx
  apply h.into _ hx
  intro x hm
  obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp (sub.subset hm)
  have he := Image.self d W Z (InSpan.self t hx)
  rw [(block _ (ht hi)).2] at he
  apply he.trans
  intro Y hy
  rcases List.mem_append.mp hy with hm|hm
  · exact (fills_iff b₀).mp (hc i hi) _ hm
  exact VSpan.self _ (List.mem_append_right _ hm)

theorem Atlas.all_pairs (h : Atlas k t W Z) (hv : ∀ i∈V, 0<vol t (M i)) :
    ∃ H C : α → List (ι → K), ∀ i∈V,
       Generates d W (H i) (Hull k (Image d t W Z (M i))) ∧
       Generates d W (C i) (Core k (Image d t W Z (M i))) ∧
       (H i).length+(C i).length=(M i).length := by
  let T := fun (i : α) (X : List (ι → K) × List (ι → K)) =>
    i∈V → Generates d W X.1 (Hull k (Image d t W Z (M i))) ∧
      Generates d W X.2 (Core k (Image d t W Z (M i))) ∧
      X.1.length+X.2.length=(M i).length
  have all : ∀ i, ∃ x, T i x := by
    intro i
    by_cases hi : i∈V
    · obtain ⟨H,C,hh,hc,e⟩ := h.split (hv i hi)
      exact ⟨(H,C),fun _ => ⟨hh,hc,e⟩⟩
    exact ⟨([],[]),fun hm => (hi hm).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice all
  exact ⟨fun i => (f i).1,fun i => (f i).2,hf⟩

theorem Atlas.charge (h : Atlas k t W Z) (hs : Saturated b A V W p)
    (block : ∀ i∈V, Image d t W Z (L i)=VSpan d (packet s (A i)++W))
    (hv : ∀ i∈V, 0<vol t (M i))
    (sub : ∀ i∈V, ∀ x∈M i, InSpan t (L i) x)
    (cover : ∀ i∈V, ∀ x∈M i, InSpan t S x)
    (hS : 0<vol t S) :
    p*mass V (fun i => (M i).length) ≤ V.length*S.length := by
  obtain ⟨H,C,all⟩ := h.all_pairs hv
  obtain ⟨H₀,C₀,hh,hc,len⟩ := h.split hS
  have into : ∀ i∈V, ∀ X, Image d t W Z (M i) X → VSpan d (packet s (A i)++W) X := by
    intro i hi X hx
    rw [←block i hi]
    exact hx.mono (sub i hi)
  have lift : ∀ i∈V, ∀ X, Image d t W Z (M i) X → Image d t W Z S X :=
    fun i hi _ hx => hx.mono (cover i hi)
  have saveH := saturated_save (L:=H) (C:=H₀) hs (fun i hi => (all i hi).1.ind)
    (fun i hi _ hX => Hull.into (into i hi) ((all i hi).1.mem hX))
    (fun i hi X hX => (hh.span _).mpr (((all i hi).1.mem hX).mono (lift i hi)))
  have saveC := saturated_save (L:=C) (C:=C₀) hs (fun i hi => (all i hi).2.1.ind)
    (fun i hi _ hX => into i hi _ ((all i hi).2.1.mem hX).1)
    (fun i hi X hX => (hc.span _).mpr (((all i hi).2.1.mem hX).mono (lift i hi)))
  rw [←len,Nat.mul_add,←mass_congr (f:=fun i => (H i).length+(C i).length)
    (g:=fun i => (M i).length) (fun i hi => (all i hi).2.2),mass_add,Nat.mul_add]
  exact Nat.add_le_add saveH saveC

theorem Atlas.sparse (root : CapRank101.PositiveRoots R) (h : Atlas k t W Z)
    (hs : Saturated b A V W p)
    (block : ∀ i∈V, Image d t W Z (L i)=VSpan d (packet s (A i)++W)) :
    FlagSparse t V L p := by
  intro J perm F tri l r split M hm
  obtain ⟨S,sub,hS,cover⟩ := real_basis t (V.flatMap M)
  have bound := flag_span_bound root h.nd perm tri split hS (by
    intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp (sub.subset hx)
    exact ((hm i hi).2 _ he).2)
  exact Nat.le_trans (h.charge hs block (fun i hi => (hm i hi).1)
    (fun i hi _ hx => ((hm i hi).2 _ hx).1)
    (fun i hi x hx => cover x (List.mem_flatMap.mpr ⟨i,hi,hx⟩)) hS)
    (Nat.mul_le_mul_left _ bound)

end
end CapProjectionIX101
#print axioms CapProjectionIX101.Atlas.coords
#print axioms CapProjectionIX101.Atlas.charge
#print axioms CapProjectionIX101.Atlas.sparse
