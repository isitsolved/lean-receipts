import CapComplexIX101

/- Exact real ranks of finite subspaces through an injective linear map
modulo the height-zero span of W. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {K R ω ι α γ : Type} [Field K] [Field R] {v : ω → Place K} {d : Divisors v}
  {k : Scalars d R} {X Y : ι → K} {U W D : List (ι → K)}
  {t : List γ} {x y : γ → R} {S B : List (γ → R)} {Z : (γ → R) → ι → K}


structure Atlas (k : Scalars d R) (t : List γ) (W : List (ι → K))
    (Z : (γ → R) → ι → K) : Prop where
  nd : t.Nodup
  lin : ∀ x y r, Z (fun i => x i-r*y i)=(fun i => Z x i-k.map r*Z y i)
  zero : ∀ x, (∀ i∈t, x i=0) → Z x=(fun _ => 0)
  inject : ∀ x, VSpan d W (Z x) → ∀ i∈t, x i=0

def Image (d : Divisors v) (t : List γ) (W : List (ι → K))
    (Z : (γ → R) → ι → K) (S : List (γ → R)) (X : ι → K) :=
  ∃ x, InSpan t S x ∧ VSpan d W (fun i => X i-Z x i)

theorem Image.mono (hx : Image d t W Z S X) (sub : ∀ y∈S, InSpan t B y) :
    Image d t W Z B X :=
  let ⟨x,hs,hw⟩ := hx; ⟨x,hs.trans sub,hw⟩

theorem Image.self (d : Divisors v) (W : List (ι → K)) (Z : (γ → R) → ι → K)
     (hx : InSpan t S x) : Image d t W Z S (Z x) := by
  refine ⟨x,hx,?_⟩
  rw [show (fun i => Z x i-Z x i)=(fun _ => 0) by funext i; grind]
  exact (VSpan.linear d W).zero

theorem Atlas.cover (h : Atlas k t W Z) (S : List (γ → R)) (hx : VSpan d W X) :
    Image d t W Z S X := by
  refine ⟨_,InSpan.zero t S,?_⟩
  rw [h.zero _ (by simp)]
  rwa [show (fun i => X i-0)=X by funext i; grind]

theorem Atlas.realSpace (h : Atlas k t W Z) (S : List (γ → R)) :
    RealSpace k (Image d t W Z S) := by
  refine ⟨h.cover S (VSpan.linear d W).zero,?_⟩
  intro X Y hx hy r
  obtain ⟨x,sx,hx⟩ := hx
  obtain ⟨y,sy,hy⟩ := hy
  refine ⟨_,sx.submul sy r,?_⟩
  rw [h.lin]
  rw [show (fun i => X i-k.map r*Y i-(Z x i-k.map r*Z y i))=
    (fun i => X i-Z x i-k.map r*(Y i-Z y i)) by funext i; grind]
  exact (VSpan.linear d W).submul hx hy (k.real _)

theorem Atlas.nil (h : Atlas k t W Z) : Image d t W Z []=VSpan d W := by
  funext X
  apply propext
  refine ⟨?_,h.cover []⟩
  rintro ⟨x,hx,hw⟩
  have zero : ∀ i∈t, x i=0 := by
    intro i hi
    have he := hx (axis R i) (by simp)
    rw [dot_flip,dot_axis h.nd hi] at he
    exact he
  rw [h.zero x zero] at hw
  rwa [show (fun i => X i-0)=X by funext i; grind] at hw

theorem Atlas.exact (h : Atlas k t W Z) (hx : Image d t W Z S (Z x)) :
    InSpan t S x := by
  obtain ⟨y,hy,hz⟩ := hx
  have hw : VSpan d W (Z (fun i => x i-1*y i)) := by
    rw [h.lin,k.one]
    rwa [show (fun i => Z x i-1*Z y i)=(fun i => Z x i-Z y i) by funext i; grind]
  have hz' := InSpan.of_zero (h.inject _ hw) S
  have add := hz'.submul hy (-1)
  rwa [show (fun i => x i-1*y i-(-1)*y i)=x by funext i; grind] at add

theorem Atlas.grow (h : Atlas k t W Z) (fresh : ¬InSpan t S x) :
    Extend k (Image d t W Z S) (Image d t W Z (x::S)) (Z x) := by
  refine ⟨h.realSpace S,h.realSpace _,fun hx => fresh (h.exact hx),?_,
    Image.self _ _ _ (InSpan.self t (by simp)),?_⟩
  · exact fun _ hy => hy.mono (fun _ hm => InSpan.self t (List.mem_cons_of_mem x hm))
  rintro Y ⟨y,hy,hw⟩
  obtain ⟨r,hr⟩ := hy.split
  refine ⟨r,_,hr,?_⟩
  rw [h.lin]
  rwa [show (fun i => Y i-k.map r*Z x i-(Z y i-k.map r*Z x i))=
    (fun i => Y i-Z y i) by funext i; grind]

theorem Atlas.into (h : Atlas k t W Z) (mapped : ∀ x∈S, VSpan d (D++W) (Z x))
    (hx : Image d t W Z S X) : VSpan d (D++W) X := by
  obtain ⟨x,sx,hw⟩ := hx
  have lin := VSpan.linear d (D++W)
  have mem : VSpan d (D++W) (Z x) := by
    apply sx.induct (P:=fun y => VSpan d (D++W) (Z y)) _ _ mapped h.nd
    · intro y hz
      rw [h.zero _ hz]
      exact lin.zero
    intro y z hy hz r
    rw [h.lin]
    exact lin.submul hy hz (k.real r)
  have res := lin.add (hw.mono (List.subset_append_right _ _)) mem
  rwa [show (fun i => X i-Z x i+Z x i)=X by funext i; grind] at res

theorem Hull.into {P : (ι → K) → Prop} (sub : ∀ Y, P Y → VSpan d D Y)
    (hx : Hull k P X) : VSpan d D X := by
  obtain ⟨Y,hy,hx⟩ := hx
  have lin := VSpan.linear d D
  have mem := lin.add (sub _ hx) (lin.scale (sub _ hy) k.imag)
  rwa [show (fun i => X i-k.I*Y i+times k.I Y i)=X by funext i; unfold times; grind] at mem


theorem Atlas.raw (h : Atlas k t W Z)
    (rep : ∀ X∈U, ∃ x y, VSpan d W (fun i => X i-Z x i) ∧
      VSpan d W (fun i => k.I*X i-Z y i)) :
    ∃ S, Image d t W Z S=VSpan d (U++W) := by
  induction U with
  | nil => exact ⟨[],h.nil⟩
  | cons X U ih =>
    obtain ⟨x,y,hx,hy⟩ := rep X (by simp)
    obtain ⟨S,hs⟩ := ih (fun Y hm => rep Y (List.mem_cons_of_mem X hm))
    let L := x::y::S
    have incl : ∀ T, VSpan d (U++W) T → Image d t W Z L T := by
      intro T ht
      rw [←hs] at ht
      exact ht.mono (fun _ hm => InSpan.self t (List.mem_cons_of_mem x (List.mem_cons_of_mem y hm)))
    have own : Core k (Image d t W Z L) X :=
      ⟨⟨x,InSpan.self t (by simp [L]),hx⟩,⟨y,InSpan.self t (by simp [L]),hy⟩⟩
    have lin := VSpan.linear d ((X::U)++W)
    have vx : VSpan d ((X::U)++W) X := VSpan.self _ (by simp)
    have back : ∀ T z, VSpan d ((X::U)++W) T →
        VSpan d W (fun i => T i-Z z i) → VSpan d ((X::U)++W) (Z z) := by
      intro T z ht hw
      have res := lin.sub ht (hw.mono (List.subset_append_right _ _))
      rwa [show (fun i => T i-(T i-Z z i))=Z z by funext i; grind] at res
    refine ⟨L,?_⟩
    funext T
    apply propext
    constructor
    · intro ht
      apply h.into _ ht
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hm
      · exact back _ _ vx hx
      rcases List.mem_cons.mp hm with rfl|hm
      · exact back _ _ (lin.scale vx k.imag) hy
      have hz' := Image.self d W Z (InSpan.self t hm)
      rw [hs] at hz'
      exact hz'.mono (fun _ he => List.mem_cons_of_mem _ he)
    intro ht
    have all : Core k (Image d t W Z L) T := by
      apply ht _ (Core.linear (h.realSpace L))
      intro Q hQ
      rcases List.mem_cons.mp hQ with rfl|hm
      · exact own
      have q := VSpan.self d hm
      exact ⟨incl _ q,incl _ ((VSpan.linear d _).scale q k.imag)⟩
    exact all.1

theorem Generates.mem {P : (ι → K) → Prop} (g : Generates d W D P)
    (hx : X∈D) : P X :=
  (g.span _).mp (VSpan.self d (List.mem_append_left _ hx))

theorem Generates.dim {P : K → Prop} {s : List K} (b₀ : Basis d P s)
    (g : Generates d W D (VSpan d (packet s X++W))) :
    D.length=defect b₀ X W := by
  obtain ⟨C,hC,hc⟩ := defect_attained b₀ X W
  have upper : D.length≤C.length := by
    apply g.ind.le
    intro Y hy
    apply (g.mem hy).trans
    intro T ht
    rcases List.mem_append.mp ht with hm|hm
    · exact (fills_iff b₀).mp hc _ hm
    exact VSpan.self _ (List.mem_append_right _ hm)
  have lower := defect_le b₀ ((fills_iff (X:=X) (W:=W) (D:=D) b₀).mpr
    (fun _ hm => (g.span _).mpr (VSpan.self d (List.mem_append_left _ hm))))
  omega

theorem hull_span (k : Scalars d R) (U : List (ι → K)) :
    Hull k (VSpan d U)=VSpan d U := by
  funext X
  apply propext
  have lin := VSpan.linear d U
  exact ⟨Hull.into (fun _ h => h), Hull.own (k:=k) ⟨lin.zero,fun hx hy a =>
    lin.submul hx hy (k.real a)⟩⟩

theorem core_span (k : Scalars d R) (U : List (ι → K)) :
    Core k (VSpan d U)=VSpan d U := by
  funext X
  apply propext
  exact ⟨fun hx => hx.1, fun hx => ⟨hx,(VSpan.linear d _).scale hx k.imag⟩⟩

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem Atlas.split (h : Atlas k t W Z) (hv : 0<vol t S) :
    DimPair k W (Image d t W Z S) S.length := by
  induction S with
  | nil => rw [h.nil]; exact DimPair.zero k W
  | cons x S ih =>
    obtain ⟨vS,hx⟩ := vol_cons_iff.mp hv
    exact (ih vS).step (h.grow hx)

theorem Atlas.choose (h : Atlas k t W Z)
    (rep : ∀ X∈U, ∃ x y, VSpan d W (fun i => X i-Z x i) ∧
      VSpan d W (fun i => k.I*X i-Z y i)) :
    ∃ S, 0<vol t S ∧ Image d t W Z S=VSpan d (U++W) := by
  obtain ⟨L,hL⟩ := h.raw rep
  obtain ⟨S,sub,hv,sp⟩ := real_basis t L
  refine ⟨S,hv,?_⟩
  rw [←hL]
  funext X
  apply propext
  exact ⟨fun hx => hx.mono (fun _ hm => InSpan.self t (sub.subset hm)),fun hx => hx.mono sp⟩

theorem Atlas.dim {P : K → Prop} {s : List K} (b₀ : Basis d P s)
    (h : Atlas k t W Z) (hv : 0<vol t S)
    (he : Image d t W Z S=VSpan d (packet s X++W)) :
    S.length=2*defect b₀ X W := by
  obtain ⟨A,B,ha,hb,len⟩ := h.split hv
  rw [he,hull_span] at ha
  rw [he,core_span] at hb
  rw [ha.dim b₀,hb.dim b₀] at len
  omega

theorem Atlas.rank (h : Atlas k t W Z) (hv : 0<vol t S)
    (sub : ∀ X, Image d t W Z S X → VSpan d (D++W) X) :
    S.length≤2*D.length := by
  obtain ⟨A,B,ha,hb,len⟩ := h.split hv
  have leA := ha.ind.le (D:=D) (fun _ hm => Hull.into sub (ha.mem hm))
  have leB := hb.ind.le (D:=D) (fun _ hm => sub _ (hb.mem hm).1)
  omega

end
end CapProjectionIX101
#print axioms CapProjectionIX101.Atlas.grow
#print axioms CapProjectionIX101.Atlas.split
#print axioms CapProjectionIX101.Atlas.dim
#print axioms CapProjectionIX101.Atlas.rank
