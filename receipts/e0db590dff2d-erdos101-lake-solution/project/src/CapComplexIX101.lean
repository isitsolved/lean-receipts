import CapRealSpanIX101

/- The height-zero field k is a quadratic complexification of an ordered
field R. The following subspace splitting uses only ring operations; no
topology on the ambient function field is required. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {K R ω ι : Type} [Field K] [Field R] {v : ω → Place K} {d : Divisors v}
  {P Q : (ι → K) → Prop} {X Y Z : ι → K} {a b : R} {c : K} {S W D : List (ι → K)}


structure Scalars (d : Divisors v) (R : Type) [Field R] where
  map : R → K
  I : K
  zero : map 0=0
  one : map 1=1
  add : ∀ a b, map (a+b)=map a+map b
  sub : ∀ a b, map (a-b)=map a-map b
  mul : ∀ a b, map (a*b)=map a*map b
  real : ∀ a, sizeH d (map a)=0
  imag : sizeH d I=0
  sq : I*I= -1
  split : ∀ c, sizeH d c=0 → ∃ a b, c=map a+I*map b
  separate : ∀ a b, map a+I*map b=0 → a=0 ∧ b=0

variable {k : Scalars d R}

theorem Scalars.const (k : Scalars d R) (a b : R) :
    sizeH d (k.map a+k.I*k.map b)=0 := by
  have h := sizeH_add d (k.map a) (k.I*k.map b)
  have hm := sizeH_mul d k.I (k.map b)
  rw [k.real] at h
  rw [k.real,k.imag] at hm
  omega

theorem back_scale (lin : VLinear d P) (hc : sizeH d c=0) (hn : c≠0)
    (hy : P (times c Y)) : P Y := by
  have hi := sizeH_solve d hn (Field.div_mul_cancel (x:=(1:K)) hn)
  rw [sizeH_one,hc] at hi
  have h := lin.scale hy (show sizeH d (1/c)=0 by omega)
  rwa [show times (1/c) (times c Y)=Y by
    funext i; unfold times
    have he := Field.div_mul_cancel (x:=(1:K)) hn
    grind] at h

structure RealSpace (k : Scalars d R) (P : (ι → K) → Prop) : Prop where
  zero : P (fun _ => 0)
  submul : ∀ {X Y}, P X → P Y → ∀ r, P (fun i => X i-k.map r*Y i)

theorem RealSpace.sub (hp : RealSpace k P) (hx : P X) (hy : P Y) :
    P (fun i => X i-Y i) := by
  have h := hp.submul hx hy 1
  rw [k.one] at h
  rwa [show (fun i => X i-1*Y i)=(fun i => X i-Y i) by funext i; grind] at h

theorem RealSpace.add (hp : RealSpace k P) (hx : P X) (hy : P Y) :
    P (fun i => X i+Y i) := by
  have h := hp.sub hx (hp.sub hp.zero hy)
  rwa [show (fun i => X i-(0-Y i))=(fun i => X i+Y i) by funext i; grind] at h

theorem RealSpace.scale (hp : RealSpace k P) (hx : P X) (a : R) :
    P (times (k.map a) X) := by
  have h := hp.sub hp.zero (hp.submul hp.zero hx a)
  rwa [show (fun i => 0-(0-k.map a*X i))=times (k.map a) X by
    funext i; unfold times; grind] at h

theorem RealSpace.complex (hp : RealSpace k P) (hi : ∀ Y, P Y → P (times k.I Y)) :
    VLinear d P := by
  refine ⟨hp.zero,?_⟩
  intro X Y c hx hy hc
  obtain ⟨a,b,rfl⟩ := k.split c hc
  have h := hp.submul (hp.submul hx hy a) (hi Y hy) b
  rwa [show (fun i => X i-k.map a*Y i-k.map b*times k.I Y i)=
    (fun i => X i-(k.map a+k.I*k.map b)*Y i) by funext i; unfold times; grind] at h

def Hull (k : Scalars d R) (P : (ι → K) → Prop) (X : ι → K) :=
  ∃ Y, P Y ∧ P (fun i => X i-k.I*Y i)

def Core (k : Scalars d R) (P : (ι → K) → Prop) (X : ι → K) :=
  P X ∧ P (times k.I X)

theorem Hull.own (hp : RealSpace k P) (hx : P X) : Hull k P X := by
  refine ⟨_,hp.zero,?_⟩
  rwa [show (fun i => X i-k.I*0)=X by funext i; grind]

theorem Hull.mono (hx : Hull k P X) (h : ∀ Y, P Y → Q Y) : Hull k Q X :=
  let ⟨Y,hy,hz⟩ := hx; ⟨Y,h _ hy,h _ hz⟩

theorem Core.mono (hx : Core k P X) (h : ∀ Y, P Y → Q Y) : Core k Q X :=
  ⟨h _ hx.1,h _ hx.2⟩

theorem Hull.linear (hp : RealSpace k P) : VLinear d (Hull k P) := by
  apply RealSpace.complex (k:=k)
  · refine ⟨Hull.own hp hp.zero,?_⟩
    intro X Y hx hy r
    obtain ⟨U,hu,hx⟩ := hx
    obtain ⟨V,hv,hy⟩ := hy
    refine ⟨_,hp.submul hu hv r,?_⟩
    rw [show (fun i => X i-k.map r*Y i-k.I*(U i-k.map r*V i))=
      (fun i => X i-k.I*U i-k.map r*(Y i-k.I*V i)) by funext i; grind]
    exact hp.submul hx hy r
  intro X hx
  obtain ⟨Y,hy,hx⟩ := hx
  refine ⟨_,hx,?_⟩
  rw [show (fun i => times k.I X i-k.I*(X i-k.I*Y i))=(fun i => 0-Y i) by
    funext i; unfold times; have := k.sq; grind]
  exact hp.sub hp.zero hy

theorem Core.linear (hp : RealSpace k P) : VLinear d (Core k P) := by
  apply RealSpace.complex (k:=k)
  · refine ⟨⟨hp.zero,?_⟩,?_⟩
    · rw [show times k.I (fun _ : ι => 0)=(fun _ => 0) by funext i; unfold times; grind]
      exact hp.zero
    intro X Y hx hy r
    refine ⟨hp.submul hx.1 hy.1 r,?_⟩
    rw [show times k.I (fun i => X i-k.map r*Y i)=
      (fun i => times k.I X i-k.map r*times k.I Y i) by funext i; unfold times; grind]
    exact hp.submul hx.2 hy.2 r
  intro X hx
  refine ⟨hx.2,?_⟩
  rw [show times k.I (times k.I X)=(fun i => 0-X i) by
    funext i; unfold times; have := k.sq; grind]
  exact hp.sub hp.zero hx.1


/-- One genuinely new real vector. -/
structure Extend (k : Scalars d R) (P Q : (ι → K) → Prop) (X : ι → K) : Prop where
  old : RealSpace k P
  enlarged : RealSpace k Q
  fresh : ¬ P X
  mono : ∀ Y, P Y → Q Y
  mem : Q X
  step : ∀ Y, Q Y → ∃ a, P (fun i => Y i-k.map a*X i)

theorem Extend.hull_growth (h : Extend k P Q X) (hy : Hull k Q Y) :
    ∃ c, sizeH d c=0 ∧ Hull k P (fun i => Y i-c*X i) := by
  obtain ⟨Z,hz,hr⟩ := hy
  obtain ⟨b,hb⟩ := h.step _ hz
  obtain ⟨a,ha⟩ := h.step _ hr
  refine ⟨_,k.const a b,_,hb,?_⟩
  rwa [show (fun i => Y i-(k.map a+k.I*k.map b)*X i-k.I*(Z i-k.map b*X i))=
    (fun i => Y i-k.I*Z i-k.map a*X i) by funext i; grind]

theorem Extend.core_stays (h : Extend k P Q X) (out : ¬ Hull k P X)
    (hy : Core k Q Y) : Core k P Y := by
  obtain ⟨a,ha⟩ := h.step _ hy.1
  obtain ⟨b,hb⟩ := h.step _ hy.2
  have lin := Hull.linear h.old
  have rel : Hull k P (times (k.map b+k.I*k.map (0-a)) X) := by
    rw [k.sub,k.zero]
    rw [show times (k.map b+k.I*(0-k.map a)) X =
        (fun i => k.I*(Y i-k.map a*X i)-(times k.I Y i-k.map b*X i)) by
        funext i; unfold times; grind]
    exact lin.sub (lin.scale (Hull.own h.old ha) k.imag) (Hull.own h.old hb)
  have zero : k.map b+k.I*k.map (0-a)=0 :=
    Classical.byContradiction (fun hn => out (back_scale lin (k.const b (0-a)) hn rel))
  obtain ⟨hb0,ha0⟩ := k.separate _ _ zero
  have ha0' : a=0 := by grind
  rw [ha0',k.zero] at ha
  rw [hb0,k.zero] at hb
  rw [show (fun i => Y i-0*X i)=Y by funext i; grind] at ha
  rw [show (fun i => times k.I Y i-0*X i)=times k.I Y by funext i; grind] at hb
  exact ⟨ha,hb⟩

theorem Extend.core_growth (h : Extend k P Q X) (hv : P Z)
    (hu : P (fun i => X i-k.I*Z i)) :
    Core k Q Z ∧ ¬Core k P Z ∧
    ∀ Y, Core k Q Y → ∃ c, sizeH d c=0 ∧ Core k P (fun i => Y i-c*Z i) := by
  refine ⟨⟨h.mono _ hv,?_⟩,?_,?_⟩
  · rw [show times k.I Z=(fun i => X i-(X i-k.I*Z i)) by funext i; unfold times; grind]
    exact h.enlarged.sub h.mem (h.mono _ hu)
  · intro hz
    apply h.fresh
    have hd := h.old.add hu hz.2
    rwa [show (fun i => X i-k.I*Z i+times k.I Z i)=X by funext i; unfold times; grind] at hd
  intro Y hy
  obtain ⟨a,ha⟩ := h.step _ hy.1
  obtain ⟨b,hb⟩ := h.step _ hy.2
  refine ⟨_,k.const b a,?_,?_⟩
  · rw [show (fun i => Y i-(k.map b+k.I*k.map a)*Z i)=
      (fun i => Y i-k.map a*X i+k.map a*(X i-k.I*Z i)-k.map b*Z i) by funext i; grind]
    exact h.old.submul (h.old.add ha (h.old.scale hu a)) hv b
  · rw [show times k.I (fun i => Y i-(k.map b+k.I*k.map a)*Z i)=
      (fun i => times k.I Y i-k.map b*X i+k.map b*(X i-k.I*Z i)+k.map a*Z i) by
      funext i; unfold times; have := k.sq; grind]
    exact h.old.add (h.old.add hb (h.old.scale hu b)) (h.old.scale hv a)


structure Generates (d : Divisors v) (W S : List (ι → K)) (P : (ι → K) → Prop) : Prop where
  ind : Free d W S
  span : ∀ X, VSpan d (S++W) X ↔ P X

theorem Generates.transfer (g : Generates d W S P) 
    (mono : ∀ Y, P Y → Q Y)
    (growth : ∀ Y, Q Y → ∃ c, sizeH d c=0 ∧ P (fun i => Y i-c*X i))
    (hx : P X) : Generates d W S Q := by
  refine ⟨g.ind,fun Y => ⟨fun hy => mono _ ((g.span Y).mp hy),?_⟩⟩
  intro hy
  obtain ⟨c,hc,hz⟩ := growth _ hy
  have lin := VSpan.linear d (S++W)
  have mem := lin.add ((g.span _).mpr hz) (lin.scale ((g.span X).mpr hx) hc)
  rwa [show (fun i => Y i-c*X i+times c X i)=Y by funext i; unfold times; grind] at mem

theorem Generates.grow (g : Generates d W S P) (lq : VLinear d Q)
    (mono : ∀ Y, P Y → Q Y)
    (growth : ∀ Y, Q Y → ∃ c, sizeH d c=0 ∧ P (fun i => Y i-c*X i))
    (hx : ¬P X) (hx' : Q X) : Generates d W (X::S) Q := by
  refine ⟨⟨fun hm => hx ((g.span X).mp hm),g.ind⟩,?_⟩
  intro Y
  rw [List.cons_append]
  constructor
  · intro hy
    apply hy Q lq
    intro Z hz
    rcases List.mem_cons.mp hz with rfl|hm
    · exact hx'
    exact mono _ ((g.span _).mp (VSpan.self d hm))
  intro hy
  obtain ⟨c,hc,hz⟩ := growth _ hy
  have lin := VSpan.linear d (X::(S++W))
  have mem := lin.add (((g.span _).mpr hz).mono (fun _ hm => List.mem_cons_of_mem X hm))
    (lin.scale (VSpan.self d (List.mem_cons_self (a:=X) (l:=S++W))) hc)
  rwa [show (fun i => Y i-c*X i+times c X i)=Y by funext i; unfold times; grind] at mem

def DimPair (k : Scalars d R) (W : List (ι → K)) (P : (ι → K) → Prop) (n : Nat) :=
  ∃ A B, Generates d W A (Hull k P) ∧ Generates d W B (Core k P) ∧ A.length+B.length=n

theorem DimPair.zero (k : Scalars d R) (W : List (ι → K)) :
    DimPair k W (VSpan d W) 0 := by
  have lin := VSpan.linear d W
  have hp : RealSpace k (VSpan d W) := ⟨lin.zero,fun hx hy a => lin.submul hx hy (k.real a)⟩
  refine ⟨[],[],⟨by trivial,?_⟩,⟨by trivial,?_⟩,rfl⟩
  · intro X
    refine ⟨fun hx => Hull.own hp hx,?_⟩
    rintro ⟨Y,hy,hz⟩
    have h := lin.add hz (lin.scale hy k.imag)
    rwa [show (fun i => X i-k.I*Y i+times k.I Y i)=X by funext i; unfold times; grind] at h
  intro X
  exact ⟨fun hx => ⟨hx,lin.scale hx k.imag⟩,fun hx => hx.1⟩

theorem DimPair.step {n : Nat} (old : DimPair k W P n) (h : Extend k P Q X) :
    DimPair k W Q (n+1) := by
  obtain ⟨A,B,ha,hb,len⟩ := old
  have hm : ∀ Y, Hull k P Y → Hull k Q Y := fun _ hy => hy.mono h.mono
  have cm : ∀ Y, Core k P Y → Core k Q Y := fun _ hy => hy.mono h.mono
  have hg : ∀ Y, Hull k Q Y → ∃ c, sizeH d c=0 ∧ Hull k P (fun i => Y i-c*X i) :=
    fun _ hy => h.hull_growth hy
  by_cases hin : Hull k P X
  · have ha' := ha.transfer hm hg hin
    obtain ⟨Z,hz,hu⟩ := hin
    obtain ⟨inQ,outP,cg⟩ := h.core_growth hz hu
    exact ⟨A,Z::B,ha',hb.grow (Core.linear h.enlarged) cm cg outP inQ,by rw [List.length_cons]; omega⟩
  have ha' := ha.grow (Hull.linear h.enlarged) hm hg hin (Hull.own h.enlarged h.mem)
  exact ⟨X::A,B,ha',⟨hb.ind,fun Y => ⟨fun hy => cm _ ((hb.span Y).mp hy),
    fun hy => (hb.span _).mpr (h.core_stays hin hy)⟩⟩,by rw [List.length_cons]; omega⟩

end
end CapProjectionIX101
#print axioms CapProjectionIX101.Extend.core_stays
#print axioms CapProjectionIX101.Extend.core_growth
#print axioms CapProjectionIX101.DimPair.step
