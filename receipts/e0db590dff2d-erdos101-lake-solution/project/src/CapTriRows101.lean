import CapTriRank101
namespace CapTriRows101
open Classical Lean.Grind CapAD101 CapVal101 CapWindowIX101 CapTriRank101
noncomputable section

set_option maxHeartbeats 1500000
variable {F R α ω:Type} [Field F] [Field R] {v:ω→Place F} {d:Divisors v}
  {E G:List (Quad α)} {V S:List α} {Y:α→XYZ→R}
  {ρ:Quad α→F} {i:α} {e:Quad α} {f:α→F} {T H n J:Nat} {P:F→Prop}

def Sol (ρ:Quad α→F) (E:List (Quad α)) (f:α→F) :=
  ∀e∈E,f e.c=(1-ρ e)*f e.a+ρ e*f e.b ∧ f e.d=0

def evs (ρ:Quad α→F) (E:List (Quad α)) (i:α) (f:α→F) :=
  if Sol ρ E f then f i else 0

def Cheap (d:Divisors v) (ρ:Quad α→F) (E:List (Quad α)) (T:Nat) :=
  ∀e∈E,ρ e≠0 ∧ ρ e≠1 ∧ sizeH d (ρ e)≤T

theorem kernel (ρ:Quad α→F) (E:List (Quad α)) : Kernel101 (Sol ρ E) := by
  constructor
  · intro e _
    grind
  · intro f hf g hg c e he
    have := hf e he
    have := hg e he
    grind

theorem sol_mono (hg:G⊆E) (h:Sol ρ E f) : Sol ρ G f :=
  fun e he=>h e (hg he)

theorem cheap_mono (hg:G⊆E) (h:Cheap d ρ E T) : Cheap d ρ G T :=
  fun e he=>h e (hg he)

theorem row (hp:proper e) (h:Cheap d ρ E T) (he:e∈E) (hi:attends e i) :
    ∃a c,attends e a ∧ a≠i ∧ attends e c ∧ c≠i ∧
     ∃r t:F,sizeH d r≤2*T ∧ sizeH d t≤2*T ∧
       ∀f,Sol ρ E f → f i=r*f a+t*f c := by
  obtain ⟨h₁,h₂,h₃⟩ := h e he
  have hn : 1-ρ e≠0 := by grind
  have hc : sizeH d (1-ρ e)≤T := by have := sizeH_sub d 1 (ρ e);rw [sizeH_one] at this;omega
  have frac (x y:F) (hx:sizeH d x≤T) (hy:sizeH d y≤T) (ny:y≠0) : sizeH d (x/y)≤2*T :=
    Nat.le_trans (sizeH_solve d ny (Field.div_mul_cancel ny)) (by omega)
  have neg (x:F) (hx:sizeH d x≤T) : sizeH d (-x)≤T := by
    have := sizeH_sub d 0 x
    rw [sizeH_zero,show (0:F)-x = -x by grind] at this
    omega
  have ho : sizeH d 1 ≤ T := by simp
  simp [proper] at hp
  rcases hi with rfl|rfl|rfl|rfl
  · refine ⟨e.c,e.b,.inr (.inr (.inl rfl)),by grind,.inr (.inl rfl),by grind,
      1/(1-ρ e),-ρ e/(1-ρ e),frac _ _ ho hc hn,frac _ _ (neg _ h₃) hc hn,?_⟩
    intro f hf
    have := (hf _ he).1
    grind
  · refine ⟨e.c,e.a,.inr (.inr (.inl rfl)),by grind,.inl rfl,by grind,
      1/ρ e,-(1-ρ e)/ρ e,frac _ _ ho h₃ h₁,frac _ _ (neg _ hc) h₃ h₁,?_⟩
    intro f hf
    have := (hf _ he).1
    grind
  · exact ⟨e.a,e.b,.inl rfl,by grind,.inr (.inl rfl),by grind,1-ρ e,ρ e,
      by omega,by omega,fun _ hf=>(hf _ he).1⟩
  · exact ⟨e.a,e.b,.inl rfl,by grind,.inr (.inl rfl),by grind,0,0,by simp,by simp,
      fun _ hf=>by have := (hf _ he).2;grind⟩

theorem design (hp:Window d n H P) (g:FrameGraph V E Y) (deg:Degree V E J)
    (sm:Cheap d ρ E T) : TriDesign d V E (evs ρ E) P J (2*T) := by
  refine ⟨g.nv,g.nd,g.g.properE,g.g.vertices,g.uq,deg,?_⟩
  intro e he i hi
  obtain ⟨a,c,ha,na,hc,nc,r,t,hr,ht,rel⟩ := row (g.g.properE _ he) sm he hi
  refine ⟨a,c,ha,na,hc,nc,r,t,?_,_,by omega,hp.common _ _⟩
  intro f
  unfold evs
  by_cases h:Sol ρ E f
  · simp [h,rel _ h]
  · simp [h];grind

variable {L:Nat} {ζ:Nat→(α→F)→F} {s:List Nat} {a b c:α} {r t:F}
def Ready (d:Divisors v) (ρ:Quad α→F) (E:List (Quad α)) (s:List Nat)
    (ζ:Nat→(α→F)→F) (L:Nat) (a:α) :=
  ∃p:Nat→F,(∀j∈s,sizeH d (p j)≤L) ∧
    ∀f,Sol ρ E f → f a=fs s (fun j=>ζ j f*p j)

theorem fill (hr:sizeH d r≤T) (ht:sizeH d t≤T)
    (hrow:∀f,Sol ρ E f → f b=r*f a+t*f c)
    (ha:Ready d ρ E s ζ L a) (hc:Ready d ρ E s ζ L c) :
    Ready d ρ E s ζ (2*(T+L)) b := by
  obtain ⟨p,hp,hp'⟩ := ha
  obtain ⟨q,hq,hq'⟩ := hc
  refine ⟨fun j => r*p j + t*q j,?_,?_⟩
  · intro j hj
    apply Nat.le_trans (sizeH_add d _ _)
    apply Nat.le_trans (Nat.add_le_add (sizeH_mul d _ _) (sizeH_mul d _ _))
    have := hp j hj; have := hq j hj
    omega
  · intro f hf
    rw [hrow _ hf,hp' _ hf,hq' _ hf,←fs_mul,←fs_mul,←fs_add]
    exact fs_congr (fun _ _ => by grind)

theorem realize (d : Divisors v) (low : ∀ x, P x → sizeH d x ≤ H)
    {i : α} {s : List Nat} {ζ : Nat → (α → F) → F}
    (h : Represented P (evs ρ E) s ζ i) :
    Ready d ρ E s ζ (2*H) i := by
  obtain ⟨x,hx,hp,p,hp',hr⟩ := h
  refine ⟨fun j => p j/x,?_,?_⟩
  · intro j hj
    apply Nat.le_trans (sizeH_solve d hx (Field.div_mul_cancel hx))
    have := low _ hp; have := low _ (hp' _ hj)
    omega
  · intro f hf
    have hrel := hr f
    rw [evs,if_pos hf] at hrel
    have he : x * fs s (fun j => ζ j f * (p j/x)) = fs s (fun j => ζ j f * p j) := by
      rw [←fs_mul]
      exact fs_congr (fun _ _ => by grind)
    grind


def Span (ρ:Quad α→F) (V:List α) (E:List (Quad α)) (s:List Nat) (U:α→Nat→F) :=
  ∀f,Sol ρ E f → ∃w:Nat→F,∀i∈V,f i=fs s (fun k=>w k*U i k)

theorem covered_spans (d : Divisors v)
    (h : ∀ i ∈ V, Ready d ρ E s ζ L i) :
    ∃ U : α → Nat → F, Span ρ V E s U ∧ EntryBound d V s U L := by
  have hall : ∀ i, ∃ p : Nat → F, i ∈ V → (∀ j ∈ s, sizeH d (p j) ≤ L) ∧
      ∀ f, Sol ρ E f → f i=fs s (fun j => ζ j f * p j) := by
    intro i
    by_cases hi : i ∈ V
    · obtain ⟨p,hp⟩ := h i hi
      exact ⟨p,fun _ => hp⟩
    · exact ⟨fun _ => 0,fun hf => False.elim (hi hf)⟩
  let U := fun i => Classical.choose (hall i)
  exact ⟨U,fun f hf => ⟨fun j => ζ j f,fun i hi =>
    ((Classical.choose_spec (hall i)) hi).2 f hf⟩,
    fun i hi => ((Classical.choose_spec (hall i)) hi).1⟩


def width (J:Nat) := 2*chargeRate J
def price (J T h:Nat) := 2*(2*T+2*(windowRate J*(1+2*T)*h))

theorem span_all (res:ConstantResidue d) {z:F} (hz:0<sizeH d z)
    (place:Placement d α) (h:FrameGraph V E Y) (deg:Degree V E J)
    (cheap:Cheap d ρ E T) : ∃s:List Nat,∃U:α→Nat→F,
      s.length≤width J ∧ Span ρ V E s U ∧ EntryBound d V s U (price J T (sizeH d z)) := by
  have win := pole_window res hz (windowRate J*(1+2*T))
  obtain ⟨s₀,_,hm,hs⟩ := win.finite
  obtain ⟨u,hu,hm',ind⟩ := win.large
  obtain ⟨W,s,ζ,hw,hlen,covered⟩ :=
    CapTriRank101.placement_rank place J (α→F) V E (evs ρ E) _ (2*T)
      win.linear ⟨s₀,hm,hs⟩ ⟨u,by omega,hm',ind⟩ (design win h deg cheap)
  have all (i:α) (hi:i∈V) : Ready d ρ E s ζ (price J T (sizeH d z)) i := by
    obtain ⟨e,he,hat,clean⟩ := clean_row h.g h.col h.nd h.uq deg hw hi
    obtain ⟨a,c,ha,na,hc,nc,r,t,hr,ht,rel⟩ := row (h.g.properE _ he) cheap he hat
    exact fill hr ht rel
      (realize d win.height (covered _ (incident_mem h he ha)
        (fun hm=>clean ⟨a,hm,inner_of_attends hat ha na.symm⟩)))
      (realize d win.height (covered _ (incident_mem h he hc)
        (fun hm=>clean ⟨c,hm,inner_of_attends hat hc nc.symm⟩)))
  obtain ⟨U,sp,hU⟩ := covered_spans d all
  exact ⟨s,U,hlen,sp,hU⟩

theorem rank (res:ConstantResidue d) {z:F} (hz:0<sizeH d z)
    (place:Placement d α) (h:FrameGraph V E Y) (deg:Degree V E J)
    (cheap:Cheap d ρ E T) : dim101 (Sol ρ E) V ≤ width J := by
  obtain ⟨s,U,hs,sp,_⟩ := span_all res hz place h deg cheap
  obtain ⟨W,hW,hw,hd⟩ := few_anchors V s U
  apply Nat.le_trans _ (Nat.le_trans hw hs)
  apply rank_le hW
  intro f hf hz i hi
  obtain ⟨w,he⟩ := sp f hf
  have heq (a:α) (ha:a∈V) : f a = Combination s U w a := he a ha
  rw [heq _ hi]
  exact hd w (fun a ha=>(heq _ (hW ha)).symm.trans (hz _ ha)) i hi


end
end CapTriRows101
#print axioms CapTriRows101.row
#print axioms CapTriRows101.design
#print axioms CapTriRows101.span_all
#print axioms CapTriRows101.rank
