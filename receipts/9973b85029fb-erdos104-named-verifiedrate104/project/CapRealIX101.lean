import CapChargeIX101

/- Coordinate construction for the complex constants. Take an independent
sublist of the joint input packet modulo W and use two real coordinates
for each of its elements. No rank, chart or capacity assumption remains. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {K R ω ι α γ : Type} [Field K] [Field R] {v : ω → Place K} {d : Divisors v}
  {k : Scalars d R} {X Y : ι → K} {U W D : List (ι → K)}
  {t : List γ} {x y : γ → R} {S B : List (γ → R)} {Z : (γ → R) → ι → K}

abbrev PlaceIdx (ι K : Type) := (ι → K) × Bool

def rowsIX (E : List (ι → K)) : List (PlaceIdx ι K) :=
  E.flatMap (fun e => [(e,false),(e,true)])

def codeIX (k : Scalars d R) (u : PlaceIdx ι K → R) (e : ι → K) :=
  k.map (u (e,false))+k.I*k.map (u (e,true))

def synth (k : Scalars d R) : List (ι → K) → (PlaceIdx ι K → R) → ι → K
  | [],_,_ => 0
  | e::E,u,i => codeIX k u e*e i+synth k E u i

variable {E : List (ι → K)} {u : PlaceIdx ι K → R}


omit [Field K] in
theorem rowsIX.nd (h : E.Nodup) : (rowsIX E).Nodup := by
  induction E with
  | nil => simp [rowsIX]
  | cons X E ih =>
    obtain ⟨hn,he⟩ := List.nodup_cons.mp h
    have nd := ih he
    simp only [rowsIX,List.flatMap_cons,List.cons_append,List.nil_append,List.nodup_cons]
    exact ⟨by simp [hn],by simp [hn],nd⟩

theorem synth.lin (k : Scalars d R) (E : List (ι → K))
    (u v : PlaceIdx ι K → R) (r : R) :
    synth k E (fun i => u i-r*v i)=(fun i => synth k E u i-k.map r*synth k E v i) := by
  induction E with
  | nil => funext i; simp [synth]; grind
  | cons X E ih =>
    funext i
    simp only [synth,ih,codeIX,k.sub,k.mul]
    grind

theorem synth.vanish (k : Scalars d R) (hz : ∀ i∈rowsIX E, u i=0) :
    synth k E u=(fun _ => 0) := by
  induction E with
  | nil => rfl
  | cons X E ih =>
    have h₀ := hz (X,false) (by simp [rowsIX])
    have h₁ := hz (X,true) (by simp [rowsIX])
    have ht := ih (fun _ hm => hz _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    funext i
    rw [synth,ht,codeIX,h₀,h₁,k.zero]
    grind

theorem synth.mem (k : Scalars d R) (E W : List (ι → K)) (u : PlaceIdx ι K → R) :
    VSpan d (E++W) (synth k E u) := by
  induction E with
  | nil => exact (VSpan.linear d W).zero
  | cons X E ih =>
    have lin := VSpan.linear d ((X::E)++W)
    exact lin.add (lin.scale (VSpan.self d (List.mem_cons_self (a:=X) (l:=E++W)))
      (k.const (u (X,false)) (u (X,true))))
      (ih.mono (fun _ hm => List.mem_cons_of_mem X hm))

theorem synth.inject (k : Scalars d R) (free : Free d W E)
    (hx : VSpan d W (synth k E u)) : ∀ i∈rowsIX E, u i=0 := by
  induction E with
  | nil => simp [rowsIX]
  | cons X E ih =>
    obtain ⟨hn,he⟩ := free
    have lin := VSpan.linear d (E++W)
    have hc : VSpan d (E++W) (times (codeIX k u X) X) := by
      have hh := lin.sub (hx.mono (List.subset_append_right _ _)) (synth.mem k E W u)
      rwa [show (fun i => synth k (X::E) u i-synth k E u i)=times (codeIX k u X) X by
        funext i; rw [synth,times]; grind] at hh
    have hz : codeIX k u X=0 := Classical.byContradiction
      (fun ne => hn (back_scale lin (k.const _ _) ne hc))
    have ht : synth k (X::E) u=synth k E u := by
      funext i; rw [synth,hz]; grind
    rw [ht] at hx
    obtain ⟨h₀,h₁⟩ := k.separate _ _ hz
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hm
    · exact h₀
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h₁
    exact ih he hx i hm

theorem synth.atlas (k : Scalars d R) (free : Free d W E) :
    Atlas k (rowsIX E) W (synth k E) :=
  ⟨rowsIX.nd free.nodup,synth.lin k E,fun _ => synth.vanish k,fun _ => synth.inject k free⟩


theorem synth.on_axis (k : Scalars d R) (nd : E.Nodup) (hx : X∈E) (b : Bool) :
    synth k E (axis R (X,b))=times (if b then k.I else 1) X := by
  induction E with
  | nil => simp at hx
  | cons Y E ih =>
    obtain ⟨hn,he⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with rfl|hm
    · have hz : ∀ i∈rowsIX E, axis R (X,b) i=0 := by
        intro i hi
        obtain ⟨z,hz,hj⟩ := List.mem_flatMap.mp hi
        have ne : z≠X := fun eq => hn (eq ▸ hz)
        rcases List.mem_cons.mp hj with rfl|hj
        · simp [axis,ne]
        obtain rfl := List.mem_singleton.mp hj
        simp [axis,ne]
      have h := synth.vanish k hz
      funext i
      rw [synth,h]
      cases b <;> simp [codeIX,axis,k.zero,k.one,times] <;> grind
    have ne : Y≠X := fun h => hn (h ▸ hm)
    funext i
    rw [synth,ih he hm]
    simp [codeIX,axis,k.zero,ne]
    grind

theorem synth.axes (k : Scalars d R) (free : Free d W E)
    (hx : VSpan d (E++W) X) :
    Core k (Image d (rowsIX E) W (synth k E) (axes R (rowsIX E))) X := by
  have h := synth.atlas k free
  apply hx _ (Core.linear (h.realSpace _))
  intro Y hy
  rcases List.mem_append.mp hy with hm|hm
  · have mem := fun b => Image.self d W (synth k E)
      (axis_span _ h.nd (axis R (Y,b)))
    constructor
    · have h' := mem false
      rw [synth.on_axis k free.nodup hm] at h'
      rwa [show times (if false then k.I else 1) Y=Y by funext i; simp [times]; grind] at h'
    have h' := mem true
    rw [synth.on_axis k free.nodup hm] at h'
    exact h'
  have hY := VSpan.self d hm
  exact ⟨h.cover _ hY,h.cover _ ((VSpan.linear d W).scale hY k.imag)⟩

theorem synth.rep (k : Scalars d R) (free : Free d W E)
    (hx : VSpan d (E++W) X) :
    ∃ x y, VSpan d W (fun j => X j-synth k E x j) ∧
      VSpan d W (fun j => k.I*X j-synth k E y j) := by
  obtain ⟨⟨x,_,hx⟩,⟨y,_,hy⟩⟩ := synth.axes k free hx
  exact ⟨x,y,hx,hy⟩

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem complex_coordinates (k : Scalars d R) (root : CapRank101.PositiveRoots R) :
    FlagCoordinates d α R := by
  intro ι P s b A V W p _ _ _ hs
  obtain ⟨E,_,free,cover⟩ := free_sublist d W (V.flatMap (fun i => packet s (A i)))
  have h := synth.atlas k free
  obtain ⟨L,hl⟩ := h.blocks (V:=V) (s:=s) (A:=A)
    (fun i hi X hx => synth.rep k free (cover X (List.mem_flatMap.mpr ⟨i,hi,hx⟩)))
  exact ⟨PlaceIdx ι K,2,rowsIX E,L,h.nd,h.coords b hl,
    h.sparse root hs (fun i hi => (hl i hi).2)⟩

theorem complex_basis {z : K} (res : ConstantResidue d) (hz : 0<sizeH d z)
    (k : Scalars d R) (ha : CapWide101.Accumulates R) (hc : CapOrder101.Complete R)
    (root : CapRank101.PositiveRoots R) (J : Nat) :
    BasisIX d α J (2*chargeRate J) (anchorCost (2*chargeRate J) (2*windowRate J*sizeH d z)) :=
  flag_basis res hz ha hc root (complex_coordinates k root) J

end
end CapProjectionIX101
#print axioms CapProjectionIX101.synth.atlas
#print axioms CapProjectionIX101.complex_coordinates
#print axioms CapProjectionIX101.complex_basis
