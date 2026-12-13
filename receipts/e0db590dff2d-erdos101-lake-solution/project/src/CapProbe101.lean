import CapProbeWeight101

namespace CapProbe101
open CapGapRadii101 CapProbeWeight101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Band where
  c : ℂ
  lo : ℝ
  hi : ℝ
  pos : 0<lo
  ord : lo≤hi

def Band.core (U:Band) (x:ℂ):Prop := U.lo≤‖x-U.c‖ ∧ ‖x-U.c‖≤U.hi
def Band.halo (U:Band) (A:ℝ) (x:ℂ):Prop := U.lo≤A*‖x-U.c‖ ∧ ‖x-U.c‖≤A*U.hi

def gain (d:ℕ) : ℝ := 4*((d:ℝ)+1)^2
def pad (d:ℕ) : ℝ := (gain d^2)^(probesN d)
def lim (d:ℕ) : ℝ := 4^d*(4*gain d)
def width (d:ℕ) : ℝ := pad d * lim d

theorem grow (d:ℕ) : 1<gain d := by unfold gain;nlinarith [(Nat.cast_nonneg (α:=ℝ) d)]
theorem g₁ (d:ℕ) : 2*((d:ℝ)+1)≤gain d := by unfold gain;nlinarith [(Nat.cast_nonneg (α:=ℝ) d)]
theorem g₂ (d:ℕ) : 2*((d:ℝ)+1)^2≤gain d := by unfold gain;nlinarith
theorem padded (d:ℕ) : 1≤pad d:=one_le_pow₀ (one_le_pow₀ (grow d).le)
theorem lim_big (d:ℕ) : 2<lim d:=by
  have z:=grow d
  have h:1≤(4:ℝ)^d:=one_le_pow₀ (by norm_num)
  unfold lim
  nlinarith
theorem wide (d:ℕ) : 2<width d:=by
  have a:=padded d
  have b:=lim_big d
  unfold width
  nlinarith

def probes (d:ℕ) (U:Band) := levels d (gain d) (U.lo/pad d) ∪ levels d (gain d) U.hi
def nodes (d:ℕ) (U:Band) := (probes d U).image (fun r:ℝ=>U.c+(r:ℂ))

variable {d:ℕ} {U V:Band} {u v x x' y y':ℝ} {c:Coeff d}

theorem size (d:ℕ) (U:Band) : (nodes d U).card≤2*(probesN d+1) := by
  unfold nodes probes
  rw [two_mul]
  exact card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add (count _ _ _) (count _ _ _)))
theorem bracket (h:u∈probes d U) : 0<u ∧ U.lo≤pad d*u ∧ u≤pad d*U.hi := by
  have pp:=padded d
  have pos:0<pad d:=by linarith
  have plo:=U.pos
  have phi:=U.ord
  have d₀:0<U.lo/pad d:=div_pos plo pos
  have d₁:U.lo/pad d≤U.lo:=div_le_self plo.le pp
  have d₂:U.hi≤pad d*U.hi:=le_mul_of_one_le_left (plo.le.trans phi) pp
  have k:U.lo/pad d≤u ∧ u≤pad d*U.hi:=by
    rcases mem_union.mp h with hl|hr
    · obtain ⟨h₁,h₂⟩:=scale (grow d) d₀ hl
      change u≤U.lo/pad d*pad d at h₂
      rw [div_mul_cancel₀ _ pos.ne'] at h₂
      exact ⟨h₁,h₂.trans (phi.trans d₂)⟩
    obtain ⟨h₁,h₂⟩:=scale (grow d) (plo.trans_le phi) hr
    exact ⟨d₁.trans (phi.trans h₁),h₂.trans_eq (mul_comm _ _)⟩
  exact ⟨d₀.trans_le k.1,((div_le_iff₀ pos).mp k.1).trans_eq (mul_comm _ _),k.2⟩

theorem padded_node {x:ℂ} (hx:x∈nodes d U) : U.halo (width d) x := by
  obtain ⟨r,hr,rfl⟩:=mem_image.mp hx
  obtain ⟨hp,hl,hh⟩:=bracket hr
  have hw:pad d≤width d:=le_mul_of_one_le_right (by linarith [padded d])
    (by linarith [lim_big d])
  have phi:0<U.hi:=U.pos.trans_le U.ord
  unfold Band.halo
  rw [add_sub_cancel_left,Complex.norm_of_nonneg hp.le]
  exact ⟨hl.trans (mul_le_mul_of_nonneg_right hw hp.le),
    hh.trans (mul_le_mul_of_nonneg_right hw phi.le)⟩

theorem select (c:Coeff d) (U:Band) :
    ∃x∈probes d U,∃x'∈probes d U,x≤U.lo ∧ U.hi≤x' ∧
    Peak c (gain d) x ∧ Peak c (gain d) x' := by
  have hp:0<pad d:=by linarith [padded d]
  have l:=div_pos U.pos hp
  obtain ⟨x,he,hx⟩:=CapGapRadii101.find c (grow d) l
  obtain ⟨x',hf,hx'⟩:=CapGapRadii101.find c (grow d) (U.pos.trans_le U.ord)
  have h: x≤U.lo/pad d*pad d:=(scale (grow d) l he).2
  rw [div_mul_cancel₀ _ hp.ne'] at h
  exact ⟨x,mem_union.mpr (.inl he),x',mem_union.mpr (.inr hf),h,
    (scale (grow d) (U.pos.trans_le U.ord) hf).1,hx,hx'⟩
def drill (c:Coeff d) (U V:Band) :=
  ∃r∈probes d U, ∃z:ℂ,V.lo≤width d*‖z‖ ∧ ‖z‖≤width d*V.hi ∧ val c (r:ℂ) z=0

theorem free (hn:¬drill c U V) (hx:x∈probes d U)
    (hy:y∈probes d V) (hy':y'∈probes d V) (hyy:y≤y')
    (peak:Peak c (gain d) x) :
    ∃i j:Idx d, Corner c (gain d) x y i j ∧ Corner c (gain d) x y' i j := by
  have pos:0<pad d:=by linarith [padded d]
  have hp:=grow d
  have wide':1≤width d:=by linarith [wide d]
  let p:=slice c x
  have pz:p≠0:=by
    intro hs
    apply hn
    refine ⟨x,hx,(V.lo:ℂ),?_,?_,?_⟩
    · rw [Complex.norm_of_nonneg V.pos.le]
      exact le_mul_of_one_le_left V.pos.le wide'
    · rw [Complex.norm_of_nonneg V.pos.le]
      exact V.ord.trans (le_mul_of_one_le_left (V.pos.le.trans V.ord) wide')
    rw [←CapProbeWeight101.eval,show slice c x=p from rfl,hs,Polynomial.eval_zero]
  have avoid (a:ℂ) (h:p.eval a=0) : lim d*‖a‖≤y ∨ lim d*y'≤‖a‖ := by
    by_contra! hlt
    apply hn
    refine ⟨x,hx,a,?_,?_,by rw [←CapProbeWeight101.eval];exact h⟩
    · rw [width,mul_assoc]
      exact (bracket hy).2.1.trans (mul_le_mul_of_nonneg_left hlt.1.le pos.le)
    rw [width,mul_comm (pad d),mul_assoc]
    exact hlt.2.le.trans (mul_le_mul_of_nonneg_left (bracket hy').2.2 (by linarith [lim_big d]))
  obtain ⟨j,hj,h₁,h₂⟩:=CapRootGap101.gap (bracket hy).1 hyy (by linarith only [hp]:1≤4*gain d)
    (le_refl (lim d)) pz (CapProbeWeight101.degree _) avoid
  let l:Idx d:=⟨j,Nat.lt_succ_of_le hj⟩
  obtain ⟨i,chief⟩:=peak l
  exact ⟨i,l,win (bracket hx).1 (bracket hy).1 hp (g₁ d) peak chief h₁,
    win (bracket hx).1 (bracket hy').1 hp (g₁ d) peak chief h₂⟩
theorem trigger {a b:ℂ} (ha:U.lo≤‖a‖ ∧ ‖a‖≤U.hi)
    (hb:V.lo≤‖b‖ ∧ ‖b‖≤V.hi) (hz:val c a b=0) :
    drill c U V ∨ drill (CapProbeWeight101.flip c) V U := by
  by_contra! bad
  obtain ⟨x,hx,x',hx',xl,xh,px,_⟩:=select c U
  obtain ⟨y,hy,y',hy',yl,yh,py,py'⟩:=select (CapProbeWeight101.flip c) V
  have leX:=xl.trans (U.ord.trans xh)
  have leY:=yl.trans (V.ord.trans yh)
  obtain ⟨i,j,bl,tl⟩:=free bad.1 hx hy hy' leY px
  obtain ⟨j₂,i₂,bl',br⟩:=free bad.2 hy hx hx' leX py
  obtain ⟨j₃,i₃,tl',tr⟩:=free bad.2 hy' hx hx' leX py'
  obtain ⟨rfl,rfl⟩:=bl.flip.unique (grow d) bl'
  obtain ⟨rfl,rfl⟩:=tl.flip.unique (grow d) tl'
  have all:∀u v:ℝ,(u=x ∨ u=x')→(v=y ∨ v=y')→Corner c (gain d) u v i j:=by
    rintro _ _ (rfl|rfl) (rfl|rfl)
    · exact bl
    · exact tl
    · exact br.flip
    exact tr.flip
  have mid:=interior (grow d) (bracket hx).1 (bracket hy).1 (xl.trans ha.1)
    (ha.2.trans xh) (yl.trans hb.1) (hb.2.trans yh) all
  exact (nonzero (grow d) (g₂ d) mid) hz

def Strike (d:ℕ) (P:ℂ→ℂ→ℂ) (U V:Band) :=
  ∃x∈nodes d U, ∃y:ℂ, V.halo (width d) y ∧ P x y=0

theorem hit {P:ℂ→ℂ→ℂ} {a b:ℂ}
    (shift:∀x y:ℂ, P (U.c+x) (V.c+y)=val c x y)
    (ha:U.core a) (hb:V.core b) (hz:P a b=0) :
    Strike d P U V ∨ Strike d (fun y x=>P x y) V U := by
  have eq: val c (a-U.c) (b-V.c)=0:=by
    rw [←shift,add_sub_cancel,add_sub_cancel,hz]
  rcases trigger (U:=U) (V:=V) ha hb eq with h|h
  · obtain ⟨r,hr,z,hl,hh,zero⟩:=h
    left
    refine ⟨_,mem_image.mpr ⟨r,hr,rfl⟩,V.c+z,?_,?_⟩
    · unfold Band.halo
      rw [add_sub_cancel_left]
      exact ⟨hl,hh⟩
    exact (shift _ _).trans zero
  obtain ⟨r,hr,z,hl,hh,zero⟩:=h
  right
  refine ⟨_,mem_image.mpr ⟨r,hr,rfl⟩,U.c+z,?_,?_⟩
  · unfold Band.halo
    rw [add_sub_cancel_left]
    exact ⟨hl,hh⟩
  exact (shift _ _).trans ((swapped _ _ _).symm.trans zero)
end
end CapProbe101
#print axioms CapProbe101.bracket
#print axioms CapProbe101.padded_node
#print axioms CapProbe101.select
#print axioms CapProbe101.free
#print axioms CapProbe101.trigger
#print axioms CapProbe101.hit
