import Tick
namespace Orbit
noncomputable section
open Cho Classical
set_option linter.unusedVariables false
abbrev DP (s : Board) (z : Int) := {p : Der s // p.val.wt false=z}
abbrev DC (s : Board) (z : Int) := {p : Core s // p.val.wt=z}

structure Solution (scope : Board → Int → Prop) where
  iso : ∀ s z, scope s z → Iso (DP s z) (DC s z)
  des : ∀ {s z} (hs : scope s z) (p : DP s z) {i j}, Edge s i j →
    ((iso s z hs).f p).val.val.des i j=p.val.val.dex false i j
  nat : ∀ {s t z} (hs : scope s z) (ht : scope t z) {p : DP s z} {q : DP t z}
    {r : Spin s t}, Links r p.val.val q.val.val →
    Echo r ((iso s z hs).f p).val.val ((iso t z ht).f q).val.val

def Allow (k : Bool) (g : Nat) := k=true → 0 < g
abbrev PP (s : Board) (b : Bool) (z : Int) (k : Bool) :=
  {p : Perm s // p.wt b=z ∧ Allow k (moving p).gaps}
abbrev CC (s : Board) (b : Bool) (z : Int) (k : Bool) :=
  {c : Paint s // level b c=z ∧ Allow k (colored c).gaps}
variable {s t : Board} {b k : Bool} {z : Int} {i j : Nat}
abbrev Frame (s : Board) (k : Bool) := {m : Mask s // Allow k m.gaps}
abbrev leftB (b : Bool) (z : Int) (m : Frame s k) := DP m.val.dom (z-bonus b m.val.gaps)
abbrev rightB (b : Bool) (z : Int) (m : Frame s k) := DC m.val.dom (z-bonus b m.val.gaps)

def embP (m : Frame s k) (p : leftB b z m) : PP s b z k :=
  ⟨putP m.val p.val,by
    rw [putP_wt,putP_on,p.property]
    exact ⟨by unfold bonus; omega,m.property⟩⟩
def embC (m : Frame s k) (p : rightB b z m) : CC s b z k :=
  ⟨(select b).f (putC m.val p.val),by
    unfold level; rw [select_gaps,select_wt,putC_on]
    change p.val.val.wt + _ = _ ∧ _
    rw [p.property]; exact ⟨by omega,m.property⟩⟩

theorem embP_inj {m : Frame s k} {p q : leftB b z m} (h : embP m p=embP m q) : p=q := by
  apply Subtype.ext; apply Subtype.ext; apply Perm.ext
  exact fun i hi => congrArg (fun x : PP s b z k => x.val.f i) h
theorem embC_inj {m : Frame s k} {p q : rightB b z m} (h : embC m p=embC m q) : p=q := by
  have v := congrArg (fun x : CC s b z k => (select b).g x.val) h
  simp only [embC,Iso.gf] at v
  apply Subtype.ext; apply Subtype.ext; apply Paint.ext
  · exact fun i hi => congrArg (fun x => x.w i) v
  · exact congrArg (fun x : Paint s => x.f) v

theorem embP_sur (p : PP s b z k) : ∃ m : Frame s k, ∃ d : leftB b z m, embP m d=p := by
  let m : Frame s k := ⟨moving p.val,p.property.2⟩
  let d := stripP p.val m.val rfl
  have h : putP m.val d=p.val := by apply Perm.ext; intro i _; rfl
  have eq := putP_wt b d
  rw [h,p.property.1] at eq
  exact ⟨m,⟨d,by unfold bonus; omega⟩,Subtype.ext h⟩
theorem embC_sur (p : CC s b z k) : ∃ m : Frame s k, ∃ d : rightB b z m, embC m d=p := by
  let c := (select b).g p.val
  have eq : (select b).f c=p.val := Iso.fg _ _
  have ok := p.property
  unfold level at ok
  rw [← eq,select_gaps,select_wt] at ok
  let m : Frame s k := ⟨colored c,ok.2⟩
  let d := stripC c m.val rfl
  have h : putC m.val d=c := by refine Paint.ext ?_ rfl; intro i _; rfl
  have v : d.val.wt=z-bonus b m.val.gaps := by
    change c.wt=z-bonus b (colored c).gaps; omega
  exact ⟨m,⟨d,v⟩,Subtype.ext (by change (select b).f (putC m.val d)=_; rw [h,eq])⟩

variable {scope : Board → Int → Prop} (d : Solution scope)
abbrev Can (scope : Board → Int → Prop) (s : Board) (b : Bool) (z : Int) (k : Bool) :=
  ∀ m : Frame s k, scope m.val.dom (z-bonus b m.val.gaps)
variable (hs : Can scope s b z k)

def liftF (d : Solution scope) (hs : Can scope s b z k) (p : PP s b z k) : CC s b z k :=
  let m := (embP_sur p).choose
  let a := (embP_sur p).choose_spec.choose
  embC m ((d.iso _ _ (hs m)).f a)
def liftG (d : Solution scope) (hs : Can scope s b z k) (p : CC s b z k) : PP s b z k :=
  let m := (embC_sur p).choose
  let a := (embC_sur p).choose_spec.choose
  embP m ((d.iso _ _ (hs m)).g a)
theorem liftF_eq (m : Frame s k) (p : leftB b z m) :
    liftF d hs (embP m p)=embC m ((d.iso _ _ (hs m)).f p) := by
  suffices aux : ∀ n : Frame s k, ∀ q : leftB b z n, embP n q=embP m p →
      embC (b:=b) (z:=z) n ((d.iso _ _ (hs n)).f q)=embC m ((d.iso _ _ (hs m)).f p) from
    aux _ _ (embP_sur (embP m p)).choose_spec.choose_spec
  intro n q eq
  have v := congrArg (fun x : PP s b z k => moving x.val) eq
  simp only [embP,putP_on] at v
  have : n=m := Subtype.ext v; subst n
  rw [embP_inj eq]
theorem liftG_eq (m : Frame s k) (p : rightB b z m) :
    liftG d hs (embC m p)=embP m ((d.iso _ _ (hs m)).g p) := by
  suffices aux : ∀ n : Frame s k, ∀ q : rightB b z n, embC n q=embC m p →
      embP (b:=b) (z:=z) n ((d.iso _ _ (hs n)).g q)=embP m ((d.iso _ _ (hs m)).g p) from
    aux _ _ (embC_sur (embC m p)).choose_spec.choose_spec
  intro n q eq
  have v := congrArg (fun x : CC s b z k => colored ((select b).g x.val)) eq
  simp only [embC,Iso.gf,putC_on] at v
  have : n=m := Subtype.ext v; subst n
  rw [embC_inj eq]
def bundle : Iso (PP s b z k) (CC s b z k) :=
  ⟨liftF d hs,liftG d hs,by
    intro x; obtain ⟨m,p,rfl⟩ := embP_sur x
    rw [liftF_eq,liftG_eq,Iso.gf],by
    intro x; obtain ⟨m,p,rfl⟩ := embC_sur x
    rw [liftG_eq,liftF_eq,Iso.fg]⟩
theorem bundle_des (p : PP s b z k) (ed : Edge s i j) :
    ((bundle d hs).f p).val.des i j=p.val.dex b i j := by
  obtain ⟨m,p,rfl⟩ := embP_sur p
  simp only [bundle,liftF_eq]
  simp only [embP,embC,select_des _ _ ed,putP_dex _ _ ed]
  unfold splice
  split
  · rename_i u; split
    · rename_i v; exact d.des (hs m) p (subEdge ed (m.val.mem.mpr u) (m.val.mem.mpr v))
    · rfl
  · rfl

theorem Solution.nat' (d : Solution scope) {s t : Board} {z z' : Int}
    (hs : scope s z) (ht : scope t z') {p : DP s z} {q : DP t z'} {r : Spin s t}
    (h : Links r p.val.val q.val.val) :
    Echo r ((d.iso s z hs).f p).val.val ((d.iso t z' ht).f q).val.val := by
  have eq := h.wt false; rw [p.property,q.property] at eq
  subst z'; exact d.nat hs ht h
theorem bundle_nat (ht : Can scope t b z k) {p : PP s b z k} {q : PP t b z k}
    {r : Spin s t} (h : Links r p.val q.val) :
    Echo r ((bundle d hs).f p).val ((bundle d ht).f q).val := by
  obtain ⟨m,p,rfl⟩ := embP_sur p
  obtain ⟨n,q,rfl⟩ := embP_sur q
  have a := moving_align h
  simp only [embP,putP_on] at a
  simp only [bundle,liftF_eq,embC]
  exact select_echo ((putC_echo a).mpr (d.nat' (hs m) (ht n) ((putP_links a).mp h))) b
theorem bundle_gaps (p : PP s b z k) :
    (colored ((bundle d hs).f p).val).gaps=(moving p.val).gaps := by
  obtain ⟨m,p,rfl⟩ := embP_sur p
  simp only [bundle,liftF_eq]
  simp only [embP,embC,select_gaps,putC_on,putP_on]
end
end Orbit
