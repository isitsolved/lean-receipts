import CapFoot101
import CapBits101
/-!
# Finite-cylinder transfer of a contraction ticket

For each tested donor, the possible starting columns form a finite list.
If every column fails, one failure per column and the local tick cutoffs
give a single finite witness of that failure. This also handles comparing
a candidate with an arbitrarily distant occurrence of a recipient.
-/
namespace CapSignal101
open CapSquare101 CapSite101 CapBits101 CapFoot101
noncomputable section
variable {V I:Type} {B:Board V I} {T:Tests I} {o:Site}
  {v:V} {a b p:Ref} {D m d:Nat} {c:Int} {ν γ:Code}

def track (ν:Code) (a:Ref) (D m:Nat) (c:Int) :=
  ∀ i, Segment c m i → ∃ b, same ν a b ∧ b.1.1=i ∧ delta (2*D) b.1

def friends (ν:Code) (a p:Ref) (D m:Nat) :=
  ∀ b:Ref, owns ν b p → (b.1.1=p.1.1 → delta (4*D) b.1) ∧
    (¬same ν a b → ∃ b', same ν b b' ∧ delta (D-m) b'.1)

def service (ν:Code) (a:Ref) (D m:Nat) (c:Int) :=
  ∀ p:Ref, owns ν a p → Segment c m p.1.1 → delta (2*D) p.1 ∧ friends ν a p D m

def Signal (ν:Code) (a:Ref) (D m:Nat) (c:Int) :=
  track ν a D m c ∧ service ν a D m c

def Beam (d:Nat) (ν:Code) := ∀ D:Nat,d≤D → ∀ a:Ref,
  hasTick ν a → delta D a.1 → ∃ c:Int, Signal ν a D (D/d) c

theorem sum_rel (o z:Site) : plus o (rel o z)=z := by
  apply Prod.ext <;> simp only [plus,rel] <;> omega

theorem rel_sum (o z:Site) : rel o (plus o z)=z := by
  apply Prod.ext <;> simp only [plus,rel] <;> omega

theorem tick_ref (o:Site) (h:B.Valid) (hv:v∈B.lines) (j:Int) :
    ∃ b, tick B o b=some v ∧ b.1=rel o (B.tick v j) ∧ b.1.1=j-o.1 := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (h.tick_at hv j)
  refine ⟨(rel o (B.tick v j),i),?_,rfl,?_⟩
  · simp only [tick,sum_rel]
    exact hi
  simp only [rel,h.column v hv]

theorem ref_tick (h:tick B o a=some v) :
    v∈B.lines ∧ B.tick v (o.1+a.1.1)=plus o a.1 :=
  Board.mem_ticksAt.mp (List.mem_iff_getElem?.mpr ⟨a.2,h⟩)

theorem ref_mark {e:I} (h:mark B o p=some e) :
    e∈B.marks ∧ B.mark e=plus o p.1 :=
  Board.mem_marksAt.mp (List.mem_iff_getElem?.mpr ⟨p.2,h⟩)

theorem finite_signal (T:Tests I) (h:B.Valid) (ha:tick B o a=some v)
    (ht:Ticket B o v D m c) : Signal (shift o (encode B T)) a D m c := by
  obtain ⟨hv,_⟩ := ref_tick ha
  constructor
  · intro i hi
    obtain ⟨b,hb,he,hi'⟩ := tick_ref o h hv (i+o.1)
    refine ⟨b,(same_eq B T o a b).mpr ⟨v,ha,hb⟩,by omega,?_⟩
    rw [he]
    apply ht.donors (i+o.1)
    rwa [show i+o.1-o.1=i by omega]
  intro p hp hi
  obtain ⟨v',e,hv',he,hu⟩ := (owns_eq B T o a p).mp hp
  have hx : v'=v := Option.some.inj (hv'.symm.trans ha)
  subst v'
  obtain ⟨he',hm⟩ := ref_mark he
  have hr : rel o (B.mark e)=p.1 := by rw [hm,rel_sum]
  have hs : Segment c m ((B.mark e).1-o.1) := by
    change Segment c m (rel o (B.mark e)).1; rwa [hr]
  obtain ⟨hz,hf⟩ := ht.marks e he' hu hs
  rw [hr] at hz
  refine ⟨hz,?_⟩
  intro b hb
  obtain ⟨w,f,hw,hf',hu'⟩ := (owns_eq B T o b p).mp hb
  have hy : f=e := Option.some.inj (hf'.symm.trans he)
  subst f
  obtain ⟨hw',heq⟩ := ref_tick hw
  obtain ⟨ht',hh⟩ := hf w hu'
  constructor
  · intro hcol
    have hi' : (B.mark e).1=o.1+b.1.1 := by rw [hm,hcol];rfl
    rwa [hi',heq,rel_sum] at ht'
  intro hn
  obtain ⟨j,hj⟩ := hh (by rintro rfl; exact hn ((same_eq B T o a b).mpr ⟨_,ha,hw⟩))
  obtain ⟨u,hw'',he',_⟩ := tick_ref o h hw' j
  exact ⟨u,(same_eq B T o b u).mpr ⟨_,hw,hw''⟩,he'.symm ▸ hj⟩

theorem candidates (hs:Signal ν a D m c) : c∈(square zero (2*D)).map Prod.fst := by
  obtain ⟨b,_,he,hz⟩ := hs.1 c (by unfold Segment;omega)
  have hi : rel zero b.1=b.1 := by simp [rel,zero]
  exact List.mem_map.mpr ⟨b.1,delta_square (by rw [hi];exact hz),he⟩

/-- Only this one-sided prefix consequence of finite validity is required
on the genuine approximants. -/
def Legal (γ:Code) := ∀ a b:Ref, same γ a b → ∀ i:Nat,i≤b.2→hasTick γ (b.1,i)
def Stops (ν:Code) := ∀ z:Site,∃ i:Nat,¬hasTick ν (z,i)

theorem legal (B:Board V I) (T:Tests I) (o:Site) : Legal (shift o (encode B T)) := by
  intro a b h i hi
  obtain ⟨v,_,hb⟩ := (same_eq B T o a b).mp h
  unfold tick at hb
  obtain ⟨ht,_⟩ := List.getElem?_eq_some_iff.mp hb
  exact (tick_eq B T o (b.1,i)).mpr (Nat.lt_of_le_of_lt hi ht)

def Forced (ν:Code) (P:Code→Prop) :=
  ∃ l:List Query, ∀ γ:Code, Legal γ → (∀ q∈l,yes ν q ↔ yes γ q) → P γ

variable {P Q:Code→Prop}

theorem Forced.map (h:Forced ν P) (f:∀ γ:Code,P γ→Q γ) : Forced ν Q := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l,fun γ hγ hs => f γ (hl γ hγ hs)⟩

theorem Forced.and (h:Forced ν P) (h':Forced ν Q) :
    Forced ν (fun γ => P γ ∧ Q γ) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr⟩ := h'
  exact ⟨l++r,fun γ hγ hs => ⟨hl γ hγ (fun q hq => hs q (List.mem_append.mpr (.inl hq))),
    hr γ hγ (fun q hq => hs q (List.mem_append.mpr (.inr hq)))⟩⟩

theorem collect {α:Type} (l:List α) (F:α→Code→Prop) (h:∀ x∈l,Forced ν (F x)) :
    Forced ν (fun γ => ∀ x∈l,F x γ) := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    refine ((h a List.mem_cons_self).and hr).map ?_
    intro γ hh x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · exact hh.1
    exact hh.2 x hm

theorem confirm (q:Query) (h:yes ν q) : Forced ν (fun γ => yes γ q) :=
  ⟨[q],fun _ _ hs => (hs q List.mem_cons_self).mp h⟩

theorem deny (q:Query) (h:¬yes ν q) : Forced ν (fun γ => ¬yes γ q) :=
  ⟨[q],fun _ _ hs hh => h ((hs q List.mem_cons_self).mpr hh)⟩

theorem miss_site (hf:Stops ν) (z:Site) (hn:∀i:Nat, ¬same ν a (z,i)) :
    Forced ν (fun γ => ∀i:Nat, ¬same γ a (z,i)) := by
  obtain ⟨n,hi⟩ := hf z
  have hr := collect (ν:=ν) (List.range n) (fun i γ => ¬same γ a (z,i))
    (fun i _ => deny (3,[a,(z,i)]) (hn i))
  obtain ⟨l,hl⟩ := (deny (0,[(z,n)]) hi).and hr
  refine ⟨l,?_⟩
  intro γ hγ hs i hh
  have hu := hl γ hγ hs
  by_cases he : i<n
  · exact hu.2 i (List.mem_range.mpr he) hh
  exact hu.1 (hγ a (z,i) hh n (by dsimp only;omega))

theorem absent (hf:Stops ν) (n:Nat) (A:Site→Prop)
    (hn:¬∃ b:Ref, same ν a b ∧ A b.1 ∧ delta n b.1) :
    Forced ν (fun γ => ¬∃ b:Ref, same γ a b ∧ A b.1 ∧ delta n b.1) := by
  have hv := collect (ν:=ν) (square zero n)
    (fun z γ => A z → delta n z → ∀i:Nat, ¬same γ a (z,i)) (by
      intro z _
      by_cases ht : A z ∧ delta n z
      · exact (miss_site (a:=a) hf z (fun i hi => hn ⟨(z,i),hi,ht⟩)).map
          (fun _ hh _ _ => hh)
      exact ⟨[],fun _ _ _ hh hd => False.elim (ht ⟨hh,hd⟩)⟩)
  refine hv.map ?_
  rintro γ hγ ⟨b,hb,hu,hd⟩
  have hi : rel zero b.1=b.1 := by simp [rel,zero]
  exact hγ b.1 (delta_square (by rw [hi];exact hd)) hu hd b.2 hb

theorem miss_track (hf:Stops ν) (hn:¬track ν a D m c) :
    Forced ν (fun γ => ¬track γ a D m c) := by
  unfold track at hn
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hn
  have hs : Segment c m i := Classical.byContradiction (fun h => hi (fun hh => False.elim (h hh)))
  have hu := absent (a:=a) hf (2*D) (fun z => z.1=i) (fun hh => hi (fun _ => hh))
  exact hu.map (fun _ hγ h => hγ (h i hs))

theorem miss_friends (hf:Stops ν) (hn:¬friends ν a p D m) :
    Forced ν (fun γ => ¬friends γ a p D m) := by
  unfold friends at hn
  obtain ⟨b,hb⟩ := Classical.not_forall.mp hn
  have he : owns ν b p := Classical.byContradiction (fun h => hb (fun hh => False.elim (h hh)))
  have hq := confirm (4,[b,p]) he
  by_cases hu : b.1.1=p.1.1 → delta (4*D) b.1
  · have hs : ¬same ν a b := fun hh => hb (fun _ => ⟨hu,fun hh' => False.elim (hh' hh)⟩)
    have hr := absent (a:=b) hf (D-m) (fun _ => True)
      (by rintro ⟨r,hh,_,hd⟩;exact hb (fun _ => ⟨hu,fun _ => ⟨r,hh,hd⟩⟩))
    refine ((hq.and (deny (3,[a,b]) hs)).and hr).map ?_
    intro γ hγ h
    obtain ⟨r,hh,hd⟩ := (h b hγ.1.1).2 hγ.1.2
    exact hγ.2 ⟨r,hh,trivial,hd⟩
  exact hq.map (fun _ hγ h => hu (h b hγ).1)

theorem miss_service (hf:Stops ν) (hn:¬service ν a D m c) :
    Forced ν (fun γ => ¬service γ a D m c) := by
  unfold service at hn
  obtain ⟨p,hp⟩ := Classical.not_forall.mp hn
  have he : owns ν a p := Classical.byContradiction (fun h => hp (fun hh => False.elim (h hh)))
  have hs : Segment c m p.1.1 := Classical.byContradiction
    (fun h => hp (fun _ hh => False.elim (h hh)))
  have hq := confirm (4,[a,p]) he
  by_cases hu : delta (2*D) p.1
  · have h₁ : ¬friends ν a p D m := fun hh => hp (fun _ _ => ⟨hu,hh⟩)
    exact (hq.and (miss_friends hf h₁)).map (fun _ hγ h => hγ.2 (h p hγ.1 hs).2)
  exact hq.map (fun _ hγ h => hu (h p hγ hs).1)

theorem miss_signal (hf:Stops ν) (hn:¬Signal ν a D m c) :
    Forced ν (fun γ => ¬Signal γ a D m c) := by
  by_cases ht : track ν a D m c
  · have hq : ¬service ν a D m c := fun hh => hn ⟨ht,hh⟩
    exact (miss_service hf hq).map (fun _ hγ h => hγ h.2)
  exact (miss_track hf ht).map (fun _ hγ h => hγ h.1)

theorem miss_beam (hf:Stops ν) (hn:¬Beam d ν) :
    Forced ν (fun γ => ¬Beam d γ) := by
  unfold Beam at hn
  obtain ⟨D,hD⟩ := Classical.not_forall.mp hn
  have hd : d≤D := Classical.byContradiction (fun h => hD (fun hh => False.elim (h hh)))
  have h₁ : ¬∀ a:Ref,hasTick ν a → delta D a.1 → ∃ c:Int, Signal ν a D (D/d) c :=
    fun hh => hD (fun _ => hh)
  obtain ⟨a,ha⟩ := Classical.not_forall.mp h₁
  have ht : hasTick ν a := Classical.byContradiction (fun h => ha (fun hh => False.elim (h hh)))
  have hz : delta D a.1 := Classical.byContradiction (fun h => ha (fun _ hh => False.elim (h hh)))
  have hr := collect (ν:=ν) ((square zero (2*D)).map Prod.fst)
    (fun c γ => ¬Signal γ a D (D/d) c)
    (fun c _ => miss_signal hf (fun hh => ha (fun _ _ => ⟨c,hh⟩)))
  refine ((confirm (0,[a]) ht).and hr).map ?_
  intro γ hγ h
  obtain ⟨c,hc⟩ := h D hd a hγ.1 hz
  exact hγ.2 c (candidates hc) hc

def Fits (seq:Nat→Code) (ν:Code) := ∀ l:List Query,
  ∃ n:Nat,∃ s:Site,∀ q∈l,yes ν q ↔ yes (shift s (seq n)) q

theorem transfer {seq:Nat→Code} (hf:Stops ν) (hw:Fits seq ν)
    (hseq : ∀ n:Nat,∀ s:Site, Legal (shift s (seq n)) ∧ Beam d (shift s (seq n))) :
    Beam d ν := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨l,hl⟩ := miss_beam hf hn
  obtain ⟨n,s,hs⟩ := hw l
  exact hl _ (hseq n s).1 hs (hseq n s).2

open Lean.Grind CapWide101 CapGeometry101
variable {R:Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η:R} {X Y:V→R} {W:I→R×R}

theorem finite_beam (ha:Accumulates R) (hη:0<η) (hd:Rate η d)
    (hb:B.Valid) (f:Faithful η B X Y W) (o:Site) (T:Tests I) :
    Beam d (shift o (encode B T)) := by
  intro D hD a ht hz
  have hi := (tick_eq B T o a).mp ht
  have hv : ∃ v:V,tick B o a=some v :=
    ⟨_,List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩⟩
  obtain ⟨v,hh⟩ := hv
  obtain ⟨hv,he⟩ := ref_tick hh
  have hd' : delta D (rel o (B.tick v (o.1+a.1.1))) := by rwa [he,rel_sum]
  exact ⟨_,finite_signal T hb hh (supply ha hη (terms hd hD) hb f hv hd')⟩

end
end CapSignal101

