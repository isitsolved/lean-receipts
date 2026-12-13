import CapFootLimit101
/-!
# Counting deficient carriers from one coded realization

We canonically use the column-zero tick as a carrier ID. A deficient
carrier is charged one complete block of distinct low-rate ticks from its
foot ticket. The charges for different carriers cannot overlap even where
arbitrarily many records occupy the very same integer site.
-/
namespace CapDensity101
open CapSquare101 CapBits101 CapRef101 CapFoot101 CapSignal101
noncomputable section
open Classical
variable {ν:Code} {L M:Ref→Prop} {d D m q J n:ℕ}
  {a b p:Ref} {c:ℤ} {z:Site}

def Counts (ν:Code) (M:Ref→Prop) (q n:ℕ) (a:Ref) :=
  ∃ H:Finset Ref, (∀p∈H,M p ∧ owns ν a p ∧ col a≤col p ∧ col p<col a+n) ∧ n≤q*H.card

def Bad (ν:Code) (L M:Ref→Prop) (q J:ℕ) (a:Ref) :=
  L a ∧ ∃ n:ℕ, J≤n ∧ ¬Counts ν M q n a

def Good (ν:Code) (M:Ref→Prop) (q D m:ℕ) (a:Ref) :=
  ∃ H:Finset Ref, (∀p∈H,M p ∧ owns ν a p ∧ delta (2*D) p.1 ∧ friends ν a p D m) ∧ m≤q*H.card

def sites (D:ℕ) := (square zero D).toFinset.filter (delta D)
def ticks (ν:Code) (D:ℕ) := refs ν 0 (sites D)
def marks (ν:Code) (D:ℕ) := refs ν 1 (sites D)

theorem mem_sites : z∈sites D ↔ delta D z := by
  have hi : rel zero z=z := by simp [rel,zero]
  rw [sites,Finset.mem_filter,List.mem_toFinset]
  exact ⟨And.right,fun h => ⟨delta_square (by rw [hi];exact h),h⟩⟩

theorem mem_ticks (hν:Limit ν) : a∈ticks ν D ↔ delta D a.1 ∧ hasTick ν a := by
  rw [ticks,mem_refs,mem_sites,← hν.length_iff (by decide)]
  rfl

theorem mem_marks (hν:Limit ν) : p∈marks ν D ↔ delta D p.1 ∧ hasMark ν p := by
  rw [marks,mem_refs,mem_sites,← hν.length_iff (by decide)]
  rfl

theorem walk (hν:Limit ν) (ha:hasTick ν a) (e:ℤ) (he:e=1 ∨ e= -1) (n:ℕ) :
    ∃ b, same ν a b ∧ col b=col a+n*e ∧ b.1∈square a.1 (2*n) := by
  induction n with
  | zero =>
    exact ⟨a,hν.same_self ha,by simp,center_mem _ _⟩
  | succ n ih =>
    obtain ⟨b,hb,hx,hs⟩ := ih
    obtain ⟨u,hu,hs',hc⟩ := hν.step (hν.same_two hb).2.1 e he
    refine ⟨u,hν.same_trans hb hs',?_,?_⟩
    · rw [hc,hx,Nat.cast_succ,add_mul,one_mul,add_assoc]
    rw [mem_square] at hu hs ⊢
    omega

theorem reach (hν:Limit ν) (ha:hasTick ν a) (c:ℤ) : ∃ b, same ν a b ∧ col b=c := by
  by_cases hc : col a≤c
  · obtain ⟨b,hb,hx,_⟩ := walk hν ha 1 (.inl rfl) (c-col a).toNat
    rw [mul_one] at hx
    exact ⟨b,hb,by omega⟩
  obtain ⟨b,hb,hx,_⟩ := walk hν ha (-1) (.inr rfl) (col a-c).toNat
  rw [mul_neg_one] at hx
  exact ⟨b,hb,by omega⟩

def anchor (ν:Code) (a:Ref) :=
  if h:∃ b, same ν a b ∧ col b=0 then h.choose else a

theorem anchor_spec (hν:Limit ν) (ha:hasTick ν a) :
    same ν a (anchor ν a) ∧ col (anchor ν a)=0 := by
  have h := reach hν ha 0
  rw [anchor,dif_pos h]
  exact h.choose_spec

def carriers (ν:Code) (L:Ref→Prop) (D:ℕ) :=
  ((ticks ν D).image (anchor ν)).filter L

theorem mem_carriers (hν:Limit ν) :
    a∈carriers ν L D ↔ L a ∧ col a=0 ∧ ∃ b, same ν a b ∧ delta D b.1 := by
  rw [carriers,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨b,hb,rfl⟩,hl⟩
    obtain ⟨hz,ht⟩ := (mem_ticks hν).mp hb
    obtain ⟨hs,hc⟩ := anchor_spec hν ht
    exact ⟨hl,hc,b,(hν.same_two hs).2.2,hz⟩
  rintro ⟨hl,hc,b,hb,hz⟩
  obtain ⟨_,ht,hr⟩ := hν.same_two hb
  obtain ⟨h₁,h₂⟩ := anchor_spec hν ht
  exact ⟨⟨b,(mem_ticks hν).mpr ⟨hz,ht⟩,
    hν.same_column (hν.same_trans (hν.same_two h₁).2.2 hr) (h₂.trans hc.symm)⟩,hl⟩

theorem charge (hν:Limit ν) (A B:Finset Ref)
    (hcol:∀a∈A,col a=0)
    (h:∀a∈A,∃ c:ℤ, ∀ i:ℕ,i<m → ∃ b∈B,same ν a b ∧ col b=c+i) :
    m*A.card ≤ B.card := by
  choose! c hc using h
  choose! f hf using hc
  have hu : ((Finset.range m) ×ˢ A).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun u => f u.2 u.1)
    · rintro ⟨i,a⟩ hx
      obtain ⟨hi,ha⟩ := Finset.mem_product.mp hx
      exact (hf a ha i (Finset.mem_range.mp hi)).1
    rintro ⟨i,a⟩ hx ⟨j,b⟩ hy he
    obtain ⟨hi,ha⟩ := Finset.mem_product.mp hx
    obtain ⟨hj,hb⟩ := Finset.mem_product.mp hy
    obtain ⟨_,h₁,h₂⟩ := hf a ha i (Finset.mem_range.mp hi)
    obtain ⟨_,h₃,h₄⟩ := hf b hb j (Finset.mem_range.mp hj)
    change f a i=f b j at he
    rw [he] at h₁ h₂
    have he' := hν.same_column (hν.same_trans h₁ (hν.same_two h₃).2.2)
      ((hcol a ha).trans (hcol b hb).symm)
    subst b
    exact Prod.ext (by dsimp only;omega) rfl
  rwa [Finset.card_product,Finset.card_range] at hu

theorem from_same (hν:Limit ν) (hs:same ν a b) (hb:Signal ν b D m c) :
    Signal ν a D m c := by
  constructor
  · intro i hi
    obtain ⟨u,hu,hx,hz⟩ := hb.1 i hi
    exact ⟨u,hν.same_trans hs hu,hx,hz⟩
  intro p hp hi
  obtain ⟨hz,hf⟩ := hb.2 p (hν.same_owns hs hp) hi
  refine ⟨hz,?_⟩
  intro u hu
  obtain ⟨hr,ht⟩ := hf u hu
  exact ⟨hr,fun hn => ht (fun h => hn (hν.same_trans hs h))⟩

theorem service_at (hν:Limit ν) (h:Beam d ν) (hd:d≤D) (ha:a∈carriers ν L D) :
    ∃ c:Int,Signal ν a D (D/d) c := by
  obtain ⟨_,_,b,hb,hs⟩ := (mem_carriers hν).mp ha
  obtain ⟨c,hc⟩ := h D hd b (hν.same_two hb).2.1 hs
  exact ⟨c,from_same hν hb hc⟩

theorem total (hν:Limit ν) (h:Beam d ν) (hd:d≤D) :
    (D/d)*(carriers ν L D).card ≤ (ticks ν (2*D)).card := by
  apply charge hν _ _ (fun _ ha => ((mem_carriers hν).mp ha).2.1)
  intro a ha
  obtain ⟨c,hc⟩ := service_at hν h hd ha
  refine ⟨c,?_⟩
  intro i hi
  obtain ⟨b,hb,hx,hz⟩ := hc.1 (c+i) (by unfold Segment;omega)
  exact ⟨b,(mem_ticks hν).mpr ⟨hz,(hν.same_two hb).2.1⟩,hb,hx⟩

theorem deliver (hν:Limit ν) (hc:Signal ν a D m c)
    (hb:same ν a b) (hi:c≤col b) (hh:col b<c+m) (hr:Counts ν M q m b) :
    Good ν M q D m a := by
  obtain ⟨H,hH,hn⟩ := hr
  refine ⟨H,?_,hn⟩
  intro p hp
  obtain ⟨hm,ho,hl,hu⟩ := hH p hp
  have he := hν.same_owns (hν.same_two hb).2.2 ho
  exact ⟨hm,he,hc.2 p he (by change Segment c m (col p);unfold Segment;omega)⟩

def deficient (ν:Code) (L M:Ref→Prop) (q D m:ℕ) :=
  (carriers ν L D).filter fun a => ¬Good ν M q D m a

def low (ν:Code) (L M:Ref→Prop) (q J D:ℕ) :=
  (ticks ν D).filter (Bad ν L M q J)

theorem aggregate (hν:Limit ν) (h:Beam d ν) (hd:d≤D)
    (hL:∀ {a b:Ref},same ν a b → L a → L b) (hJ:J≤D/d) :
    (D/d)*(deficient ν L M q D (D/d)).card ≤ (low ν L M q J (2*D)).card := by
  apply charge hν _ _ (fun _ ha =>
    ((mem_carriers hν).mp (Finset.mem_filter.mp ha).1).2.1)
  intro a ha
  obtain ⟨ha',hn⟩ := Finset.mem_filter.mp ha
  have hl := ((mem_carriers hν).mp ha').1
  obtain ⟨c,hc⟩ := service_at hν h hd ha'
  refine ⟨c,?_⟩
  intro i hi
  obtain ⟨b,hb,hx,hz⟩ := hc.1 (c+i) (by unfold Segment;omega)
  change col b=c+i at hx
  refine ⟨b,Finset.mem_filter.mpr ⟨(mem_ticks hν).mpr ⟨hz,(hν.same_two hb).2.1⟩,
    hL hb hl,D/d,hJ,?_⟩,hb,hx⟩
  exact fun hr => hn (deliver hν hc hb (by omega) (by omega) hr)

end
end CapDensity101

