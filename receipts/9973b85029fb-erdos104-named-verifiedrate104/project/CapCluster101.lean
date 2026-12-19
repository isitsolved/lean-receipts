import CapRoutes101
/-!
# Persistent carrier and mark IDs inside one connected component

The component is chosen after the random realization. All its marks
and carriers keep the same identities, and it retains its old rates,
since every retained tick retains all its marked incidences.
-/
namespace CapCluster101
open CapSquare101 CapBits101 CapRef101 CapFoot101 CapSignal101 CapDensity101
  CapEntry101 CapChart101 CapPairs101 CapRoutes101 Filter
noncomputable section
open Classical
variable {ν:Code} {L M:Ref→Prop} {d D m q n J:ℕ}
  {a b p r u:Ref} {z:Site} {i j:Role}

structure Core (ν:Code) (L M:Ref→Prop) (q:ℕ) : Prop where
  lim : Limit ν
  tick : ∀a,L a → hasTick ν a
  mark : ∀p,M p → hasMark ν p
  stable : ∀{a b},same ν a b → L a → L b
  carries : ∀{a p},owns ν a p → M p → L a
  rich : ∀a,L a → ∃J:ℕ,∀n:ℕ,J≤n → Counts ν M q n a

def Vertex (ν:Code) (p:Ref) (i:Role) (a:Ref) := col a=0 ∧ owns ν a p ∧ role ν a i

def corner (ν:Code) (p:Ref) (i:Role) :=
  if h : ∃ a, Vertex ν p i a then h.choose else p

theorem exists_vertex (hν:Limit ν) (hp:hasMark ν p) (i:Role) :
    ∃ a,Vertex ν p i a := by
  obtain ⟨b,_,hb,hr⟩ := hν.owner hp i
  have ht := (hν.cargo_info hb).1
  obtain ⟨a,ha,hc⟩ := reach hν ht 0
  exact ⟨a,hc,hν.same_owns ha hb.1,hν.same_role ha hr⟩

theorem corner_spec (hν:Limit ν) (hp:hasMark ν p) (i:Role) :
    Vertex ν p i (corner ν p i) := by
  have h := exists_vertex hν hp i
  rw [corner,dif_pos h]
  exact h.choose_spec

theorem vertex_unique (hν:Limit ν) (ha:Vertex ν p i a) (hb:Vertex ν p i b) : a=b := by
  obtain ⟨x,hx,hc⟩ := carry hν ha.2.1
  obtain ⟨y,hy,hd⟩ := carry hν hb.2.1
  have he : x=y := hν.owner_unique (i:=i) ⟨hc,hν.same_role hx ha.2.2⟩
    ⟨hd,hν.same_role hy hb.2.2⟩
  subst y
  exact hν.same_column (hν.same_trans hx (hν.same_two hy).2.2) (ha.1.trans hb.1.symm)

theorem corner_inj (hν:Limit ν) (hp:hasMark ν p) :
    Function.Injective (corner ν p) := by
  intro i j he
  have hi := (corner_spec hν hp i).2.2
  rw [he] at hi
  exact hν.role_unique hi (corner_spec hν hp j).2.2

theorem role_own (hν:Limit ν) (ho:owns ν a p) :
    hasTick ν a ∧ hasMark ν p := by
  obtain ⟨b,hb,hc⟩ := carry hν ho
  exact ⟨(hν.same_two hb).1,(hν.cargo_info hc).2.1⟩

theorem corner_iff (hν:Limit ν) (hp:hasMark ν p) :
    (col a=0 ∧ owns ν a p) ↔ ∃i:Role,corner ν p i=a := by
  constructor
  · rintro ⟨hc,ho⟩
    obtain ⟨i,hi⟩ := hν.role_exists (role_own hν ho).1
    exact ⟨i,vertex_unique hν (corner_spec hν hp i) ⟨hc,ho,hi⟩⟩
  rintro ⟨i,rfl⟩
  have h := corner_spec hν hp i
  exact ⟨h.1,h.2.1⟩

theorem Core.edge (C:Core ν L M q) (hp:M p) (i:Role) :
    Inc ν L M (corner ν p i) p := by
  have h := corner_spec C.lim (C.mark p hp) i
  exact ⟨C.carries h.2.1 hp,h.1,hp,h.2.1⟩

def localL (ν:Code) (L M:Ref→Prop) (u a:Ref) := L a ∧ Route ν M u a
def localM (ν:Code) (M:Ref→Prop) (u p:Ref) :=
  M p ∧ ∃a,owns ν a p ∧ Route ν M u a

theorem local_iff (hp:M p) (ho:owns ν a p) :
    localM ν M u p ↔ Route ν M u a := by
  constructor
  · rintro ⟨_,b,hb,hr⟩
    exact hr.join (.step hp hb ho)
  exact fun hr => ⟨hp,a,ho,hr⟩

theorem local_core (C:Core ν L M q) (u:Ref) :
    Core ν (localL ν L M u) (localM ν M u) q := by
  refine ⟨C.lim,fun a ha => C.tick a ha.1,fun p hp => C.mark p hp.1,
    fun hs hl => ⟨C.stable hs hl.1,hl.2.join (.stay hs)⟩,
    fun ho hm => ⟨C.carries ho hm.1,(local_iff hm.1 ho).mp hm⟩,?_⟩
  intro a ha
  obtain ⟨J,hJ⟩ := C.rich a ha.1
  refine ⟨J,?_⟩
  intro n hn
  obtain ⟨H,hH,hh⟩ := hJ n hn
  refine ⟨H,?_,hh⟩
  intro p hp
  obtain ⟨hm,ho,hc⟩ := hH p hp
  exact ⟨(local_iff hm ho).mpr ha.2,ho,hc⟩

theorem local_carriers (hν:Limit ν) (u:Ref) :
    carriers ν (localL ν L M u) D ⊆ carriers ν L D := by
  intro x hx
  obtain ⟨hl,hc,he⟩ := (mem_carriers hν).mp hx
  exact (mem_carriers hν).mpr ⟨hl.1,hc,he⟩

theorem local_deficient (hν:Limit ν) (u:Ref) :
    deficient ν (localL ν L M u) (localM ν M u) q D m ⊆ deficient ν L M q D m := by
  intro x hx
  obtain ⟨ha,hn⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨local_carriers hν u ha,?_⟩
  rintro ⟨H,hH,hn'⟩
  refine hn ⟨H,?_,hn'⟩
  intro p hp
  obtain ⟨hm,ho,hrest⟩ := hH p hp
  exact ⟨(local_iff hm ho).mpr ((mem_carriers hν).mp ha).1.2,ho,hrest⟩

theorem local_seed (C:Core ν L M q) (hd:1024≤d) (hq:0<q) (u:Ref)
    (hs:∀ᶠ D:ℕ in atTop, q*((deficient ν L M q D (D/d)).card+2) ≤ D/d) :
    ∃ seed:List Ref, seed.Nodup ∧ (∀a∈seed,localL ν L M u a ∧ col a=0) ∧
      ∀a:Ref,localL ν L M u a → col a=0 →
        ∃n:ℕ,CapSeed101.Built (Inc ν (localL ν L M u) (localM ν M u)) seed n a := by
  have C' := local_core C u
  apply generate C.lim hd hq C'.tick C'.rich
  filter_upwards [hs] with D hD
  exact le_trans (Nat.mul_le_mul_left q (Nat.add_le_add_right
    (Finset.card_le_card (local_deficient C.lim u)) 2)) hD

theorem other_role (i:Role) : ∃ j:Role, j≠i := by
  by_cases h:Role.A=i
  · exact ⟨.B,by simp [←h]⟩
  exact ⟨.A,h⟩

theorem Core.from_seed (C:Core ν L M q) {seed:List Ref}
    (h:CapSeed101.Built (Inc ν L M) seed n a) (ha:L a) :
    ∃u∈seed,Route ν M u a := by
  induction n generalizing a with
  | zero => exact ⟨a,h,.stay (C.lim.same_self (C.tick a ha))⟩
  | succ n ih =>
    rw [CapSeed101.Built] at h
    rcases h with h|⟨e,f,_,he,_,hh⟩
    · exact ih h ha
    obtain ⟨i,hi⟩ := C.lim.role_exists (C.tick a ha)
    obtain ⟨j,hj⟩ := other_role i
    have hy := C.edge he.2.2.1 j
    have hne : corner ν e j≠a := by
      intro h
      have hr := (corner_spec C.lim (C.mark e he.2.2.1) j).2.2
      rw [h] at hr
      exact hj (C.lim.role_unique hr hi)
    obtain ⟨u,hu,hr⟩ := ih (hh _ hne (.inl hy)) hy.1
    exact ⟨u,hu,hr.join (.step he.2.2.1 hy.2.2.2 he.2.2.2)⟩

theorem Core.finitely_many (C:Core ν L M q) (hd:1024≤d) (hq:0<q)
    (hs:∀ᶠ D:ℕ in atTop, q*((deficient ν L M q D (D/d)).card+2) ≤ D/d) :
    ∃seed:List Ref, seed.Nodup ∧ (∀a∈seed,L a∧col a=0) ∧
      ∀a:Ref,L a → ∃u∈seed, Route ν M u a := by
  obtain ⟨S,hS,hL,hB⟩ := generate C.lim hd hq C.tick C.rich hs
  refine ⟨S,hS,hL,?_⟩
  intro a ha
  obtain ⟨b,hb,hc⟩ := reach C.lim (C.tick a ha) 0
  have hl := C.stable hb ha
  obtain ⟨n,hn⟩ := hB b hl hc
  obtain ⟨u,hu,hr⟩ := C.from_seed hn hl
  exact ⟨u,hu,hr.join (.stay (C.lim.same_two hb).2.2)⟩

/-- Keep every selected mark in the physical inner window whose four
canonical representatives are available. The windows are monotone. -/
def inner (ν:Code) (L M:Ref→Prop) (D:ℕ) : Finset Ref :=
  (marks ν (2*D)).filter (fun p => M p ∧ ∀i:Role,corner ν p i∈carriers ν L D)

theorem Core.mem_inner (C:Core ν L M q) :
    p∈inner ν L M D ↔ M p ∧ delta (2*D) p.1 ∧ ∀i:Role,corner ν p i∈carriers ν L D := by
  rw [inner,Finset.mem_filter,mem_marks C.lim]
  exact ⟨fun h => ⟨h.2.1,h.1.1,h.2.2⟩,fun h => ⟨⟨h.2.1,C.mark p h.1⟩,h.1,h.2.2⟩⟩

theorem carriers_mono (hν:Limit ν) (hd:m≤D) :
    carriers ν L m ⊆ carriers ν L D := by
  intro x hx
  obtain ⟨hl,hc,b,hb,hz⟩ := (mem_carriers hν).mp hx
  exact (mem_carriers hν).mpr ⟨hl,hc,b,hb,delta_mono hd hz⟩

theorem Core.inner_mono (C:Core ν L M q) (hd:m≤D) :
    inner ν L M m ⊆ inner ν L M D := by
  intro p hp
  obtain ⟨hm,hz,he⟩ := C.mem_inner.mp hp
  exact C.mem_inner.mpr ⟨hm,delta_mono (by omega) hz,fun i => carriers_mono C.lim hd (he i)⟩

theorem Core.goods (C:Core ν L M q) (ha:a∈carriers ν L D)
    (hg:Good ν M q D m a) :
    m≤q*((inner ν L M D).filter (Inc ν L M a)).card := by
  obtain ⟨hl,hc,_⟩ := (mem_carriers C.lim).mp ha
  obtain ⟨H,hH,hsize⟩ := hg
  apply le_trans hsize
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm,ho,hz,hf⟩ := hH p hp
  refine Finset.mem_filter.mpr ⟨C.mem_inner.mpr ⟨hm,hz,?_⟩,hl,hc,hm,ho⟩
  intro i
  by_cases he:corner ν p i=a
  · rwa [he]
  exact friend_mem C.lim (Nat.sub_le _ _) hc hf he (C.edge hm i)

theorem truncation (hd:0<d) (hD:d≤D) : D≤2*d*(D/d) := by
  have hi : 1≤D/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hD)
  have h := Nat.mod_add_div D d
  have h' := Nat.mod_lt D hd
  have hh := Nat.mul_le_mul_left d hi
  rw [Nat.mul_assoc]
  omega

theorem Core.rate (C:Core ν L M q) (hd:1024≤d) (ha:L a) (hc:col a=0) :
    ∀ᶠ D:ℕ in atTop, D ≤ 2*d*q*((inner ν L M D).filter (Inc ν L M a)).card := by
  filter_upwards [eventual_entry C.lim hd (C.tick a ha) ha hc (C.rich a ha),
    eventually_ge_atTop d] with D h hD
  rw [Nat.mul_assoc _ q]
  exact le_trans (truncation (by omega) hD) (Nat.mul_le_mul_left _ (C.goods h.1 h.2))

theorem Core.role_bound (C:Core ν L M q) (hne:¬role ν a i) (D:ℕ) :
    ((inner ν L M D).filter (Inc ν L M a)).card ≤
      ((carriers ν L D).filter fun b => role ν b i).card := by
  have aux : ∀ p∈(inner ν L M D).filter (Inc ν L M a), M p ∧ corner ν p i≠a := by
    intro p hp
    have hm := (Finset.mem_filter.mp hp).2.2.2.1
    refine ⟨hm,?_⟩
    intro he
    exact hne (he ▸ (corner_spec C.lim (C.mark p hm) i).2.2)
  apply Finset.card_le_card_of_injOn (fun p => corner ν p i)
  · intro p hp
    have h := C.mem_inner.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_filter.mpr ⟨h.2.2 i,(corner_spec C.lim (C.mark p h.1) i).2.2⟩
  intro p hp r hr he
  have h := aux p hp
  have hh := C.edge (aux r hr).1 i
  change corner ν p i=corner ν r i at he
  rw [←he] at hh
  exact CapEntry101.unique C.lim h.2 (Finset.mem_filter.mp hp).2
    (C.edge h.1 i) (Finset.mem_filter.mp hr).2 hh

theorem Core.roles (C:Core ν L M q) (hd:1024≤d) (hp:M p) (i:Role) :
    ∀ᶠ D:ℕ in atTop, D ≤ 2*d*q*((carriers ν L D).filter fun b => role ν b i).card := by
  obtain ⟨j,hj⟩ := other_role i
  have ha := C.edge hp j
  have hne : ¬ role ν (corner ν p j) i :=
    fun hi => hj (C.lim.role_unique (corner_spec C.lim (C.mark p hp) j).2.2 hi)
  filter_upwards [C.rate hd ha.1 ha.2.1] with D h
  exact le_trans h (Nat.mul_le_mul_left _ (C.role_bound hne D))

theorem Core.eventual_mark (C:Core ν L M q) (hd:1024≤d) (hp:M p) :
    ∀ᶠ D:ℕ in atTop, p∈inner ν L M D := by
  have h (i:Role) : ∀ᶠ D:ℕ in atTop, corner ν p i∈carriers ν L D := by
    have he := C.edge hp i
    filter_upwards [eventual_entry C.lim hd (C.tick _ he.1) he.1 he.2.1
      (C.rich _ he.1)] with D hD
    exact hD.1
  let k := p.1.1.natAbs+p.1.2.natAbs
  have hz : p.1∈square zero k := by
    rw [mem_square]
    dsimp [zero,k]
    omega
  filter_upwards [h .A,h .B,h .C,h .D,eventually_ge_atTop k] with D h1 h2 h3 h4 hD
  refine C.mem_inner.mpr ⟨hp,square_delta (by omega) hz,?_⟩
  intro i
  cases i <;> assumption

theorem Core.own_unique (C:Core ν L M q) (hp:M p) (hr:M r)
    (ha:corner ν p .A = corner ν r .A) (hb:corner ν p .B = corner ν r .B) : p=r := by
  have hB := C.edge hr .B
  have hA := C.edge hr .A
  rw [←ha] at hA
  rw [←hb] at hB
  exact CapEntry101.unique C.lim (fun h => by
    have h' := corner_inj C.lim (C.mark p hp) h
    cases h') (C.edge hp .A) (C.edge hp .B) hA hB

end
end CapCluster101

