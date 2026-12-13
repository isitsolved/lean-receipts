import CapCluster101
import CapGauge101
/-! Exact arithmetic quadruples attached to canonical carrier IDs. -/
namespace CapQuad101
open CapBits101 CapRef101 CapEntry101 CapCluster101 CapChart101 CapVal101 CapAD101
noncomputable section
open Classical
variable {ν:Code} {L M:Ref→Prop} {p r a b:Ref} {q:ℕ} {i:Role}

def E (ν:Code) (p:Ref) : Quad Ref :=
  ⟨corner ν p .A,corner ν p .B,corner ν p .C,corner ν p .D⟩

def mixed (e:Quad Ref) (χ:Ref→Prop) :=
  ∃u w, attends e u ∧ attends e w ∧ χ u ∧ ¬χ w

theorem attends_corner : attends (E ν p) a ↔ ∃i:Role,corner ν p i=a := by
  constructor
  · rintro (h|h|h|h)
    · exact ⟨.A,h.symm⟩
    · exact ⟨.B,h.symm⟩
    · exact ⟨.C,h.symm⟩
    exact ⟨.D,h.symm⟩
  rintro ⟨i,rfl⟩
  cases i <;> simp [attends,E]

theorem attends_iff (hν:Limit ν) (hp:hasMark ν p) :
    attends (E ν p) a ↔ col a=0 ∧ owns ν a p :=
  attends_corner.trans (corner_iff hν hp).symm

theorem inc_iff (C:Core ν L M q) (hp:M p) :
    attends (E ν p) a ↔ Inc ν L M a p := by
  rw [attends_iff C.lim (C.mark p hp)]
  exact ⟨fun h => ⟨C.carries h.2 hp,h.1,hp,h.2⟩,fun h => ⟨h.2.1,h.2.2.2⟩⟩

theorem unique (hν:Limit ν) (hp:hasMark ν p) (hr:hasMark ν r) (hne:a≠b)
    (ha:attends (E ν p) a) (hb:attends (E ν p) b)
    (ha':attends (E ν r) a) (hb':attends (E ν r) b) : p=r := by
  have aux {p a:Ref} (hm:hasMark ν p) (h:attends (E ν p) a) :
      Inc ν (hasTick ν) (hasMark ν) a p := by
    obtain ⟨hc,ho⟩ := (attends_iff hν hm).mp h
    exact ⟨(role_own hν ho).1,hc,hm,ho⟩
  exact CapEntry101.unique hν hne.symm (aux hp ha) (aux hp hb) (aux hr ha') (aux hr hb')

theorem injective (hν:Limit ν) (hp:hasMark ν p) (hr:hasMark ν r) (h:E ν p=E ν r) :
    p=r := by
  have ha : attends (E ν p) (corner ν p .A) := attends_corner.mpr ⟨.A,rfl⟩
  have hb : attends (E ν p) (corner ν p .B) := attends_corner.mpr ⟨.B,rfl⟩
  exact unique hν hp hr (fun he => by cases corner_inj hν hp he) ha hb
    (h ▸ ha) (h ▸ hb)

theorem distinct (hν:Limit ν) (hp:hasMark ν p) :
    [(E ν p).a,(E ν p).b,(E ν p).c,(E ν p).d].Nodup := by
  have h := corner_inj hν hp
  exact List.Nodup.map h (show [Role.A,Role.B,Role.C,Role.D].Nodup by decide)

theorem pop_eq {α:Type} (A:Finset α) (P:α→Prop) [DecidablePred P] :
    pop A.toList P=(A.filter P).card := by
  rw [pop,mass,Finset.sum_map_toList]
  trans ∑ x∈A,if P x then 1 else 0
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h:P x <;> simp [h]
  simpa only [Nat.cast_id] using (Finset.sum_boole (R:=ℕ) P A)

theorem vertices {D:ℕ} (C:Core ν L M q) (hp:p∈CapCluster101.inner ν L M D) :
    (E ν p).a∈(CapDensity101.carriers ν L D).toList ∧
    (E ν p).b∈(CapDensity101.carriers ν L D).toList ∧
    (E ν p).c∈(CapDensity101.carriers ν L D).toList ∧
    (E ν p).d∈(CapDensity101.carriers ν L D).toList := by
  have h := (C.mem_inner.mp hp).2.2
  exact ⟨Finset.mem_toList.mpr (h .A),Finset.mem_toList.mpr (h .B),
    Finset.mem_toList.mpr (h .C),Finset.mem_toList.mpr (h .D)⟩

theorem proper_edge (hν:Limit ν) (hp:hasMark ν p) : proper (E ν p) :=
  distinct hν hp

theorem nodup {s:List Ref} (hν:Limit ν) (hs:s.Nodup)
    (hh:∀p∈s,hasMark ν p) : (s.map (E ν)).Nodup := by
  exact hs.map_on fun _ hp _ hr he => injective hν (hh _ hp) (hh _ hr) he

end
end CapQuad101

