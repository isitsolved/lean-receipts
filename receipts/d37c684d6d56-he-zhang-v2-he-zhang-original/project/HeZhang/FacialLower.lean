import HeZhang.ColorMatching
import HeZhang.FaceFlip

namespace HeZhang.FacialMap

variable {n : Nat} {G : Map n}

private theorem swap_last {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) : (A ++ C ++ B).Perm G.faces := by
  apply List.Perm.trans _ part
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := C) (l₂ := B)).append_left A

private theorem rotate_classes {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) : (B ++ C ++ A).Perm G.faces := by
  apply List.Perm.trans _ part
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := B ++ C) (l₂ := A))

private theorem alternate_closed {M : Perfect G} {f} (alt : alternating M f) {x} (hx : x ∈ f) :
    M.mate x ∈ f := by
  obtain ⟨⟨u,v⟩,d,h⟩ := alt x hx
  obtain ⟨hu,hv⟩ := dart_ends d
  rcases h with ⟨_,e⟩ | ⟨_,e⟩
  · exact e ▸ hv
  · exact e ▸ hu

/-- Flip one alternating face from its AB half to its AC half. A completely
forcing set must hit its AB half, and the counted edge is an actual edge of s. -/
theorem forcing_hits_color_half {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {s} (forces : forcing G s) {f} (hf : f ∈ A) :
    ∃ e ∈ s, e.1 ∈ f ∧ ColorPair A B e.1 e.2 := by
  obtain ⟨M,pm,altM⟩ := color_pair_matching part ac bc cc
  obtain ⟨N,pn,altN⟩ := color_pair_matching (swap_last part) ac cc bc
  have fm := altM f (List.mem_append_left B hf)
  have fn' := altN f (List.mem_append_left C hf)
  have facial := (G.facial f (part.mem_iff.mp (by simp [hf]))).2
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (show 0 < f.length by omega)
  have diff : N.mate v ≠ M.mate v := fun e =>
    triple_impossible part ⟨(pm v).1,(pm v).2,e ▸ (pn v).2⟩
  obtain ⟨x,xf,_,hit⟩ := forcing_hits_flip M s forces (· ∈ f)
    (fun _ h => alternate_closed fm h) N.mate (fun _ h => alternate_closed fn' h)
    (fun z _ => N.invol z) (fun z _ => N.adjacent z) v hv diff
  refine ⟨_,hit,?_⟩
  unfold edge
  split
  · exact ⟨xf,pm x⟩
  · exact ⟨alternate_closed fm xf,colorPair_symm (pm x)⟩

private theorem choose_hits {s : List (Fin n × Fin n)} {P : Fin n → Fin n → Prop}
    (fs : List (List (Fin n))) (sep : fs.Pairwise (fun f g => ∀ x ∈ f, x ∉ g))
    (hit : ∀ f ∈ fs, ∃ e ∈ s, e.1 ∈ f ∧ P e.1 e.2) :
    ∃ ws : List (Fin n × Fin n), ws.length = fs.length ∧ ws.Nodup ∧
      ∀ e ∈ ws, e ∈ s ∧ P e.1 e.2 ∧ ∃ f ∈ fs, e.1 ∈ f := by
  induction fs with
  | nil => exact ⟨[],rfl,List.nodup_nil,by simp⟩
  | cons f fs ih =>
    obtain ⟨apart,rest⟩ := List.pairwise_cons.mp sep
    obtain ⟨e,es,ef,ep⟩ := hit f (by simp)
    obtain ⟨tail,len,nd,wit⟩ := ih rest (fun g hg => hit g (by simp [hg]))
    refine ⟨e :: tail,by simp [len],List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
    · intro present
      obtain ⟨g,hg,eg⟩ := (wit e present).2.2
      exact apart g hg _ ef eg
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨es,ep,f,by simp,ef⟩
      · obtain ⟨ts,tp,g,hg,tg⟩ := wit t ht
        exact ⟨ts,tp,g,by simp [hg],tg⟩

/-- Three pairwise disjoint families of face witnesses cost 2a+b edges:
one AB edge for every A face, one AC edge for every A face and one BC edge
for every B face. This is valid even before sorting the class sizes. -/
theorem forcing_budget_lower {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {k : Nat} (feasible : cfSize G k) : 2*A.length + B.length ≤ k := by
  obtain ⟨s,_,rfl,_,forces⟩ := feasible
  obtain ⟨ab,len1,nd1,h1⟩ := choose_hits A (cover_separates ac)
    (fun _ hf => forcing_hits_color_half part ac bc cc forces hf)
  obtain ⟨ac',len2,nd2,h2⟩ := choose_hits A (cover_separates ac)
    (fun _ hf => forcing_hits_color_half (swap_last part) ac cc bc forces hf)
  obtain ⟨bc',len3,nd3,h3⟩ := choose_hits B (cover_separates bc)
    (fun _ hf => forcing_hits_color_half (rotate_classes part) bc cc ac forces hf)
  have nd : (ab ++ ac' ++ bc').Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨nd1,nd2,?_⟩,nd3,?_⟩
    · rintro e he _ hf rfl
      have p := (h1 e he).2.1
      exact triple_impossible part ⟨p.1,p.2,(h2 e hf).2.1.2⟩
    · rintro e he _ hf rfl
      have p := (h3 e hf).2.1
      rcases List.mem_append.mp he with he|he
      · exact triple_impossible part ⟨(h1 e he).2.1.1,p.1,p.2⟩
      · exact triple_impossible part ⟨(h2 e he).2.1.1,p.1,p.2⟩
  have cap := packing_length _ s nd (by
    intro e he
    simp only [List.mem_append] at he
    rcases he with (t|t)|t
    · exact (h1 e t).1
    · exact (h2 e t).1
    · exact (h3 e t).1)
  simp only [List.length_append,len1,len2,len3] at cap
  omega

/-- After deriving the actual ordered face classes, the remaining upper-bound
obligation can be stated solely with edges and forcing in the original map. -/
theorem original_extrema_of_construction {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ab : B.length ≤ A.length) (bc' : C.length ≤ B.length)
    (constructed : cfSize G (2*A.length + B.length)) :
    ∃ cf clar fries, leastSize (cfSize G) cf ∧ greatestSize (faceSize G true) clar ∧
      greatestSize (faceSize G false) fries ∧ cf = clar + fries := by
  obtain ⟨clar,fries⟩ := exact_colored_face_numbers part ac bc cc ab bc'
  exact ⟨_,_,_,⟨constructed,fun _ => forcing_budget_lower part ac bc cc⟩,clar,fries,by omega⟩

#print axioms forcing_budget_lower
#print axioms original_extrema_of_construction

end HeZhang.FacialMap
