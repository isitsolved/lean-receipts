import HeZhangSphere.Branch330MainPathCaps

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}

private theorem first_two {α : Type} {l : List α} {a b : α}
    (ha : l.head? = some a) (hb : l.getLast? = some b) (ne : a ≠ b) :
    ∃ c : α, ∃ rest : List α, l = a :: c :: rest := by
  cases l with
  | nil => simp at ha
  | cons i t =>
    have h : i = a := by simpa using ha
    subst i
    cases t with
    | nil => exact (ne (by simpa using hb)).elim
    | cons c rest => exact ⟨c,rest,rfl⟩

private theorem list_at_head {α : Type} {l : List α} {a : α}
    (ha : l.head? = some a) : ∃ rest, l = a :: rest := by
  cases l with
  | nil => simp at ha
  | cons x xs =>
    have h : x = a := by simpa using ha
    exact ⟨xs,by rw [h]⟩

private theorem unique_port {P Q : Bipartition G} {r : Face G} {g : Face G} {h : ℕ}
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (reg : arity P r g = 1) (lev : height P r (corner g) = 6*h) :
    (∃! e : Edge G, 0 < load P (layerPotential P r h) e ∧ tail Q e = g) ∧
      (∃! e : Edge G, 0 < load P (layerPotential P r h) e ∧ head Q e = g) := by
  have p := regular_layer_ports P r reg lev
  rcases orient with rfl|rfl
  · exact p
  · simpa using p.symm

private theorem opened_prefix {P Q : Bipartition G} {r : Face G} {h : ℕ} {e : Edge G}
    (l : OrientedOpenedLayer P Q r h e)
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (ne : head Q e ≠ tail Q e)
    (reg : arity P r (head Q e) = 1) (lev : height P r (corner (head Q e)) = 6*h)
    {c : Face G} (move : MainLayerArc P Q r h (head Q e) c) :
    ∃ rest, l.faces = head Q e :: c :: rest := by
  obtain ⟨d,rest,eq⟩ := first_two l.first l.last ne
  have chain := l.chain
  rw [eq] at chain
  obtain ⟨e₁,h₁,t₁,b₁⟩ := (List.chain'_cons.mp chain).1
  obtain ⟨e₂,h₂,t₂,b₂⟩ := move
  have same := (unique_port orient reg lev).1.unique ⟨h₁,t₁⟩ ⟨h₂,t₂⟩
  exact ⟨rest,by rw [eq,←b₁,same,b₂]⟩

private theorem opened_suffix {P Q : Bipartition G} {r : Face G} {h : ℕ} {e : Edge G}
    (l : OrientedOpenedLayer P Q r h e)
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (ne : head Q e ≠ tail Q e)
    (reg : arity P r (tail Q e) = 1) (lev : height P r (corner (tail Q e)) = 6*h)
    {c : Face G} (move : MainLayerArc P Q r h c (tail Q e)) :
    ∃ rest, l.faces = rest ++ [c,tail Q e] := by
  have chain : l.faces.reverse.Chain' (fun a b => MainLayerArc P Q r h b a) :=
    List.chain'_reverse.mpr l.chain
  have hd : l.faces.reverse.head? = some (tail Q e) := by simpa using l.last
  have tl : l.faces.reverse.getLast? = some (head Q e) := by simpa using l.first
  obtain ⟨d,rest,eq⟩ := first_two hd tl ne.symm
  rw [eq] at chain
  obtain ⟨e₁,h₁,t₁,b₁⟩ := (List.chain'_cons.mp chain).1
  obtain ⟨e₂,h₂,t₂,b₂⟩ := move
  have same := (unique_port orient reg lev).2.unique ⟨h₁,b₁⟩ ⟨h₂,b₂⟩
  have rev : l.faces.reverse = tail Q e :: c :: rest := by rw [eq,←t₁,same,t₂]
  exact ⟨rest.reverse,by simpa [List.reverse_cons,List.append_assoc] using congrArg List.reverse rev⟩

private theorem prefix_of_layers {P Q : Bipartition G} {r p : Face G} {k : ℕ} 
    (d : LayerLinks P Q r p k) {b c : Face G}
    (first : ∃ l, (d.opened ⟨0,d.nonempty⟩).faces = b :: c :: l) :
    ∃ l, d.faces = r :: b :: c :: l := by
  obtain ⟨l,one⟩ := first
  let pieces : List (List (Face G)) := List.ofFn (fun i : Fin k => (d.opened i).faces)
  have h : pieces.head? = some (b :: c :: l) := by
    rw [←one,List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp [pieces,d.nonempty])]
    simp [pieces]
  obtain ⟨pieces',hp⟩ := list_at_head h
  refine ⟨l ++ pieces'.flatten ++ [p],?_⟩
  change [r] ++ pieces.flatten ++ [p] = _
  simp [hp]

private theorem suffix_of_layers {P Q : Bipartition G} {r p : Face G} {k : ℕ} 
    (d : LayerLinks P Q r p k) {a c : Face G}
    (last : ∃ l, (d.opened ⟨k-1,by have := d.nonempty; omega⟩).faces = l ++ [c,a]) :
    ∃ l, d.faces = l ++ [c,a,p] := by
  obtain ⟨l,one⟩ := last
  let pieces : List (List (Face G)) := List.ofFn (fun i : Fin k => (d.opened i).faces)
  have h : pieces.getLast? = some (l ++ [c,a]) := by
    have ne : pieces ≠ [] := by simp [pieces,d.nonempty.ne']
    rw [←one,List.getLast?_eq_getLast ne,List.getLast_eq_getElem]
    simp [pieces]
  have h' : pieces.reverse.head? = some (l ++ [c,a]) := by simpa using h
  obtain ⟨left,hp⟩ := list_at_head h'
  have eq : pieces = left.reverse ++ [l ++ [c,a]] := by simpa using congrArg List.reverse hp
  refine ⟨[r] ++ left.reverse.flatten ++ l,?_⟩
  change [r] ++ pieces.flatten ++ [p] = _
  simp [eq,List.append_assoc]

private theorem faces_length {l : List (Face G)} (nd : l.Nodup) (span : ∀ g : Face G, g ∈ l) :
    l.length = G.faces.length := by
  have count : Fintype.card (Face G) = G.faces.length :=
    (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
  have eq := Fintype.card_congr (List.Nodup.getEquivOfForallMemList l nd span)
  simpa [count] using eq

/-- Complete either end of an ascending path using its actual first and
last ports. The interior layer-opening choices are preserved. -/
theorem saddle_free_augmented_main_path_of_links (P Q : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e, classColor A B (head Q e) = classColor A B (tail Q e) + 1)
    {p : Face G} {k : ℕ} (d : LayerLinks P Q r p k) (pB : p.val ∈ B)
    (above : ∀ g : Face G, g ≠ p → height P r (corner g) < height P r (corner p))
    (slots : ∀ g : Face G, arity P r g = if g = r ∨ g = p then 0 else 1)
    (ports : ∀ j : Fin k, (tail Q (d.removed j)).val ∈ A ∧ (head Q (d.removed j)).val ∈ B ∧
      0 < load P (layerPotential P r (j.val+1)) (d.removed j)) :
    ∃ path : EndPath Q (d.faces.length-1), path.arcs.card = 2*A.length+B.length ∧
      ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i := by
  classical
  have kp := d.nonempty
  have ph := d.peakLevel
  let u : Fin k := ⟨0,kp⟩
  let v : Fin k := ⟨k-1,by omega⟩
  let a₁ := tail Q (d.removed v)
  let b₀ := head Q (d.removed u)
  have bB : b₀.val ∈ B := (ports u).2.1
  obtain ⟨c₀,e₀,bh,b₀e,c₀e,e₀pos,close₀⟩ :=
    saddle_free_root_cap_from P Q r part ac bc cc step ra bB d.enter
  have ah : height P r (corner a₁) = 6*k := by
    have lev := positive_arc_layer P r _ (ports v).2.2 _ (main_tail_side Q (d.removed v))
    change height P r (corner a₁) = 6*(k-1+1) at lev
    omega
  have aA := (ports v).1
  have p0 : arity P r p = 0 := by simp [slots]
  obtain ⟨c₁,e₁,c₁e,a₁e,e₁pos,close₁⟩ := saddle_free_peak_cap P Q r part ac bc cc qa qb qc ra sq free
    step kp aA pB ah ph above p0 d.leave
  have ne (j : Fin k) : head Q (d.removed j) ≠ tail Q (d.removed j) := by
    intro eq
    exact main_A_not_B part (ports j).1 (eq ▸ (ports j).2.1)
  have regular {g : Face G} (gr : g ≠ r) (gp : g ≠ p) : arity P r g = 1 := by
    simp [slots,gr,gp]
  have br : b₀ ≠ r := fun h => main_A_not_B part ra (h ▸ bB)
  have bp : b₀ ≠ p := by intro e; rw [e,ph] at bh; omega
  have ar : a₁ ≠ r := by intro e; rw [e,root_height] at ah; omega
  have ap : a₁ ≠ p := by intro e; rw [e,ph] at ah; omega
  have reg₀ : arity P r (head Q (d.removed u)) = 1 := regular br bp
  have reg₁ : arity P r a₁ = 1 := regular ar ap
  have lev₀ : height P r (corner (head Q (d.removed u))) = 6*(u.val+1) := bh
  have lev₁ : height P r (corner a₁) = 6*(v.val+1) := by
    have z : v.val+1 = k := by dsimp [v]; omega
    rw [z,ah]
  have move₀ : MainLayerArc P Q r (u.val+1) (head Q (d.removed u)) c₀ :=
    ⟨e₀,e₀pos,b₀e,c₀e⟩
  have move₁ : MainLayerArc P Q r (v.val+1) c₁ a₁ := by
    have z : v.val+1 = k := by dsimp [v]; omega
    rw [z]
    exact ⟨e₁,e₁pos,c₁e,a₁e⟩
  have startPair := opened_prefix (d.opened u) orient (ne u) reg₀ lev₀ move₀
  change ∃ l, (d.opened ⟨0,kp⟩).faces = _ at startPair
  obtain ⟨left,hleft⟩ := prefix_of_layers d startPair
  obtain ⟨right,hright⟩ := suffix_of_layers d
    (opened_suffix (d.opened v) orient (ne v) reg₁ lev₁ move₁)
  obtain ⟨nd,span,ordered,_,_⟩ := d.spanning_list
  have len := faces_length nd span
  have long : 6 ≤ d.faces.length := by
    have le : squares G.faces ≤ G.faces.length := List.countP_le_length
    have eq := six_squares G
    omega
  have first : MainArc Q d.faces[2] d.faces[0] := by
    simpa [hleft] using close₀
  have last : MainArc Q d.faces[d.faces.length-1] d.faces[d.faces.length-3] := by
    have src : d.faces[d.faces.length-1] = p := by
      simp only [hright]
      rw [List.getElem_append_right (by simp)]
      simp
    have dst : d.faces[d.faces.length-3] = c₁ := by
      simp only [hright]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [src,dst]; exact close₁
  obtain ⟨path,rank⟩ := endPath_of_list_rank Q d.faces long nd span ordered first last
  have ia := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have ib := color_incidence G B (fun f hf => part.mem_iff.mp (by simp [hf])) bc
  have ic := color_incidence G C (fun f hf => part.mem_iff.mp (by simp [hf])) cc
  have total := part.length_eq
  simp only [List.length_append] at total
  refine ⟨path,?_,rank⟩
  rw [path.arcs_card]
  omega

/-- For a saddle-free square source the actual ordered faces make a
spanning directed path with both triangles closed. The rank agrees
with the concatenation of the individual opened height layers. -/
theorem saddle_free_augmented_main_path (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z) :
    ∃ (Q : Bipartition G) (p : Face G) (k : ℕ) (d : LayerLinks P Q r p k)
      (path : EndPath Q (d.faces.length-1)), path.arcs.card = 2*A.length+B.length ∧
      (Q = P ∨ Q = reverseMainOrientation P) ∧
      (∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i) ∧
      ∀ j : Fin k, (tail Q (d.removed j)).val ∈ A ∧ (head Q (d.removed j)).val ∈ B ∧
        0 < load P (layerPotential P r (j.val+1)) (d.removed j) := by
  classical
  obtain ⟨Q,orient,step⟩ := increasing_main_orientation P (classColor A B)
    (classColor_proper part ac bc cc)
  obtain ⟨p,k,pB,pr,kp,ph,above,slots⟩ := saddle_free_top_level P r part ac bc cc qa qb qc ra sq free
  obtain ⟨b₀,_,_,bB,bh,rise,_,_,_,_⟩ :=
    saddle_free_root_cap P Q r part ac bc cc step ra sq
  obtain ⟨d,_,ports⟩ := saddle_free_link_layers_from P r part ac bc cc qa qb qc ra sq free
    orient step pr kp ph above slots bB bh rise
  obtain ⟨path,card,rank⟩ := saddle_free_augmented_main_path_of_links P Q r part ac bc cc
    qa qb qc ra sq free orient step d pB above slots ports
  exact ⟨Q,p,k,d,path,card,orient,rank,ports⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_augmented_main_path_of_links
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_augmented_main_path
