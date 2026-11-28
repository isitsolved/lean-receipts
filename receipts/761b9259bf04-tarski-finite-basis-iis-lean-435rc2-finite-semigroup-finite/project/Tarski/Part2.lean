module
public import Tarski.Part1

@[expose] public section
set_option maxErrors 1000
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false
/- Begin Problem455OtherProjection (from finite-semigroup-identity-bases). -/
section




namespace P455OtherProjection
open P455Witness P455Paths P455SourceFamilies P455PortReflection P455DefectProjection Problem455.Slots
open Problem455Swap (SameBlock)

def Covers (keep xs : W) := ∀ a ∈ xs, a ∈ keep

theorem fan {r w} (hr : 0 < r) (cp : P455Closure.Cap r w) (a : Nat) (xs : W)
    (ca : w.count a = r) (sat : ∀ b ∈ xs, w.count b = r)
    (diff : ∀ b ∈ xs, ¬ SameBlock r w a b) :
    ∃ aux : W, aux.length ≤ 2*xs.length ∧ ∀ keep : W, a ∈ keep → Covers keep xs → Covers keep aux →
      ∀ b ∈ xs, ¬ SameBlock r (select keep w) a b := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨c,d,wit⟩ := P455BlockSeparators.robust_separators hr cp ca (sat x (by simp)) (diff x (by simp))
    obtain ⟨more,len,win⟩ := ih (fun b h => sat b (by simp [h])) (fun b h => diff b (by simp [h]))
    refine ⟨c::d::more,by simp; omega,?_⟩
    intro keep ha members extra b hb
    rcases List.mem_cons.mp hb with rfl|hx
    · exact wit keep ha (members _ (by simp)) (extra _ (by simp)) (extra _ (by simp))
    · exact win keep ha (fun j hj => members j (by simp [hj])) (fun j hj => extra j (by simp [hj])) b hx

theorem simultaneous {r w} (hr : 0 < r) (cp : P455Closure.Cap r w) (xs : W)
    (sat : ∀ a ∈ xs, w.count a = r) (diff : xs.Pairwise (fun a b => ¬ SameBlock r w a b)) :
    ∃ aux : W, aux.length ≤ xs.length * (xs.length-1) ∧ ∀ keep : W, Covers keep xs → Covers keep aux →
      xs.Pairwise (fun a b => ¬ SameBlock r (select keep w) a b) := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨ds,pw⟩ := List.pairwise_cons.mp diff
    have st (b) (h : b ∈ xs) := sat b (by simp [h])
    obtain ⟨xs₁,n₁,k₁⟩ := fan hr cp a xs (sat a (by simp)) st ds
    obtain ⟨xs₂,n₂,k₂⟩ := ih st pw
    refine ⟨xs₁ ++ xs₂,?_,?_⟩
    · simp only [List.length_append,List.length_cons,Nat.add_sub_cancel]
      have le := Nat.add_le_add n₁ n₂
      cases n : xs.length with
      | zero => simpa only [n,Nat.mul_zero,Nat.zero_mul] using le
      | succ m =>
        simp [n,Nat.add_mul,Nat.mul_add,Nat.succ_mul,Nat.mul_succ] at *
        omega
    · intro keep mem more
      have keepX (b) (h : b ∈ xs) := mem b (by simp [h])
      exact List.pairwise_cons.mpr ⟨k₁ keep (mem a (by simp)) keepX (fun z h => more z (by simp [h])),
        k₂ keep keepX (fun z h => more z (by simp [h]))⟩

theorem walk_count {r allow mark w} (cap : P455Closure.Cap r w) (a : Nat) (p : List Step)
    (ct : w.count a = r) (walk : Walk r allow mark w a p) : w.count (endpoint a p) = r := by
  induction p generalizing a with
  | nil => exact ct
  | cons bc p ih =>
    obtain ⟨b,c⟩ := bc
    apply ih b _ walk.2
    cases c with
    | record tag rev =>
      cases rev with
      | false => exact (record_counts cap walk.1).2
      | true => exact (record_counts cap walk.1).1
    | port phase rev => exact walk.1.2.2.1

theorem bounded_overflow {r allow u} (hr : 0 < r) (cap : P455Closure.Cap r u) (s : SlotCertificate)
    (xs : W) (kind : s.defect = .overflow xs) (ok : Holds r allow (markNode s.anchor) u (s.query r)) :
    ∃ keep : W, keep.length ≤ 43 ∧ s.anchor.owner ∈ keep ∧ s.anchor.mate ∈ keep ∧
      Covers keep (s.steps.map Prod.fst ++ xs) ∧ P455Closure.Cap r (select keep u) ∧
      Holds r allow (markNode s.anchor) (select keep u) (s.query r) := by
  let a := picked s
  let t := endpoint a s.steps
  obtain ⟨bound,walk,term⟩ := slot_route s ok
  rw [kind] at term
  obtain ⟨len,diff,all,_⟩ := term
  have members (b : Nat) (h : b ∈ xs) :
      u.count b = r ∧ slotStart s.terminalIndex ∧ occupies u t s.terminalIndex b :=
    (allQ_iff _).mp all _ (List.mem_map_of_mem h)
  have ct := record_counts cap (marked_typed (a := s.anchor) (bit := s.bit) ok.1)
  have start : u.count a = r := by
    cases side : s.startAtMate <;> simp [a,picked,side,ct]
  have termCount := walk_count cap a s.steps start walk
  have st : ∀ b ∈ t::xs, u.count b = r := by
    intro b h; rcases List.mem_cons.mp h with rfl|h
    · exact termCount
    · exact (members b h).1
  obtain ⟨more,n,apart⟩ := simultaneous hr cap (t::xs) st ((P455TerminalTransfer.block_separation _).mp diff)
  let keep := s.anchor.owner :: s.anchor.mate :: (s.steps.map Prod.fst ++ xs ++ more)
  have owner : s.anchor.owner ∈ keep := by simp [keep]
  have mate : s.anchor.mate ∈ keep := by simp [keep]
  have used (z) (hz : z ∈ s.steps.map Prod.fst ++ xs) : z ∈ keep :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
  have keptOcc (b) (hb : b ∈ xs) := used b (List.mem_append_right _ hb)
  have path (m : Step) (hm : m ∈ s.steps) : m.1 ∈ keep :=
    used _ (List.mem_append_left _ (List.mem_map_of_mem hm))
  have pickedKept : a ∈ keep := by cases side : s.startAtMate <;> simp [a,picked,side,owner,mate]
  have last := endpoint_kept keep a s.steps pickedKept path
  have allSep := apart keep (by simpa [Covers] using And.intro last keptOcc)
    (fun z h => by simp [keep,h])
  refine ⟨keep,?_,owner,mate,used,select_cap keep cap,select_marked keep _ _ owner mate ok.1,bound,?_,True.intro⟩
  · change xs.length = 5 at len
    simp only [List.length_cons,len] at n
    simp [keep,len]
    omega
  · apply (route_iff ..).mpr
    refine ⟨select_walk keep a s.steps pickedKept path walk,?_⟩
    rw [kind]
    refine ⟨len,(P455TerminalTransfer.block_separation _).mpr allSep,?_,True.intro⟩
    apply (allQ_iff _).mpr
    intro q hq; obtain ⟨b,h,rfl⟩ := List.mem_map.mp hq
    have m := members b h
    exact ⟨(select_count keep u b (keptOcc b h)).trans m.1,m.2.1,select_slot keep t _ b last (keptOcc b h) m.2.2⟩

theorem select_early {r allow mark u} (keep xs ys : W) (hx : Covers keep xs) (hy : Covers keep ys)
    (obs : Holds r allow mark u (earlyBefore xs ys)) : Holds r allow mark (select keep u) (earlyBefore xs ys) := by
  apply (earlyBefore_iff _ _).mpr
  intro a ha b hb
  apply select_order keep _ _ ((earlyBefore_iff _ _).mp obs a ha b hb)
  simp [hx a ha,hy b hb]

theorem select_port {r allow mark u} (keep : W) (a b : Node) (i : Nat)
    (keepA : Covers keep (roles a)) (keepB : Covers keep (roles b))
    (obs : Holds r allow mark u (orientedPort i a b)) : Holds r allow mark (select keep u) (orientedPort i a b) := by
  have ao := keepA a.owner (by simp [roles]); have am := keepA a.mate (by simp [roles])
  have bo := keepB b.owner (by simp [roles]); have bm := keepB b.mate (by simp [roles])
  obtain ⟨ra,rb,early,order,_⟩ := obs
  refine ⟨select_record keep _ _ _ ao am ra,select_record keep _ _ _ bo bm rb,?_,?_,True.intro⟩
  · rcases early with e|e
    · exact .inl (select_early keep _ _ keepA keepB e)
    · exact .inr (select_early keep _ _ keepB keepA e)
  · apply select_order keep _ _ order; simp [ao,am,bo,bm]

theorem select_neighbor {r allow mark u} (keep : W) (ts : Tiles) (a b : Node) (dir : Dir)
    (keepA : Covers keep (roles a)) (keepB : Covers keep (roles b))
    (obs : Holds r allow mark u (neighbor ts a b dir)) :
    Holds r allow mark (select keep u) (neighbor ts a b dir) := by
  have ao := keepA a.owner (by simp [roles]); have bo := keepB b.owner (by simp [roles])
  cases dir with
  | down => exact ⟨obs.1,select_port keep _ _ _ keepA keepB obs.2⟩
  | up => exact ⟨obs.1,select_port keep _ _ _ keepB keepA obs.2⟩
  | right => exact ⟨obs.1,select_port keep _ _ _ keepA keepB obs.2.1,
      select_order keep _ (by simp [ao,bo]) obs.2.2.1,True.intro⟩
  | left => exact ⟨obs.1,select_port keep _ _ _ keepB keepA obs.2.1,
      select_order keep _ (by simp [ao,bo]) obs.2.2.1,True.intro⟩

theorem bounded_functionality {r allow u} (hr : 0 < r) (cap : P455Closure.Cap r u)
    (ts : Tiles) (f : FunctionalityCertificate)
    (ok : Holds r allow (markNode f.anchor) u (f.query ts)) :
    ∃ keep : W, keep.length ≤ 8 ∧ Covers keep (roles f.anchor ++ roles f.b ++ roles f.c) ∧
      P455Closure.Cap r (select keep u) ∧ Holds r allow (markNode f.anchor) (select keep u) (f.query ts) := by
  obtain ⟨anchor,nb,nc,apart,_⟩ := ok
  let role := roleOf f.distinguishMate
  have sat (n : Node) (obs : Holds r allow (markNode f.anchor) u (neighbor ts f.anchor n f.dir)) :
      u.count (role n) = r := by
    have ct := record_counts cap (neighbor_target_record obs)
    cases side : f.distinguishMate <;> simp [role,roleOf,side,ct]
  obtain ⟨x,y,diff⟩ := P455BlockSeparators.robust_separators hr cap (sat _ nb) (sat _ nc) apart
  let names := roles f.anchor ++ roles f.b ++ roles f.c
  let keep := x::y::names
  have k : Covers keep names := fun z hz => by simp [keep,hz]
  have ka : Covers keep (roles f.anchor) := fun z h => k z (by simp [names,h])
  have kb : Covers keep (roles f.b) := fun z h => k z (by simp [names,h])
  have kc : Covers keep (roles f.c) := fun z h => k z (by simp [names,h])
  have kr (n : Node) (h : Covers keep (roles n)) : role n ∈ keep := by
    apply h
    cases side : f.distinguishMate <;> simp [roles,role,roleOf,side]
  refine ⟨keep,by simp [keep,names,roles],k,select_cap keep cap,
    select_marked keep _ _ (ka _ (by simp [roles])) (ka _ (by simp [roles])) anchor,
    select_neighbor keep ts _ _ _ ka kb nb,select_neighbor keep ts _ _ _ ka kc nc,
    diff keep (kr _ kb) (kr _ kc) (by simp [keep]) (by simp [keep]),True.intro⟩

end P455OtherProjection

end

/- Begin Problem455StructuralWords (from finite-semigroup-identity-bases). -/
section




namespace P455Structural
open P455Witness P455Quotient P455Closure P455Uncrossed Problem455.Slots
open P455SourceFamilies P455FirstTesters
abbrev W := List Nat

def Rec (T : W) (r : Nat) (allow : Tag → Prop) (a b : Nat) :=
  ∃ tag, Holds r allow (fun _ _ => False) T (.record a b tag)
def Edge (T : W) (r : Nat) (allow : Tag → Prop) (a b : Nat) :=
  Rec T r allow a b ∨ Rec T r allow b a
def Width (k : Nat) (T : W) := ∃ C : W, C.length ≤ k ∧ ∀ x ∈ T, x ∈ C
def Overlap (T : W) (r : Nat) (allow : Tag → Prop) :=
  ∃ o p q, o ≠ p ∧ o ≠ q ∧ p ≠ q ∧ Edge T r allow o p ∧ Edge T r allow o q
def Intrusion (T : W) (r : Nat) (allow : Tag → Prop) :=
  ∃ o p z j, o ≠ p ∧ z ≠ o ∧ z ≠ p ∧ Rec T r allow o p ∧ sees T [(o,0),(z,j),(p,2)]
def Structural (T : W) (r : Nat) (allow : Tag → Prop) :=
  (Width 4 T ∧ Overlap T r allow) ∨ (Width 3 T ∧ Intrusion T r allow)
def early (a b : Nat) : W := [a,a,b,a,b,b]
def Closed (T : W) (a b : Nat) :=
  a ≠ b ∧ ∃ L R : W, T = L ++ early a b ++ R ∧ a ∉ L ∧ b ∉ L

theorem only_z (x z : Nat) (L : W) (nx : x ∉ L) :
    select [x,z] L = List.replicate (L.count z) z := by
  induction L with
  | nil => rfl
  | cons c t ih =>
    have nt : x ∉ t := fun h => nx (List.mem_cons_of_mem _ h)
    have cx : c ≠ x := fun e => nx (e ▸ List.mem_cons_self)
    by_cases cz : c = z <;> simp_all [select,List.count_cons,List.replicate_succ]

theorem early_projection {a b x z : Nat} {T : W} (closed : Closed T a b)
    (inPair : x = a ∨ x = b) (outside : z ≠ a ∧ z ≠ b) :
    ∃ n R, select [x,z] T = List.replicate n z ++ [x,x,x] ++ R := by
  obtain ⟨ab,L,R,rfl,na,nb⟩ := closed
  refine ⟨L.count z,select [x,z] R,?_⟩
  rcases inPair with rfl|rfl <;> rw [select_append,select_append,only_z _ _ _ (by assumption)] <;>
    simp [select,early,ab,Ne.symm ab,Ne.symm outside.1,Ne.symm outside.2]

theorem not_record_tail {x z : Nat} (xz : x ≠ z) (n : Nat) (tail : W) (tag : Tag) (bit : Bool) :
    List.replicate n z ++ [x,x,x] ++ tail ≠ profile x z tag bit ∧
    List.replicate n z ++ [x,x,x] ++ tail ≠ profile z x tag bit := by
  cases n with
  | zero => simp [profile,profilePrefix,xz]
  | succ n =>
    cases n with
    | zero => simp [profile,profilePrefix,xz,Ne.symm xz,List.replicate_succ]
    | succ n =>
      cases n with
      | zero => simp [profile,profilePrefix,xz,Ne.symm xz,List.replicate_succ]
      | succ n => simp [profile,profilePrefix,xz,Ne.symm xz,List.replicate_succ]

theorem no_external_record {r allow a b T} (closed : Closed T a b) {x z : Nat}
    (inside : x = a ∨ x = b) (out : z ≠ a ∧ z ≠ b) : ¬ Edge T r allow x z := by
  obtain ⟨n,tail,eq⟩ := early_projection closed inside out
  have nz : x ≠ z := by omega
  rintro (⟨t,_,_,_,bit,profileEq⟩|⟨t,_,_,_,bit,profileEq⟩)
  · exact (not_record_tail nz n tail t bit).1 (eq.symm.trans profileEq)
  · exact (not_record_tail nz n tail t bit).2 (eq.symm.trans ((select_pair_symm x z T).symm.trans profileEq))

theorem early_bound {T : W} {a b o p z j : Nat} (closed : Closed T a b)
    (oi : o=a ∨ o=b) (pi' : p=a ∨ p=b) (out : z ≠ a ∧ z ≠ b) :
    ¬ sees T [(o,0),(z,j),(p,2)] := by
  obtain ⟨ab,L,R,rfl,na,nb⟩ := closed
  intro obs
  have no : o ∉ L := oi.elim (fun e => e ▸ na) (fun e => e ▸ nb)
  have cp : (early a b).count p = 3 := by
    rcases pi' with rfl|rfl <;> simp [early,List.count_cons,ab,Ne.symm ab]
  let inner := (events (early a b)).map (shift (fun x => L.count x))
  let right := stamp (fun x => L.count x + (early a b).count x) R
  have h : [(o,0),(z,j),(p,2)].Sublist (events L ++ (inner ++ right)) := by
    simpa only [sees,events_of_factor,inner,right] using obs
  have nl : (o,0) ∉ events L := fun m => no (stamped_mem_label _ _ _ m)
  have nr : (p,2) ∉ right := by
    intro m
    have low := (P455ContactGeometry.stamp_range (fun x => L.count x + (early a b).count x) R m).1
    omega
  have strip {α : Type} (x : α) (pat u v : List α) (nx : x ∉ u)
      (sub : (x::pat).Sublist (u++v)) : (x::pat).Sublist v := by
    induction u with
    | nil => exact sub
    | cons c u ih =>
      cases sub with
      | cons _ s => exact ih (fun m => nx (List.mem_cons_of_mem _ m)) s
      | cons_cons => exact False.elim (nx List.mem_cons_self)
  have h1 := (strip _ _ _ _ nl h).reverse
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] at h1
  have h2 := (strip _ _ right.reverse inner.reverse (by simpa using nr) h1).reverse
  have mid : (z,j) ∈ inner := by simpa using h2.subset (show (z,j) ∈ ([(p,2),(z,j),(o,0)] : List Event).reverse by simp)
  obtain ⟨e,me,eq⟩ := List.mem_map.mp mid
  have ze : e.1 = z := congrArg Prod.fst eq
  have is := stamped_mem_label _ _ _ me
  simp [early,ze,out.1,out.2] at is

theorem rec_mem {T r allow a b} (h : Rec T r allow a b) : a ∈ T ∧ b ∈ T := by
  obtain ⟨t,_,_,_,bit,eq⟩ := h
  have f (x : Nat) (hx : x=a ∨ x=b) : x ∈ T := by
    have mm : x ∈ profile a b t bit := by rcases hx with rfl|rfl <;> simp [profile,profilePrefix]
    rw [← eq] at mm
    exact (List.mem_filter.mp mm).1
  exact ⟨f a (.inl rfl),f b (.inr rfl)⟩

theorem edge_mem {T r allow a b} (h : Edge T r allow a b) : a ∈ T ∧ b ∈ T :=
  h.elim rec_mem (fun q => (rec_mem q).symm)

theorem closed_mem {T a b} (h : Closed T a b) : a ∈ T ∧ b ∈ T := by
  obtain ⟨_,l,t,rfl,_,_⟩ := h
  simp [early]

theorem separated_core {T r allow a b o p} (c : Closed T a b) (edge : Edge T r allow o p) :
    (o=a ∨ o=b) ↔ (p=a ∨ p=b) := by
  constructor
  · intro h
    apply Classical.byContradiction; intro n
    exact no_external_record c h ⟨fun e => n (.inl e),fun e => n (.inr e)⟩ edge
  · intro h
    apply Classical.byContradiction; intro n
    exact no_external_record c h ⟨fun e => n (.inl e),fun e => n (.inr e)⟩ edge.symm



theorem structural_excludes_closed {r allow T a b} (stest : Structural T r allow) (c : Closed T a b) : False := by
  obtain ⟨ma,mb⟩ := closed_mem c
  have ab := c.1
  rcases stest with ⟨⟨C,len,Cmem⟩,o,p,q,op,oq,pq,e1,e2⟩|⟨⟨C,len,Cmem⟩,o,p,z,j,op,zo,zp,rec',seen⟩
  · have linkP := separated_core c e1
    have linkQ := separated_core c e2
    by_cases h : o=a ∨ o=b
    · have hp := linkP.mp h; have hq := linkQ.mp h; omega
    · have A := edge_mem e1; have B := edge_mem e2
      have uniq : [a,b,o,p,q].Nodup := by simp [List.nodup_cons]; omega
      have sub (x) (m : x ∈ [a,b,o,p,q]) : x ∈ C := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl|rfl|rfl <;> apply Cmem <;> simp_all
      have := P455FirstRewrite.size_le uniq sub
      simp at this; omega
  · have link := separated_core c (Or.inl rec' : Edge T r allow o p)
    by_cases h : o=a ∨ o=b
    · have hp := link.mp h
      apply early_bound c h hp _ seen
      omega
    · have A := rec_mem rec'
      have uniq : [a,b,o,p].Nodup := by simp [List.nodup_cons]; omega
      have sub (x) (m : x ∈ [a,b,o,p]) : x ∈ C := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl|rfl <;> apply Cmem <;> simp_all
      have := P455FirstRewrite.size_le uniq sub
      simp at this; omega

end P455Structural

end

/- Begin Problem455RectangleRank (from finite-semigroup-identity-bases). -/
section




namespace P455RectangleRank
open P455FirstRewrite
def owner (i : Nat) := 2*i
def mate (i : Nat) := 2*i+1
def privateCell (i : Nat) : W := [owner i,owner i,mate i,owner i,mate i,mate i]
def mutableCell (bit : Nat → Bool) (i : Nat) : W :=
  if bit i then [mate i,owner i] else [owner i,mate i]

def word (t : Nat) (middle tail : W) (bit : Nat → Bool) :=
  (List.range t).flatMap privateCell ++ middle ++ (List.range t).flatMap (mutableCell bit) ++ tail

def constant (b : Bool) : Nat → Bool := fun _ => b

theorem within {t i : Nat} (m : i ∈ List.range t) {x : Nat}
    (member : x = owner i ∨ x = mate i) : x < 2*t := by
  have := List.mem_range.mp m
  unfold owner mate at member
  omega

theorem word_names {t : Nat} {middle tail : W} (bit : Nat → Bool)
    (small : ∀ x ∈ middle ++ tail, x < 2*t) (x) (hx : x ∈ word t middle tail bit) : x < 2*t := by
  simp only [word,List.mem_append,List.mem_flatMap] at hx
  rcases hx with ((⟨i,mi,m⟩|m)|⟨i,mi,m⟩)|m
  · apply within mi
    simp only [privateCell,List.mem_cons,List.mem_nil_iff,or_false] at m
    rcases m with h|h|h|h|h|h <;> simp [h]
  · exact small x (List.mem_append_left _ m)
  · apply within mi
    unfold mutableCell at m
    split at m <;> simp_all [Or.comm]
  · exact small x (List.mem_append_right _ m)

theorem private_factor {t i : Nat} (ix : i < t) (middle tail : W) (bit : Nat → Bool) :
    P455Quotient.Factor (privateCell i) (word t middle tail bit) := by
  obtain ⟨l,r,e⟩ := List.append_of_mem (List.mem_range.mpr ix)
  refine ⟨l.flatMap privateCell,r.flatMap privateCell ++ middle ++
    (List.range t).flatMap (mutableCell bit) ++ tail,?_⟩
  unfold word
  conv => lhs; arg 1; arg 1; arg 1; rw [e]
  simp [List.flatMap_cons,List.append_assoc]

theorem positive_factor {a b : Nat} {f u : W} (factor : P455Quotient.Factor f u)
    (pos : 0 < Problem455Swap.bigram a b f) : 0 < Problem455Swap.bigram a b u := by
  obtain ⟨p,q,rfl⟩ := factor
  rw [Problem455Swap.bigram_append,Problem455Swap.bigram_append]
  omega




theorem no_links {r t : Nat} (hr : 0 < r) {middle tail : W} (bit : Nat → Bool)
    (small : ∀ x ∈ middle ++ tail, x < 2*t)
    (cap : P455Quotient.Cap r (word t middle tail bit)) :
    P455SourceFamilies.Compressed r (word t middle tail bit) := by
  let U := word t middle tail bit
  intro x y link
  change Problem455Swap.bigram x y U = r at link
  have bound := Problem455Swap.out_bound x y (y+1) (by omega) U
  rw [Problem455BlockBridge.occ_count] at bound
  have mem : x ∈ U := List.count_pos_iff.mp (by omega)
  have smallX := word_names bit small x mem
  let i := x/2
  have ix : i < t := by dsimp [i]; omega
  have either : x = owner i ∨ x = mate i := by simp only [owner,mate,i]; omega
  have ne : owner i ≠ mate i := by simp [owner,mate]
  have fac := private_factor ix middle tail bit
  have aPos : 0 < Problem455Swap.bigram x (owner i) U := by
    apply positive_factor fac
    rcases either with e|e <;> conv => rhs; arg 1; rw [e]
    all_goals simp [privateCell,Problem455Swap.bigram,Problem455Swap.hit,ne,Ne.symm ne] <;> omega
  have bPos : 0 < Problem455Swap.bigram x (mate i) U := by
    apply positive_factor fac
    rcases either with e|e <;> conv => rhs; arg 1; rw [e]
    all_goals simp [privateCell,Problem455Swap.bigram,Problem455Swap.hit,ne,Ne.symm ne] <;> omega
  obtain ⟨z,ny,pz⟩ : ∃ z, y ≠ z ∧ 0 < Problem455Swap.bigram x z U := by
    by_cases e : y = owner i
    · exact ⟨mate i,e ▸ ne,bPos⟩
    · exact ⟨owner i,e,aPos⟩
  have upper := Problem455Swap.out_bound x y z ny U
  rw [Problem455BlockBridge.occ_count] at upper
  have cx : U.count x ≤ r := cap x
  omega

theorem project_mutable (cells : W) (nd : cells.Nodup) (bit : Nat → Bool) (i : Nat) :
    proj (owner i) (mate i) (cells.flatMap (mutableCell bit)) =
      (if i ∈ cells then mutableCell bit i else []) := by
  induction cells with
  | nil => rfl
  | cons j t ih =>
    have tail := ih (List.nodup_cons.mp nd).2
    by_cases e : i=j
    · subst j
      have out := (List.nodup_cons.mp nd).1
      have one : proj (owner i) (mate i) (mutableCell bit i) = mutableCell bit i := by
        cases hb : bit i <;> simp [proj,mutableCell,hb]
      simp only [List.flatMap_cons,proj,List.filter_append] at tail one ⊢
      rw [one,tail]
      simp [out]
    · have eqs : owner j ≠ owner i ∧ owner j ≠ mate i ∧ mate j ≠ owner i ∧ mate j ≠ mate i := by
        unfold owner mate; omega
      have no : proj (owner i) (mate i) (mutableCell bit j) = [] := by
        cases b : bit j <;> simp [proj,mutableCell,b,eqs.1,eqs.2.1,eqs.2.2.1,eqs.2.2.2]
      simp only [List.flatMap_cons,proj,List.filter_append] at tail no ⊢
      rw [no,tail]
      simp [e]

theorem participants {t : Nat} (middle tail : W) :
    ∀ x ∈ List.range (2*t), ∃ y,
      proj x y (word t middle tail (constant false)) ≠ proj x y (word t middle tail (constant true)) := by
  intro x m
  have lt := List.mem_range.mp m
  let i := x/2
  have mi : i ∈ List.range t := List.mem_range.mpr (by dsimp [i]; omega)
  have pairDiff : proj (owner i) (mate i) (word t middle tail (constant false)) ≠
      proj (owner i) (mate i) (word t middle tail (constant true)) := by
    intro eq
    simp only [word,proj,List.filter_append,List.append_cancel_right_eq,List.append_cancel_left_eq] at eq
    change proj (owner i) (mate i) ((List.range t).flatMap (mutableCell (constant false))) =
      proj (owner i) (mate i) ((List.range t).flatMap (mutableCell (constant true))) at eq
    rw [project_mutable _ List.nodup_range,project_mutable _ List.nodup_range] at eq
    simp [mi,mutableCell,constant,owner,mate] at eq
  have either : x = owner i ∨ x = mate i := by simp only [owner,mate,i]; omega
  rcases either with e|e
  · exact ⟨mate i,e ▸ pairDiff⟩
  · refine ⟨owner i,?_⟩
    rw [e]
    simpa only [proj,Or.comm] using pairDiff

/-- Local inequalities along the numbered snake and its wrap force a
constant bit on all cells. There is no assumption on bits outside the array. -/
theorem cycle_constant {t : Nat} (bit : Nat → Bool) (next : ∀ i, i+1 < t →
      bit i = true → bit (i+1) = true) (wrap : 0 < t → bit (t-1) = true → bit 0 = true) :
    ∃ b, ∀ i < t, bit i = b := by
  have onward (i j : Nat) (le : i ≤ j) (lt : j < t) (yes : bit i = true) : bit j = true := by
    induction j with
    | zero => have := Nat.eq_zero_of_le_zero le; simpa [this] using yes
    | succ j ih =>
      by_cases e : i=j+1
      · exact e ▸ yes
      · exact next j lt (ih (by omega) (by omega))
  by_cases existsTrue : ∃ i < t, bit i = true
  · obtain ⟨i,lt,active⟩ := existsTrue
    have first := wrap (by omega) (onward i (t-1) (by omega) (by omega) active)
    exact ⟨true,fun j lj => onward 0 j (by omega) lj first⟩
  · exact ⟨false,fun i li => by cases eq : bit i <;> simp_all⟩

theorem word_constant {t : Nat} (middle tail : W) (bit : Nat → Bool) (b : Bool)
    (all : ∀ i < t, bit i = b) : word t middle tail bit = word t middle tail (constant b) := by
  have m : (List.range t).flatMap (mutableCell bit) = (List.range t).flatMap (mutableCell (constant b)) := by
    have go (xs : W) (small : ∀ i ∈ xs, i < t) : xs.flatMap (mutableCell bit) = xs.flatMap (mutableCell (constant b)) := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        have tailEq := ih (fun i hi => small i (List.mem_cons_of_mem _ hi))
        simp [List.flatMap_cons,tailEq,mutableCell,constant,all x (small x List.mem_cons_self)]
    exact go _ (fun _ => List.mem_range.mp)
  simp only [word,m]

/-- The remaining semantic inputs are the constant identity, representation
of every identical word by cell bits, and detection of each descending
snake (including wrap) edge. The two-word class is proved from these. -/
theorem witness {A : Type} {M : Model A} {r t : Nat} (hr : 0 < r) (ht : 0 < t) (middle tail : W)
    (small : ∀ x ∈ middle ++ tail, x < 2*t)
    (cap : P455Quotient.Cap r (word t middle tail (constant false)))
    (identity : M.Valid (word t middle tail (constant false)) (word t middle tail (constant true)))
    (represent : ∀ w, M.Valid (word t middle tail (constant false)) w →
      ∃ bit, w = word t middle tail bit)
    (edge : ∀ bit, M.Valid (word t middle tail (constant false)) (word t middle tail bit) →
      (∀ i, i+1 < t → bit i = true → bit (i+1) = true) ∧
      (0 < t → bit (t-1) = true → bit 0 = true)) :
    RankWitness M r (word t middle tail (constant false)) (word t middle tail (constant true))
      (List.range (2*t)) := by
  have m0 : 0 ∈ List.range (2*t) := List.mem_range.mpr (by omega)
  obtain ⟨y,change0⟩ := participants middle tail 0 m0
  have ne : word t middle tail (constant false) ≠ word t middle tail (constant true) :=
    fun e => change0 (congrArg (proj 0 y) e)
  have nonempty (bit : Nat → Bool) : word t middle tail bit ≠ [] := by
    obtain ⟨p,q,eq⟩ := private_factor (i:=0) ht middle tail bit
    rw [eq]; simp [privateCell]
  refine ⟨⟨nonempty _,nonempty _⟩,ne,identity,?_,cap,no_links hr _ small cap,
    List.nodup_range,participants middle tail⟩
  intro w valid
  obtain ⟨bit,rfl⟩ := represent w valid
  obtain ⟨nx,wrap⟩ := edge bit valid
  obtain ⟨b,all⟩ := cycle_constant bit nx wrap
  cases b with
  | false => exact Or.inl (word_constant middle tail bit false all)
  | true => exact Or.inr (word_constant middle tail bit true all)

end P455RectangleRank

end

/- Begin Problem455EffectiveMachineDiagonal (from finite-semigroup-identity-bases). -/
section

/- A diagonal argument for actual deterministic finite-control one-head
machines. Input is a finite Boolean word over two tape symbols. -/
namespace P455EffectiveMachine
open P455MachineLocal P455MachineCleanup P455MachineTable

structure Alphabet (M : Ordinary g q) where
  bit : Bool → Fin g
  away : ∀ b, bit b ≠ M.marker
  ink : ∀ b, bit b ≠ M.blank
  distinct : bit false ≠ bit true

/-- Position zero holds the permanent marker. Input occupies positions
1 through length. All further cells are initially blank. -/
def inputTape (M : Ordinary g q) (A : Alphabet M) (w : List Bool) : Nat → Fin g
  | 0 => M.marker
  | x+1 => (w[x]?).elim M.blank A.bit

def inputConfig (M : Ordinary g q) (A : Alphabet M) (w : List Bool) : Config g q :=
  ⟨inputTape M A w,0,M.start⟩

def follow (M : Ordinary g q) (c : Config g q) : Nat → Config g q
  | 0 => c
  | t+1 => once M (follow M c t)

def HALT (M : Ordinary g q) (c : Config g q) := ∃ t, instruction M (follow M c t)=none

def selfBits (M : Ordinary g q) (A : Alphabet M) : List Bool :=
  unary (A.bit false).val ++ unary (A.bit true).val ++ (quote M).bits

def SelfHalt (M : Ordinary g q) (A : Alphabet M) :=
  HALT M (inputConfig M A (selfBits M A))

theorem inputTape_blank (M : Ordinary g q) (A : Alphabet M) :
    inputConfig M A [] = config₀ M := by
  have tape : inputTape M A [] = fun x => if x=0 then M.marker else M.blank := by
    funext x; cases x <;> simp [inputTape]
  simp [inputConfig,config₀,tape]

theorem blank_run (M : Ordinary g q) (t : Nat) : follow M (config₀ M) t = original M t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [follow,original,ih]

theorem blank_halts (M : Ordinary g q) : HALT M (config₀ M) ↔ ∃ t, stopped M t := by
  simp only [HALT,stopped,blank_run]

theorem rest (M : Ordinary g q) (c : Config g q) {t} (h : instruction M (follow M c t)=none) (k) :
    follow M c (t+k)=follow M c t := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Nat.add_succ,follow,ih,once,h]

theorem unique_halt (M : Ordinary g q) (c : Config g q) {a b}
    (ha : instruction M (follow M c a)=none) (hb : instruction M (follow M c b)=none) :
    follow M c a=follow M c b := by
  by_cases le : a≤b
  · have e := rest M c ha (b-a)
    rw [show a+(b-a)=b by omega] at e
    exact e.symm
  · have e := rest M c hb (a-b)
    rw [show b+(a-b)=a by omega] at e
    exact e

def trap (M : Ordinary g q) (answer : Fin q → Bool) : Ordinary g q where
  marker := M.marker
  blank := M.blank
  blank_ne := M.blank_ne
  start := M.start
  delta := fun s a =>
    match M.delta s a with
    | some i => some i
    | none => if answer s then some ⟨s,a,.stay⟩ else none
  keeps := by
    intro s a i eq
    cases h : M.delta s a with
    | some j => simp only [h,Option.some.injEq] at eq; exact M.keeps s a i (eq ▸ h)
    | none =>
      simp only [h] at eq
      split at eq <;> simp_all <;> subst i <;> simp
  leftSafe := by
    intro s i eq
    cases h : M.delta s M.marker with
    | some j => simp only [h,Option.some.injEq] at eq; exact M.leftSafe s i (eq ▸ h)
    | none =>
      simp only [h] at eq
      split at eq <;> simp_all <;> subst i <;> simp

def liftAlphabet (M : Ordinary g q) (A : Alphabet M) (answer : Fin q → Bool) : Alphabet (trap M answer) :=
  ⟨A.bit,A.away,A.ink,A.distinct⟩

theorem write_same (f : Nat → Fin g) (p) : writeAt f p (f p) = f := by
  funext i; by_cases h : i=p <;> simp [writeAt,h]

theorem once_trap (M : Ordinary g q) (ans) (c : Config g q) : once (trap M ans) c = once M c := by
  cases c with
  | mk tape pos state =>
    cases e : M.delta state (tape pos) with
    | some i => simp [once,instruction,trap,e]
    | none => cases h : ans state <;> simp [once,instruction,trap,e,h,dest,write_same]

theorem follow_trap (M : Ordinary g q) (ans) (c : Config g q) (t) :
    follow (trap M ans) c t = follow M c t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [follow,ih,once_trap]

theorem stop_trap (M : Ordinary g q) (ans) (c : Config g q) :
    instruction (trap M ans) c=none ↔ instruction M c=none ∧ ans c.state=false := by
  cases e : M.delta c.state (c.tape c.pos) <;> cases h : ans c.state <;> simp [instruction,trap,e,h]

theorem halt_trap_iff (M : Ordinary g q) (ans) (c : Config g q) {t}
    (ended : instruction M (follow M c t)=none) :
    HALT (trap M ans) c ↔ ans (follow M c t).state=false := by
  constructor
  · rintro ⟨i,hi⟩
    rw [follow_trap,stop_trap] at hi
    exact unique_halt M c hi.1 ended ▸ hi.2
  · intro h
    exact ⟨t,by rw [follow_trap,stop_trap]; exact ⟨ended,h⟩⟩

/-- A decider may have any finite work alphabet and arbitrary finite
control. On the code of a binary-input machine it must halt and its
Boolean output is read from the final control state. No behavior on
ill-formed encodings is required. -/
def DecidesSelf (D : Ordinary g q) (A : Alphabet D) (answer : Fin q→Bool) : Prop :=
  ∀ {g' q'} (P : Ordinary g' q') (B : Alphabet P),
    let c := inputConfig D A (selfBits P B)
    ∃ t, instruction D (follow D c t)=none ∧
      (answer (follow D c t).state=true ↔ SelfHalt P B)

theorem no_self_decider (D : Ordinary g q) (A : Alphabet D) (answer : Fin q → Bool) :
    ¬DecidesSelf D A answer := by
  intro correct
  let P := trap D answer
  let B := liftAlphabet D A answer
  let c := inputConfig D A (selfBits P B)
  have same : inputConfig P B (selfBits P B)=c := rfl
  obtain ⟨t,halt,ok⟩ := correct P B
  change instruction D (follow D c t)=none at halt
  change (answer (follow D c t).state=true ↔ HALT P (inputConfig P B (selfBits P B))) at ok
  rw [same] at ok
  have contradiction := ok.trans (halt_trap_iff D answer c halt)
  cases e : answer (follow D c t).state <;> simp [e] at contradiction

end P455EffectiveMachine

end

/- Begin Problem455CrossedSupport (from finite-semigroup-identity-bases). -/
section

/- The guard used for a crossed flip is constructed from the two actual
   source names. The remaining geometric premise concerns only the counts
   of literal original-slot occupants in the indicated radius. -/
namespace P455CrossedSupport
open P455Witness P455Paths P455ContactLift P455SourceFamilies
open P455OriginalWalk P455SourceTheorem Problem455.Slots

def ClosedFlip (r : Nat) (allow : Tag → Prop) (u : W) (x y : Nat) : Prop :=
  ∃ (f : P455Closure.Frame Nat) (b : Bool) (l k : W),
    f.p = [x] ∧ f.q = [y] ∧ f.Valid r allow (fun _ _ => False) ∧ u = l ++ f.core b ++ k

theorem flip_counts {r allow u x y} (cap : P455Closure.Cap r u) (flip : ClosedFlip r allow u x y) :
    1 < r ∧ u.count x = r ∧ u.count y = r ∧ x ≠ y := by
  obtain ⟨f,b,l,k,hp,hq,v,rfl⟩ := flip
  have one (a : Nat) (mem : a ∈ f.p ∨ a ∈ f.q) : (l ++ f.core b ++ k).count a = r := by
    have sat := v.2.2.2.2.2.2.2 a mem
    have bit : (f.core b).count a = r := by cases b <;> first | exact sat | exact (f.count_core a true).trans sat
    have bound := cap a; simp only [List.count_append,bit] at bound ⊢; omega
  have xp : x ∈ f.p := by simp [hp]
  have yq : y ∈ f.q := by simp [hq]
  exact ⟨by have := v.1; omega,one _ (.inl xp),one _ (.inr yq),
    fun e => v.2.2.2.2.2.1 _ xp (e ▸ yq)⟩

def markedRecord (c : Certificate) (second : Bool) : Node :=
  match c with
  | .slot s => s.anchor
  | .functionality f => f.anchor
  | .edge e => if second then e.b else e.a

/-- Either orientation of the chosen unordered pair across the two images. -/
def Crosses (n : Node) (h : Nat → W) (x y : Nat) : Prop :=
  (n.owner ∈ h x ∧ n.mate ∈ h y) ∨ (n.owner ∈ h y ∧ n.mate ∈ h x)

theorem start_role (c : Certificate) (second mate : Bool) :
    startLabel c second mate = (markedRecord c second).owner ∨
    startLabel c second mate = (markedRecord c second).mate := by
  cases c with
  | slot s => cases e : s.startAtMate <;> simp [picked,startLabel,markedRecord,e]
  | functionality f => exact .inl rfl
  | edge e => cases mate <;> simp [startLabel,markedRecord]

theorem choose_seed {h x y} (c : Certificate) (second mate : Bool)
    (cross : Crosses (markedRecord c second) h x y) :
    ∃ seed, (seed = x ∨ seed = y) ∧ startLabel c second mate ∈ h seed := by
  rcases start_role c second mate with owner|other
  · rcases cross with c1|c2
    · exact ⟨x,.inl rfl,owner.symm ▸ c1.1⟩
    · exact ⟨y,.inr rfl,owner.symm ▸ c2.1⟩
  · rcases cross with c1|c2
    · exact ⟨y,.inr rfl,other.symm ▸ c1.2⟩
    · exact ⟨x,.inl rfl,other.symm ▸ c2.2⟩

def InBall (r : Nat) (allow : Tag → Prop) (mark : Marking) (u : W) (x y t : Nat) :=
  Near r allow mark u x t 6 ∨ Near r allow mark u y t 6

def UniformSlots (r : Nat) (allow : Tag → Prop) (mark : Marking) (u : W) (x y : Nat) :=
  ∀ t, InBall r allow mark u x y t → ∀ i, slotStart i → ∀ b, occupies u t i b → u.count b = r

def Needed (r : Nat) (allow : Tag → Prop) (mark : Marking) (u : W) (x y b : Nat) : Prop :=
  InBall r allow mark u x y b ∨ ∃ t i, InBall r allow mark u x y t ∧ slotStart i ∧ occupies u t i b

/-- Finite retained support. Repetitions in the carrier list u do not affect
    membership. Tile compatibility and allowed tags can be arbitrary predicates. -/
noncomputable def retained (r : Nat) (allow : Tag → Prop) (mark : Marking) (u : W) (x y : Nat) : W := by
  classical
  exact u.filter (fun b => decide (Needed r allow mark u x y b))

theorem mem_retained {r allow mark u x y b} :
    b ∈ retained r allow mark u x y ↔ b ∈ u ∧ Needed r allow mark u x y b := by
  classical
  simp [retained]

theorem walked_name {r allow mark u} (hr : 0 < r) (cap : P455Closure.Cap r u) (a : Nat)
    (p : List Step) (ha : a ∈ u) (w : Walk r allow mark u a p) : endpoint a p ∈ u := by
  induction p generalizing a with
  | nil => exact ha
  | cons step ps ih =>
    obtain ⟨b,c⟩ := step
    have count := (P455Retained.contact_counts cap w.1).2
    exact ih b (List.count_pos_iff.mp (count.symm ▸ hr)) w.2

theorem actual_guard {r allow mark u x y seed} (hr : 0 < r) (cap : P455Closure.Cap r u)
    (hx : x ∈ u) (hy : y ∈ u) (side : seed = x ∨ seed = y) (unif : UniformSlots r allow mark u x y) :
    OriginalGuard r allow mark u (fun a => a ∈ retained r allow mark u x y) seed 6 := by
  intro t near
  have ball : InBall r allow mark u x y t := side.elim (fun a => .inl (a ▸ near)) (fun a => .inr (a ▸ near))
  have hs : seed ∈ u := side.elim (fun a => a.symm ▸ hx) (fun a => a.symm ▸ hy)
  obtain ⟨p,w,eq,_⟩ := near
  have ht := eq ▸ walked_name hr cap seed p hs w
  refine ⟨mem_retained.mpr ⟨ht,.inl ball⟩,?_⟩
  intro i hi b between
  have inside : b ∈ u := by
    obtain ⟨j,events⟩ := between
    exact stamped_mem_label _ _ (b,j) (events.subset (by simp))
  exact ⟨mem_retained.mpr ⟨inside,.inr ⟨t,i,ball,hi,between⟩⟩,unif t ball i hi b between⟩

end P455CrossedSupport

end

/- Begin Problem455EdgeProjection (from finite-semigroup-identity-bases). -/
section




namespace P455EdgeProjection
open P455Witness P455Paths P455SourceFamilies P455CertificateReach P455PortReflection P455EdgeSource
open P455DefectProjection P455OtherProjection P455DefectRename Problem455.Slots

def candidates (ts : Tiles) (e : EdgeCertificate) : List (Node × Bool) :=
  [(e.a,true),(e.b,true),(e.right,!ts.right e.a.tag),(e.left,!ts.left e.a.tag),
   (e.down,!ts.bottom e.a.tag),(e.up,!ts.top e.a.tag),
   (e.diagonal,!ts.right e.a.tag && !ts.bottom e.a.tag)]

def nodes (ts : Tiles) (e : EdgeCertificate) :=
  ((candidates ts e).filter Prod.snd).map Prod.fst

def names (ts : Tiles) (e : EdgeCertificate) := (nodes ts e).flatMap roles

theorem nodes_exact {ts e n} : n ∈ nodes ts e ↔ Active ts e n := by
  constructor
  · intro h; obtain ⟨⟨j,b⟩,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨cand,bok⟩ := List.mem_filter.mp m
    change b = true at bok; subst b
    simp only [candidates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
      true_and,and_true] at cand
    rcases cand with h|h|⟨h,p⟩|⟨h,p⟩|⟨h,p⟩|⟨h,p⟩|⟨h,p⟩ <;> subst j
    · exact .anchor
    · exact .successor
    · exact .right (by simpa using p.symm)
    · exact .left (by simpa using p.symm)
    · exact .down (by simpa using p.symm)
    · exact .up (by simpa using p.symm)
    · have two : ts.right e.a.tag = false ∧ ts.bottom e.a.tag = false := by simpa using p.symm
      exact .diagonal two.1 two.2
  · intro active
    apply List.mem_map.mpr
    refine ⟨(_,true),List.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
    cases active <;> simp_all [candidates]

theorem names_exact {ts e x} : x ∈ names ts e ↔ ∃ n, Active ts e n ∧ x ∈ roles n := by
  simp [names,List.mem_flatMap,nodes_exact]

theorem names_bound (ts : Tiles) (e : EdgeCertificate) : (names ts e).length ≤ 14 := by
  have rep (ls : List Node) : (ls.flatMap roles).length = ls.length * 2 := by
    induction ls with
    | nil => rfl
    | cons x ls ih => simp [roles,List.flatMap_cons,ih,Nat.add_mul, Nat.add_comm] at *; omega
  have bound : (nodes ts e).length ≤ 7 := by
    simpa [nodes,candidates] using (List.length_filter_le Prod.snd (candidates ts e))
  rw [names,rep]; omega

theorem covered {ts e n} (ac : Active ts e n) : Covers (names ts e) (roles n) :=
  fun _ h => names_exact.mpr ⟨n,ac,h⟩

theorem saturated {r allow mark u} (cap : P455Closure.Cap r u) (ts : Tiles) (e : EdgeCertificate)
    (ok : Holds r allow mark u (e.query ts)) {x : Nat} (mem : x ∈ names ts e) : u.count x = r := by
  obtain ⟨n,ac,role⟩ := names_exact.mp mem
  have ct := record_counts cap (active_owner cap ts e ok ac).2
  rcases (show x = n.owner ∨ x = n.mate by simpa [roles] using role) with rfl|rfl
  · exact ct.1
  · exact ct.2

theorem flag {r allow mark u} (keep : W) (b : Bool) (q : Query)
    (transfer : b = true → Holds r allow mark u q → Holds r allow mark (select keep u) q)
    (h : Holds r allow mark u (flagQ b q)) : Holds r allow mark (select keep u) (flagQ b q) := by
  cases b
  · exact True.intro
  · exact transfer rfl h

theorem project_edge {r allow mark u} (ts : Tiles) (e : EdgeCertificate)
    (ok : Holds r allow mark u (e.query ts)) : Holds r allow mark (select (names ts e) u) (e.query ts) := by
  let keep := names ts e
  have ka : Covers keep (roles e.a) := covered .anchor
  have kb : Covers keep (roles e.b) := covered .successor
  have ao := ka e.a.owner (by simp [roles]); have am := ka e.a.mate (by simp [roles])
  have bo := kb e.b.owner (by simp [roles]); have bm := kb e.b.mate (by simp [roles])
  obtain ⟨ma,mb,lc,succ,_⟩ := ok
  refine ⟨select_marked keep _ _ ao am ma,select_marked keep _ _ bo bm mb,?_,?_,True.intro⟩
  · refine ⟨flag keep _ _ (fun b q => ?_) lc.1,flag keep _ _ (fun b q => ?_) lc.2.1,
        flag keep _ _ (fun b q => ?_) lc.2.2.1,flag keep _ _ (fun b q => ?_) lc.2.2.2.1,
        flag keep _ _ (fun b q => ?_) lc.2.2.2.2.1,True.intro⟩
    · exact select_neighbor keep ts e.a e.right .right ka (covered (.right (by simpa using b))) q
    · exact select_neighbor keep ts e.a e.left .left ka (covered (.left (by simpa using b))) q
    · exact select_neighbor keep ts e.a e.down .down ka (covered (.down (by simpa using b))) q
    · exact select_neighbor keep ts e.a e.up .up ka (covered (.up (by simpa using b))) q
    · have pair : ts.right e.a.tag = false ∧ ts.bottom e.a.tag = false := by simpa using b
      have dg := covered (e := e) (.diagonal pair.1 pair.2)
      exact ⟨select_neighbor keep ts e.right e.diagonal .down (covered (.right pair.1)) dg q.1,
        select_neighbor keep ts e.down e.diagonal .right (covered (.down pair.2)) dg q.2⟩
  · unfold chosenSuccessor at succ ⊢
    dsimp only at succ ⊢
    split at succ
    next ret =>
      rw [if_pos ret]
      refine ⟨succ.1,succ.2.1.elim (fun q => .inl (select_port keep _ _ _ ka kb q))
          (fun q => .inr (select_port keep _ _ _ kb ka q)),
        select_order keep _ (by simp [bo,ao]) succ.2.2.1,True.intro⟩
    next other =>
      rw [if_neg other]
      exact ⟨succ.1,select_order keep _ (by simp [bo,ao]) succ.2⟩

def template (ts : Tiles) (e : EdgeCertificate) (u : W) :=
  (select (names ts e) u).map (names ts e).idxOf

/-- The only source assumptions are the cap and an actual 1,0 edge
    certificate in the observed side. The other side is unrestricted.
    Marking the two endpoint records retains the bit of either one. -/
theorem canonical_edge {r allow mark u} (cap : P455Closure.Cap r u) (ts : Tiles) (e : EdgeCertificate)
    (ok : Holds r allow mark u (e.query ts)) :
    let keep := names ts e
    let T := template ts e u
    P455Closure.Cap r T ∧ (∀ x ∈ T, x < 14 ∧ T.count x = r) ∧
      Holds r allow (endpointMarks keep.idxOf e) T ((sendEdge keep.idxOf e).query ts) := by
  let keep := names ts e
  let w := select keep u
  let T := template ts e u
  let d := keep.idxOf
  have hr : 0 < r := by have h : e.a.tag.length + 16 = r := ok.1.2.1; omega
  have sat {x : Nat} (hx : x ∈ keep) : w.count x = r :=
    (select_count keep u x hx).trans (saturated cap ts e ok hx)
  have small (x) (m : x ∈ w) : x ∈ keep := kept m
  have ext : w.map (extend keep) = T := extend_map small
  have cp : P455Closure.Cap r T := ext ▸ cap_rename (extend keep) (extend_inj keep) (select_cap keep cap)
  have ct {x : Nat} (hx : x ∈ keep) : T.count (d x) = r := by
    rw [← ext,show d x = extend keep x by simp [d,extend,hx],count_rename _ (extend_inj keep),sat hx]
  refine ⟨cp,?_,?_⟩
  · intro y hy; obtain ⟨x,xm,rfl⟩ := List.mem_map.mp hy
    exact ⟨Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (small x xm)) (names_bound ts e),ct (small x xm)⟩
  · let h := fun j => [decode keep j]
    have back : ([] : W) ++ T.flatMap h ++ [] = w := by
      have single (v : W) : v.flatMap h = v.map (decode keep) := by
        induction v with
        | nil => rfl
        | cons a v ih => simp [h,List.flatMap_cons,ih] at *
      simpa only [List.nil_append,List.append_nil,single,T,template,keep,w] using decode_map small
    have uniform (n : Node) (ac : Active ts e n) : UniformOn r T h d (roles n) := by
      intro x hx; have k := covered ac x hx
      exact ⟨ct k,by simp [h,d,decode_idx keep k]⟩
    exact edge_source (mark := mark) (l := []) (k := []) hr (by rw [back]; exact select_cap keep cap)
      ts e uniform (by rw [back]; exact project_edge ts e ok)

end P455EdgeProjection

end

/- Begin Problem455Structural (from finite-semigroup-identity-bases). -/
section

 
namespace P455Structural
open P455Witness P455Quotient P455Closure P455Uncrossed Problem455.Slots
open P455SourceFamilies P455FirstTesters

theorem image_edge (h : Nat → W) (x a b : Nat)
    (pos : 0 < Problem455Swap.bigram a b (h x)) (u : W) :
    u.count x ≤ Problem455Swap.bigram a b (u.flatMap h) := by
  induction u with
  | nil => simp [Problem455Swap.bigram]
  | cons z u ih =>
    simp only [List.flatMap_cons,Problem455Swap.bigram_append]
    by_cases e : z=x
    · subst z; simp [List.count_cons]; omega
    · simp [List.count_cons,e]; omega

theorem singleton_in_template {r : Nat} {T p q u : W} {h : Nat → W} {x : Nat}
    (eq : T = p ++ u.flatMap h ++ q) (cap : P455Closure.Cap r T) (cmp : Compressed r T)
    (cx : u.count x = r) (nonempty : h x ≠ []) : ∃ a, h x = [a] := by
  cases z : h x with
  | nil => exact False.elim (nonempty z)
  | cons a t =>
    cases t with
    | nil => exact ⟨a,rfl⟩
    | cons b t =>
      have pair : 0 < Problem455Swap.bigram a b (h x) := by
        rw [z]; simp [Problem455Swap.bigram,Problem455Swap.hit] <;> omega
      have base := image_edge h x a b pair u
      have low : r ≤ Problem455Swap.bigram a b T := by
        rw [eq,Problem455Swap.bigram_append,Problem455Swap.bigram_append]; omega
      have top := Problem455Swap.out_bound a b (b+1) (by omega) T
      rw [Problem455BlockBridge.occ_count] at top
      have high := cap a
      exact False.elim (cmp a b (by unfold Problem455Swap.Link; omega))

theorem image_count {r : Nat} (h : Nat → W) (u : W) (x a : Nat)
    (c : u.count x = r) (img : h x = [a]) : r ≤ (u.flatMap h).count a := by
  have h := P455DonorInterval.split_contributions h u x a
  simp [img,c] at h
  omega

/-- Under any substitution, a live factor in a structural tester gives
literal equality of the two substituted words. All other images may be
empty or arbitrarily long and may use shared names. -/
theorem structural_factor {r T allow} (cap : P455Closure.Cap r T) (cmp : Compressed r T)
    (stest : Structural T r allow) (f : Frame Nat) (l k : W) (bit : Bool) (x y : Nat)
    (hp : f.p = [x]) (hq : f.q = [y]) (valid : f.Valid r allow (fun _ _ => False))
    (h : Nat → W) (fac : Factor ((side f l k bit).flatMap h) T) :
    (side f l k bit).flatMap h = (side f l k (!bit)).flatMap h := by
  obtain ⟨pre,post,eq⟩ := fac
  have eqCore : T = (pre ++ l.flatMap h) ++ (f.core bit).flatMap h ++ (k.flatMap h ++ post) := by
    simpa [side,List.flatMap_append,List.append_assoc] using eq
  have count (z : Nat) (role : z = x ∨ z = y) : (f.core bit).count z = r := by
    have has : z ∈ f.p ∨ z ∈ f.q := by simpa [hp,hq] using role
    have orig := valid.2.2.2.2.2.2.2 z has
    cases bit with
    | false => exact orig
    | true => exact (f.count_core z true).trans orig
  have commute : h x ++ h y = h y ++ h x := by
    by_cases nx : h x = []
    · simp [nx]
    by_cases ny : h y = []
    · simp [ny]
    obtain ⟨a,ax⟩ := singleton_in_template eqCore cap cmp (count x (.inl rfl)) nx
    obtain ⟨b,by'⟩ := singleton_in_template eqCore cap cmp (count y (.inr rfl)) ny
    by_cases ab : a=b
    · simp [ax,by',ab]
    exfalso
    apply structural_excludes_closed stest
    let L := pre ++ l.flatMap h
    have fresh (z s : Nat) (kind : z=x ∨ z=y) (im : h z = [s]) : s ∉ L := by
      have bound := cap s
      rw [eqCore] at bound
      have ct := image_count h (f.core bit) z s (count z kind) im
      apply List.count_eq_zero.mp
      dsimp [L]
      simp only [List.count_append] at bound ⊢
      omega
    let tail := f.mid ++ f.beforeMutable ++ f.pair bit ++ f.beforeFinalP ++ f.p ++ f.beforeFinalQ ++ f.q
    have shape : f.core bit = f.early ++ tail := by simp [Frame.core,tail,List.append_assoc]
    refine ⟨ab,L,tail.flatMap h ++ (k.flatMap h ++ post),?_,fresh x a (.inl rfl) ax,fresh y b (.inr rfl) by'⟩
    rw [eqCore,shape]
    simp [L,Frame.early,hp,hq,List.flatMap_append,List.flatMap_cons,ax,by',List.append_assoc,early]
  cases bit <;>
    simp only [side,Frame.core,Frame.pair,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true,hp,hq,List.append_nil] <;>
    rw [commute]

theorem plain_factor {r : Nat} {T u : W} (g : Good (plain r) T u) : Factor u T := by
  obtain ⟨v,walk,fac⟩ := g
  have e : T=v := by induction walk with
                      | refl => rfl
                      | snoc _ impossible _ => exact False.elim impossible
  exact e ▸ fac

/-- Universal equality in the actual Rees factor monoid of each structural
template. Zero evaluations, either live orientation and arbitrary good
representatives are handled through the quotient evaluation. -/
theorem structural_eval {r T allow} (cap : P455Closure.Cap r T) (cmp : Compressed r T)
    (stest : Structural T r allow) (f : Frame Nat) (l k : W) (x y : Nat)
    (hp : f.p=[x]) (hq : f.q=[y]) (valid : f.Valid r allow (fun _ _ => False))
    (val : Nat → Q (plain r) T) :
    eval (plain r) cap val (side f l k false) = eval (plain r) cap val (side f l k true) := by
  classical
  apply Classical.byContradiction
  intro d
  let R := plain r
  have live : ∃ b : Bool, eval R cap val (side f l k b) ≠ zero R T := by
    by_cases nz : eval R cap val (side f l k false) ≠ zero R T
    · exact ⟨false,nz⟩
    · exact ⟨true,fun eq => d ((Classical.not_not.mp nz).trans eq.symm)⟩
  obtain ⟨b,nz⟩ := live
  let u := side f l k b
  have existsRep (a : Nat) (ha : a ∈ u) :=
    nonzero_representative R (val a) (live_inputs R cap val _ nz a ha)
  let h (a : Nat) := if yes : a ∈ u then (existsRep a yes).choose else []
  have rep (a) (mem : a ∈ u) : ofWord R T (h a) = val a := by
    simpa only [h,dif_pos mem] using (existsRep a mem).choose_spec.2
  have original := eval_rep R cap val u h rep
  have separated := structural_factor cap cmp stest f l k b x y hp hq valid h
    (plain_factor ((nonzero_iff R).mp (original ▸ nz)))
  have other := eval_rep R cap val (side f l k (!b)) h
    (fun a ha => rep a ((same_letters f l k b a).mpr ha))
  have done := original.trans ((congrArg (ofWord R T) separated).trans other.symm)
  cases b
  · exact d done
  · exact d done.symm

end P455Structural

end

/- Begin Problem455PaddedPorts (from finite-semigroup-identity-bases). -/
section



namespace P455PaddedPorts
open P455RectangleRank Problem455.Slots
abbrev W := List Nat

inductive Block where
  | single (i : Nat)
  | pair (i j : Nat)
  deriving DecidableEq

def cells : Block → W
  | .single i => [i]
  | .pair i j => [i,j]

def phase (bs : List Block) := bs.flatMap fun b => cells b ++ cells b
def roles (i : Nat) := [owner i,mate i]
def letters (bs : List Block) := (phase bs).flatMap roles

theorem singleton_head {i j u : Nat} {p : W} (ne : i≠j)
    (eq : u :: u :: p = [i,j,i,j]) : False := by
  obtain ⟨rfl,e⟩ := List.cons.inj eq
  exact ne (List.cons.inj e).1

theorem only_pair (bs : List Block) (i j : Nat) (ne : i≠j)
    (obs : select [i,j] (phase bs)=[i,j,i,j]) : Block.pair i j ∈ bs := by
  induction bs with
  | nil => simp [phase,select] at obs
  | cons b bs ih =>
    change select [i,j] ((cells b ++ cells b) ++ phase bs) = _ at obs
    rw [select_append,select_append] at obs
    cases b with
    | single u =>
      by_cases hu : u=i ∨ u=j
      · have su : select [i,j] [u]=[u] := by simp [select,hu]
        simp only [cells,su,List.cons_append,List.nil_append] at obs
        exact (singleton_head ne obs).elim
      · have su : select [i,j] [u]=[] := by simp [select,hu]
        simp only [cells,su,List.nil_append] at obs
        exact List.mem_cons_of_mem _ (ih obs)
    | pair u v =>
      by_cases hu : u=i ∨ u=j <;> by_cases hv : v=i ∨ v=j
      · have sv : select [i,j] [u,v]=[u,v] := by simp [select,hu,hv]
        simp only [cells,sv,List.cons_append,List.nil_append,List.cons.injEq] at obs
        obtain ⟨rfl,rfl,_⟩ := obs
        exact List.mem_cons_self
      · have sv : select [i,j] [u,v]=[u] := by simp [select,hu,hv]
        simp only [cells,sv,List.cons_append,List.nil_append] at obs
        exact (singleton_head ne obs).elim
      · have sv : select [i,j] [u,v]=[v] := by simp [select,hu,hv]
        simp only [cells,sv,List.cons_append,List.nil_append] at obs
        exact (singleton_head ne obs).elim
      · have sv : select [i,j] [u,v]=[] := by simp [select,hu,hv]
        simp only [cells,sv,List.nil_append] at obs
        exact List.mem_cons_of_mem _ (ih obs)

theorem phase_mem (bs : List Block) (x : Nat) : x∈phase bs ↔ x∈bs.flatMap cells := by
  simp [phase,List.mem_flatMap]

theorem pair_present {bs : List Block} (nd : (bs.flatMap cells).Nodup)
    (i j : Nat) (present : Block.pair i j ∈ bs) : select [i,j] (phase bs)=[i,j,i,j] := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem present
  subst bs
  change ((_ ++ (.pair i j :: post)).flatMap cells).Nodup at nd
  simp only [List.flatMap_append,List.flatMap_cons,cells,List.cons_append,List.nil_append] at nd
  have parts := List.pairwise_append.mp nd
  have hits (x : Nat) (m : x∈pre.flatMap cells) : x∉[i,j] := by
    intro e
    have no := parts.2.2 x m x (by simpa using List.mem_append_left (post.flatMap cells) e : x∈i::j::post.flatMap cells)
    exact no rfl
  have ends (x : Nat) (m : x∈post.flatMap cells) : x∉[i,j] := by
    have hi := (List.nodup_cons.mp parts.2.1).1
    have hj := (List.nodup_cons.mp (List.nodup_cons.mp parts.2.1).2).1
    intro e
    rcases (show x=i ∨ x=j by simpa using e) with rfl|rfl
    · exact hi (List.mem_cons_of_mem _ m)
    · exact hj m
  have s1 := select_nil [i,j] (phase pre) (fun x m => hits x ((phase_mem ..).mp m))
  have s2 := select_nil [i,j] (phase post) (fun x m => ends x ((phase_mem ..).mp m))
  change select [i,j] ((pre ++ .pair i j :: post).flatMap _) = _
  rw [List.flatMap_append,List.flatMap_cons,select_append]
  change select [i,j] (phase pre) ++ select [i,j] (([i,j] ++ [i,j]) ++ phase post)=_
  rw [s1,select_append,s2]
  simp [select]

theorem phase_exact {bs : List Block} (nd : (bs.flatMap cells).Nodup)
    (i j : Nat) (ne : i≠j) :
    select [i,j] (phase bs)=[i,j,i,j] ↔ Block.pair i j∈bs :=
  ⟨only_pair bs i j ne,pair_present nd i j⟩

theorem roles_inj {s t : W} (eq : s.flatMap roles=t.flatMap roles) : s=t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [roles]
  | cons i s ih =>
    cases t with
    | nil => simp [roles] at eq
    | cons j t =>
      simp only [List.flatMap_cons,roles,List.cons_append,List.nil_append,List.cons.injEq] at eq
      have e : i=j := by have := eq.1; unfold owner at this; omega
      rw [e,ih eq.2.2]

theorem role_selection (s : W) (i j : Nat) :
    select (roles i ++ roles j) (s.flatMap roles) = (select [i,j] s).flatMap roles := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases h : a=i ∨ a=j
    · have kept : select (roles i ++ roles j) (roles a)=roles a := by
        rcases h with rfl|rfl <;> simp [roles,select]
      have er : select [i,j] (a::s)=a::select [i,j] s := by simp [select,h]
      simp only [List.flatMap_cons,select_append,kept,ih,er]
    · have hf : a≠i ∧ a≠j := by simpa using h
      have non : ∀ b∈roles a, b∉roles i ++ roles j := by
        intro b m n
        simp only [roles,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m n
        unfold owner mate at m n
        omega
      have erased := select_nil _ _ non
      have er : select [i,j] (a::s)=select [i,j] s := by simp [select,h]
      simp only [List.flatMap_cons,select_append,erased,ih,er,List.nil_append]

/-- In the literal eight-occurrence projection on the four actual roles,
the oriented interleaving exists exactly for an intended matching edge.
This is independent of block order and permits unmatched boundary cells. -/
theorem literal_phase_exact {bs : List Block} (nd : (bs.flatMap cells).Nodup)
    (i j : Nat) (ne : i≠j) :
    select (roles i ++ roles j) (letters bs) =
      [owner i,mate i,owner j,mate j,owner i,mate i,owner j,mate j] ↔
      Block.pair i j∈bs := by
  unfold letters
  rw [role_selection,← phase_exact nd i j ne]
  change _ = [i,j,i,j].flatMap roles ↔ _
  exact ⟨roles_inj,congrArg (List.flatMap roles)⟩

end P455PaddedPorts

end

/- Begin Problem455EffectiveMachinePrefix (from finite-semigroup-identity-bases). -/
section

/- Compile a finite straight-line initialization script into ordinary finite
control, preserving halting from arbitrary tapes and positions. -/
namespace P455EffectivePrefix
open P455EffectiveMachine P455MachineLocal P455MachineTable P455MachineCleanup

inductive Cmd (g : Nat) | right | left | putRight (v : Fin g)

structure Env (g : Nat) where
  tape : Nat → Fin g
  pos : Nat

def Env.start (env : Env g) (M : Ordinary g q) : Config g q := ⟨env.tape,env.pos,M.start⟩

def write (mark : Fin g) (cmd : Cmd g) (a : Fin g) :=
  match cmd with
  | .putRight v => if a=mark ∨ v=mark then a else v
  | _ => a

def motion (mark : Fin g) (cmd : Cmd g) (a : Fin g) : Direction :=
  match cmd with
  | .left => if a=mark then .stay else .left
  | _ => .right

def effect (mark : Fin g) (cmd : Cmd g) (env : Env g) : Env g :=
  let a := env.tape env.pos
  ⟨writeAt env.tape env.pos (write mark cmd a),dest (motion mark cmd a) env.pos⟩

theorem write_marker (mark : Fin g) (cmd : Cmd g) (a) :
    write mark cmd a=mark ↔ a=mark := by
  cases cmd <;> simp [write]
  split <;> simp_all

theorem safe_motion (mark : Fin g) (cmd : Cmd g) : motion mark cmd mark ≠ .left := by
  cases cmd <;> simp [motion]

def old (s : Fin q) : Fin (q+1) := ⟨s.val,by have := s.isLt; omega⟩
def head (q) : Fin (q+1) := ⟨q,by omega⟩
def liftIns (i : Ins (Fin g) (Fin q)) : Ins (Fin g) (Fin (q+1)) := ⟨old i.state,i.symbol,i.dir⟩

def push (M : Ordinary g q) (cmd : Cmd g) : Ordinary g (q+1) where
  marker := M.marker
  blank := M.blank
  blank_ne := M.blank_ne
  start := head q
  delta s a := if h : s.val<q then (M.delta ⟨s.val,h⟩ a).map liftIns
    else some ⟨old M.start,write M.marker cmd a,motion M.marker cmd a⟩
  keeps := by
    intro s a i eq
    split at eq
    next h =>
      cases e : M.delta ⟨s.val,h⟩ a with
      | none => simp [e] at eq
      | some j => rw [e] at eq; change some (liftIns j) = some i at eq; obtain rfl := Option.some.inj eq; exact M.keeps _ _ _ e
    next =>
      simp only [Option.some.injEq] at eq
      subst i; exact write_marker .. 
  leftSafe := by
    intro s i eq
    split at eq
    next h =>
      cases e : M.delta ⟨s.val,h⟩ M.marker with
      | none => simp [e] at eq
      | some j => rw [e] at eq; change some (liftIns j) = some i at eq; obtain rfl := Option.some.inj eq; exact M.leftSafe _ _ e
    next =>
      simp only [Option.some.injEq] at eq
      subst i; exact safe_motion M.marker cmd

def liftConfig (c : Config g q) : Config g (q+1) := ⟨c.tape,c.pos,old c.state⟩

theorem old_ins (M : Ordinary g q) (cmd) (s a) :
    (push M cmd).delta (old s) a=(M.delta s a).map liftIns := by
  simp [push,old,s.isLt]

theorem head_ins (M : Ordinary g q) (cmd) (a) :
    (push M cmd).delta (head q) a=some ⟨old M.start,write M.marker cmd a,motion M.marker cmd a⟩ := by
  simp [push,head]

theorem once_old (M : Ordinary g q) (cmd) (c : Config g q) :
    once (push M cmd) (liftConfig c)=liftConfig (once M c) := by
  cases c with
  | mk tape pos s =>
    cases h : M.delta s (tape pos) <;> simp [once,instruction,liftConfig,old_ins,h,liftIns]

theorem after_one (M : Ordinary g q) (cmd) (e : Env g) (t) :
    follow (push M cmd) (e.start (push M cmd)) (t+1)=
      liftConfig (follow M ((effect M.marker cmd e).start M) t) := by
  induction t with
  | zero =>
    change once (push M cmd) ⟨e.tape,e.pos,head q⟩=_
    simp [once,instruction,head_ins,follow,liftConfig,effect,Env.start]
  | succ t ih => rw [follow,ih,once_old,follow]

theorem push_iff (M : Ordinary g q) (cmd) (e : Env g) :
    HALT (push M cmd) (e.start (push M cmd)) ↔ HALT M ((effect M.marker cmd e).start M) := by
  constructor
  · rintro ⟨t,fin⟩
    cases t with
    | zero =>
      change (push M cmd).delta (head q) (e.tape e.pos)=none at fin
      simp [head_ins] at fin
    | succ t =>
      refine ⟨t,?_⟩
      rw [after_one] at fin
      simp only [instruction,liftConfig,old_ins,Option.map_eq_none_iff] at fin
      exact fin
  · rintro ⟨t,fin⟩
    refine ⟨t+1,?_⟩
    rw [after_one]
    simpa only [instruction,liftConfig,old_ins,Option.map_eq_none_iff] using fin

def install (M : Ordinary g q) : List (Cmd g) → (s : Nat) × Ordinary g s
  | [] => ⟨q,M⟩
  | c::cs => let N := install M cs; ⟨N.1+1,push N.2 c⟩

theorem installed_marker (M : Ordinary g q) (cs) : (install M cs).2.marker=M.marker := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

theorem installed_blank (M : Ordinary g q) (cs) : (install M cs).2.blank=M.blank := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

def perform (mark : Fin g) (cs : List (Cmd g)) (e : Env g) := cs.foldl (fun z c => effect mark c z) e

theorem install_iff (M : Ordinary g q) (cs) (e : Env g) :
    HALT (install M cs).2 (e.start (install M cs).2) ↔ HALT M ((perform M.marker cs e).start M) := by
  induction cs generalizing e with
  | nil => rfl
  | cons c cs ih =>
    exact (push_iff (install M cs).2 c e).trans (by rw [installed_marker]; exact ih _)

end P455EffectivePrefix

end

/- Begin Problem455EffectiveMachineChain (from finite-semigroup-identity-bases). -/
section

/- An executable finite-control composition of a tape transducer and a
decision machine. The transition at the writer's terminal configuration
changes control to the reader and leaves the entire tape unchanged. -/
namespace P455EffectiveChain
open P455EffectiveMachine P455MachineLocal P455MachineCleanup P455MachineTable

def left (r) (s : Fin q) : Fin (q+r) := ⟨s.val,by have := s.isLt; omega⟩
def right (q) (s : Fin r) : Fin (q+r) := ⟨q+s.val,by have := s.isLt; omega⟩

def insMap (f : Fin q → Fin r) (i : Ins (Fin g) (Fin q)) : Ins (Fin g) (Fin r) := ⟨f i.state,i.symbol,i.dir⟩
def rename (f : Fin q → Fin r) (c : Config g q) : Config g r := ⟨c.tape,c.pos,f c.state⟩

def seqDelta (W : Ordinary g q) (D : Ordinary g r) (s : Fin (q+r)) (a : Fin g) :
    Option (Ins (Fin g) (Fin (q+r))) :=
  if h : s.val<q then
    match W.delta ⟨s.val,h⟩ a with
    | some i => some (insMap (left r) i)
    | none => some ⟨right q D.start,a,.stay⟩
  else (D.delta ⟨s.val-q,by have := s.isLt; omega⟩ a).map (insMap (right q))

theorem left_delta (W : Ordinary g q) (D : Ordinary g r) (s a) :
    seqDelta W D (left r s) a = match W.delta s a with
    | some i => some (insMap (left r) i)
    | none => some ⟨right q D.start,a,.stay⟩ := by simp [seqDelta,left,s.isLt]

theorem right_delta (W : Ordinary g q) (D : Ordinary g r) (s a) :
    seqDelta W D (right q s) a=(D.delta s a).map (insMap (right q)) := by
  have h : ¬ q+s.val<q := by omega
  simp [seqDelta,right,h,Nat.add_sub_cancel_left]

def chain (W : Ordinary g q) (D : Ordinary g r) (mark : W.marker=D.marker) : Ordinary g (q+r) where
  marker := W.marker
  blank := W.blank
  blank_ne := W.blank_ne
  start := left r W.start
  delta := seqDelta W D
  keeps := by
    intro s a i eq
    by_cases h : s.val<q
    · let j : Fin q := ⟨s.val,h⟩
      have e : s=left r j := rfl
      rw [e,left_delta] at eq
      cases d : W.delta j a with
      | none => rw [d] at eq; obtain rfl := Option.some.inj eq; rfl
      | some z => rw [d] at eq; obtain rfl := Option.some.inj eq; exact W.keeps _ _ _ d
    · let j : Fin r := ⟨s.val-q,by have := s.isLt; omega⟩
      have e : s=right q j := Fin.ext (by dsimp [j,right]; omega)
      rw [e,right_delta] at eq
      cases d : D.delta j a with
      | none => simp [d] at eq
      | some z =>
        rw [d] at eq; obtain rfl := Option.some.inj eq
        exact mark ▸ D.keeps _ _ _ d
  leftSafe := by
    intro s i eq
    by_cases h : s.val<q
    · let j : Fin q := ⟨s.val,h⟩
      have e : s=left r j := rfl
      rw [e,left_delta] at eq
      cases d : W.delta j W.marker with
      | none => rw [d] at eq; obtain rfl := Option.some.inj eq; exact Direction.noConfusion
      | some z => rw [d] at eq; obtain rfl := Option.some.inj eq; exact W.leftSafe _ _ d
    · let j : Fin r := ⟨s.val-q,by have := s.isLt; omega⟩
      have e : s=right q j := Fin.ext (by dsimp [j,right]; omega)
      rw [e,right_delta,mark] at eq
      cases d : D.delta j D.marker with
      | none => simp [d] at eq
      | some z => rw [d] at eq; obtain rfl := Option.some.inj eq; exact D.leftSafe _ _ d

def liftAlphabet (W : Ordinary g q) (D : Ordinary g r) (mark) (A : Alphabet W) : Alphabet (chain W D mark) :=
  ⟨A.bit,A.away,A.ink,A.distinct⟩

def out (q) (ans : Fin r→Bool) (s : Fin (q+r)) : Bool :=
  if h : s.val<q then false else ans ⟨s.val-q,by have := s.isLt; omega⟩

theorem out_right (q) (ans : Fin r→Bool) (s) : out q ans (right q s)=ans s := by
  have h : ¬ q+s.val<q := by omega
  simp [out,right,h,Nat.add_sub_cancel_left]

theorem left_step (W : Ordinary g q) (D : Ordinary g r) (mark) (c : Config g q)
    (live : instruction W c≠none) :
    once (chain W D mark) (rename (left r) c)=rename (left r) (once W c) := by
  cases c with
  | mk tape pos s =>
    cases e : W.delta s (tape pos) with
    | none => exact False.elim (live e)
    | some i => simp [once,instruction,chain,rename,left_delta,e,insMap]

theorem shift_control (W : Ordinary g q) (D : Ordinary g r) (mark) (c : Config g q)
    (halt : instruction W c=none) :
    once (chain W D mark) (rename (left r) c)=rename (right q) ⟨c.tape,c.pos,D.start⟩ := by
  change W.delta c.state (c.tape c.pos)=none at halt
  simp [once,instruction,chain,rename,left_delta,halt,write_same,dest]

theorem right_step (W : Ordinary g q) (D : Ordinary g r) (mark) (c : Config g r) :
    once (chain W D mark) (rename (right q) c)=rename (right q) (once D c) := by
  cases c with
  | mk tape pos s => cases e : D.delta s (tape pos) <;> simp [once,instruction,chain,rename,right_delta,e,insMap]

theorem follows_left (W : Ordinary g q) (D : Ordinary g r) (mark) (c : Config g q) (t)
    (before : ∀ j, j<t → instruction W (follow W c j)≠none) :
    follow (chain W D mark) (rename (left r) c) t=rename (left r) (follow W c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [follow,ih (fun j h => before j (by omega)),left_step _ _ _ _ (before t (by omega)),follow]

theorem follows_right (W : Ordinary g q) (D : Ordinary g r) (mark) (c : Config g r) (t) :
    follow (chain W D mark) (rename (right q) c) t=rename (right q) (follow D c t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [follow,ih,right_step]

theorem follow_add (M : Ordinary g q) (c : Config g q) (t k) :
    follow M c (t+k)=follow M (follow M c t) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (once M) ih

theorem earliest (P : Nat→Prop) (t : Nat) (hit : P t) : ∃ j, P j ∧ ∀ i, i<j → ¬P i := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : ∃ j, j<t ∧ P j
    · obtain ⟨j,lt,yes⟩ := h; exact ih j lt yes
    · exact ⟨t,hit,fun i lt yes => h ⟨i,lt,yes⟩⟩

def Delivers (W : Ordinary g q) (A : Alphabet W) (x : List Bool) (D : Ordinary g r)
    (B : Alphabet D) (y : List Bool) : Prop :=
  ∃ t, let c := follow W (inputConfig W A x) t
       instruction W c=none ∧ c.pos=0 ∧ c.tape=inputTape D B y

def Answers (D : Ordinary g q) (B : Alphabet D) (ans : Fin q → Bool) (y : List Bool) (v : Bool) : Prop :=
  ∃ t, let c := follow D (inputConfig D B y) t
       instruction D c=none ∧ ans c.state=v

theorem answers_chain (W : Ordinary g q) (D : Ordinary g r) (mark : W.marker=D.marker)
    (A : Alphabet W) (B : Alphabet D) (ans : Fin r→Bool) {x y v}
    (produces : Delivers W A x D B y) (reads : Answers D B ans y v) :
    Answers (chain W D mark) (liftAlphabet W D mark A) (out q ans) x v := by
  obtain ⟨t,atT,pos,tape⟩ := produces
  obtain ⟨k,stopped,verdict⟩ := reads
  let c := inputConfig W A x
  let C := chain W D mark
  obtain ⟨j,atJ,before⟩ := earliest (fun i => instruction W (follow W c i)=none) t atT
  have eq : follow W c j=follow W c t := unique_halt W c atJ atT
  have env : (⟨(follow W c j).tape,(follow W c j).pos,D.start⟩ : Config g r)=inputConfig D B y := by
    rw [eq]; change (⟨(follow W (inputConfig W A x) t).tape,(follow W (inputConfig W A x) t).pos,D.start⟩ : Config g r)=_
    rw [pos,tape]; rfl
  let ini := inputConfig C (liftAlphabet W D mark A) x
  have ini_eq : ini=rename (left r) c := rfl
  have start : follow C ini (j+1)=rename (right q) (inputConfig D B y) := by
    rw [ini_eq,follow,follows_left _ _ _ _ _ before,shift_control _ _ _ _ atJ,env]
  have final : follow C ini (j+1+k)=rename (right q) (follow D (inputConfig D B y) k) := by
    rw [follow_add,start,follows_right]
  refine ⟨j+1+k,?_⟩
  change instruction C (follow C ini (j+1+k))=none ∧ out q ans (follow C ini (j+1+k)).state=v
  rw [final]
  constructor
  · simpa only [instruction,C,chain,rename,right_delta,Option.map_eq_none_iff] using stopped
  · exact (out_right ..).trans verdict

end P455EffectiveChain

end

/- Begin Problem455MarkedPath (from finite-semigroup-identity-bases). -/
section




namespace P455MarkedPath
open P455Witness P455Paths P455ContactLift P455SourceFamilies P455SourceTheorem
open P455CrossedSupport P455OriginalWalk P455Compression

noncomputable def ruleWord (r : Nat) (allow : Tag → Prop) (mark : Marking) (u : W) (x y : Nat) :=
  small u (retained r allow mark u x y)

/-- A source statement independent of any arbitrary donor map or proposed
    walk in the source. All ordered comparisons and all witness labels in its
    query are the result of the three concrete tester proofs. -/
theorem crossed_gadget {r allow mark T} (capT : P455Quotient.Cap r T)
    (u : W) (capU : P455Closure.Cap r u) (x y : Nat) (flip : ClosedFlip r allow u x y)
    (uniform : UniformSlots r allow mark u x y)
    (h : Nat → W) (val : Nat → P455Quotient.Q (rules r allow mark) T)
    (reps : ∀ a ∈ ruleWord r allow mark u x y, P455Quotient.ofWord (rules r allow mark) T (h a) = val a)
    (live : P455Quotient.eval (rules r allow mark) capT val (ruleWord r allow mark u x y) ≠
            P455Quotient.zero (rules r allow mark) T)
    (ts : Tiles) (c : Certificate) (valid : Holds r allow mark T (c.query r ts))
    (second mate : Bool) (cross : Crosses (markedRecord c second) h x y) :
    let names := retained r allow mark u x y
    let v := ruleWord r allow mark u x y
    let d := donor v h r
    let a := startLabel c second mate
    ∃ seed z l k, (seed = x ∨ seed = y) ∧ Supplies v h r seed a ∧
      P455Quotient.Variant (rules r allow mark) T z ∧ z = l ++ v.flatMap h ++ k ∧
      Holds r allow mark z (c.query r ts) ∧ SourceEvidence r allow ts v h seed c ∧
      (Compressed r u → Holds r allow (sourceMarks d c) u ((transferred d c).query r ts)) ∧
      ∀ p : List Step, p.length ≤ 6 → Walk r allow mark z a p →
        Walk r allow mark u seed (relabel d p) ∧ endpoint seed (relabel d p) = d (endpoint a p) ∧
        (relabel d p).length = p.length ∧ d (endpoint a p) ∈ names ∧
        Supplies v h r (d (endpoint a p)) (endpoint a p) ∧ Supplies u h r (d (endpoint a p)) (endpoint a p) := by
  let names := retained r allow mark u x y
  let v := ruleWord r allow mark u x y
  let e := expand u names
  have exp : P455Retained.Expansion v e (fun a => a ∈ names) := canonical u names
  have orig : v.flatMap e = u := recover u names
  obtain ⟨hr,cx,cy,_⟩ := flip_counts capU flip
  have pos : 0 < r := by omega
  have hx : x ∈ u := List.count_pos_iff.mp (cx.symm ▸ pos)
  have hy : y ∈ u := List.count_pos_iff.mp (cy.symm ▸ pos)
  obtain ⟨seed,side,img⟩ := choose_seed c second mate cross
  have guard := actual_guard pos capU hx hy side uniform
  have ks := (guard seed (near_self _ _)).1
  have count : u.count seed = r := side.elim (fun eq => eq.symm ▸ cx) (fun eq => eq.symm ▸ cy)
  have start : Supplies v h r seed (startLabel c second mate) := ⟨(counts_retained u names seed ks).trans count,img⟩
  have cap : P455Closure.Cap r (v.flatMap e) := orig.symm ▸ capU
  have guard' : OriginalGuard r allow mark (v.flatMap e) (fun a => a ∈ names) seed 6 := orig.symm ▸ guard
  obtain ⟨z,l,k,path,eq,vw,ev,cmp,walks⟩ :=
    arbitrary_reps_original_gadget capT val v h reps live ts c valid second mate seed hr start exp cap guard'
  rw [orig] at cmp walks
  exact ⟨seed,z,l,k,side,start,path,eq,vw,ev,cmp,walks⟩

end P455MarkedPath

end

/- Begin Problem455SupportBound (from finite-semigroup-identity-bases). -/
section



namespace P455SupportBound
open P455Witness P455Paths P455ContactGeometry P455CrossedSupport Problem455.Slots
open P455FirstRewrite (names mem_names names_distinct size_le)

noncomputable def occupants (u : W) (t i : Nat) : W := by
  classical
  exact (names u).filter (fun a => decide (occupies u t i a))

theorem mem_occupants {u : W} {t i a : Nat} : a ∈ occupants u t i ↔ occupies u t i a := by
  classical
  simp only [occupants,List.mem_filter,mem_names,decide_eq_true_eq,and_iff_right_iff_imp]
  rintro ⟨j,seen⟩
  exact stamped_mem_label _ _ (a,j) (seen.subset (by simp))

def Capacity (r : Nat) (allow : Tag → Prop) (mark : Marking) (u : W) (x y K : Nat) :=
  ∀ t, InBall r allow mark u x y t → ∀ i, slotStart i → (occupants u t i).length ≤ K

def starts : W := [0,1,3,5,7,9,11]
theorem in_starts (i : Nat) : i ∈ starts ↔ slotStart i := by simp [starts,slotStart]

theorem flat_bound (u : W) (F : Nat → W) (K : Nat) (b : ∀ t ∈ u, (F t).length ≤ K) :
    (u.flatMap F).length ≤ u.length*K := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have v := ih (fun t ht => b t (List.mem_cons_of_mem _ ht))
    have h := b a List.mem_cons_self
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

/-- Includes all seven literal slots of a reached vertex. It may overcount
    non-neighbors. Outside the radius-six ball there is no outgoing list. -/
noncomputable def next (r : Nat) (allow : Tag → Prop) (mark : Marking) (u : W) (x y t : Nat) : W := by
  classical
  exact if InBall r allow mark u x y t then starts.flatMap (occupants u t) else []

theorem next_bound {r allow mark u x y K} (cap : Capacity r allow mark u x y K)
    (t : Nat) : (next r allow mark u x y t).length ≤ 7*K := by
  classical
  by_cases ball : InBall r allow mark u x y t
  · rw [next,if_pos ball]
    exact flat_bound starts (occupants u t) K (fun i hi => cap t ball i ((in_starts i).mp hi))
  · simp [next,ball]

theorem next_slot {r allow mark u x y t i a} (ball : InBall r allow mark u x y t)
    (slot : slotStart i) (o : occupies u t i a) : a ∈ next r allow mark u x y t := by
  classical
  rw [next,if_pos ball]
  exact List.mem_flatMap.mpr ⟨i,(in_starts i).mpr slot,mem_occupants.mpr o⟩

/-- 1 + D + ... + D^j. -/
def geometric (D : Nat) : Nat → Nat | 0 => 1 | j+1 => 1+D*geometric D j

def explore (F : Nat → W) : Nat → Nat → W
  | 0, t => [t]
  | j+1, t => t :: (F t).flatMap (explore F j)

theorem seed_mem (F : Nat → W) (j t : Nat) : t ∈ explore F j t := by
  cases j <;> exact List.mem_cons_self

theorem explore_bound (F : Nat → W) (D : Nat) (bound : ∀ t, (F t).length ≤ D) (j t : Nat) :
    (explore F j t).length ≤ geometric D j := by
  induction j generalizing t with
  | zero => simp [geometric,explore]
  | succ j ih =>
    have s := flat_bound (F t) (explore F j) (geometric D j) (fun a _ => ih a)
    have b := Nat.mul_le_mul_right (geometric D j) (bound t)
    simp only [geometric,explore,List.length_cons]; omega

theorem walked {r allow mark u x y} (source t : Nat) (seed : source=x ∨ source=y)
    (n j : Nat) (budget : n+j ≤ 6) (pre : Near r allow mark u source t n)
    (p : List Step) (walk : Walk r allow mark u t p) (len : p.length ≤ j) :
    endpoint t p ∈ explore (next r allow mark u x y) j t := by
  induction p generalizing t n j with
  | nil => exact seed_mem _ _ _
  | cons e p ih =>
    obtain ⟨a,c⟩ := e
    cases j with
    | zero => simp at len
    | succ j =>
      have ball : InBall r allow mark u x y t :=
        seed.elim (fun eq => .inl (eq ▸ near_mono pre (by omega))) (fun eq => .inr (eq ▸ near_mono pre (by omega)))
      obtain ⟨i,slot,occ⟩ := contact_slot walk.1
      have into := next_slot ball slot occ
      have more := near_trans pre (near_one c walk.1)
      have cont := ih a (n+1) j (by omega) more walk.2 (by simp_all)
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,into,cont⟩)

theorem retained_bound {r allow mark u x y K} (cap : Capacity r allow mark u x y K) :
    (names (retained r allow mark u x y)).length ≤
      2*(1+7*K)*geometric (7*K) 6 := by
  let F := next r allow mark u x y
  let D := 7*K
  let ball := explore F 6 x ++ explore F 6 y
  let covered := ball ++ ball.flatMap F
  have all (b) (hb : InBall r allow mark u x y b) : b ∈ ball := by
    have mem (s) (origin : s=x ∨ s=y) (near : Near r allow mark u s b 6) : b ∈ explore F 6 s := by
      obtain ⟨p,wp,eq,len⟩ := near
      exact eq ▸ walked s s origin 0 6 (by decide) (near_self s 0) p wp len
    exact List.mem_append.mpr (hb.imp (mem x (.inl rfl)) (mem y (.inr rfl)))
  have included (a) (ha : a ∈ names (retained r allow mark u x y)) : a ∈ covered := by
    obtain ⟨_,needs⟩ := mem_retained.mp ((mem_names _ _).mp ha)
    unfold covered
    apply List.mem_append.mpr
    rcases needs with b | ⟨t,i,reach,slot,occ⟩
    · exact .inl (all a b)
    · exact .inr (List.mem_flatMap.mpr ⟨t,all t reach,next_slot reach slot occ⟩)
  have fb (a) : (F a).length ≤ D := next_bound cap a
  have count := size_le (names_distinct _) included
  have size : ball.length ≤ 2*geometric D 6 := by
    have bx := explore_bound F D fb 6 x
    have by' := explore_bound F D fb 6 y
    dsimp only [ball]; rw [List.length_append]; omega
  have more := flat_bound ball F D (fun t _ => fb t)
  have gross : covered.length ≤ ball.length*(1+D) := by
    dsimp only [covered]; rw [List.length_append,Nat.mul_add,Nat.mul_one]; omega
  have lim := Nat.mul_le_mul_right (1+D) size
  have fin := Nat.le_trans count (Nat.le_trans gross lim)
  simpa only [D,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using fin

theorem retained_bound_four {r allow mark u x y} (cap : Capacity r allow mark u x y 4) :
    (names (retained r allow mark u x y)).length ≤ 2*(1+28)*geometric 28 6 := retained_bound cap


/-- The owner cannot itself be a literal occupant between two consecutive
    indexed copies, whether or not the containing word is capped. -/
theorem owner_absent (u : W) (t i : Nat) : ¬ occupies u t i t := by
  intro occ
  obtain ⟨j,hj⟩ := occ
  have mem : (t,i+1) ∈ events u := hj.mem (by simp)
  have b := (P455SlotOrigin.event_bounds (fun _ => 0) u t (i+1) mem).2
  obtain ⟨l,mid,k,cut,index,fresh⟩ := P455SlotOrigin.slot_cut u t i (by omega)
  have occ' : occupies u t i t := ⟨j,hj⟩
  rw [cut,←index] at occ'
  exact fresh ((P455SlotOrigin.occupies_at_cut l mid k t t fresh).mp occ')

/-- An overfull genuine protected slot supplies five distinct saturated
    occupants and their literal terminal witness in a compressed source. -/
theorem overflow_of_more {r allow mark u x y t i}
    (uniform : UniformSlots r allow mark u x y) (cmp : P455SourceFamilies.Compressed r u)
    (ball : InBall r allow mark u x y t) (slot : slotStart i)
    (over : 4 < (occupants u t i).length) :
    ∃ xs, Holds r allow mark u (terminalSlot r t i (.overflow xs)) := by
  classical
  let xs := (occupants u t i).take 5
  have inside (a) (ha : a ∈ xs) : occupies u t i a :=
    mem_occupants.mp ((List.take_sublist _ _).subset ha)
  have nodup : xs.Nodup :=
    (names_distinct u).sublist (List.Sublist.trans (List.take_sublist _ _) List.filter_sublist)
  have uniq : (t::xs).Nodup := List.nodup_cons.mpr ⟨fun h => owner_absent u t i (inside t h),nodup⟩
  refine ⟨xs,List.length_take_of_le (by omega),
    (P455TerminalTransfer.block_separation _).mpr
      (uniq.imp (fun ne => P455SourceFamilies.compressed_separates cmp ne)),?_,True.intro⟩
  apply (allQ_iff _).mpr
  intro q mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  have occ := inside a ha
  exact ⟨uniform t ball i slot a occ,slot,occ⟩

theorem capacity_of_no_overflow {r allow mark u x y}
    (uniform : UniformSlots r allow mark u x y) (cmp : P455SourceFamilies.Compressed r u)
    (none : ∀ t, InBall r allow mark u x y t → ∀ i, slotStart i →
      ∀ xs, ¬ Holds r allow mark u (terminalSlot r t i (.overflow xs))) :
    Capacity r allow mark u x y 4 := by
  intro t ball i slot
  exact Nat.le_of_not_lt (fun h => by
    obtain ⟨xs,w⟩ := overflow_of_more uniform cmp ball slot h
    exact none t ball i slot xs w)


/-- Uniform one-step rank under the actual source geometric guard and validity
    of the canonical smaller identity. Bound depends only on the fixed r. -/
theorem bounded_step_of_capacity {A : Type} (M : P455FirstRewrite.Model A)
    {r allow mark} (f : P455Closure.Frame Nat) (l k : W) {x y : Nat}
    (hp : f.p = [x]) (hq : f.q = [y]) (valid : f.Valid r allow (fun _ _ => False))
    (b : Bool) (cap : P455Closure.Cap r (P455Uncrossed.side f l k b))
    (capacity : Capacity r allow mark (P455Uncrossed.side f l k b) x y 4)
    (semantic :
      let keep := retained r allow mark (P455Uncrossed.side f l k b) x y
      M.Valid (P455Compression.small (P455Uncrossed.side f l k b) keep)
        (P455Compression.small (P455Uncrossed.side f l k (!b)) keep)) :
    let N := 2*(1+28)*geometric 28 6
    P455FirstRewrite.Step (fun u v => M.Valid u v ∧ P455FirstRewrite.rank u v ≤ N+r*N+1)
      (P455Uncrossed.side f l k b) (P455Uncrossed.side f l k (!b)) := by
  let u := P455Uncrossed.side f l k b
  let keep := retained r allow mark u x y
  have flip : ClosedFlip r allow u x y := ⟨f,b,l,k,hp,hq,valid,rfl⟩
  obtain ⟨hr,cx,cy,_⟩ := flip_counts cap flip
  have hx : x ∈ keep := mem_retained.mpr
    ⟨List.count_pos_iff.mp (cx.symm ▸ (by omega : 0 < r)),.inl (.inl (near_self x 6))⟩
  have hy : y ∈ keep := mem_retained.mpr
    ⟨List.count_pos_iff.mp (cy.symm ▸ (by omega : 0 < r)),.inl (.inr (near_self y 6))⟩
  have step := P455SmallRank.bounded_step M f l k keep hx hy hp hq valid b cap semantic
  have small : (names keep).length ≤ 2*(1+28)*geometric 28 6 := retained_bound_four capacity
  have scaled := Nat.mul_le_mul_left r small
  obtain ⟨U,V,L,R,h,hyp,nu,nv,ne,src,dst⟩ := step
  refine ⟨U,V,L,R,h,?_,nu,nv,ne,src,dst⟩
  rcases hyp with ⟨val,rnk⟩|⟨val,rnk⟩
  · exact .inl ⟨val,by omega⟩
  · exact .inr ⟨val,by omega⟩

end P455SupportBound

end

/- Begin Problem455StructuralProduct (from finite-semigroup-identity-bases). -/
section



namespace P455StructuralProduct
open P455Structural P455Witness P455Quotient P455Closure P455Uncrossed
open P455SourceFamilies P455FirstTesters P455FirstRewrite

def templates (r : Nat) := Problem455Finite.wordsUpTo (List.range 4) (4*r)
structure Index (r : Nat) (allow : Tag → Prop) where
  pos : Fin (templates r).length
  cap : P455Closure.Cap r ((templates r).get pos)
  cmp : Compressed r ((templates r).get pos)
  test : Structural ((templates r).get pos) r allow
def Index.T (i : Index r allow) := (templates r).get i.pos
abbrev Carrier (r : Nat) (allow : Tag → Prop) := (i : Index r allow) → Q (plain r) i.T

def product (r : Nat) (allow : Tag → Prop) : Model (Carrier r allow) where
  op := fun x y i => mul (plain r) i.cap (x i) (y i)
  unit := fun i => ofWord (plain r) i.T []
  assoc := fun x y z => funext (fun i => mul_assoc (plain r) i.cap (x i) (y i) (z i))
  oneL := fun x => funext (fun i => (unit_laws (plain r) i.cap (x i)).1)
  oneR := fun x => funext (fun i => (unit_laws (plain r) i.cap (x i)).2)

theorem coordinate (f : Nat → Carrier r allow) (w : List Nat) (i : Index r allow) :
    (product r allow).eval f w i = eval (plain r) i.cap (fun x => f x i) w := by
  induction w with
  | nil => rfl
  | cons x xs ih => exact congrArg (mul (plain r) i.cap (f x i)) ih

theorem identity {r allow} (f : Frame Nat) (l k : List Nat) (x y : Nat)
    (hp : f.p=[x]) (hq : f.q=[y]) (valid : f.Valid r allow (fun _ _ => False)) :
    (product r allow).Valid (side f l k false) (side f l k true) := by
  intro val
  funext i
  rw [coordinate,coordinate]
  exact structural_eval i.cap i.cmp i.test f l k x y hp hq valid _

/-- The actual shared canonical words of the positional gap construction
satisfy the structural subproduct identity for every retained-name list
containing the marked roles. -/
theorem small_identity {r allow} (f : Frame Nat) (l k names : List Nat) (x y : Nat)
    (hx : x ∈ names) (hy : y ∈ names) (hp : f.p=[x]) (hq : f.q=[y])
    (valid : f.Valid r allow (fun _ _ => False)) (bit : Bool)
    (cap : P455Closure.Cap r (side f l k bit)) :
    (product r allow).Valid (P455Compression.small (side f l k false) names)
      (P455Compression.small (side f l k true) names) := by
  obtain ⟨g,L,K,gp,gq,gv,eq,_⟩ :=
    P455CompressedFrame.canonical_pair f l k names hx hy hp hq valid bit cap
  rw [eq,eq]
  exact identity g L K x y gp gq gv

end P455StructuralProduct

end

/- Begin Problem455PaddedMatchings (from finite-semigroup-identity-bases). -/
section



namespace P455PaddedMatchings
open P455PaddedPorts P455PaddedTiles

def idAt (w y x : Nat) := w*y + (if odd y then w-1-x else x)

theorem offset_lt {w x : Nat} (y : Nat) (hx : x<w) :
    (if odd y then w-1-x else x)<w := by split <;> omega

theorem id_inj {w y x z q : Nat} (hx : x<w) (hq : q<w) (eq : idAt w y x=idAt w z q) :
    y=z ∧ x=q := by
  have wt : 0<w := by omega
  have div := congrArg (· / w) eq
  simp only [idAt,Nat.mul_add_div wt,Nat.div_eq_of_lt (offset_lt y hx),
    Nat.div_eq_of_lt (offset_lt z hq),Nat.add_zero] at div
  subst z
  simp only [idAt,Nat.add_left_cancel_iff] at eq
  split at eq <;> omega

theorem id_bound {w h y x : Nat} (hy : y<h) (hx : x<w) : idAt w y x < w*h := by
  have le := Nat.mul_le_mul_left w (show y+1≤h by omega)
  rw [Nat.mul_add,Nat.mul_one] at le
  have off := offset_lt y hx
  unfold idAt; omega

theorem id_covers {w h i : Nat} (lt : i<w*h) :
    ∃ y<h, ∃ x<w, idAt w y x=i := by
  have wpos : 0<w := by
    cases w with
    | zero => simp at lt
    | succ => omega
  let y := i/w
  let j := i%w
  have jo : j<w := Nat.mod_lt _ wpos
  have ex := Nat.mod_add_div i w
  have yl : y<h := by
    by_cases e : y<h
    · exact e
    · have mul := Nat.mul_le_mul_left w (show h≤y by omega)
      change w*h≤w*(i/w) at mul
      omega
  refine ⟨y,yl,if odd y then w-1-j else j,offset_lt y jo,?_⟩
  unfold idAt
  by_cases e : odd y=true
  · simp [e]
    have z : w-1-(w-1-j)=j := by omega
    rw [z]
    dsimp [y,j]; omega
  · simp [e]
    dsimp [y,j]; omega

def pairs (f : Nat → Nat) (start : Nat) : Nat → List Block
  | 0 => []
  | 1 => [.single (f start)]
  | n+2 => .pair (f start) (f (start+1)) :: pairs f (start+2) n

def line (skip : Bool) (f : Nat → Nat) (size : Nat) :=
  if skip then match size with
    | 0 => []
    | k+1 => .single (f 0) :: pairs f 1 k
  else pairs f 0 size

theorem pair_cells (f : Nat→Nat) (s n : Nat) :
    (pairs f s n).flatMap cells = (List.range' s n).map f := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n =>
        simp [pairs,cells,ih n (by omega) (s+2),List.range'_succ]

theorem line_cells (skip : Bool) (f : Nat→Nat) (n : Nat) :
    (line skip f n).flatMap cells=(List.range n).map f := by
  cases skip
  · simp [line,pair_cells,List.range_eq_range']
  · cases n with
    | zero => rfl
    | succ n => simp [line,cells,pair_cells,List.range_eq_range',List.range'_succ]

theorem pair_edge (f : Nat → Nat) (s n a b : Nat) :
    Block.pair a b ∈ pairs f s n ↔
      ∃ k, k+1<n ∧ k%2=0 ∧ a=f (s+k) ∧ b=f (s+k+1) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => simp [pairs]
    | succ n => cases n with
      | zero => simp [pairs]
      | succ n =>
        simp only [pairs,List.mem_cons,Block.pair.injEq]
        rw [ih n (by omega)]
        constructor
        · rintro (⟨ea,eb⟩|⟨k,lt,par,ea,eb⟩)
          · exact ⟨0,by omega,rfl,by simpa using ea,by simpa using eb⟩
          · exact ⟨k+2,by omega,by omega,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ea,
              by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using eb⟩
        · rintro ⟨k,lt,par,ea,eb⟩
          by_cases e : k=0
          · subst k; exact .inl ⟨by simpa using ea,by simpa using eb⟩
          · have kk : s+2+(k-2)=s+k := by omega
            exact .inr ⟨k-2,by omega,by omega,by simpa only [kk] using ea,by simpa only [kk] using eb⟩

theorem line_edge (skip : Bool) (f : Nat→Nat) (size a b : Nat) :
    Block.pair a b ∈ line skip f size ↔
      ∃ k, k+1<size ∧ odd k=skip ∧ a=f k ∧ b=f (k+1) := by
  cases skip
  · simp only [line,Bool.false_eq_true,if_false,pair_edge,Nat.zero_add]
    constructor
    · rintro ⟨k,lt,p,u,v⟩; exact ⟨k,lt,by simp [odd,p],u,v⟩
    · rintro ⟨k,lt,p,u,v⟩; exact ⟨k,lt,by simp [odd] at p; omega,u,v⟩
  · cases size with
    | zero => simp [line]
    | succ n =>
      simp only [line,if_true,List.mem_cons,Block.noConfusion,reduceCtorEq,false_or,pair_edge]
      constructor
      · rintro ⟨k,lt,p,u,v⟩
        refine ⟨k+1,by omega,?_,?_,?_⟩
        · simp [odd,show (k+1)%2=1 by omega]
        · simpa [Nat.add_comm] using u
        · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using v
      · rintro ⟨k,lt,p,u,v⟩; simp [odd] at p
        exact ⟨k-1,by omega,by omega,by simpa [show 1+(k-1)=k by omega] using u,
          by simpa [show 1+(k-1)=k by omega] using v⟩

def lines (m n : Nat) (skip : Bool) (f : Nat→Nat→Nat) :=
  (List.range m).flatMap fun z=>line skip (f z) n

theorem flatten_lines (m n : Nat) (skip : Bool) (f : Nat→Nat→Nat) :
    (lines m n skip f).flatMap cells=(List.range m).flatMap (fun z=>(List.range n).map (f z)) := by
  simp [lines,List.flatMap_assoc,line_cells]

theorem lines_unique (m n : Nat) (skip : Bool) (f : Nat→Nat→Nat)
    (inj : ∀ z<m, ∀ x<n, ∀ t<m, ∀ j<n, f z x=f t j → z=t ∧ x=j) :
    ((lines m n skip f).flatMap cells).Nodup := by
  rw [flatten_lines]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro z hz
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp_of_mem (fun hx hj ne eq => ne
      (inj z (List.mem_range.mp hz) _ (List.mem_range.mp hx) z (List.mem_range.mp hz) _ (List.mem_range.mp hj) eq).2)
  · apply List.nodup_range.imp_of_mem
    intro z t hz ht ne a ha b hb eq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    exact ne (inj z (List.mem_range.mp hz) x (List.mem_range.mp hx) t (List.mem_range.mp ht) j (List.mem_range.mp hj) eq).1

def horizontal (h w : Nat) (skip : Bool) := lines h w skip (idAt w)
def vertical (h w : Nat) (skip : Bool) := lines w h skip (fun x y=>idAt w y x)

theorem horizontal_unique (h w : Nat) (skip : Bool) :
    ((horizontal h w skip).flatMap cells).Nodup :=
  lines_unique _ _ _ _ (fun _ _ _ hx _ _ _ hj eq=>id_inj hx hj eq)

theorem vertical_unique (h w : Nat) (skip : Bool) :
    ((vertical h w skip).flatMap cells).Nodup :=
  lines_unique _ _ _ _ (fun _ hx _ _ _ hj _ _ eq=>And.symm (id_inj hx hj eq))

theorem horizontal_cells (h w i : Nat) (skip : Bool) :
    i∈(horizontal h w skip).flatMap cells ↔ i<w*h := by
  rw [horizontal,flatten_lines]
  constructor
  · intro m; obtain ⟨y,hy,mx⟩ := List.mem_flatMap.mp m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mx
    exact id_bound (List.mem_range.mp hy) (List.mem_range.mp hx)
  · intro lt; obtain ⟨y,hy,x,hx,eq⟩ := id_covers lt
    exact List.mem_flatMap.mpr ⟨y,List.mem_range.mpr hy,List.mem_map.mpr ⟨x,List.mem_range.mpr hx,eq⟩⟩

theorem vertical_cells (h w i : Nat) (skip : Bool) :
    i∈(vertical h w skip).flatMap cells ↔ i<w*h := by
  rw [vertical,flatten_lines]
  constructor
  · intro m; obtain ⟨x,hx,my⟩ := List.mem_flatMap.mp m
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp my
    exact id_bound (List.mem_range.mp hy) (List.mem_range.mp hx)
  · intro lt; obtain ⟨y,hy,x,hx,eq⟩ := id_covers lt
    exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,List.mem_map.mpr ⟨y,List.mem_range.mpr hy,eq⟩⟩

theorem horizontal_edge (h w a b : Nat) (skip : Bool) :
    Block.pair a b∈horizontal h w skip ↔
      ∃ y<h, ∃ x, x+1<w ∧ odd x=skip ∧ a=idAt w y x ∧ b=idAt w y (x+1) := by
  simp [horizontal,lines,List.mem_flatMap,line_edge]

theorem vertical_edge (h w a b : Nat) (skip : Bool) :
    Block.pair a b∈vertical h w skip ↔
      ∃ x<w, ∃ y, y+1<h ∧ odd y=skip ∧ a=idAt w y x ∧ b=idAt w (y+1) x := by
  simp [vertical,lines,List.mem_flatMap,line_edge]

def wrap (t : Nat) : List Block :=
  .pair (t-1) 0 :: ((List.range t).filter fun i=>0<i && i<t-1).map Block.single

theorem wrap_edge (t a b : Nat) : Block.pair a b ∈ wrap t ↔ a=t-1 ∧ b=0 := by
  simp [wrap,List.mem_map]

theorem flatten_singles (xs : List Nat) : (xs.map Block.single).flatMap cells=xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [cells,ih]

theorem wrap_unique {t : Nat} (ht : 1<t) : ((wrap t).flatMap cells).Nodup := by
  simp only [wrap,List.flatMap_cons,cells,flatten_singles,List.cons_append,List.nil_append]
  simp [List.nodup_cons,show t-1≠0 by omega]
  exact List.Pairwise.filter _ List.nodup_range

theorem wrap_cells {t : Nat} (ht : 1<t) (i : Nat) : i∈(wrap t).flatMap cells ↔ i<t := by
  simp only [wrap,List.flatMap_cons,cells,flatten_singles,List.cons_append,List.nil_append,List.mem_cons,List.mem_filter,
    List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  omega

end P455PaddedMatchings

end

/- Begin Problem455PaddedIndexed (from finite-semigroup-identity-bases). -/
section



namespace P455PaddedPorts
open P455RectangleRank Problem455.Slots

theorem count_one {ks : W} (nd : ks.Nodup) {a : Nat} (m : a∈ks) : ks.count a=1 := by
  induction ks with
  | nil => simp at m
  | cons x ks ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    by_cases e : a=x
    · subst x; simp [List.count_cons,List.count_eq_zero.mpr out]
    · have z : a∈ks := by simpa [e] using m
      simp [List.count_cons,e,Ne.symm e,ih tail z]

theorem count_phase (bs : List Block) (c : Nat) :
    (phase bs).count c = 2*(bs.flatMap cells).count c := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change ((cells b ++ cells b) ++ phase bs).count c=2*((cells b) ++ bs.flatMap cells).count c
    simp only [List.count_append,ih]; omega

theorem count_role (s : W) (c a : Nat) (target : a=owner c ∨ a=mate c) :
    (s.flatMap roles).count a=s.count c := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    simp only [List.flatMap_cons,List.count_append,ih]
    by_cases eq : k=c
    · subst k
      rcases target with rfl|rfl <;> simp [roles,List.count_cons,owner,mate] <;> omega
    · have non : a∉roles k := by
        unfold roles
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        unfold owner mate at target ⊢; omega
      simp [List.count_eq_zero.mpr non,List.count_cons,eq,Ne.symm eq]

/-- Context can contribute arbitrarily many other events, including earlier
or later copies of the four observed roles. Only the counts at the actual
phase boundary are relevant. -/
theorem indexed_window {ks pre mid post : W} {k : Nat} (nd : ks.Nodup)
    (before : ∀ a∈ks, pre.count a=k) (inside : ∀ a∈ks, mid.count a=2) :
    sees (pre++mid++post) (stamp (fun _=>k) (ks++ks)) ↔ select ks mid=ks++ks := by
  let active (e : Event) := decide (e.1∈ks ∧ k≤e.2 ∧ e.2<k+2)
  let zero : Nat → Nat := fun _=>0
  let p : Nat → Nat := fun a=>pre.count a
  let q : Nat → Nat := fun a=>pre.count a+mid.count a
  have whole : events (pre++mid++post)=stamp zero pre ++ (stamp p mid ++ stamp q post) := by
    simp only [List.append_assoc,events,stamp_append]
    have e : advance (fun _=>0) pre=p := by funext a; simp [advance,p]
    have f : advance p mid=q := by rfl
    rw [e,f]
  have none₁ : (stamp zero pre).filter active=[] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨a,i⟩ mem yes
    obtain ⟨m,lo,_⟩ := of_decide_eq_true yes
    have lim := (P455ContactGeometry.stamp_range zero pre mem).2
    change i<0+pre.count a at lim
    have := before a m; omega
  have none₂ : (stamp q post).filter active=[] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨a,i⟩ mem yes
    obtain ⟨m,_,hi⟩ := of_decide_eq_true yes
    have lim := (P455ContactGeometry.stamp_range q post mem).1
    change pre.count a+mid.count a≤i at lim
    have := before a m; have := inside a m; omega
  have middle : (stamp p mid).filter active=stamp (fun _=>k) (select ks mid) := by
    rw [P455ContactGeometry.project_stamp ks mid (fun _=>k) p (fun a m => (before a m).symm)]
    apply List.filter_congr
    rintro ⟨a,i⟩ mem
    by_cases m : a∈ks
    · have lim := P455ContactGeometry.stamp_range p mid mem
      change pre.count a≤i ∧ i<pre.count a+mid.count a at lim
      have := before a m; have := inside a m
      simp [active,m,show k≤i by omega,show i<k+2 by omega]
    · simp [active,m]
  have observed : (events (pre++mid++post)).filter active=stamp (fun _=>k) (select ks mid) := by
    simp only [whole,List.filter_append,none₁,none₂,middle,List.append_nil,List.nil_append]
  have full : (stamp (fun _=>k) (ks++ks)).filter active = stamp (fun _=>k) (ks++ks) := by
    apply List.filter_eq_self.mpr
    rintro ⟨x,i⟩ m
    have mem := stamped_mem_label (fun _=>k) (ks++ks) _ m
    have mx : x∈ks := by simpa using mem
    have lim := P455ContactGeometry.stamp_range (fun _=>k) (ks++ks) m
    simp only [List.count_append,count_one nd mx] at lim
    exact decide_eq_true ⟨mx,lim.1,by omega⟩
  constructor
  · intro seq
    have sub := seq.filter active
    change ((stamp (fun _=>k) (ks++ks)).filter active).Sublist ((events (pre++mid++post)).filter active) at sub
    rw [full,observed] at sub
    have words := sub.map Prod.fst
    simp only [labels_of_stamp] at words
    have perm : (select ks mid).Perm (ks++ks) := by
      apply List.perm_iff_count.mpr
      intro a
      by_cases m : a∈ks
      · unfold select
        rw [List.count_filter (p:=fun e => decide (e ∈ ks)) (decide_eq_true m),List.count_append,inside a m,count_one nd m]
      · have no : a∉select ks mid := by simp [select,m]
        simp [List.count_eq_zero.mpr no,List.count_eq_zero.mpr m]
    exact (words.eq_of_length perm.length_eq.symm).symm
  · intro eq
    rw [←eq,←observed]
    exact List.filter_sublist ..

def portPattern (i j k : Nat) : List Event :=
  [(owner i,k),(mate i,k),(owner j,k),(mate j,k),
   (owner i,k+1),(mate i,k+1),(owner j,k+1),(mate j,k+1)]

theorem indexed_port_exact {bs : List Block} {pre post : W} {i j k : Nat} (ne : i≠j)
    (nd : (bs.flatMap cells).Nodup) (mi : i∈bs.flatMap cells) (mj : j∈bs.flatMap cells)
    (prefixCount : ∀ a∈roles i ++ roles j, pre.count a=k) :
    sees (pre++letters bs++post) (portPattern i j k) ↔ Block.pair i j∈bs := by
  let ks := roles i ++ roles j
  have dis : owner i≠mate i ∧ owner j≠mate j ∧ owner i≠owner j ∧ owner i≠mate j ∧
      mate i≠owner j ∧ mate i≠mate j := by unfold owner mate; omega
  have nod : ks.Nodup := by simp [ks,roles,dis.1,dis.2.1,dis.2.2.1,dis.2.2.2.1,dis.2.2.2.2.1,dis.2.2.2.2.2]
  have window (a) (used : a∈ks) : (letters bs).count a=2 := by
    have ea : (a=owner i ∨ a=mate i) ∨ (a=owner j ∨ a=mate j) := by
      simpa only [ks,roles,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] using used
    rcases ea with ai|aj
    · rw [letters,count_role _ i a ai,count_phase,count_one nd mi]
    · rw [letters,count_role _ j a aj,count_phase,count_one nd mj]
  have ev : stamp (fun _=>k) (ks++ks)=portPattern i j k := by
    rw [stamp_append,stamp_at (fun _=>k) k ks nod (fun _ _ => rfl),
      stamp_at (advance (fun _=>k) ks) (k+1) ks nod (fun a m=>by simp [advance,count_one nod m])]
    rfl
  rw [← ev,indexed_window nod prefixCount window]
  exact literal_phase_exact nd i j ne

/-- The original tester query, without any hypothesis that it holds. The
static typed-record and early-disjoint requirements are displayed separately
from the geometric matching criterion. -/
theorem oriented_port_iff {r : Nat} (hr : 16≤r) (allow : P455Witness.Tag → Prop)
    (mark : P455Witness.Marking) (port : Fin 5) (tagI tagJ : P455Witness.Tag)
    {bs : List Block} {pre post : W} {i j : Nat} (ne : i≠j)
    (nd : (bs.flatMap cells).Nodup) (mi : i∈bs.flatMap cells) (mj : j∈bs.flatMap cells)
    (prefixCount : ∀ a∈roles i ++ roles j, pre.count a=3+2*port.val) :
    let a : P455Witness.Node := ⟨owner i,mate i,tagI⟩
    let b : P455Witness.Node := ⟨owner j,mate j,tagJ⟩
    let H := P455Witness.Holds r allow mark (pre++letters bs++post)
    H (P455Witness.orientedPort port.val a b) ↔ H (P455Witness.typedNode a) ∧
      H (P455Witness.typedNode b) ∧ H (P455Witness.earlyDisjoint (roles i) (roles j)) ∧
      Block.pair i j∈bs := by
  dsimp only
  have obs := indexed_port_exact (post:=post) ne nd mi mj prefixCount
  constructor
  · rintro ⟨ta,tb,ear,ord,_⟩
    exact ⟨ta,tb,ear,obs.mp ord.2⟩
  · rintro ⟨ta,tb,ear,matchEdge⟩
    refine ⟨ta,tb,ear,⟨?_,obs.mpr matchEdge⟩,True.intro⟩
    intro e m
    have lt := port.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h|h|h|h|h|h|h|h <;> rw [h] <;> dsimp <;> omega

end P455PaddedPorts

end

/- Begin Problem455WriterFrontier (from finite-semigroup-identity-bases). -/
section

/- A simulated blank and a never-scanned blank have different physical codes.
   Thus the used interval can be erased even if it contains arbitrary blank gaps. -/
namespace P455WriterFrontier
open P455MachineLocal P455MachineTable P455MachineCleanup P455EffectiveMachine

def ink (a : Fin g) : Fin (g+1) := ⟨a.val, by have := a.isLt; omega⟩
def fresh (g : Nat) : Fin (g+1) := ⟨g, by omega⟩
theorem ink_inj {a b : Fin g} : ink a=ink b ↔ a=b := ⟨fun h => Fin.ext (congrArg (fun z : Fin (g+1) => z.val) h),congrArg ink⟩
theorem ink_ne_fresh (a : Fin g) : ink a ≠ fresh g := by
  intro h; have v := congrArg Fin.val h; change a.val=g at v; exact (Nat.ne_of_lt a.isLt) v

def eraseTag (blank : Fin g) (a : Fin (g+1)) : Fin g :=
  if h : a.val<g then ⟨a.val,h⟩ else blank

@[simp] theorem erase_ink (blank a : Fin g) : eraseTag blank (ink a)=a := by simp [eraseTag,ink,a.isLt]
@[simp] theorem erase_fresh (blank : Fin g) : eraseTag blank (fresh g)=blank := by simp [eraseTag,fresh]

theorem erase_marker (M : Ordinary g q) (a : Fin (g+1)) :
    eraseTag M.blank a=M.marker ↔ a=ink M.marker := by
  by_cases h : a.val<g
  · simp only [eraseTag,h,↓reduceDIte]
    constructor
    · intro e; exact Fin.ext (congrArg (fun z : Fin g => z.val) e)
    · intro e; exact Fin.ext (congrArg (fun z : Fin (g+1) => z.val) e)
  · have ne : a≠ink M.marker := by
      intro eq; subst a; exact h M.marker.isLt
    simp [eraseTag,h,M.blank_ne,ne]

def tagIns (i : Ins (Fin g) (Fin q)) : Ins (Fin (g+1)) (Fin q) :=
  ⟨i.state,ink i.symbol,i.dir⟩

def monitor (M : Ordinary g q) : Ordinary (g+1) q where
  marker := ink M.marker
  blank := fresh g
  blank_ne := Ne.symm (ink_ne_fresh _)
  start := M.start
  delta z a := (M.delta z (eraseTag M.blank a)).map tagIns
  keeps := by
    intro z a i e
    cases h : M.delta z (eraseTag M.blank a) with
    | none => simp [h] at e
    | some j =>
      rw [h] at e
      change some (tagIns j)=some i at e
      have e := Option.some.inj e
      subst i; exact ink_inj.trans ((M.keeps _ _ _ h).trans (erase_marker M a))
  leftSafe := by
    intro z i e
    simp only [erase_ink] at e
    cases h : M.delta z M.marker with
    | none => simp [h] at e
    | some j =>
      rw [h] at e
      change some (tagIns j)=some i at e
      have e := Option.some.inj e
      subst i; exact M.leftSafe _ _ h

def alphabet (M : Ordinary g q) (A : Alphabet M) : Alphabet (monitor M) where
  bit b := ink (A.bit b)
  away b h := A.away b (ink_inj.mp h)
  ink b := ink_ne_fresh (A.bit b)
  distinct h := A.distinct (ink_inj.mp h)

def tape (n : Nat) (f : Nat → Fin g) (j : Nat) := if j≤n then ink (f j) else fresh g
def liftCfg (n : Nat) (c : Config g q) : Config (g+1) q := ⟨tape n c.tape,c.pos,c.state⟩

def Good (M : Ordinary g q) (c : Config g q) (n : Nat) : Prop :=
  c.pos≤n+1 ∧ (∀ j, n<j → c.tape j=M.blank) ∧ (∀ j, c.tape j=M.marker ↔ j=0)

theorem input_good (M : Ordinary g q) (A : Alphabet M) (x : List Bool) :
    Good M (inputConfig M A x) x.length := by
  refine ⟨Nat.zero_le _,?_,?_⟩
  · intro j h; cases j with
    | zero => omega
    | succ i => simp [inputConfig,inputTape,List.getElem?_eq_none (show x.length≤i by omega)]
  · intro j; cases j with
    | zero => simp [inputConfig,inputTape]
    | succ i =>
      change (x[i]?).elim M.blank A.bit=M.marker ↔ i+1=0
      cases x[i]? with
      | none => simp [M.blank_ne]
      | some b => simp [A.away]

theorem input_eq (M : Ordinary g q) (A : Alphabet M) (x : List Bool) :
    inputConfig (monitor M) (alphabet M A) x=liftCfg x.length (inputConfig M A x) := by
  suffices h : inputTape (monitor M) (alphabet M A) x=tape x.length (inputTape M A x) by
    change (⟨_,0,M.start⟩ : Config (g+1) q)=⟨_,0,M.start⟩
    rw [h]
    rfl
  funext j
  cases j with
  | zero => simp [inputTape,tape,monitor]
  | succ i =>
    by_cases h : i<x.length
    · simp [inputTape,tape,show i+1≤x.length by omega,List.getElem?_eq_getElem h,alphabet]
    · simp [inputTape,tape,show ¬ i+1≤x.length by omega,List.getElem?_eq_none (show x.length≤i by omega),monitor]

theorem ins_eq (M : Ordinary g q) {c : Config g q} {n} (h : Good M c n) :
    instruction (monitor M) (liftCfg n c)=(instruction M c).map tagIns := by
  change (M.delta c.state (eraseTag M.blank (tape n c.tape c.pos))).map _=_
  by_cases p : c.pos≤n
  · simp [tape,p,instruction]
  · simp [tape,p,instruction,h.2.1 c.pos (by omega)]

theorem good_step (M : Ordinary g q) {c : Config g q} {n} (h : Good M c n) {i}
    (e : instruction M c=some i) :
    Good M (once M c) (max n c.pos) := by
  have pos := h.1
  have p : c.pos ≤ max n c.pos := Nat.le_max_right _ _
  simp only [once,e,Good]
  refine ⟨?_,?_,?_⟩
  · cases i.dir <;> simp [dest] <;> omega
  · intro j lt
    have ne : j≠c.pos := by omega
    simp [writeAt,ne,h.2.1 j (by omega)]
  · intro j
    by_cases eq : j=c.pos
    · subst j; simpa [writeAt] using (M.keeps _ _ _ e).trans (h.2.2 c.pos)
    · simp [writeAt,eq,h.2.2]

theorem step_eq (M : Ordinary g q) {c : Config g q} {n} (h : Good M c n) {i}
    (e : instruction M c=some i) :
    once (monitor M) (liftCfg n c)=liftCfg (max n c.pos) (once M c) := by
  have k : writeAt (tape n c.tape) c.pos (ink i.symbol)=
      tape (max n c.pos) (writeAt c.tape c.pos i.symbol) := by
    funext j
    by_cases eq : j=c.pos
    · subst j; simp [tape,writeAt,Nat.le_max_right]
    · have pos := h.1
      have iff : j≤max n c.pos ↔ j≤n := by omega
      simp [writeAt,tape,eq,iff]
  have s := ins_eq M h
  rw [e] at s
  change instruction (monitor M) (liftCfg n c)=some (tagIns i) at s
  rw [once,s]
  simp only [once,e,liftCfg,tagIns,k]

theorem simulates (M : Ordinary g q) (A : Alphabet M) (x : List Bool) (t : Nat) :
    ∃ n, Good M (follow M (inputConfig M A x) t) n ∧
      follow (monitor M) (inputConfig (monitor M) (alphabet M A) x) t=
        liftCfg n (follow M (inputConfig M A x) t) := by
  induction t with
  | zero => exact ⟨_,input_good M A x,input_eq M A x⟩
  | succ t ih =>
    obtain ⟨n,ok,sim⟩ := ih
    let c := follow M (inputConfig M A x) t
    change ∃ k, Good M (once M c) k ∧ once (monitor M) _=liftCfg k (once M c)
    rw [sim]
    cases e : instruction M c with
    | none =>
      have stop := ins_eq M ok
      change instruction (monitor M) (liftCfg n c)=(instruction M c).map tagIns at stop
      rw [e] at stop
      exact ⟨n,by simpa [once,e] using ok,by simp [once,e,stop,c] at *⟩
    | some i => exact ⟨_,good_step M ok e,step_eq M ok e⟩

end P455WriterFrontier

end

/- Begin Problem455EffectiveMachineRelabel (from finite-semigroup-identity-bases). -/
section



namespace P455EffectiveRelabel
open P455MachineLocal P455MachineCleanup P455MachineTable P455EffectiveMachine
open P455EffectiveChain

structure Emb (g h : Nat) where
  enc : Fin g → Fin h
  back : Fin h → Fin g
  undo : ∀ a, back (enc a)=a

theorem Emb.inj (e : Emb g h) (a b) : e.enc a=e.enc b ↔ a=b := by
  constructor
  · intro eq; simpa only [e.undo] using congrArg e.back eq
  · intro eq; rw [eq]

def mapped (e : Emb g h) (i : Ins (Fin g) (Fin q)) : Ins (Fin h) (Fin q) :=
  ⟨i.state,e.enc i.symbol,i.dir⟩

def expand (M : Ordinary g q) (e : Emb g h) : Ordinary h q where
  marker := e.enc M.marker
  blank := e.enc M.blank
  blank_ne := fun equ => M.blank_ne ((e.inj ..).mp equ)
  start := M.start
  delta s x := if x=e.enc (e.back x) then (M.delta s (e.back x)).map (mapped e) else none
  keeps := by
    intro s x i yes
    split at yes
    next right =>
      cases st : M.delta s (e.back x) with
      | none => simp [st] at yes
      | some z =>
        rw [st] at yes; obtain rfl := Option.some.inj yes
        change e.enc z.symbol=e.enc M.marker ↔ x=e.enc M.marker
        exact (e.inj ..).trans ((M.keeps _ _ _ st).trans
          ⟨fun eq => right.trans (congrArg e.enc eq), fun eq =>
            (e.inj ..).mp (right.symm.trans eq)⟩)
    next => contradiction
  leftSafe := by
    intro s i yes
    simp only [e.undo,if_true] at yes
    cases st : M.delta s M.marker with
    | none => simp [st] at yes
    | some z =>
      rw [st] at yes; obtain rfl := Option.some.inj yes
      exact M.leftSafe _ _ st

def alpha (M : Ordinary g q) (A : Alphabet M) (e : Emb g h) : Alphabet (expand M e) where
  bit b := e.enc (A.bit b)
  away b eq := A.away b ((e.inj ..).mp eq)
  ink b eq := A.ink b ((e.inj ..).mp eq)
  distinct eq := A.distinct ((e.inj ..).mp eq)

def conf (e : Emb g h) (c : Config g q) : Config h q := ⟨fun j => e.enc (c.tape j),c.pos,c.state⟩

theorem input_tape (M : Ordinary g q) (A : Alphabet M) (e : Emb g h) (w : List Bool) (j) :
    inputTape (expand M e) (alpha M A e) w j = e.enc (inputTape M A w j) := by
  cases j with
  | zero => rfl
  | succ j => cases eq : w[j]? <;> simp [inputTape,eq,expand,alpha]

theorem exp_instruction (M : Ordinary g q) (e : Emb g h) (c : Config g q) :
    instruction (expand M e) (conf e c)=(instruction M c).map (mapped e) := by
  simp [instruction,expand,conf,e.undo]

theorem exp_once (M : Ordinary g q) (e : Emb g h) (c : Config g q) :
    once (expand M e) (conf e c)=conf e (once M c) := by
  unfold once; rw [exp_instruction]
  cases st : instruction M c with
  | none => rfl
  | some z =>
    have tape : writeAt (conf e c).tape c.pos (e.enc z.symbol)=fun j=>e.enc (writeAt c.tape c.pos z.symbol j) := by
      funext j; by_cases eq : j=c.pos <;> simp [conf,writeAt,eq]
    exact congrArg (fun f => Config.mk f (dest z.dir c.pos) z.state) tape

theorem exp_run (M : Ordinary g q) (A : Alphabet M) (e : Emb g h) (w t) :
    follow (expand M e) (inputConfig (expand M e) (alpha M A e) w) t=
      conf e (follow M (inputConfig M A w) t) := by
  induction t with
  | zero =>
    exact congrArg (fun f => Config.mk f 0 M.start) (funext (input_tape M A e w))
  | succ t ih => simp only [follow,ih,exp_once]

theorem exp_answers (M : Ordinary g q) (A : Alphabet M) (e : Emb g h) {ans w b}
    (out : Answers M A ans w b) : Answers (expand M e) (alpha M A e) ans w b := by
  obtain ⟨t,stop,ok⟩ := out
  refine ⟨t,?_⟩
  simp only [exp_run]
  constructor
  · rw [exp_instruction,stop]; rfl
  · exact ok

/-- The distinguished four symbols occupy exactly 0 (marker), 1 (blank),
2 (false) and 3 (true). Other symbols retain their index at the chosen
offset. This allows two unrelated scratch alphabets to coexist. -/
def number (M : Ordinary g q) (A : Alphabet M) (base : Nat) (a : Fin g) :=
  if a=M.marker then 0 else if a=M.blank then 1 else if a=A.bit false then 2 else if a=A.bit true then 3 else base+a.val

def denumber (M : Ordinary g q) (A : Alphabet M) (base y : Nat) :=
  if y=0 then M.marker else if y=1 then M.blank else if y=2 then A.bit false else if y=3 then A.bit true
  else if h : y-base<g then (⟨y-base,h⟩ : Fin g) else M.blank

theorem number_lt (M : Ordinary g q) (A : Alphabet M) (lo : 4≤base) (hi : base+g ≤ h) (a : Fin g) :
    number M A base a < h := by
  have small := a.isLt
  unfold number
  split <;> (first | omega | split <;> (first | omega | split <;> (first | omega | split <;> omega)))

theorem denumber_number (M : Ordinary g q) (A : Alphabet M) (lo : 4≤base) (a : Fin g) :
    denumber M A base (number M A base a)=a := by
  unfold number
  split
  next eq => simp [denumber,eq]
  next =>
    split
    next eq => simp [denumber,eq]
    next =>
      split
      next eq => simp [denumber,eq]
      next =>
        split
        next eq => simp [denumber,eq]
        next =>
          have zero : base+a.val≠0 := by omega
          have one : base+a.val≠1 := by omega
          have two : base+a.val≠2 := by omega
          have three : base+a.val≠3 := by omega
          simp [denumber,zero,one,two,three,Nat.add_sub_cancel_left,a.isLt] <;> omega

def common (M : Ordinary g q) (A : Alphabet M) (lo : 4≤base) (hi : base+g≤h) : Emb g h :=
  ⟨fun a => ⟨number M A base a,number_lt M A lo hi a⟩,fun a => denumber M A base a.val,denumber_number M A lo⟩

@[simp] theorem mark_number (M : Ordinary g q) (A : Alphabet M) (base) : number M A base M.marker=0 := by
  simp [number]

@[simp] theorem blank_number (M : Ordinary g q) (A : Alphabet M) (base) : number M A base M.blank=1 := by
  simp [number,M.blank_ne]

@[simp] theorem bit_number (M : Ordinary g q) (A : Alphabet M) (base) (b : Bool) :
    number M A base (A.bit b)=if b then 3 else 2 := by
  cases b <;> simp [number,A.away,A.ink,Ne.symm A.distinct]

end P455EffectiveRelabel

end

/- Begin Problem455SlotProduct (from finite-semigroup-identity-bases). -/
section




namespace P455SlotProduct
open P455Witness P455Paths P455SourceFamilies P455CrossedSupport Problem455.Slots

def alphabet := List.range 9
def templates (r : Nat) := Problem455Finite.wordsUpTo alphabet (9*r)
def pairMark (a b : Nat) : Marking := fun x y => x = a ∧ y = b

structure Index (r : Nat) (allow : Tag → Prop) where
  num : Fin (templates r).length
  a : Fin 9
  b : Fin 9
  cap : P455Closure.Cap r ((templates r).get num)
  test : ∃ (s : SlotCertificate) (d : Nat), s.defect = .deficient d ∧
    s.anchor.owner = a.val ∧ s.anchor.mate = b.val ∧
    Holds r allow (pairMark a.val b.val) ((templates r).get num) (s.query r)

def Index.T (i : Index r allow) := (templates r).get i.num
def Index.R (i : Index r allow) := rules r allow (pairMark i.a i.b)
abbrev Carrier (r : Nat) (allow : Tag → Prop) := (i : Index r allow) → P455Quotient.Q i.R i.T

def evalP (v : Nat → Carrier r allow) (w : W) : Carrier r allow :=
  fun i => P455Quotient.eval i.R i.cap (fun x => v x i) w

def Identity (r : Nat) (allow : Tag → Prop) (u w : W) :=
  ∀ v : Nat → Carrier r allow, evalP v u = evalP v w

theorem index_injective {i j : Index r allow} (n : i.num = j.num) (a : i.a = j.a)
    (b : i.b = j.b) : i = j := by cases i; cases j; cases n; cases a; cases b; rfl

theorem coordinate_finite (i : Index r allow) (q : P455Quotient.Q i.R i.T) :
    q ∈ Problem455Finite.carrier i.R i.T := Problem455Finite.carrier_complete .. 

theorem remove_count (w : W) (a : Nat) :
    (w.filter (· != a)).length + w.count a = w.length := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    by_cases eq : a = b
    · subst b; simp [List.count_cons] at ih ⊢; omega
    · simp [List.count_cons,eq,Ne.symm eq,beq_iff_eq] at ih ⊢; omega

theorem capped_length {r : Nat} (k : Nat) (w : W) (cap : P455Closure.Cap r w)
    (names : ∀ x ∈ w, x < k) : w.length ≤ k*r := by
  induction k generalizing w with
  | zero => cases w with
            | nil => simp
            | cons x xs => exact False.elim (Nat.not_lt_zero _ (names x (by simp)))
  | succ k ih =>
    have cp : P455Closure.Cap r (w.filter (· != k)) :=
      fun x => Nat.le_trans (List.Sublist.count_le x List.filter_sublist) (cap x)
    have low := ih _ cp (fun x hx => by
      obtain ⟨mem,p⟩ := List.mem_filter.mp hx
      have h := names x mem
      have e : x ≠ k := by simpa [bne_iff_ne] using p
      omega)
    have ct := cap k
    have tot := remove_count w k
    rw [Nat.succ_mul]; omega

def image (keep : W) (a : Nat) : W := if a ∈ keep then [keep.idxOf a] else []
theorem image_word (keep w : W) :
    w.flatMap (image keep) = (select keep w).map keep.idxOf := by
  induction w with
  | nil => rfl
  | cons a t ih => by_cases h : a ∈ keep <;> simp [image,select,h,ih, List.flatMap_cons] at *

/-- A true identity at the finite product specializes simultaneously at
    the coordinatewise erasing-and-renaming valuation, even if other
    coordinates send some of its one-letter words to zero. -/
theorem marked_test {r allow u w} (valid : Identity r allow u w) (keep : W)
    (i : Index r allow) (eq : (select keep u).map keep.idxOf = i.T) :
    select [i.a.val,i.b.val] ((select keep u).map keep.idxOf) =
    select [i.a.val,i.b.val] ((select keep w).map keep.idxOf) := by
  let v : Nat → Carrier r allow := fun x j => P455Quotient.ofWord j.R j.T (image keep x)
  have comp := congrFun (valid v) i
  change P455Quotient.eval i.R i.cap _ u = P455Quotient.eval i.R i.cap _ w at comp
  rw [P455Quotient.eval_rep i.R i.cap (fun x => v x i) u (image keep) (fun _ _ => rfl),
      P455Quotient.eval_rep i.R i.cap (fun x => v x i) w (image keep) (fun _ _ => rfl),image_word,image_word,eq] at comp
  have good : P455Quotient.Good i.R i.T i.T := ⟨i.T,.refl _,[],[],by simp⟩
  have path := ((P455Quotient.same_nonzero_class i.R good).mp comp).2
  rw [eq]
  apply P455Quotient.Walk.transport (P := fun z => select [i.a.val,i.b.val] i.T = select [i.a.val,i.b.val] z) path rfl
  intro z z' mv old
  exact old.trans (mv.marked_proj _ _ ⟨rfl,rfl⟩)

theorem tag_map (x y : Nat) (t : Tag) :
    (t.flatMap P455Closure.phasePair).map (fun b => if b then y else x) = t.flatMap (pair x y) := by
  induction t with
  | nil => rfl
  | cons b t ih => cases b <;> simp [List.flatMap_cons,P455Closure.phasePair,pair,ih]

theorem profile_eq (x y : Nat) (t : Tag) (b : Bool) :
    P455Closure.Frame.profileWord x y t b = profile x y t b := by
  cases b <;> simp [P455Closure.Frame.profileWord,P455Closure.Frame.profileBits,
    P455Closure.fixedPhases,P455Closure.phasePair,profile,profilePrefix,pair,
    List.replicate_succ,tag_map,List.append_assoc]

theorem flip_anchor {r allow u x y} (cap : P455Closure.Cap r u)
    (flip : ClosedFlip r allow u x y) : ∃ tag bit,
    Holds r allow (markNode ⟨x,y,tag⟩) u (markedNode ⟨x,y,tag⟩ bit) := by
  obtain ⟨_,_,_,ne⟩ := flip_counts cap flip
  obtain ⟨f,b,l,k,hp,hq,ok,rfl⟩ := flip
  refine ⟨f.tag,b,ne,by change f.tag.length + 16 = r; have h := ok.1; omega,ok.2.1,.inl ⟨rfl,rfl⟩,?_⟩
  have h := f.cross_projection ok b l k cap x y (by simp [hp]) (by simp [hq])
  simpa [select,profile_eq] using h

end P455SlotProduct

end

/- Begin Problem455PaddedSnake (from finite-semigroup-identity-bases). -/
section


namespace P455PaddedMatchings
open P455PaddedTiles

def rowEnd (w y x : Nat) : Prop := if odd y then x=0 else x+1=w

def Next (w y x v z : Nat) : Prop :=
  (odd y=false ∧ v=y ∧ z=x+1) ∨
  (odd y=true ∧ v=y ∧ z+1=x) ∨
  (v=y+1 ∧ z=x ∧ rowEnd w y x)

theorem odd_succ (y : Nat) : odd (y+1)= !odd y := by
  by_cases e : y%2=1
  · simp [odd,e,show (y+1)%2≠1 by omega]
  · simp [odd,e,show (y+1)%2=1 by omega]

theorem first_id (w : Nat) : idAt w 0 0=0 := by simp [idAt,odd]

theorem end_id {w y x : Nat} (hx : x<w) (endRow : rowEnd w y x) :
    idAt w y x+1=w*(y+1) := by
  cases par : odd y <;> simp [rowEnd,par] at endRow <;> simp [idAt,par,Nat.mul_add] <;> omega

theorem down_id {w y x : Nat} (hx : x<w) (endRow : rowEnd w y x) :
    idAt w (y+1) x=idAt w y x+1 := by
  rw [end_id hx endRow]
  cases par : odd y <;> simp [rowEnd,par] at endRow <;> simp [idAt,odd_succ,par] <;> omega

theorem stepping {w h i : Nat} (bound : i+1<w*h) :
    ∃ y<h, ∃ x<w, ∃ v<h, ∃ z<w, idAt w y x=i ∧ idAt w v z=i+1 ∧ Next w y x v z := by
  obtain ⟨y,hy,x,hx,eq⟩ := id_covers (show i<w*h by omega)
  refine ⟨y,hy,x,hx,?_⟩
  by_cases b : rowEnd w y x
  · have jy : y+1<h := by
      by_cases strict : y+1<h
      · exact strict
      · have e : y+1=h := by omega
        have endPos := end_id hx b
        rw [e,eq] at endPos; omega
    exact ⟨y+1,jy,x,hx,eq,(down_id hx b).trans (congrArg (·+1) eq),.inr (.inr ⟨rfl,rfl,b⟩)⟩
  · cases par : odd y with
    | false =>
      simp [rowEnd,par] at b
      refine ⟨y,hy,x+1,by omega,eq,?_,.inl ⟨par,rfl,rfl⟩⟩
      simp [idAt,par] at eq ⊢; omega
    | true =>
      simp [rowEnd,par] at b
      refine ⟨y,hy,x-1,by omega,eq,?_,.inr (.inl ⟨par,rfl,by omega⟩)⟩
      simp [idAt,par] at eq ⊢; omega

theorem last_cell {w h : Nat} (pos : 0<w*h) :
    ∃ y<h, ∃ x<w, y+1=h ∧ rowEnd w y x ∧ idAt w y x=w*h-1 := by
  have wy : 0<w := by cases w with | zero => simp at pos | succ => omega
  have hy : 0<h := by cases h with | zero => simp at pos | succ => omega
  let y := h-1
  let x := if odd y then 0 else w-1
  have hx : x<w := by dsimp [x]; split <;> omega
  have b : rowEnd w y x := by cases p : odd y <;> simp [rowEnd,x,p] <;> omega
  have e : y+1=h := by dsimp [y]; omega
  have z := end_id hx b
  rw [e] at z
  exact ⟨y,by dsimp [y]; omega,x,hx,e,b,by omega⟩

def decodeRow (w i : Nat) := i/w
def decodeCol (w i : Nat) := if odd (decodeRow w i) then w-1-(i%w) else i%w

theorem decode_id {w y x : Nat} (hx : x<w) :
    decodeRow w (idAt w y x)=y ∧ decodeCol w (idAt w y x)=x := by
  have wt : 0<w := by omega
  have off : (if odd y then w-1-x else x)<w := by split <;> omega
  have yr : decodeRow w (idAt w y x)=y := by
    simp [decodeRow,idAt,Nat.mul_add_div wt,Nat.div_eq_of_lt off]
  refine ⟨yr,?_⟩
  unfold decodeCol
  rw [yr]
  simp only [idAt,Nat.mul_add_mod,Nat.mod_eq_of_lt off]
  cases p : odd y <;> simp <;> omega

def tagAt (w : Nat) (tile : Nat→Nat→List Bool) (i : Nat) :=
  tile (decodeRow w i) (decodeCol w i)

theorem tag_id (tile : Nat→Nat→List Bool) {w y x : Nat} (hx : x<w) :
    tagAt w tile (idAt w y x)=tile y x := by simp [tagAt,(decode_id hx).1,(decode_id hx).2]

end P455PaddedMatchings

end

/- Begin Problem455PaddedSlots (from finite-semigroup-identity-bases). -/
section



namespace P455PaddedPorts
open P455RectangleRank Problem455.Slots

def Covered (w : W) (a k : Nat) := ∃ small : W, small.length≤4 ∧
  ∀ z, occupies w a k z → z∈small

theorem trim {α : Type} (a : α) (t l m : List α) (h : a∉l)
    (sub : (a::t).Sublist (l++m)) : (a::t).Sublist m := by
  induction l with
  | nil => exact sub
  | cons z l ih =>
    cases sub with
    | cons _ s => exact ih (fun mem=>h (List.mem_cons_of_mem _ mem)) s
    | cons_cons _ _ => exact (h List.mem_cons_self).elim

/-- If the two bounding indexed occurrences are in one literal factor,
the occupant occurs in that factor, even if other copies occur elsewhere. -/
theorem occupant_in_factor (l m t : W) (a k z : Nat) (start : l.count a≤k)
    (finish : k+1<l.count a+m.count a) (occ : occupies (l++m++t) a k z) : z∈m := by
  obtain ⟨j,sub⟩ := occ
  unfold sees at sub
  rw [events_of_factor] at sub
  have nl : (a,k)∉events l := by
    intro e; have := (P455ContactGeometry.stamp_range (fun _=>0) l e).2
    omega
  have nt : (a,k+1) ∉ stamp (fun x=>l.count x+m.count x) t := by
    intro e; have := (P455ContactGeometry.stamp_range (fun x=>l.count x+m.count x) t e).1
    omega
  have rest := trim _ _ _ _ nl sub
  have back := rest.reverse
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.singleton_append] at back
  have small := (trim _ _ _ _ (by simpa using nt : (a,k+1) ∉ (stamp (fun x=>l.count x+m.count x) t).reverse) back).reverse
  have mid : [(a,k),(z,j),(a,k+1)].Sublist ((events m).map (shift (fun x=>l.count x))) := by simpa using small
  obtain ⟨e,em,ev⟩ := List.mem_map.mp (mid.subset (by simp : (z,j)∈[(a,k),(z,j),(a,k+1)]))
  have lab := congrArg Prod.fst ev
  change e.1=z at lab
  rw [←lab]; exact stamped_mem_label (fun _=>0) m e em

theorem private_slot_bound (l t : W) (c a k : Nat) (role : a∈roles c) (lo : l.count a=0)
    (early : k=0 ∨ k=1) : Covered (l++privateCell c++t) a k := by
  refine ⟨roles c,by simp [roles],?_⟩
  intro z occ
  have ne : owner c≠mate c := by simp [owner,mate]
  have count : (privateCell c).count a=3 := by
    rcases (show a=owner c ∨ a=mate c by simpa [roles] using role) with rfl|rfl <;>
      simp [privateCell,List.count_cons,ne,Ne.symm ne]
  have mem := occupant_in_factor l (privateCell c) t a k z (by omega) (by omega) occ
  simpa [privateCell,roles,or_assoc,or_left_comm,or_comm] using mem

theorem letters_split (l t : List Block) :
    letters (l++t)=letters l++letters t := by simp [letters,phase,List.flatMap_append]

theorem block_letters (b : Block) (t : List Block) :
    letters (b::t)=(cells b).flatMap roles ++ (cells b).flatMap roles ++ letters t := by
  simp [letters,phase,List.flatMap_cons,List.flatMap_append,List.append_assoc]

theorem role_from (x a c : Nat) (m : a∈roles c) (same : a∈roles x) : c=x := by
  simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at m same
  unfold owner mate at m same; omega

theorem index_mem (bs : List Block) (a c : Nat) (role : a∈roles c)
    (m : a∈letters bs) : c∈bs.flatMap cells := by
  obtain ⟨x,hx,mx⟩ := List.mem_flatMap.mp m
  have eq := role_from _ _ _ role mx
  rw [eq]
  obtain ⟨b,hb,inBlock⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨b,hb,by simpa using inBlock⟩

theorem matching_slot_bound {bs : List Block} (nd : (bs.flatMap cells).Nodup)
    {l t : W} (c a k : Nat) (role : a∈roles c) (present : c∈bs.flatMap cells)
    (index : l.count a=k) : Covered (l++letters bs++t) a k := by
  obtain ⟨b,inBs,inBlock⟩ := List.mem_flatMap.mp present
  obtain ⟨pre,post,e⟩ := List.append_of_mem inBs
  subst bs
  simp only [List.flatMap_append,List.flatMap_cons] at nd
  have ds := (List.pairwise_append.mp nd).2.2
  have noPre : a∉letters pre := by
    intro hm
    exact ds c (index_mem pre a c role hm) c (List.mem_append_left _ inBlock) rfl
  let names := (cells b).flatMap roles
  have has : a∈names := List.mem_flatMap.mpr ⟨c,inBlock,role⟩
  have size : names.length≤4 := by cases b <;> simp [names,cells,roles]
  have positive := List.count_pos_iff.mpr has
  have cut : l++letters (pre++b::post)++t=(l++letters pre)++(names++names)++(letters post++t) := by
    rw [letters_split,block_letters]; simp [names,List.append_assoc]
  have left : (l++letters pre).count a=k := by simp [List.count_eq_zero.mpr noPre,index]
  refine ⟨names,size,?_⟩
  intro z occ
  rw [cut] at occ
  have hit := occupant_in_factor (l++letters pre) (names++names) (letters post++t) a k z
    (by omega) (by simp only [List.count_append] at left ⊢; omega) occ
  simpa using hit

end P455PaddedPorts

end

/- Begin Problem455WriterSweep (from finite-semigroup-identity-bases). -/
section

namespace P455WriterSweep
open P455MachineLocal P455MachineTable P455MachineCleanup P455EffectiveMachine
open P455EffectiveChain P455WriterFrontier

def reach (M : Ordinary g q) (c d : Config g q) := ∃ t, follow M c t=d

theorem trans {M : Ordinary g q} {a b c} (h : reach M a b) (k : reach M b c) : reach M a c := by
  obtain ⟨u,rfl⟩ := h; obtain ⟨v,hv⟩ := k
  exact ⟨u+v,by rw [follow_add,hv]⟩

theorem single {M : Ordinary g q} {c d} (h : once M c=d) : reach M c d := ⟨1,h⟩

def cleanSym (M : Ordinary g q) (O : Alphabet M) (read : Fin g → Option Bool)
    (a : Fin (g+1)) : Fin (g+1) :=
  if a=ink M.marker then ink M.marker else
  if a=fresh g then fresh g else
  (read (eraseTag M.blank a)).elim (fresh g) (fun b => ink (O.bit b))

theorem clean_mark (M : Ordinary g q) (O : Alphabet M) (read) (a) :
    cleanSym M O read a=ink M.marker ↔ a=ink M.marker := by
  have freshNe := Ne.symm (ink_ne_fresh M.marker)
  by_cases h : a=ink M.marker
  · simp [cleanSym,h]
  · simp only [cleanSym,h,↓reduceIte,iff_false]
    split
    · exact freshNe
    · cases read (eraseTag M.blank a) with
      | none => exact freshNe
      | some b => exact fun e => O.away b (ink_inj.mp e)

def control (M : Ordinary g q) (O : Alphabet M) (read : Fin g→Option Bool)
    (s : Fin 3) (a : Fin (g+1)) : Option (Ins (Fin (g+1)) (Fin 3)) :=
  if s=0 then
    if a=ink M.marker then some ⟨1,a,.right⟩ else some ⟨0,a,.left⟩
  else if s=1 then
    if a=fresh g then some ⟨2,a,.left⟩ else some ⟨1,cleanSym M O read a,.right⟩
  else if a=ink M.marker then none else some ⟨2,a,.left⟩

def sweep (M : Ordinary g q) (O : Alphabet M) (read : Fin g→Option Bool) : Ordinary (g+1) 3 where
  marker := ink M.marker
  blank := fresh g
  blank_ne := Ne.symm (ink_ne_fresh _)
  start := 0
  delta := control M O read
  keeps := by
    intro s a i e
    unfold control at e
    split at e <;> split at e
    · cases e; rfl
    · cases e; rfl
    · split at e
      · cases e; rfl
      · cases e; exact clean_mark ..
    · split at e
      · contradiction
      · cases e; rfl
  leftSafe := by
    intro s i e
    simp only [control,if_pos rfl,ink_ne_fresh,↓reduceIte] at e
    split at e
    · cases e; exact Direction.noConfusion
    · split at e
      · cases e; exact Direction.noConfusion
      · contradiction

def mix (src dst : Nat→Fin k) (p i : Nat) := if i<p then dst i else src i

theorem mix_next (src dst : Nat→Fin k) (p) :
    writeAt (mix src dst p) p (dst p)=mix src dst (p+1) := by
  funext i; by_cases e : i=p
  · subst i; simp [writeAt,mix]
  · have same : i<p+1 ↔ i<p := by omega
    simp [writeAt,mix,e,same]

theorem rewind (M : Ordinary g q) (O : Alphabet M) (read) (src : Nat → Fin (g+1))
    (proper : ∀ j, src j=ink M.marker ↔ j=0) (s : Fin 3) (mode : s=0 ∨ s=2) (p) :
    reach (sweep M O read) ⟨src,p,s⟩ ⟨src,0,s⟩ := by
  induction p with
  | zero => exact ⟨0,rfl⟩
  | succ p ih =>
    apply trans _ ih
    apply single
    have ne : src (p+1)≠ink M.marker := fun e => Nat.succ_ne_zero p ((proper _).mp e)
    rcases mode with rfl|rfl <;> simp [once,instruction,sweep,control,ne,write_same,dest]

theorem sweep_run (M : Ordinary g q) (O : Alphabet M) (read) (src dst : Nat → Fin (g+1))
    (n : Nat) (used : ∀ i, i≤n → src i≠fresh g)
    (tailBlank : ∀ i, n<i → src i=fresh g)
    (clean : ∀ i, dst i=cleanSym M O read (src i))
    (p k : Nat) (bound : p+k=n+1) :
    reach (sweep M O read) ⟨mix src dst p,p,1⟩ ⟨dst,n,2⟩ := by
  induction k generalizing p with
  | zero =>
    have e : p=n+1 := by omega
    subst p
    have ne := Ne.symm (ink_ne_fresh M.marker)
    have whole : mix src dst (n+1)=dst := by
      funext i; by_cases le : i<n+1
      · simp [mix,le]
      · have blank := tailBlank i (by omega)
        simp [mix,le,clean i,blank,cleanSym,ne]
    have blank : dst (n+1)=fresh g := by
      rw [clean,tailBlank _ (by omega)]
      simp [cleanSym,ne]
    rw [whole]; apply single
    have stop : instruction (sweep M O read) ⟨dst,n+1,1⟩=some ⟨2,dst (n+1),.left⟩ := by
      simp [instruction,sweep,control,blank]
    rw [once,stop]; simp [write_same,dest]
  | succ k ih =>
    have le : p≤n := by omega
    apply trans _ (ih (p+1) (by omega))
    apply single
    have atp : mix src dst p p=src p := by simp [mix]
    have ins : instruction (sweep M O read) ⟨mix src dst p,p,1⟩=
        some ⟨1,dst p,.right⟩ := by
      simp [instruction,sweep,control,atp,used _ le,clean p]
    rw [once,ins]
    simp [mix_next,dest]

theorem finish (M : Ordinary g q) (O : Alphabet M) (read) (src : Nat→Fin (g+1)) (p n)
    (proper : ∀ j, src j=ink M.marker ↔ j=0)
    (used : ∀ i, i≤n → src i≠fresh g) (tailBlank : ∀ i, n<i → src i=fresh g) :
    let dst := fun j => cleanSym M O read (src j)
    reach (sweep M O read) ⟨src,p,0⟩ ⟨dst,0,2⟩ ∧
    instruction (sweep M O read) ⟨dst,0,2⟩=none := by
  let dst := fun j => cleanSym M O read (src j)
  have mp : ∀ j, dst j=ink M.marker ↔ j=0 := fun j => (clean_mark ..).trans (proper j)
  have origin := (proper 0).mpr rfl
  have start : mix src dst 1=src := by
    funext i; cases i with
    | zero => simp [mix,dst,origin,cleanSym]
    | succ i => simp [mix]
  constructor
  · apply trans (rewind M O read src proper 0 (Or.inl rfl) p)
    have first : reach (sweep M O read) ⟨src,0,0⟩ ⟨mix src dst 1,1,1⟩ := by
      rw [start]; apply single
      have i : instruction (sweep M O read) ⟨src,0,0⟩=some ⟨1,src 0,.right⟩ := by
        simp [instruction,sweep,control,origin]
      rw [once,i]; simp [dest,write_same]
    exact trans first (trans (sweep_run M O read src dst n used tailBlank (fun _ => rfl) 1 n (by omega))
      (rewind M O read dst mp 2 (Or.inr rfl) n))
  · change control M O read 2 (dst 0)=none
    simp [control,(mp 0).mpr rfl]

end P455WriterSweep

end

/- Begin Problem455EffectiveMachineRelabelChain (from finite-semigroup-identity-bases). -/
section

/- A single concrete writer suffices for every numerical-table decider,
without any requirement tying their work alphabets or bit conventions. -/
namespace P455RelabeledChain
open P455MachineLocal P455MachineCleanup P455MachineTable P455EffectiveMachine
open P455EffectiveChain P455EffectiveRelabel

def writerEmb (W : Ordinary g q) (O : Alphabet W) (h : Nat) : Emb g (4+g+h) :=
  common W O (base:=4) (by decide) (by omega)

def readerEmb (g : Nat) (D : Ordinary h r) (B : Alphabet D) : Emb h (4+g+h) :=
  common D B (base:=4+g) (by omega) (by omega)

theorem marker_agrees (W : Ordinary g q) (O : Alphabet W) (D : Ordinary h r) (B : Alphabet D) :
    (expand W (writerEmb W O h)).marker=(expand D (readerEmb g D B)).marker := by
  apply Fin.ext
  exact (mark_number W O 4).trans (mark_number D B (4+g)).symm

theorem tapes_agree (W : Ordinary g q) (O : Alphabet W) (D : Ordinary h r) (B : Alphabet D) (w : List Bool) :
    (fun j => (writerEmb W O h).enc (inputTape W O w j))=
      inputTape (expand D (readerEmb g D B)) (alpha D B (readerEmb g D B)) w := by
  funext j; rw [input_tape]; apply Fin.ext
  cases j with
  | zero => exact (mark_number W O 4).trans (mark_number D B (4+g)).symm
  | succ j =>
    cases eq : w[j]? with
    | none => simpa only [inputTape,eq,Option.elim_none,writerEmb,readerEmb,common] using
        (blank_number W O 4).trans (blank_number D B (4+g)).symm
    | some b => simpa only [inputTape,eq,Option.elim_some,writerEmb,readerEmb,common] using
        (bit_number W O 4 b).trans (bit_number D B (4+g) b).symm

def combined (W : Ordinary g q) (O : Alphabet W) (D : Ordinary h r) (B : Alphabet D) :
    Ordinary (4+g+h) (q+r) :=
  chain (expand W (writerEmb W O h)) (expand D (readerEmb g D B)) (marker_agrees W O D B)

def inputs (W : Ordinary g q) (A O : Alphabet W) (D : Ordinary h r) (B : Alphabet D) :
    Alphabet (combined W O D B) :=
  P455EffectiveChain.liftAlphabet _ _ _ (alpha W A (writerEmb W O h))

theorem expands_delivery (W : Ordinary g q) (A O : Alphabet W) (D : Ordinary h r) (B : Alphabet D) {x y}
    (writing : Delivers W A x W O y) :
    Delivers (expand W (writerEmb W O h)) (alpha W A (writerEmb W O h)) x
      (expand D (readerEmb g D B)) (alpha D B (readerEmb g D B)) y := by
  obtain ⟨t,stopped,pos,tape⟩ := writing
  refine ⟨t,?_⟩
  simp only [exp_run]
  constructor
  · rw [exp_instruction,stopped]; rfl
  · refine ⟨pos,?_⟩
    change (fun j => (writerEmb W O h).enc ((follow W (inputConfig W A x) t).tape j))=_
    rw [tape]; exact tapes_agree W O D B y

/-- Physical composition on one one-sided tape. The writer may use two
different bit alphabets for input and output. The reader's original
alphabet and final-state convention are unrestricted. The fresh common
alphabet and all transition tables are computed from the two programs. -/
theorem answers_combined (W : Ordinary g q) (A O : Alphabet W) (D : Ordinary h r)
    (B : Alphabet D) (ans : Fin r→Bool) {x y b}
    (writing : Delivers W A x W O y) (reading : Answers D B ans y b) :
    Answers (combined W O D B) (inputs W A O D B) (out q ans) x b :=
  answers_chain _ _ (marker_agrees W O D B) _ _ ans
    (expands_delivery W A O D B writing) (exp_answers D B (readerEmb g D B) reading)

end P455RelabeledChain

end

/- Begin Problem455SlotSaturation (from finite-semigroup-identity-bases). -/
section




namespace P455SlotSaturation
open P455Witness P455Paths P455ContactLift P455OriginalWalk P455CrossedSupport
open P455SlotProduct P455SourceFamilies P455SourceTheorem P455MarkedPath
open P455DefectRename Problem455.Slots

theorem uniform_of_identity {r allow mark u w x y} (cap : P455Closure.Cap r u)
    (valid : Identity r allow u w) (flip : ClosedFlip r allow u x y)
    (changed : select [x,y] u ≠ select [x,y] w) : UniformSlots r allow mark u x y := by
  obtain ⟨tag,bit,marked⟩ := flip_anchor cap flip
  let n : Node := ⟨x,y,tag⟩
  intro t near i slot bad occ
  apply Classical.byContradiction
  intro ne
  have defic : u.count bad < r := by have := cap bad; omega
  have route : ∃ side : Bool, Near r allow mark u (if side then n.mate else n.owner) t 6 := by
    rcases near with hx | hy
    · exact ⟨false,hx⟩
    · exact ⟨true,hy⟩
  obtain ⟨side,rt⟩ := route
  obtain ⟨keep,s,len,ho,hm,sx,sy,_,kind,labels,capT,test⟩ :=
    canonical_defect cap n bit side t i bad marked rt slot occ defic
  let T := (select keep u).map keep.idxOf
  have mem : T ∈ templates r := Problem455Finite.covered _ _ _
    (capped_length 9 T capT labels) (fun a ha => List.mem_range.mpr (labels a ha))
  obtain ⟨j,eq⟩ := List.get_of_mem mem
  let a : Fin 9 := ⟨keep.idxOf x, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem ho) len⟩
  let b : Fin 9 := ⟨keep.idxOf y, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm) len⟩
  have xa : s.anchor.owner = a.val := sx
  have yb : s.anchor.mate = b.val := sy
  have fm : markNode s.anchor = pairMark a b := by
    unfold markNode pairMark
    rw [xa,yb]
  have tc : Holds r allow (pairMark a b) T (s.query r) := fm ▸ test
  let idx : Index r allow := ⟨j,a,b,eq.symm ▸ capT,
    s, keep.idxOf bad,kind,xa,yb,eq.symm ▸ tc⟩
  have proj := marked_test valid keep idx eq.symm
  change select [keep.idxOf x, keep.idxOf y] _ = select [keep.idxOf x, keep.idxOf y] _ at proj
  rw [← binary_select_map keep u ho hm, ← binary_select_map keep w ho hm] at proj
  have kept' (word : W) (c : Nat) (hc : c ∈ select [x,y] word) : c ∈ keep := by
    rcases (by simpa using kept hc : c = x ∨ c = y) with h|h
    · exact h ▸ ho
    · exact h ▸ hm
  have decoded := congrArg (List.map (decode keep)) proj
  dsimp only [n] at decoded
  exact changed (by simpa only [decode_map (kept' u),decode_map (kept' w)] using decoded)

abbrev noMark : Marking := fun _ _ => False

theorem pull_walk {r allow mark u v} (mv : P455Closure.Move r allow noMark u v)
    (t : Nat) (p : List Step) (w : Walk r allow mark v t p) : Walk r allow mark u t p := by
  have w0 : Walk r allow noMark v t p := remark_walk t p w
  apply remark_walk (mark := noMark) t p
  clear w
  induction p generalizing t with
  | nil => trivial
  | cons bc tail ih => exact ⟨(query_invariant mv _).mpr w0.1, ih _ w0.2⟩

theorem uniform_variant {r allow mark u v x y}
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u v)
    (uf : UniformSlots r allow mark u x y) : UniformSlots r allow mark v x y := by
  apply path.transport uf
  intro w z mv old t near i slot b occ
  have pull {s} (h : Near r allow mark z s t 6) : Near r allow mark w s t 6 := by
    obtain ⟨p,wa,ep,len⟩ := h
    exact ⟨p,pull_walk mv s p wa,ep,len⟩
  exact (mv.count_eq b).symm.trans (old t (near.imp pull pull) i slot b ((mv.slot_iff t i b slot).mpr occ))

theorem crossed_at_variant {r allow mark T} (capT : P455Quotient.Cap r T)
    (u : W) (capU : P455Closure.Cap r u) (x y : Nat) (flip : ClosedFlip r allow u x y)
    (u₀ w : W) (cap₀ : P455Closure.Cap r u₀) (identity : Identity r allow u₀ w)
    (flip₀ : ClosedFlip r allow u₀ x y) (changed : select [x,y] u₀ ≠ select [x,y] w)
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ u)
    (h : Nat → W) (val : Nat → P455Quotient.Q (rules r allow mark) T)
    (reps : ∀ a ∈ ruleWord r allow mark u x y, P455Quotient.ofWord (rules r allow mark) T (h a) = val a)
    (live : P455Quotient.eval (rules r allow mark) capT val (ruleWord r allow mark u x y) ≠
            P455Quotient.zero (rules r allow mark) T)
    (ts : Tiles) (c : Certificate) (valid : Holds r allow mark T (c.query r ts))
    (second mate : Bool) (cross : Crosses (markedRecord c second) h x y) :
    let names := retained r allow mark u x y
    let v := ruleWord r allow mark u x y
    let d := donor v h r
    let a := startLabel c second mate
    ∃ seed z l k, (seed = x ∨ seed = y) ∧ Supplies v h r seed a ∧
      P455Quotient.Variant (rules r allow mark) T z ∧ z = l ++ v.flatMap h ++ k ∧
      Holds r allow mark z (c.query r ts) ∧ SourceEvidence r allow ts v h seed c ∧
      (Compressed r u → Holds r allow (sourceMarks d c) u ((transferred d c).query r ts)) ∧
      ∀ p : List Step, p.length ≤ 6 → Walk r allow mark z a p →
        Walk r allow mark u seed (relabel d p) ∧ endpoint seed (relabel d p) = d (endpoint a p) ∧
        (relabel d p).length = p.length ∧ d (endpoint a p) ∈ names ∧
        Supplies v h r (d (endpoint a p)) (endpoint a p) ∧ Supplies u h r (d (endpoint a p)) (endpoint a p) :=
  crossed_gadget capT u capU x y flip
    (uniform_variant path (uniform_of_identity cap₀ identity flip₀ changed))
    h val reps live ts c valid second mate cross

end P455SlotSaturation

end

/- Begin Problem455EdgeProduct (from finite-semigroup-identity-bases). -/
section




namespace P455EdgeProduct
open P455Witness P455Paths P455EdgeSource P455EdgeProjection P455PortReflection P455CertificateReach
open P455DefectRename P455SlotProduct Problem455.Slots
open P455FirstRewrite (Model)
abbrev W := List Nat

def words (r : Nat) := Problem455Finite.wordsUpTo (List.range 14) (14*r)

def marks (a b c d : Nat) (x y : Nat) := (x = a ∧ y = b) ∨ (x = c ∧ y = d)

structure Index (r : Nat) (allow : Tag → Prop) (ts : Tiles) where
  num : Fin (words r).length
  a : Fin 14
  b : Fin 14
  c : Fin 14
  d : Fin 14
  cap : P455Closure.Cap r ((words r).get num)
  test : ∃ e : EdgeCertificate, e.a.owner = a.val ∧ e.a.mate = b.val ∧
    e.b.owner = c.val ∧ e.b.mate = d.val ∧
    (∀ x : Nat, x ∈ (words r).get num ↔ x ∈ names ts e) ∧
    Holds r allow (marks a b c d) ((words r).get num) (e.query ts)

def Index.T (i : Index r allow ts) := (words r).get i.num
def Index.R (i : Index r allow ts) := rules r allow (marks i.a i.b i.c i.d)
abbrev Carrier (r : Nat) (allow : Tag → Prop) (ts : Tiles) :=
  (i : Index r allow ts) → P455Quotient.Q i.R i.T

def product (r : Nat) (allow : Tag → Prop) (ts : Tiles) : Model (Carrier r allow ts) where
  op := fun u v i => P455Quotient.mul i.R i.cap (u i) (v i)
  unit := fun i => P455Quotient.ofWord i.R i.T []
  assoc := fun u v w => funext (fun i => P455Quotient.mul_assoc i.R i.cap (u i) (v i) (w i))
  oneL := fun u => funext (fun i => (P455Quotient.unit_laws i.R i.cap (u i)).1)
  oneR := fun u => funext (fun i => (P455Quotient.unit_laws i.R i.cap (u i)).2)

theorem observed {r allow ts u w} (valid : (product r allow ts).Valid u w)
    (i : Index r allow ts) (h : Nat → W) :
    P455Quotient.ofWord i.R i.T (u.flatMap h) = P455Quotient.ofWord i.R i.T (w.flatMap h) := by
  let val : Nat → Carrier r allow ts := fun x j => P455Quotient.ofWord j.R j.T (h x)
  have comp (z : W) : (product r allow ts).eval val z i = P455Quotient.ofWord i.R i.T (z.flatMap h) := by
    induction z with
    | nil => rfl
    | cons a z ih =>
      change P455Quotient.mul i.R i.cap (val a i) _ = _
      rw [ih]; rfl
  exact (comp u).symm.trans ((congrFun (valid val) i).trans (comp w))

theorem names_send (f : Nat → Nat) (ts : Tiles) (e : EdgeCertificate) :
    names ts (sendEdge f e) = (names ts e).map f := by
  cases rr : ts.right e.a.tag <;> cases dd : ts.bottom e.a.tag <;>
    cases ll : ts.left e.a.tag <;> cases uu : ts.top e.a.tag <;>
    simp [names,nodes,candidates,sendEdge,sendNode,roles,rr,dd,ll,uu,List.filter_cons]

/-- At either endpoint of a true identity the complete 1,0 edge test
    forces both marked binary projections to agree with the opposite
    word. The opposite word is arbitrary. -/
theorem endpoint_observed {r allow mark ts u w} (cap : P455Closure.Cap r u)
    (valid : (product r allow ts).Valid u w) (e : EdgeCertificate)
    (ok : Holds r allow mark u (e.query ts)) :
    select [e.a.owner,e.a.mate] u = select [e.a.owner,e.a.mate] w ∧
    select [e.b.owner,e.b.mate] u = select [e.b.owner,e.b.mate] w := by
  let keep := names ts e
  let T := template ts e u
  let f := keep.idxOf
  obtain ⟨ct,namesT,cert⟩ := canonical_edge cap ts e ok
  have hr : 0 < r := by have h : e.a.tag.length + 16 = r := ok.1.2.1; omega
  have exactT (x : Nat) : x ∈ T ↔ x ∈ names ts (sendEdge f e) := by
    rw [names_send]
    constructor
    · intro h; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact List.mem_map_of_mem (kept hz)
    · intro h; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      apply List.mem_map_of_mem
      apply List.count_pos_iff.mp
      change 0 < (select keep u).count z
      rw [P455DefectProjection.select_count keep u z hz,saturated cap ts e ok hz]
      exact hr
  have low (a : Nat) (h : a ∈ keep) : f a < 14 :=
    Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem h) (names_bound ts e)
  have ao := covered (ts := ts) (e := e) .anchor e.a.owner (by simp [roles])
  have am := covered (ts := ts) (e := e) .anchor e.a.mate (by simp [roles])
  have bo := covered (ts := ts) (e := e) .successor e.b.owner (by simp [roles])
  have bm := covered (ts := ts) (e := e) .successor e.b.mate (by simp [roles])
  let a : Fin 14 := ⟨_,low _ ao⟩
  let b : Fin 14 := ⟨_,low _ am⟩
  let c : Fin 14 := ⟨_,low _ bo⟩
  let d : Fin 14 := ⟨_,low _ bm⟩
  have lowT (x : Nat) (h : x ∈ T) := (namesT x h).1
  obtain ⟨j,eq⟩ := List.get_of_mem (Problem455Finite.covered (List.range 14) _ T
    (capped_length _ T ct lowT) (fun x h => List.mem_range.mpr (lowT x h)))
  let i : Index r allow ts := ⟨j,a,b,c,d,eq.symm ▸ ct,sendEdge f e,rfl,rfl,rfl,rfl,
    eq.symm ▸ exactT,eq.symm ▸ cert⟩
  have comp := observed valid i (image keep)
  rw [image_word,image_word] at comp
  have sameT : T = i.T := eq.symm
  change P455Quotient.ofWord i.R i.T T = _ at comp
  rw [sameT] at comp
  have good : P455Quotient.Good i.R i.T i.T := ⟨_,.refl _,[],[],by simp⟩
  have path := ((P455Quotient.same_nonzero_class i.R good).mp comp).2
  have recover (x y : Nat) (hx : x ∈ keep) (hy : y ∈ keep) (markPair : marks a b c d (f x) (f y)) :
      select [x,y] u = select [x,y] w := by
    have pr := path.transport (P := fun z => select [f x,f y] i.T = select [f x,f y] z) rfl
      (fun mv old => old.trans (mv.marked_proj _ _ markPair))
    rw [← sameT] at pr
    change select [keep.idxOf x,keep.idxOf y] ((select keep u).map keep.idxOf) = _ at pr
    rw [← binary_select_map keep u hx hy,← binary_select_map keep w hx hy] at pr
    have k (z : W) (j : Nat) (mem : j ∈ select [x,y] z) : j ∈ keep := by
      rcases (by simpa using kept mem : j=x ∨ j=y) with rfl|rfl <;> assumption
    simpa only [decode_map (k u),decode_map (k w)] using congrArg (List.map (decode keep)) pr
  exact ⟨recover _ _ ao am (.inl ⟨rfl,rfl⟩),recover _ _ bo bm (.inr ⟨rfl,rfl⟩)⟩

end P455EdgeProduct

end

/- Begin Problem455PaddedWord (from finite-semigroup-identity-bases). -/
section



namespace P455PaddedWord
open P455PaddedPorts P455PaddedMatchings P455RectangleRank
abbrev W := List Nat

def matching (h w : Nat) : Nat → List Block
  | 0 => horizontal h w false
  | 1 => horizontal h w true
  | 2 => vertical h w false
  | 3 => vertical h w true
  | _+4 => wrap (w*h)

def portChunks (h w n : Nat) :=
  (List.range n).flatMap fun k => letters (matching h w k)

def tagPhase (t : Nat) (tag : Nat → List Bool) (k : Nat) :=
  (List.range t).flatMap (mutableCell fun i => (tag i)[k]?.getD false)

def columnCells (h w : Nat) := (List.range h).flatMap fun y => (List.range w).map (idAt w y)

def suffix (h w k : Nat) (tag : Nat → List Bool) : W :=
  (List.range k).flatMap (tagPhase (w*h) tag) ++ (columnCells h w).flatMap roles

def middle (h w k : Nat) (tag : Nat → List Bool) : W := portChunks h w 5 ++ suffix h w k tag
def tail (t : Nat) : W := (List.range t).flatMap (mutableCell (constant false))

theorem matching_unique {h w : Nat} (size : 1<w*h) (k : Nat) :
    ((matching h w k).flatMap cells).Nodup := by
  cases k with
  | zero => exact horizontal_unique .. 
  | succ k => cases k with
    | zero => exact horizontal_unique ..
    | succ k => cases k with
      | zero => exact vertical_unique ..
      | succ k => cases k with
        | zero => exact vertical_unique ..
        | succ k => exact wrap_unique size

theorem matching_cells {h w : Nat} (size : 1<w*h) (k i : Nat) :
    i∈(matching h w k).flatMap cells ↔ i<w*h := by
  cases k with
  | zero => exact horizontal_cells ..
  | succ k => cases k with
    | zero => exact horizontal_cells ..
    | succ k => cases k with
      | zero => exact vertical_cells ..
      | succ k => cases k with
        | zero => exact vertical_cells ..
        | succ k => exact wrap_cells size i

theorem columns_eq (h w : Nat) :
    columnCells h w=(horizontal h w false).flatMap cells := by
  change _ = (lines h w false (idAt w)).flatMap cells
  simp [columnCells,lines,List.flatMap_assoc,line_cells]

theorem columns_unique (h w : Nat) : (columnCells h w).Nodup := by
  rw [columns_eq]; exact horizontal_unique ..

theorem columns_cells (h w i : Nat) : i∈columnCells h w ↔ i<w*h := by
  rw [columns_eq]; exact horizontal_cells ..

end P455PaddedWord

end

/- Begin Problem455RetainedVariant (from finite-semigroup-identity-bases). -/
section

/- Retention is relative to the chosen marked component only through
   mark-independent contact observations. Both live orientations use
   exactly the same literal names and the same numerical gap naming. -/
namespace P455RetainedVariant
open P455Witness P455Paths P455CrossedSupport P455SlotSaturation P455Compression
open Problem455.Slots

theorem near_move {r allow mark u v} (mv : P455Closure.Move r allow noMark u v) (a t J : Nat) :
    Near r allow mark u a t J ↔ Near r allow mark v a t J := by
  constructor
  · rintro ⟨p,w,e,len⟩; exact ⟨p,pull_walk mv.symm _ _ w,e,len⟩
  · rintro ⟨p,w,e,len⟩; exact ⟨p,pull_walk mv _ _ w,e,len⟩

theorem needed_move {r allow mark u v} (mv : P455Closure.Move r allow noMark u v) (x y b : Nat) :
    Needed r allow mark u x y b ↔ Needed r allow mark v x y b := by
  have ball (t) : InBall r allow mark u x y t ↔ InBall r allow mark v x y t :=
    or_congr (near_move mv x t 6) (near_move mv y t 6)
  apply or_congr (ball b)
  constructor
  · rintro ⟨t,i,nb,sl,oc⟩; exact ⟨t,i,(ball t).mp nb,sl,(mv.slot_iff t i b sl).mp oc⟩
  · rintro ⟨t,i,nb,sl,oc⟩; exact ⟨t,i,(ball t).mpr nb,sl,(mv.slot_iff t i b sl).mpr oc⟩

theorem same_retained {r allow mark u v} (mv : P455Closure.Move r allow noMark u v) (x y : Nat) :
    (retained r allow mark u x y).Perm (retained r allow mark v x y) := by
  classical
  have perm : u.Perm v := List.perm_iff_count.mpr mv.count_eq
  unfold retained
  have pred : (fun b => decide (Needed r allow mark u x y b)) =
              (fun b => decide (Needed r allow mark v x y b)) := by
    funext b; simp [(needed_move mv x y b : Needed r allow mark u x y b ↔ _)]
  rw [pred]
  exact perm.filter _

theorem sum_perm {s t : W} (h : s.Perm t) : s.sum = t.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem pieces_perm (w : W) {s t : W} (perm : s.Perm t) : pieces s w = pieces t w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a ∈ s
    · simp [pieces,h,perm.mem_iff.mp h,ih]
    · have ht : a ∉ t := fun m => h (perm.mem_iff.mpr m)
      simp [pieces,h,ht,ih]

theorem small_congr_names (w : W) {s t : W} (perm : s.Perm t) : small w s = small w t := by
  simp only [small,base,sum_perm perm,pieces_perm w perm]

theorem retained_remark {r allow mark mark' u x y} :
    retained r allow mark u x y = retained r allow mark' u x y := by
  classical
  have near (a b : Nat) (m m' : Marking) (h : Near r allow m u a b 6) : Near r allow m' u a b 6 := by
    obtain ⟨p,w,ep,len⟩ := h
    exact ⟨p,P455SourceFamilies.remark_walk a p w,ep,len⟩
  have ball (b : Nat) (m m' : Marking) (h : InBall r allow m u x y b) : InBall r allow m' u x y b :=
    h.imp (near _ _ _ _) (near _ _ _ _)
  have need (a : Nat) (m m' : Marking) (h : Needed r allow m u x y a) : Needed r allow m' u x y a := by
    rcases h with h|⟨t,i,h,hi,occ⟩
    · exact .inl (ball _ _ _ h)
    · exact .inr ⟨t,i,ball _ _ _ h,hi,occ⟩
  unfold retained
  apply List.filter_congr
  intro b _
  simp [show Needed r allow mark u x y b ↔ Needed r allow mark' u x y b from ⟨need _ _ _,need _ _ _⟩]

end P455RetainedVariant

end

/- Begin Problem455ProfileComponent (from finite-semigroup-identity-bases). -/
section




namespace P455ProfileComponent
open P455Witness P455Closure P455SlotProduct P455SlotSaturation Problem455.Slots
abbrev W := List Nat

theorem profile_support (a b : Nat) (tag : Tag) (bit : Bool) {z : Nat}
    (m : z ∈ profile a b tag bit) : z = a ∨ z = b := by
  rw [← profile_eq] at m
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
  cases c <;> simp

theorem profile_length (a b : Nat) (tag : Tag) (bit : Bool) :
    (profile a b tag bit).length = 2 * (tag.length + 16) := by
  cases bit <;> simp [profile,pair,profile_prefix_length] <;> omega

theorem profile_cap {a b : Nat} (ne : a ≠ b) (tag : Tag) (bit : Bool) :
    Cap (tag.length + 16) (profile a b tag bit) := by
  intro x
  have tagct (x : Nat) : (tag.flatMap (pair a b)).count x ≤ tag.length := by
    induction tag with
    | nil => simp
    | cons f tag ih =>
      cases f <;> by_cases xa : a=x <;> by_cases xb : b=x <;>
        simp [List.flatMap_cons,pair,List.count_cons,beq_iff_eq,xa,xb,ne,Ne.symm ne] at * <;> omega
  have cp := tagct x
  cases bit <;> by_cases xa : a=x <;> by_cases xb : b=x <;>
    simp [profile,profilePrefix,pair,List.replicate_succ,List.count_cons,beq_iff_eq,xa,xb,ne,Ne.symm ne] at * <;> omega

def frame (a b : Nat) (tag : Tag) : Frame Nat :=
  ⟨a,[],[],b,tag,(fixedPhases tag).map (fun token => ([],token)),[],[],[]⟩

theorem frame_core (a b : Nat) (tag : Tag) (bit : Bool) :
    (frame a b tag).core bit = profile a b tag bit := by
  have md (ls : List Bool) : (ls.map (fun token => (([] : W),token))).flatMap
      (fun e => e.1 ++ (if e.2 then [b] else [a])) = ls.map (fun k => if k then b else a) := by
    induction ls with
    | nil => rfl
    | cons c ls ih => cases c <;> simp [List.flatMap_cons, ih] at *
  rw [← profile_eq]
  cases bit <;> simp [Frame.core,Frame.early,Frame.mid,Frame.pair,Frame.p,Frame.q,frame,
    Frame.profileWord,Frame.profileBits,md,phasePair,List.append_assoc]

theorem forward {r allow a b tag} (ne : a ≠ b) (length : tag.length+16 = r)
    (allowed : allow tag) (bit : Bool) :
    Move r allow noMark (profile a b tag bit) (profile a b tag (!bit)) := by
  let f := frame a b tag
  have cp : Cap r (profile a b tag bit) := length ▸ profile_cap ne tag bit
  have cf : Cap r ([] ++ f.core bit ++ []) := by simpa [f,frame_core] using cp
  refine ⟨f,bit,[],[],f.valid_of_capped_shape (by change r = 16+tag.length; omega) allowed
     (by simp [f,frame,List.map_map,Function.comp_def]) (by simp [f,frame,Frame.p])
     (by simp [f,frame,Frame.q]) (by simpa [f,frame,Frame.p,Frame.q] using ne)
     (by simp [noMark]) bit [] [] cf,by simp [f,frame_core],by simp [f,frame_core],cp⟩

theorem variants {r allow a b tag} (ne : a ≠ b) (length : tag.length+16 = r)
    (allowed : allow tag) (bit : Bool) (u : W) :
    P455Quotient.Variant (rules r allow noMark) (profile a b tag bit) u ↔
      ∃ v : Bool, u = profile a b tag v := by
  constructor
  · intro path
    have supp (x : Nat) (inU : x ∈ u) : x=a ∨ x=b := by
      have ct := P455Quotient.count_walk (rules r allow noMark) path x
      exact profile_support a b tag bit (List.count_pos_iff.mp (ct ▸ List.count_pos_iff.mpr inU))
    have selfU : select [a,b] u = u := by apply List.filter_eq_self.mpr; simpa using supp
    have selfT : select [a,b] (profile a b tag bit) = profile a b tag bit := by
      apply List.filter_eq_self.mpr
      intro x h; simpa using profile_support a b tag bit h
    have typed' := path.transport (P := fun z => typed z a b tag) ⟨bit,selfT⟩
      (fun mv yes => (mv.typed_iff a b tag ne length).mp yes)
    simpa [typed,selfU] using typed'
  · rintro ⟨v,rfl⟩
    cases bit <;> cases v
    · exact .refl _
    · exact .snoc (.refl _) (forward ne length allowed false)
    · exact .snoc (.refl _) (forward ne length allowed true)
    · exact .refl _

theorem factors {r allow a b tag} (ne : a ≠ b) (length : tag.length+16 = r)
    (allowed : allow tag) (bit : Bool) (u : W) :
    P455Quotient.Good (rules r allow noMark) (profile a b tag bit) u ↔
      ∃ v : Bool, P455Quotient.Factor u (profile a b tag v) := by
  constructor
  · rintro ⟨w,p,f⟩; obtain ⟨v,rfl⟩ := (variants ne length allowed bit w).mp p; exact ⟨v,f⟩
  · rintro ⟨v,f⟩; exact ⟨_,(variants ne length allowed bit _).mpr ⟨v,rfl⟩,f⟩

theorem move_size {r allow mark} {u v : W} (h : Move r allow mark u v) : 2*r ≤ u.length := by
  obtain ⟨f,t,l,k,ok,rfl,_,cp⟩ := h
  have pr := f.cross_projection ok t l k cp f.pHead f.qLast (by simp [Frame.p]) (by simp [Frame.q])
  have small := List.length_filter_le (fun a => decide (a=f.pHead ∨ a=f.qLast)) (l ++ f.core t ++ k)
  rw [pr,profile_eq,profile_length] at small
  have eq := ok.1
  omega

theorem proper_singleton {r allow a b tag bit u v} (live : P455Quotient.Good (rules r allow noMark)
    (profile a b tag bit) u) (short : u.length < 2*r) :
    P455Quotient.ofWord (rules r allow noMark) (profile a b tag bit) u =
      P455Quotient.ofWord (rules r allow noMark) (profile a b tag bit) v ↔ u=v := by
  constructor
  · intro eq
    have path := ((P455Quotient.same_nonzero_class _ live).mp eq).2
    exact path.transport (P := fun z => u=z) rfl (fun mv e => by
      subst_vars; have := move_size mv; omega)
  · rintro rfl; rfl

theorem classes {r allow a b tag} (ne : a ≠ b) (length : tag.length+16 = r)
    (allowed : allow tag) (bit : Bool) (u v : W) :
    let R := rules r allow noMark
    let T := profile a b tag bit
    P455Quotient.ofWord R T u = P455Quotient.ofWord R T v ↔ u=v ∨
      ((∃ i : Bool, u = profile a b tag i) ∧ (∃ j : Bool, v = profile a b tag j)) ∨
      (¬ (∃ i : Bool, P455Quotient.Factor u (profile a b tag i)) ∧
       ¬ (∃ j : Bool, P455Quotient.Factor v (profile a b tag j))) := by
  let R := rules r allow noMark
  let T := profile a b tag bit
  change P455Quotient.ofWord R T u = P455Quotient.ofWord R T v ↔ _
  constructor
  · intro eq
    by_cases valid : P455Quotient.Good R T u
    · by_cases short : u.length < 2*r
      · exact .inl ((proper_singleton valid short).mp eq)
      · obtain ⟨i,L,K,e⟩ := (factors ne length allowed bit u).mp valid
        have lens := congrArg List.length e
        simp only [profile_length,length,List.length_append] at lens
        have lk : L=[] ∧ K=[] := ⟨List.length_eq_zero_iff.mp (by omega),List.length_eq_zero_iff.mp (by omega)⟩
        have full : u = profile a b tag i := by simpa [lk.1,lk.2] using e.symm
        have path := ((P455Quotient.same_nonzero_class _ valid).mp eq).2
        rw [full] at path
        exact .inr (.inl ⟨⟨i,full⟩,(variants ne length allowed i v).mp path⟩)
    · have dead : ¬ P455Quotient.Good R T v := by
        intro g; exact valid (((P455Quotient.same_nonzero_class _ g).mp eq.symm).1)
      exact .inr (.inr ⟨fun h => valid ((factors ne length allowed bit u).mpr h),
        fun h => dead ((factors ne length allowed bit v).mpr h)⟩)
  · rintro (rfl|⟨⟨i,rfl⟩,⟨j,rfl⟩⟩|⟨du,dv⟩)
    · rfl
    · have live (b' : Bool) : P455Quotient.Good R T (profile a b tag b') :=
        (factors ne length allowed bit _).mpr ⟨b',[],[],by simp⟩
      exact (P455Quotient.same_nonzero_class _ (live i)).mpr
        ⟨live j,(variants ne length allowed i _).mpr ⟨j,rfl⟩⟩
    · apply Quotient.sound; exact .inl ⟨fun gu => du ((factors ne length allowed bit u).mp gu),
        fun gv => dv ((factors ne length allowed bit v).mp gv)⟩

end P455ProfileComponent

end

/- Begin Problem455GridRows (from finite-semigroup-identity-bases). -/
section



namespace P455GridRows
open P455Witness P455Paths Problem455.Slots

/-- Horizontal and vertical compatible tile pairs obey the flags in the
    machine construction. The bare `Tiles` structure does not impose them. -/
structure Laws (ts : Tiles) : Prop where
  horiz : ∀ a b, ts.horizontal a b →
    ts.right a=false ∧ ts.left b=false ∧ ts.top a=ts.top b ∧
    ts.bottom a=ts.bottom b ∧ ts.oddRow a=ts.oddRow b ∧ ts.oddColumn b= !ts.oddColumn a
  vert : ∀ a b, ts.vertical a b →
    ts.bottom a=false ∧ ts.top b=false ∧ ts.left b=ts.left a ∧
    ts.right b=ts.right a ∧ ts.oddColumn b=ts.oddColumn a ∧ ts.oddRow b= !ts.oddRow a

def Arrow (r : Nat) (allow : Tag → Prop) (mark : Marking) (w : W) (ts : Tiles) (e : EdgeCertificate) :=
  Holds r allow mark w (typedNode e.a) ∧ Holds r allow mark w (typedNode e.b) ∧
  Holds r allow mark w (localCert ts e) ∧ Holds r allow mark w (chosenSuccessor ts e)

def Functional (r : Nat) (allow : Tag → Prop) (mark : Marking) (w : W) (ts : Tiles) (a : Node) :=
  ∀ (d : Dir) (b c : Node), Holds r allow mark w (neighbor ts a b d) →
    Holds r allow mark w (neighbor ts a c d) → b=c

theorem active {r allow mark w q b} (h : Holds r allow mark w (flagQ (!b) q))
    (off : b=false) : Holds r allow mark w q := by simpa only [off,Bool.not_false,flagQ,if_true] using h

/-- The diagonal must be the down-neighbor of the already visited right-hand
    upper cell. No functionality on either of the two proposed lower cells. -/
theorem descend_pair {r allow mark w ts} (law : Laws ts) (x y : EdgeCertificate)
    (hX : Holds r allow mark w (localCert ts x)) (hY : Holds r allow mark w (localCert ts y))
    (fx : Functional r allow mark w ts x.a) (fy : Functional r allow mark w ts y.a)
    (edge : Holds r allow mark w (rightward ts x.a y.a)) (nb : ts.bottom x.a.tag=false) :
    Holds r allow mark w (downward ts x.a x.down) ∧
    Holds r allow mark w (downward ts y.a y.down) ∧
    Holds r allow mark w (rightward ts x.down y.down) := by
  have lawH := law.horiz _ _ edge.1
  have nr := lawH.1
  have ny : ts.bottom y.a.tag=false := lawH.2.2.2.1.symm.trans nb
  have square : Holds r allow mark w (downward ts x.right x.diagonal) ∧
      Holds r allow mark w (rightward ts x.down x.diagonal) := by
    simpa [flagQ,nr,nb,Holds] using hX.2.2.2.2.1
  have toY := fx .right x.right y.a (active hX.1 nr) edge
  have downY := active hY.2.2.1 ny
  have d : x.diagonal = y.down := fy .down _ _ (toY ▸ square.1) downY
  exact ⟨active hX.2.2.1 nb,downY,d ▸ square.2⟩

theorem enters_down {r allow mark w ts} (e : EdgeCertificate) (arr : Arrow r allow mark w ts e)
    (endRow : endOfRow ts e.a = true) (notBottom : ts.bottom e.a.tag = false) : e.b = e.down := by
  have suc := arr.2.2.2
  simp only [chosenSuccessor,endRow,notBottom,Bool.and_false,Bool.false_eq_true,if_false,if_true] at suc
  exact suc.1.symm

theorem goes_right {r allow mark w ts} (e : EdgeCertificate) (arr : Arrow r allow mark w ts e)
    (odd : ts.oddRow e.a.tag=false) (right : ts.right e.a.tag=false) :
    Holds r allow mark w (rightward ts e.a e.b) := by
  have endRow : endOfRow ts e.a = false := by simp [endOfRow,odd,right]
  have suc := arr.2.2.2
  simp only [chosenSuccessor,endRow,Bool.false_and,Bool.false_eq_true,if_false,odd] at suc
  exact suc.1 ▸ active arr.2.2.1.1 right

theorem goes_left {r allow mark w ts} (e : EdgeCertificate) (arr : Arrow r allow mark w ts e)
    (odd : ts.oddRow e.a.tag=true) (left : ts.left e.a.tag=false) :
    Holds r allow mark w (rightward ts e.b e.a) := by
  have endRow : endOfRow ts e.a = false := by simp [endOfRow,odd,left]
  have suc := arr.2.2.2
  simp only [chosenSuccessor,endRow,Bool.false_and,Bool.false_eq_true,if_false,odd,if_true] at suc
  exact suc.1 ▸ active arr.2.2.1.2.1 left

/-- An arbitrary candidate row is forced onto the cycle once its first cell
    is known to lie there. Induction obtains functionality from the trace
    before identifying its next cell. Width one is n=0. -/
theorem trace_row {r allow mark w ts} (law : Laws ts) (atCell : Nat → EdgeCertificate)
    (arrow : ∀ i, Arrow r allow mark w ts (atCell i))
    (continuous : ∀ i, (atCell i).b=(atCell (i+1)).a)
    (functional : ∀ i, Functional r allow mark w ts (atCell i).a)
    (row : Nat → Node) (n start : Nat) (odd : Bool)
    (init : (atCell start).a=row 0)
    (rowOdd : ∀ j, j≤n → ts.oddRow (row j).tag=odd)
    (links : ∀ j, j<n → Holds r allow mark w
      (if odd then rightward ts (row (j+1)) (row j) else rightward ts (row j) (row (j+1)))) :
    ∀ j, j≤n → (atCell (start+j)).a=row j := by
  intro j
  induction j with
  | zero => intro _; exact init
  | succ j ih =>
    intro le
    have here := ih (by omega)
    have p : ts.oddRow (atCell (start+j)).a.tag=odd := here ▸ rowOdd j (by omega)
    have one := links j (by omega)
    have eq : (atCell (start+j)).b=row (j+1) := by
      cases odd with
      | false =>
        have R : Holds r allow mark w (rightward ts (atCell (start+j)).a (row (j+1))) := here ▸ one
        have next := goes_right _ (arrow (start+j)) p (law.horiz _ _ R.1).1
        exact functional _ .right _ _ next R
      | true =>
        have L : Holds r allow mark w (rightward ts (row (j+1)) (atCell (start+j)).a) := here ▸ one
        have next := goes_left _ (arrow (start+j)) p (law.horiz _ _ L.1).2.1
        exact functional _ .left _ _ next L
    exact (continuous _).symm.trans eq

/-- Positive left-to-right ordering of a nonbottom upper row; its cells are
    given by positions in the trace. This yields the entire lower right chain
    and its vertical links, even before the new row is known to be on the trace. -/
theorem lower_row {r allow mark w ts} (law : Laws ts) (atCell : Nat → EdgeCertificate)
    (arrow : ∀ i, Arrow r allow mark w ts (atCell i))
    (functional : ∀ i, Functional r allow mark w ts (atCell i).a)
    (index : Nat → Nat) (n : Nat)
    (edges : ∀ j, j<n → Holds r allow mark w (rightward ts (atCell (index j)).a (atCell (index (j+1))).a))
    (nonbottom : ∀ j, j≤n → ts.bottom (atCell (index j)).a.tag=false) :
    (∀ j, j≤n → Holds r allow mark w (downward ts (atCell (index j)).a (atCell (index j)).down)) ∧
    (∀ j, j<n → Holds r allow mark w (rightward ts (atCell (index j)).down (atCell (index (j+1))).down)) := by
  refine ⟨fun j hj => active (arrow (index j)).2.2.1.2.2.1 (nonbottom _ hj),?_⟩
  intro j hj
  exact (descend_pair law _ _ (arrow _).2.2.1 (arrow _).2.2.1
    (functional _) (functional _) (edges j hj) (nonbottom j (by omega))).2.2


/-- Turn a directed indexed comparison in the actual word into a strict
    numerical rank. Every stamped occurrence appears in just one position. -/
theorem idx_lt (a b : Event) (ls : List Event) (nd : ls.Nodup)
    (sub : [a,b].Sublist ls) : ls.idxOf a < ls.idxOf b := by
  induction ls with
  | nil => cases sub
  | cons x ls ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    cases sub with
    | cons _ sub =>
      have hitA : a ∈ ls := sub.subset (by simp)
      have hitB : b ∈ ls := sub.subset (by simp)
      have xa : x ≠ a := fun eq => fresh (eq ▸ hitA)
      have xb : x ≠ b := fun eq => fresh (eq ▸ hitB)
      simpa only [List.idxOf_cons,cond_eq_if,beq_iff_eq,if_neg xa,if_neg xb,
        if_neg (Ne.symm xa),if_neg (Ne.symm xb),Nat.add_lt_add_iff_right] using ih distinct sub
    | cons_cons _ sub =>
      have hit : b ∈ ls := sub.subset List.mem_cons_self
      have ab : a ≠ b := fun eq => fresh (eq ▸ hit)
      simp [List.idxOf_cons,cond_eq_if,beq_iff_eq,ab,Ne.symm ab]

def position (w : W) (a : Node) := (events w).idxOf (a.owner,0)
def Return (ts : Tiles) (e : EdgeCertificate) :=
  endOfRow ts e.a && ts.bottom e.a.tag

theorem forward_increases {r allow mark w ts} (e : EdgeCertificate)
    (arr : Arrow r allow mark w ts e) (forward : Return ts e=false) :
    position w e.a < position w e.b := by
  have h := arr.2.2.2
  change (endOfRow ts e.a && ts.bottom e.a.tag)=false at forward
  simp only [chosenSuccessor,forward,Bool.false_eq_true,if_false] at h
  exact idx_lt _ _ _ (stamp_unique _ _) h.2.2

/-- On an indefinitely continued trace of genuine arrows (in particular a
    repeated directed cycle), a return occurs beyond every starting index. -/
theorem later_return {r allow mark w ts} (atCell : Nat → EdgeCertificate)
    (arrow : ∀ i, Arrow r allow mark w ts (atCell i))
    (continuous : ∀ i, (atCell i).b=(atCell (i+1)).a) (start : Nat) :
    ∃ offset, Return ts (atCell (start+offset))=true := by
  apply Classical.byContradiction
  intro none
  have forward (j) : Return ts (atCell (start+j))=false := by
    cases e : Return ts (atCell (start+j)) with
    | false => rfl
    | true => exact (none ⟨j,e⟩).elim
  have grows (j) : j ≤ position w (atCell (start+j)).a := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have inc := forward_increases _ (arrow _) (forward j)
      rw [continuous] at inc
      exact Nat.lt_of_le_of_lt ih inc
  have impossible := grows ((events w).length+1)
  have bound (z : Event) : (events w).idxOf z ≤ (events w).length := by
    by_cases h : z ∈ events w
    · exact Nat.le_of_lt (List.idxOf_lt_length_of_mem h)
    · exact Nat.le_of_eq (List.idxOf_eq_length h)
  have c := bound ((atCell (start+((events w).length+1))).a.owner,0)
  unfold position at impossible
  omega

theorem return_target {r allow mark w ts} (e : EdgeCertificate) (arr : Arrow r allow mark w ts e)
    (back : Return ts e=true) :
    ts.top e.b.tag=true ∧ ts.left e.b.tag=true ∧ ts.oddRow e.b.tag=false ∧ ts.oddColumn e.b.tag=false := by
  have h := arr.2.2.2
  change (endOfRow ts e.a && ts.bottom e.a.tag)=true at back
  simp only [chosenSuccessor,back,if_true] at h
  simpa [and_assoc,P455Witness.Holds] using h.1

/-- Column reached after j snake steps in a row with last column n. -/
def column (n : Nat) (odd : Bool) (j : Nat) := if odd then n-j else j

/-- Descend from the traveled end of a nonbottom row, reverse direction, and
    identify each prospective cell in the lower row with its actual trace
    index. Only the old row is initially known to be on the trace. -/
theorem advance_row {r allow mark w ts} (law : Laws ts) (atCell : Nat → EdgeCertificate)
    (arrow : ∀ i, Arrow r allow mark w ts (atCell i))
    (continuous : ∀ i, (atCell i).b=(atCell (i+1)).a)
    (functional : ∀ i, Functional r allow mark w ts (atCell i).a)
    (index : Nat → Nat) (n : Nat) (odd : Bool)
    (edges : ∀ j, j<n → Holds r allow mark w (rightward ts (atCell (index j)).a (atCell (index (j+1))).a))
    (nonbottom : ∀ j, j≤n → ts.bottom (atCell (index j)).a.tag=false)
    (parity : ∀ j, j≤n → ts.oddRow (atCell (index j)).a.tag=odd)
    (left : ts.left (atCell (index 0)).a.tag=true) (right : ts.right (atCell (index n)).a.tag=true) :
    let last := column n (!odd) 0
    let start := index last+1
    ∀ j, j≤n → (atCell (start+column n (!odd) j)).a=(atCell (index j)).down := by
  let last := column n (!odd) 0
  let start := index last+1
  let row (j : Nat) := (atCell (index (column n (!odd) j))).down
  have lastBound : last≤n := by cases odd <;> simp [last,column]
  have ending : endOfRow ts (atCell (index last)).a=true := by
    rw [endOfRow,parity last lastBound]
    cases odd <;> simp_all only [last,column,Bool.not_false,Bool.not_true,if_true,
      Bool.false_eq_true,if_false,Nat.sub_zero]
  obtain ⟨v,h⟩ := lower_row law atCell arrow functional index n edges nonbottom
  have init : (atCell start).a=row 0 :=
    (continuous _).symm.trans (enters_down _ (arrow _) ending (nonbottom _ lastBound))
  have rowOdd (j) (le : j≤n) : ts.oddRow (row j).tag= !odd := by
    have c : column n (!odd) j ≤ n := by cases odd <;> simp [column,le,Nat.sub_le]
    exact (law.vert _ _ (v _ c).1).2.2.2.2.2.trans (congrArg Bool.not (parity _ c))
  have adjacent (j) (le : j<n) : Holds r allow mark w
      (if !odd then rightward ts (row (j+1)) (row j) else rightward ts (row j) (row (j+1))) := by
    cases odd with
    | true => exact h j le
    | false =>
      have u := h (n-(j+1)) (by omega)
      have ix : n-(j+1)+1=n-j := by omega
      simpa only [row,column,Bool.not_false,if_true,ix] using u
  have trace := trace_row law atCell arrow continuous functional row n start (!odd) init rowOdd adjacent
  dsimp only
  intro j le
  have c : column n (!odd) j ≤ n := by cases odd <;> simp [column,le,Nat.sub_le]
  have twice : column n (!odd) (column n (!odd) j)=j := by cases odd <;> simp [column] <;> omega
  simpa only [row,twice,start,last] using trace (column n (!odd) j) c

end P455GridRows

end

/- Begin Problem455CatalogueBounds (from finite-semigroup-identity-bases). -/
section

/- Exact finite witness search for the two-mark catalogue. Syntactically
   unused fields are unbounded in the Lean index. Every successful
   witness has a representative using only occurring names and admitted
   tags, even when nodes and labels alias. -/
namespace P455CatalogueBounds
open P455Witness P455Paths P455CertificateReach P455EdgeProjection Problem455.Slots
abbrev W := List Nat

def canonical (ts : Tiles) (e : EdgeCertificate) : EdgeCertificate :=
  ⟨e.a,e.b,if ts.right e.a.tag then e.a else e.right,
    if ts.left e.a.tag then e.a else e.left,if ts.bottom e.a.tag then e.a else e.down,
    if ts.top e.a.tag then e.a else e.up,
    if ts.right e.a.tag || ts.bottom e.a.tag then e.a else e.diagonal⟩

theorem query_canonical (ts : Tiles) (e : EdgeCertificate) :
    (canonical ts e).query ts = e.query ts := by
  cases rr : ts.right e.a.tag <;> cases ll : ts.left e.a.tag <;>
    cases dd : ts.bottom e.a.tag <;> cases uu : ts.top e.a.tag <;> cases oo : ts.oddRow e.a.tag <;>
      simp [canonical,EdgeCertificate.query,localCert,chosenSuccessor,endOfRow,flagQ,rr,ll,dd,uu,oo]

theorem names_canonical (ts : Tiles) (e : EdgeCertificate) : names ts (canonical ts e)=names ts e := by
  cases rr : ts.right e.a.tag <;> cases ll : ts.left e.a.tag <;>
    cases dd : ts.bottom e.a.tag <;> cases uu : ts.top e.a.tag <;>
      simp [canonical,names,nodes,candidates,rr,ll,dd,uu,List.filter_cons]

def fields (e : EdgeCertificate) := [e.a,e.b,e.right,e.left,e.down,e.up,e.diagonal]

theorem original_active (ts : Tiles) (e : EdgeCertificate) {a : Node}
    (h : a∈fields (canonical ts e)) : Active ts e a := by
  simp only [fields,canonical,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
  · exact .anchor
  · exact .successor
  · cases f : ts.right e.a.tag <;> simp only [f,Bool.false_eq_true,if_false,if_true]
    · exact .right f
    · exact .anchor
  · cases f : ts.left e.a.tag <;> simp only [f,Bool.false_eq_true,if_false,if_true]
    · exact .left f
    · exact .anchor
  · cases f : ts.bottom e.a.tag <;> simp only [f,Bool.false_eq_true,if_false,if_true]
    · exact .down f
    · exact .anchor
  · cases f : ts.top e.a.tag <;> simp only [f,Bool.false_eq_true,if_false,if_true]
    · exact .up f
    · exact .anchor
  · cases rr : ts.right e.a.tag <;> cases dd : ts.bottom e.a.tag <;>
      simp only [rr,dd,Bool.or_false,Bool.or_true,Bool.false_eq_true,if_false,if_true]
    · exact .diagonal rr dd
    all_goals exact .anchor

def pool (w : W) (tags : List Tag) := w.flatMap (fun x => w.flatMap (fun y => tags.map (Node.mk x y)))

theorem record_in_pool {r allow mark w} (tags : List Tag) (finiteTags : ∀ t,allow t → t ∈ tags)
    (node : Node) (valid : Holds r allow mark w (typedNode node)) : node ∈ pool w tags := by
  obtain ⟨_,_,yes,bit,pr⟩ := valid
  have mem (z : Nat) (side : z=node.owner ∨ z=node.mate) : z∈w := by
    have m : z ∈ select [node.owner,node.mate] w := by
      rw [pr]; rcases side with rfl|rfl <;> simp [profile,profilePrefix]
    exact (List.mem_filter.mp m).1
  exact List.mem_flatMap.mpr ⟨node.owner,mem _ (.inl rfl),List.mem_flatMap.mpr
    ⟨node.mate,mem _ (.inr rfl),List.mem_map.mpr ⟨node.tag,finiteTags _ yes,rfl⟩⟩⟩

/-- The exact name-set side condition and both marked name-pairs are
    kept. Arbitrary unused original nodes need not be encoded or bounded. -/
theorem bounded_edge {r allow mark ts w} (cap : P455Closure.Cap r w)
    (tags : List Tag) (finiteTags : ∀ t,allow t → t∈tags) (e : EdgeCertificate)
    (read : Holds r allow mark w (e.query ts)) :
    ∃ c : EdgeCertificate, c.a=e.a ∧ c.b=e.b ∧ names ts c=names ts e ∧
      Holds r allow mark w (c.query ts) ∧ ∀ n ∈ fields c, n ∈ pool w tags := by
  exact ⟨canonical ts e,rfl,rfl,names_canonical ..,(query_canonical ts e) ▸ read,
    fun n mem => record_in_pool tags finiteTags n (active_owner cap ts e read (original_active ts e mem)).2⟩

/-- A catalogue position and its literal template are interchangeable for
    duplicate-free finite alphabets, including all five alphabets used by
    the concrete model. Distinct isomorphic templates remain separate. -/
theorem words_nodup {α : Type} (alphabet : List α) (nd : alphabet.Nodup) (bound : Nat) :
    (Problem455Finite.wordsUpTo alphabet bound).Nodup := by
  induction bound with
  | zero => simp [Problem455Finite.wordsUpTo]
  | succ n ih =>
    apply List.nodup_cons.mpr
    constructor
    · simp [List.mem_flatMap]
    · apply List.pairwise_flatMap.mpr
      constructor
      · intro a _
        exact ih.map (fun _ _ eq => (List.cons.inj eq).2)
      · apply nd.imp
        intro a b ab x hx y hy same
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
        exact ab (List.cons.inj same).1

theorem bounded_functionality {r allow ts mark w} (tags : List Tag)
    (finiteTags : ∀ t,allow t → t∈tags) (f : FunctionalityCertificate)
    (ok : Holds r allow mark w (f.query ts)) :
    f.anchor ∈ pool w tags ∧ f.b ∈ pool w tags ∧ f.c ∈ pool w tags := by
  exact ⟨record_in_pool tags finiteTags _ (marked_typed ok.1),
    record_in_pool tags finiteTags _ (neighbor_target_record ok.2.1),
    record_in_pool tags finiteTags _ (neighbor_target_record ok.2.2.1)⟩

end P455CatalogueBounds

end

/- Begin Problem455PaddedCounts (from finite-semigroup-identity-bases). -/
section


namespace P455PaddedWord
open P455PaddedMatchings P455PaddedPorts P455RectangleRank Problem455.Slots

theorem cell_role {i a : Nat} (h : a∈roles i) : a=owner i ∨ a=mate i := by simpa [roles] using h

theorem absent_other {i j a : Nat} (r : a∈roles i) (different : i≠j) : a∉roles j := by
  intro m; have p := cell_role r; have q := cell_role m; unfold owner mate at p q; omega

theorem range_count (i t : Nat) : (List.range t).count i=(if i<t then 1 else 0) := by
  by_cases h : i<t
  · simp [h,count_one List.nodup_range (List.mem_range.mpr h)]
  · simp [h,List.count_eq_zero.mpr (fun m=>h (List.mem_range.mp m))]

theorem weighted (f : Nat→List Nat) (i a v : Nat) (s : List Nat)
    (w : ∀ j,(f j).count a=(if j=i then v else 0)) : (s.flatMap f).count a=v*s.count i := by
  induction s with
  | nil => simp
  | cons j s ih =>
    by_cases e : j=i
    · subst j; simp [List.flatMap_cons,List.count_append,w,ih,List.count_cons,Nat.mul_add,Nat.add_comm]
    · simp [List.flatMap_cons,List.count_append,w,ih,List.count_cons,e,Ne.symm e]

theorem private_counts (i a : Nat) (role : a∈roles i) (t : Nat) :
    ((List.range t).flatMap privateCell).count a=if i<t then 3 else 0 := by
  have ne : owner i≠mate i := by unfold owner mate; omega
  have ct (j : Nat) : (privateCell j).count a=if j=i then 3 else 0 := by
    by_cases e : j=i
    · subst j; rcases cell_role role with rfl|rfl <;> simp [privateCell,List.count_cons,ne,Ne.symm ne]
    · have no := absent_other role (Ne.symm e)
      have no' : a∉privateCell j := by simpa [roles,privateCell,or_assoc,or_left_comm,or_comm] using no
      simp [List.count_eq_zero.mpr no',e]
  rw [weighted _ _ _ _ _ ct,range_count]; split <;> simp

theorem mutable_counts (i a : Nat) (role : a∈roles i) (bits : Nat→Bool) (t : Nat) :
    ((List.range t).flatMap (mutableCell bits)).count a=if i<t then 1 else 0 := by
  have ne : owner i≠mate i := by unfold owner mate; omega
  have ct (j : Nat) : (mutableCell bits j).count a=if j=i then 1 else 0 := by
    by_cases e : j=i
    · subst j; rcases cell_role role with rfl|rfl <;> cases b : bits i <;> simp [mutableCell,b,List.count_cons,ne,Ne.symm ne]
    · have no := absent_other role (Ne.symm e)
      have no' : a∉mutableCell bits j := by cases b : bits j <;> simpa [roles,mutableCell,b,or_comm] using no
      simp [List.count_eq_zero.mpr no',e]
  rw [weighted _ _ _ _ _ ct,range_count,Nat.one_mul]

theorem port_count {h w : Nat} (size : 1<w*h) (q i a : Nat) (role : a∈roles i) :
    (letters (matching h w q)).count a=if i<w*h then 2 else 0 := by
  rw [letters,count_role _ i a (cell_role role),count_phase]
  by_cases e : i<w*h
  · simp [e,count_one (matching_unique size q) ((matching_cells size q i).mpr e)]
  · simp [e,List.count_eq_zero.mpr (fun m=> e ((matching_cells size q i).mp m))]

theorem select_roles (s : List Nat) (i : Nat) :
    select (roles i) (s.flatMap roles)=(List.replicate (s.count i) (roles i)).flatten := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.flatMap_cons,select_append,ih]
    by_cases e : a=i
    · subst a; simp [roles,select,List.count_cons,List.replicate_succ]
    · have no := select_nil (roles i) (roles a) (fun _ h => absent_other h e)
      simp [no,List.count_cons,e,Ne.symm e]

theorem match_projection {h w : Nat} (size : 1<w*h) (q i : Nat) (lt : i<w*h) :
    select (roles i) (letters (matching h w q))=roles i++roles i := by
  rw [letters,select_roles,count_phase,count_one (matching_unique size q) ((matching_cells size q i).mpr lt)]
  simp

theorem count_uniform (xs : List Nat) (a v : Nat) (f : Nat→List Nat)
    (each : ∀ j∈xs,(f j).count a=v) : (xs.flatMap f).count a=xs.length*v := by
  induction xs with
  | nil => simp
  | cons j t ih =>
    simp [List.flatMap_cons,List.count_append,each j List.mem_cons_self,
      ih (fun x hx=>each x (List.mem_cons_of_mem _ hx)),Nat.add_mul,Nat.add_comm]

theorem chunks_count {h w : Nat} (size : 1<w*h) (q i a : Nat) (role : a∈roles i) :
    (portChunks h w q).count a=q*(if i<w*h then 2 else 0) := by
  unfold portChunks
  rw [count_uniform _ _ _ _ (fun j _ => port_count size j i a role),List.length_range]

theorem suffix_count {h w k : Nat} (tag : Nat→List Bool) (i a : Nat) (role : a∈roles i) :
    (suffix h w k tag).count a=if i<w*h then k+1 else 0 := by
  unfold suffix
  have ct (j : Nat) : (tagPhase (w*h) tag j).count a = if i<w*h then 1 else 0 := mutable_counts i a role _ _
  rw [List.count_append,count_uniform (List.range k) a _ (tagPhase (w*h) tag) (fun j _ => ct j),
    List.length_range,count_role _ i a (cell_role role)]
  by_cases e : i<w*h
  · simp [e,count_one (columns_unique h w) ((columns_cells h w i).mpr e)]
  · simp [e,List.count_eq_zero.mpr (fun m=> e ((columns_cells h w i).mp m))]

theorem word_count {h w k : Nat} (size : 1<w*h) (tag : Nat→List Bool) (bits : Nat→Bool)
    (i a : Nat) (role : a∈roles i) :
    (word (w*h) (middle h w k tag) (tail (w*h)) bits).count a=if i<w*h then k+16 else 0 := by
  simp only [word,middle,tail,List.count_append,private_counts i a role,chunks_count size 5 i a role,
    suffix_count tag i a role,mutable_counts i a role]
  split <;> omega

theorem capped {h w k : Nat} (size : 1<w*h) (tag : Nat→List Bool) (bits : Nat→Bool) :
    P455Quotient.Cap (k+16) (word (w*h) (middle h w k tag) (tail (w*h)) bits) := by
  intro a
  have role : a∈roles (a/2) := by simp only [roles,List.mem_cons,List.not_mem_nil,or_false,owner,mate]; omega
  rw [word_count size tag bits _ a role]
  split <;> omega

end P455PaddedWord

end

/- Begin Problem455SingletonEvaluation (from finite-semigroup-identity-bases). -/
section




namespace P455SingletonEvaluation
open P455Witness P455ContactLift P455CrossedSupport P455SourceFamilies P455SourceTheorem
open P455MarkedPath P455SlotSaturation P455SlotProduct P455RetainedVariant P455Compression
open P455Uncrossed P455PortReflection P455EdgeSource Problem455.Slots
abbrev W := List Nat

def Matches (n : Node) (x y : Nat) :=
  (n.owner = x ∧ n.mate = y) ∨ (n.owner = y ∧ n.mate = x)

def MarksOnly (mark : Marking) (c : Certificate) :=
  ∀ a b, mark a b → ∃ s : Bool, Matches (markedRecord c s) a b

theorem designated_marks (c : Certificate) : MarksOnly (sourceMarks id c) c := by
  intro a b hit
  cases c with
  | slot s => exact ⟨false,.inl ⟨hit.1.symm,hit.2.symm⟩⟩
  | functionality f => exact ⟨false,.inl ⟨hit.1.symm,hit.2.symm⟩⟩
  | edge e =>
    rcases hit with h|h
    · exact ⟨false,.inl ⟨h.1.symm,h.2.symm⟩⟩
    · exact ⟨true,.inl ⟨h.1.symm,h.2.symm⟩⟩

theorem pick_cross {c h mark x y} (only : MarksOnly mark c)
    (hit : ∃ a ∈ h x, ∃ b ∈ h y, mark a b ∨ mark b a) :
    ∃ s, Crosses (markedRecord c s) h x y := by
  obtain ⟨a,ax,b,by',ab|ba⟩ := hit
  · obtain ⟨s,⟨p,q⟩|⟨p,q⟩⟩ := only a b ab
    · exact ⟨s,.inl ⟨p ▸ ax,q ▸ by'⟩⟩
    · exact ⟨s,.inr ⟨p ▸ by',q ▸ ax⟩⟩
  · obtain ⟨s,⟨p,q⟩|⟨p,q⟩⟩ := only b a ba
    · exact ⟨s,.inr ⟨p ▸ by',q ▸ ax⟩⟩
    · exact ⟨s,.inl ⟨p ▸ ax,q ▸ by'⟩⟩

def Violation (r : Nat) (allow : Tag → Prop) (ts : Tiles) (w : W) (x y : Nat) :=
  ∃ (c : Certificate) (s : Bool), Matches (markedRecord c s) x y ∧
    Holds r allow (sourceMarks id c) w (c.query r ts)

theorem changed_anchor (c : Certificate) (s : Bool) (d : Nat → Nat) :
    markedRecord (transferred d c) s = sendNode d (markedRecord c s) := by
  cases c <;> cases s <;> rfl

theorem reindexed_marks (c : Certificate) (d : Nat → Nat) :
    sourceMarks id (transferred d c) = sourceMarks d c := by cases c <;> rfl

theorem compare_uniform {r allow mark T} (capT : P455Quotient.Cap r T)
    (ts : Tiles) (c : Certificate) (only : MarksOnly mark c)
    (tester : Holds r allow mark T (c.query r ts))
    (f : P455Closure.Frame Nat) (l k : W) (x y : Nat) (hp : f.p = [x]) (hq : f.q = [y])
    (fv : f.Valid r allow noMark) (capF : P455Closure.Cap r (side f l k false))
    (u₀ : W) (uf : UniformSlots r allow mark u₀ x y)
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ (side f l k false))
    (cmp : Compressed r (side f l k false))
    (val : Nat → P455Quotient.Q (rules r allow mark) T)
    (diff : P455Quotient.eval (rules r allow mark) capT val (ruleWord r allow noMark (side f l k false) x y) ≠
      P455Quotient.eval (rules r allow mark) capT val (ruleWord r allow noMark (side f l k true) x y)) :
    ∃ b : Bool, Violation r allow ts (side f l k b) x y := by
  let u := side f l k
  let R := rules r allow mark
  let names := retained r allow noMark (u false) x y
  have mv : P455Closure.Move r allow noMark (u false) (u true) := ⟨f,false,l,k,fv,rfl,rfl,capF⟩
  have cbit (b : Bool) : P455Closure.Cap r (u b) := by cases b; exact capF; exact mv.cap_right
  have fc (b : Bool) : ClosedFlip r allow (u b) x y := ⟨f,b,l,k,hp,hq,fv,rfl⟩
  obtain ⟨hr,cx,cy,_⟩ := flip_counts capF (fc false)
  have hi : 0 < r := by omega
  have hx : x ∈ names := mem_retained.mpr ⟨List.count_pos_iff.mp (cx.symm ▸ hi),.inl (.inl (P455Paths.near_self ..))⟩
  have hy : y ∈ names := mem_retained.mpr ⟨List.count_pos_iff.mp (cy.symm ▸ hi),.inl (.inr (P455Paths.near_self ..))⟩
  obtain ⟨g,L,K,gp,gq,gv,both,_⟩ := P455CompressedFrame.canonical_pair f l k names hx hy hp hq fv false capF
  have perm (b : Bool) : names.Perm (retained r allow noMark (u b) x y) := by
    cases b
    · exact List.Perm.refl _
    · exact same_retained mv x y
  have eq0 (b : Bool) : ruleWord r allow noMark (u b) x y = side g L K b :=
    (small_congr_names _ (perm b).symm).trans (both b)
  have eqm (b : Bool) : ruleWord r allow mark (u b) x y = side g L K b := by
    unfold ruleWord; rw [retained_remark (mark' := noMark)]; exact eq0 b
  have neq : P455Quotient.eval R capT val (side g L K false) ≠ P455Quotient.eval R capT val (side g L K true) := by
    rw [← eq0,← eq0]; exact diff
  obtain ⟨b,live,⟨h,represent⟩,_⟩ := difference_live_representatives capT g L K val neq
  have reps := fun a ha => (represent a ha).2
  have nd : P455Quotient.eval R capT val (side g L K b) ≠ P455Quotient.eval R capT val (side g L K (!b)) := by
    cases b
    · exact neq
    · exact Ne.symm neq
  obtain ⟨s,cs⟩ := pick_cross only (difference_crosses capT g L K b x y gp gq gv val h reps nd)
  let v := ruleWord r allow mark (u b) x y
  have repv : ∀ a ∈ v, P455Quotient.ofWord R T (h a) = val a := by rw [show v = _ from eqm b]; exact reps
  have livev : P455Quotient.eval R capT val v ≠ P455Quotient.zero R T := by rw [show v = _ from eqm b]; exact live
  have pb : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ (u b) := by
    cases b; exact path; exact .snoc path mv
  have cb : Compressed r (u b) := by
    cases b
    · exact cmp
    · intro a z link
      exact cmp a z ((Problem455BlockBridge.move_link mv a z).mpr link)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,read,_⟩ := crossed_gadget capT (u b) (cbit b) x y (fc b)
    (uniform_variant pb uf) h val repv livev ts c tester s false cs
  let names' := retained r allow mark (u b) x y
  obtain ⟨_,ax,ay,_⟩ := flip_counts (cbit b) (fc b)
  have eqNames : names.Perm names' := by
    change names.Perm (retained r allow mark (u b) x y)
    rw [retained_remark (mark' := noMark)]; exact perm b
  have xcnt : v.count x = r := (counts_retained _ _ _ (eqNames.mem_iff.mp hx)).trans ax
  have ycnt : v.count y = r := (counts_retained _ _ _ (eqNames.mem_iff.mp hy)).trans ay
  have ev := P455Quotient.eval_rep R capT val v h repv
  have good := (P455Quotient.nonzero_iff R).mp (ev ▸ livev)
  have cap := P455Quotient.good_cap R capT good
  let d := donor v h r
  refine ⟨b,transferred d c,s,?_,?_⟩
  · rw [changed_anchor]
    rcases cs with ⟨o,m⟩|⟨o,m⟩
    · exact .inl ⟨donor_eq hi cap ⟨xcnt,o⟩,donor_eq hi cap ⟨ycnt,m⟩⟩
    · exact .inr ⟨donor_eq hi cap ⟨ycnt,o⟩,donor_eq hi cap ⟨xcnt,m⟩⟩
  · rw [reindexed_marks]; exact read cb

theorem compare {r allow mark T} (capT : P455Quotient.Cap r T)
    (ts : Tiles) (c : Certificate) (only : MarksOnly mark c)
    (tester : Holds r allow mark T (c.query r ts))
    (f : P455Closure.Frame Nat) (l k : W) (x y : Nat) (hp : f.p = [x]) (hq : f.q = [y])
    (fv : f.Valid r allow noMark) (capF : P455Closure.Cap r (side f l k false))
    (u₀ w : W) (cap₀ : P455Closure.Cap r u₀) (identity : Identity r allow u₀ w)
    (flip₀ : ClosedFlip r allow u₀ x y) (changed : select [x,y] u₀ ≠ select [x,y] w)
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ (side f l k false))
    (cmp : Compressed r (side f l k false))
    (val : Nat → P455Quotient.Q (rules r allow mark) T)
    (diff : P455Quotient.eval (rules r allow mark) capT val (ruleWord r allow noMark (side f l k false) x y) ≠
      P455Quotient.eval (rules r allow mark) capT val (ruleWord r allow noMark (side f l k true) x y)) :
    ∃ b : Bool, Violation r allow ts (side f l k b) x y :=
  compare_uniform capT ts c only tester f l k x y hp hq fv capF u₀
    (uniform_of_identity cap₀ identity flip₀ changed) path cmp val diff

end P455SingletonEvaluation

end

/- Begin Problem455GridAssembly (from finite-semigroup-identity-bases). -/
section



namespace P455GridAssembly
open P455GridRows P455Witness Problem455.Slots
abbrev W := List Nat

structure Rectangle (allow : Tag → Prop) (ts : Tiles) where
  height : Nat
  width : Nat
  tile : Nat → Nat → Tag
  allowed : ∀ i j, i ≤ height → j ≤ width → allow (tile i j)
  horiz : ∀ i j, i ≤ height → j < width → ts.horizontal (tile i j) (tile i (j+1))
  vert : ∀ i j, i < height → j ≤ width → ts.vertical (tile i j) (tile (i+1) j)
  left : ∀ i j, i ≤ height → j ≤ width → (ts.left (tile i j) = true ↔ j=0)
  right : ∀ i j, i ≤ height → j ≤ width → (ts.right (tile i j) = true ↔ j=width)
  top : ∀ i j, i ≤ height → j ≤ width → (ts.top (tile i j) = true ↔ i=0)
  bottom : ∀ i j, i ≤ height → j ≤ width → (ts.bottom (tile i j) = true ↔ i=height)

structure Row {r : Nat} {allow : Tag → Prop} {mark : Marking} {w : W} (ts : Tiles)
    (c : Nat → EdgeCertificate) (s n : Nat) (odd : Bool) : Prop where
  parity : ∀ j, j≤n → ts.oddRow (c (s+column n odd j)).a.tag=odd
  left : ts.left (c (s+column n odd 0)).a.tag=true
  right : ts.right (c (s+column n odd n)).a.tag=true
  links : ∀ j, j<n → Holds r allow mark w
    (rightward ts (c (s+column n odd j)).a (c (s+column n odd (j+1))).a)

theorem min_bounded (p : Nat → Prop) (j : Nat) (yes : p j) :
    ∃ a, p a ∧ ∀ b, b<a → ¬ p b := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases e : ∃ k, k < j ∧ p k
    · obtain ⟨k,lt,ok⟩ := e
      exact ih k lt ok
    · exact ⟨j,yes,fun b lt pb => e ⟨b,lt,pb⟩⟩

theorem right_step {r allow mark w ts} (c : Nat → EdgeCertificate)
    (arr : ∀ i, Arrow r allow mark w ts (c i)) (cont : ∀ i,(c i).b=(c (i+1)).a)
    (i : Nat) (p : ts.oddRow (c i).a.tag=false) (q : ts.right (c i).a.tag=false) :
    Holds r allow mark w (rightward ts (c i).a (c (i+1)).a) := by
  have ending : endOfRow ts (c i).a=false := by simp [endOfRow,p,q]
  have hs := (arr i).2.2.2
  simp only [chosenSuccessor,ending,Bool.false_and,Bool.false_eq_true,if_false,p] at hs
  have h := (arr i).2.2.1.1
  simp only [q,Bool.not_false,flagQ,if_true] at h
  rw [← cont, ← hs.1]
  exact h

theorem first_row {r allow mark w ts} (law : Laws ts) (c : Nat → EdgeCertificate)
    (arr : ∀ i, Arrow r allow mark w ts (c i)) (cont : ∀ i,(c i).b=(c (i+1)).a)
    (s : Nat) (left : ts.left (c s).a.tag=true) (par : ts.oddRow (c s).a.tag=false) :
    ∃ n, @Row r allow mark w ts c s n false := by
  obtain ⟨j,ret⟩ := later_return c arr cont s
  have parity (a) (before : ∀ k, k<a → ts.right (c (s+k)).a.tag≠true) :
      ts.oddRow (c (s+a)).a.tag=false := by
    induction a with
    | zero => simpa using par
    | succ a ih =>
      have p := ih (fun k lt => before k (by omega))
      have q : ts.right (c (s+a)).a.tag=false := by
        have n := before a (by omega)
        cases b : ts.right (c (s+a)).a.tag <;> simp_all
      have step := right_step c arr cont (s+a) p q
      exact (law.horiz _ _ step.1).2.2.2.2.1.symm.trans p
  have hasRight : ∃ a, ts.right (c (s+a)).a.tag=true := by
    apply Classical.byContradiction; intro missing
    have noR (a) : ts.right (c (s+a)).a.tag≠true := fun ok => missing ⟨a,ok⟩
    have p := parity j (fun k _ => noR k)
    have q : ts.right (c (s+j)).a.tag=false := by
      cases b : ts.right (c (s+j)).a.tag <;> simp_all
    simp [Return,endOfRow,p,q] at ret
  obtain ⟨a,ha⟩ := hasRight
  obtain ⟨n,last,prior⟩ := min_bounded (fun i => ts.right (c (s+i)).a.tag=true) a ha
  refine ⟨n,?_,?_,?_,?_⟩
  · intro k le; exact parity k (fun b lt => prior b (by omega))
  · simpa [column] using left
  · exact last
  · intro k lt
    have p := parity k (fun b lb => prior b (by omega))
    have q : ts.right (c (s+k)).a.tag=false := by
      have off := prior k lt
      cases b : ts.right (c (s+k)).a.tag <;> simp_all
    exact right_step c arr cont (s+k) p q

theorem row_const (n : Nat) (f : Nat → Bool) (step : ∀ j, j<n → f j = f (j+1)) :
    ∀ j, j≤n → f j = f 0 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih => intro le; exact (step j (by omega)).symm.trans (ih (by omega))

theorem next_row {r allow mark w ts} (law : Laws ts) (c : Nat → EdgeCertificate)
    (arr : ∀ i, Arrow r allow mark w ts (c i)) (cont : ∀ i,(c i).b=(c (i+1)).a)
    (funct : ∀ i, Functional r allow mark w ts (c i).a)
    {s n odd} (row : @Row r allow mark w ts c s n odd)
    (nonbottom : ∀ j, j≤n → ts.bottom (c (s+column n odd j)).a.tag=false) :
    @Row r allow mark w ts c (s+n+1) n (!odd) ∧
    ∀ j, j≤n → Holds r allow mark w
      (downward ts (c (s+column n odd j)).a (c ((s+n+1)+column n (!odd) j)).a) := by
  let ix (j : Nat) := s+column n odd j
  have tr := advance_row law c arr cont funct ix n odd row.links nonbottom row.parity row.left row.right
  have en : ix (column n (!odd) 0)=s+n := by cases odd <;> simp [ix,column]
  simp only [en] at tr
  obtain ⟨vs,hs⟩ := lower_row law c arr funct ix n row.links nonbottom
  have down (j : Nat) (le : j≤n) : Holds r allow mark w
      (downward ts (c (ix j)).a (c ((s+n+1)+column n (!odd) j)).a) := by
    rw [tr j le]; exact vs j le
  refine ⟨⟨?_,?_,?_,?_⟩,down⟩
  · intro j le
    exact (law.vert _ _ (down j le).1).2.2.2.2.2.trans (congrArg Bool.not (row.parity _ le))
  · exact (law.vert _ _ (down 0 (by omega)).1).2.2.1.trans row.left
  · exact (law.vert _ _ (down n (by omega)).1).2.2.2.1.trans row.right
  · intro j lt; rw [tr j (by omega),tr (j+1) (by omega)]; exact hs _ lt

/-- A suffix of a rectangle indexed by its specified first row. Only this
    first row may be top. Its actual top flag is supplied by the trace. -/
structure Strip (allow : Tag → Prop) (ts : Tiles) (n : Nat) (first : Nat → Tag) where
  h : Nat
  t : Nat → Nat → Tag
  head : ∀ j, j≤n → t 0 j=first j
  ok : ∀ i j, i≤h → j≤n → allow (t i j)
  horizontal : ∀ i j, i≤h → j<n → ts.horizontal (t i j) (t i (j+1))
  vertical : ∀ i j, i<h → j≤n → ts.vertical (t i j) (t (i+1) j)
  l : ∀ i j, i≤h → j≤n → (ts.left (t i j)=true ↔ j=0)
  r : ∀ i j, i≤h → j≤n → (ts.right (t i j)=true ↔ j=n)
  b : ∀ i j, i≤h → j≤n → (ts.bottom (t i j)=true ↔ i=h)
  noTop : ∀ i j, 0<i → i≤h → j≤n → ts.top (t i j)=false

theorem build {r allow mark w ts} (law : Laws ts) (c : Nat → EdgeCertificate)
    (arr : ∀ i, Arrow r allow mark w ts (c i)) (cont : ∀ i,(c i).b=(c (i+1)).a)
    (funct : ∀ i, Functional r allow mark w ts (c i).a)
    (J : Nat) (ret : Return ts (c J)=true) (fuel : Nat) :
    ∀ s n odd, s≤J → J-s≤fuel → @Row r allow mark w ts c s n odd →
    Nonempty (Strip allow ts n (fun j => (c (s+column n odd j)).a.tag)) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro s n odd bound time row
    let tag (j : Nat) := (c (s+column n odd j)).a.tag
    have ok (j : Nat) : allow (tag j) := (arr _).1.2.2.1
    have H (j) (lt : j<n) : ts.horizontal (tag j) (tag (j+1)) := (row.links j lt).1
    have L (j) (le : j≤n) : ts.left (tag j)=true ↔ j=0 := by
      cases j with
      | zero => simp [tag,row.left]
      | succ j => simp [(law.horiz _ _ (H j (by omega))).2.1]
    have R (j) (le : j≤n) : ts.right (tag j)=true ↔ j=n := by
      by_cases eq : j=n
      · subst j; simp [tag,row.right]
      · have lt : j<n := by omega
        simp [(law.horiz _ _ (H j lt)).1,eq]
    have B := row_const n (fun j => ts.bottom (tag j)) (fun j lt => (law.horiz _ _ (H j lt)).2.2.2.1)
    cases bot : ts.bottom (tag 0) with
    | true =>
      refine ⟨⟨0,fun _ => tag,fun _ _ => rfl,fun _ j _ _ => ok j,
        fun _ j _ lt => H j lt,fun _ _ lt _ => by omega,fun _ j _ => L j,
        fun _ j _ => R j,?_,fun _ _ pos le _ => by omega⟩⟩
      intro i j il jl
      have bi := (B j jl).trans bot
      simp [bi,Nat.le_zero.mp il]
    | false =>
      have nonbottom (j : Nat) (le : j≤n) : ts.bottom (tag j)=false := (B j le).trans bot
      have nextLe : s+n+1≤J := by
        apply Classical.byContradiction; intro short
        have small : J-s≤n := by omega
        let j := column n odd (J-s)
        have inRow : j≤n := by cases odd <;> simp [j,column,small,Nat.sub_le]
        have atJ : s+column n odd j=J := by cases odd <;> simp [j,column] <;> omega
        have off := nonbottom j inRow
        change ts.bottom (c (s+column n odd j)).a.tag=false at off
        rw [atJ] at off
        simp [Return,off] at ret
      obtain ⟨low,V⟩ := next_row law c arr cont funct row nonbottom
      obtain ⟨below⟩ := ih (J-(s+n+1)) (by omega) (s+n+1) n (!odd) nextLe (by omega) low
      let t : Nat → Nat → Tag
        | 0 => tag
        | i+1 => below.t i
      refine ⟨⟨below.h+1,t,fun _ _ => rfl,?_,?_,?_,?_,?_,?_,?_⟩⟩
      · intro i j le jl; cases i with
        | zero => exact ok j
        | succ i => exact below.ok i j (by omega) jl
      · intro i j le jl; cases i with
        | zero => exact H j jl
        | succ i => exact below.horizontal i j (by omega) jl
      · intro i j lt jl; cases i with
        | zero =>
          change ts.vertical (tag j) (below.t 0 j)
          rw [below.head _ jl]; exact (V j jl).1
        | succ i => exact below.vertical i j (by omega) jl
      · intro i j le jl; cases i with
        | zero => exact L j jl
        | succ i => exact below.l i j (by omega) jl
      · intro i j le jl; cases i with
        | zero => exact R j jl
        | succ i => exact below.r i j (by omega) jl
      · intro i j le jl; cases i with
        | zero => change ts.bottom (tag j)=true ↔ _; simp [nonbottom j jl]
        | succ i => exact (below.b i j (by omega) jl).trans (by omega)
      · intro i j pos le jl
        cases i with
        | zero => omega
        | succ i =>
          cases i with
          | zero =>
            change ts.top (below.t 0 j)=false
            rw [below.head _ jl]; exact (law.vert _ _ (V j jl).1).2.1
          | succ i => exact below.noTop _ j (by omega) (by omega) jl

/-- Any indefinitely continued trace of actual arrows, with directional
    functionality at each visited source, gives a positive legal rectangle.
    The hypotheses only concern the trace in the original word. -/
theorem rectangle_of_trace {r allow mark w ts} (law : Laws ts) (c : Nat → EdgeCertificate)
    (arr : ∀ i, Arrow r allow mark w ts (c i)) (cont : ∀ i,(c i).b=(c (i+1)).a)
    (funct : ∀ i, Functional r allow mark w ts (c i).a) : Nonempty (Rectangle allow ts) := by
  obtain ⟨k,ret⟩ := later_return c arr cont 0
  simp only [Nat.zero_add] at ret
  have start := return_target _ (arr k) ret
  rw [cont] at start
  let s := k+1
  obtain ⟨n,row⟩ := first_row law c arr cont s start.2.1 start.2.2.1
  obtain ⟨off,ending⟩ := later_return c arr cont s
  have tops := row_const n (fun j => ts.top (c (s+j)).a.tag)
    (fun j lt => (law.horiz _ _ (row.links j lt).1).2.2.1)
  obtain ⟨box⟩ := build law c arr cont funct (s+off) ending off s n false (by omega) (by omega) row
  refine ⟨⟨box.h,n,box.t,box.ok,box.horizontal,box.vertical,box.l,box.r,?_,box.b⟩⟩
  intro i j le jl
  cases i with
  | zero =>
    rw [box.head j jl]
    have same := (tops j jl).trans (by simpa [s] using start.1)
    simpa [column] using (show ts.top (c (s+j)).a.tag=true ↔ 0=0 from by simp [same])
  | succ i => simp [box.noTop _ j (by omega) le jl]

end P455GridAssembly

end

/- Begin Problem455PaddedWordSlots (from finite-semigroup-identity-bases). -/
section


namespace P455PaddedWord
open P455PaddedMatchings P455PaddedPorts P455RectangleRank Problem455.Slots P455Witness

def text (h w k : Nat) (tag : Nat→Tag) (bit : Nat→Bool) := word (w*h) (middle h w k tag) (tail (w*h)) bit

theorem range_cut {i n : Nat} (lt : i<n) :
    List.range n=List.range i ++ i :: List.range' (i+1) (n-(i+1)) := by
  have app := List.range'_append_1 (s:=0) (m:=i+1) (n:=n-(i+1))
  rw [show i+1+(n-(i+1))=n by omega] at app
  simpa [←List.range_eq_range',List.range_succ,List.append_assoc] using app.symm

theorem phase_cut {h w k : Nat} (tag : Nat→Tag) (bits : Nat→Bool) (p : Fin 5) :
    ∃ post, text h w k tag bits=
      (((List.range (w*h)).flatMap privateCell) ++ portChunks h w p.val) ++ letters (matching h w p.val) ++ post := by
  let rest := (List.range' (p.val+1) (5-(p.val+1))).flatMap fun a=>letters (matching h w a)
  refine ⟨rest ++ suffix h w k tag ++ (List.range (w*h)).flatMap (mutableCell bits) ++ tail (w*h),?_⟩
  have e : portChunks h w 5 = portChunks h w p.val ++ letters (matching h w p.val) ++ rest := by
    unfold portChunks
    conv => lhs; rw [range_cut p.isLt]
    simp [rest,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  simp [text,word,middle,e,List.append_assoc]

theorem phase_index {h w : Nat} (size : 1<w*h) (p : Fin 5) (i a : Nat)
    (lt : i<w*h) (role : a∈roles i) :
    (((List.range (w*h)).flatMap privateCell) ++ portChunks h w p.val).count a=3+2*p.val := by
  simp only [List.count_append,private_counts i a role,chunks_count size p.val i a role,if_pos lt]; omega

theorem private_cut {h w k : Nat} (tag : Nat→Tag) (bits : Nat→Bool) {i : Nat} (lt : i<w*h) :
    ∃ post,text h w k tag bits=(List.range i).flatMap privateCell ++ privateCell i ++ post := by
  let rest := (List.range' (i+1) (w*h-(i+1))).flatMap privateCell
  refine ⟨rest++middle h w k tag++(List.range (w*h)).flatMap (mutableCell bits)++tail (w*h),?_⟩
  have e : (List.range (w*h)).flatMap privateCell=(List.range i).flatMap privateCell ++ privateCell i ++ rest := by
    conv => lhs; rw [range_cut lt]
    simp [rest,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  simp [text,word,e,List.append_assoc]

theorem small_slots {h w k : Nat} (size : 1<w*h) (tag : Nat→Tag) (bits : Nat→Bool) :
    ∀ a∈text h w k tag bits, ∀ d, slotStart d → Covered (text h w k tag bits) a d := by
  intro a mem d sl
  let i := a/2
  have role : a∈roles i := by simp only [roles,List.mem_cons,List.not_mem_nil,or_false,owner,mate,i]; omega
  have lt : i<w*h := by
    have positive := List.count_pos_iff.mpr mem
    rw [text,word_count size tag bits i a role] at positive
    split at positive <;> omega
  by_cases early : d=0 ∨ d=1
  · obtain ⟨post,cut⟩ := private_cut tag bits lt
    rw [cut]; exact private_slot_bound _ _ i a d role (by simp [private_counts i a role]) early
  · have place : ∃ p : Fin 5, d=3+2*p.val := by
      unfold slotStart at sl
      rcases sl with e|e|e|e|e|e|e
      · exact (early (.inl e)).elim
      · exact (early (.inr e)).elim
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
      · exact ⟨2,e⟩
      · exact ⟨3,e⟩
      · exact ⟨4,e⟩
    obtain ⟨p,rfl⟩ := place
    obtain ⟨post,cut⟩ := phase_cut tag bits p
    rw [cut]; exact matching_slot_bound (matching_unique size _) i a _ role ((matching_cells size _ _).mpr lt)
      (phase_index size p i a lt role)

def node (tag : Nat→Tag) (i : Nat) : Node := ⟨owner i,mate i,tag i⟩

theorem port_iff {h w k : Nat} (size : 1<w*h) (tag : Nat→Tag) (bits : Nat→Bool)
    (allow : Tag→Prop) (mark : Marking) (p : Fin 5) {i j : Nat} (ne : i≠j) (li : i<w*h) (lj : j<w*h) :
    let H := Holds (k+16) allow mark (text h w k tag bits)
    H (orientedPort p.val (node tag i) (node tag j)) ↔ H (typedNode (node tag i)) ∧
      H (typedNode (node tag j)) ∧ H (earlyDisjoint (roles i) (roles j)) ∧ Block.pair i j∈matching h w p.val := by
  obtain ⟨post,cut⟩ := phase_cut tag bits p
  dsimp only
  rw [cut]
  exact oriented_port_iff (by omega) allow mark p _ _ ne (matching_unique size _) ((matching_cells size _ _).mpr li)
    ((matching_cells size _ _).mpr lj) (fun a m=> (List.mem_append.mp m).elim
      (fun x=>phase_index size p i a li x) (fun x=>phase_index size p j a lj x))

end P455PaddedWord

end

/- Begin Problem455GuardProduct (from finite-semigroup-identity-bases). -/
section




namespace P455GuardProduct
open P455Witness P455SlotProduct P455SourceFamilies P455CrossedSupport
open P455PortReflection P455SlotSaturation P455DefectRename P455FirstRewrite
open Problem455.Slots
abbrev W := List Nat

inductive Guard where
  | slot (s : SlotCertificate)
  | func (f : FunctionalityCertificate)

def Guard.anchor : Guard → Node | .slot s => s.anchor | .func f => f.anchor
def Guard.bit : Guard → Bool | .slot s => s.bit | .func f => f.bit
def Guard.isFunc : Guard → Bool | .slot _ => false | .func _ => true
def Guard.query (g : Guard) (r : Nat) (ts : Tiles) : Query := match g with
  | .slot s => s.query r | .func f => f.query ts
def Guard.withBit (g : Guard) (b : Bool) : Guard := match g with
  | .slot s => .slot {s with bit := b} | .func f => .func {f with bit := b}
def width (isFunc : Bool) : Nat := if isFunc then 8 else 43
def words (r : Nat) (kind : Bool) := Problem455Finite.wordsUpTo (List.range (width kind)) (width kind*r)
structure Index (r : Nat) (allow : Tag → Prop) (ts : Tiles) where
  kind : Bool
  pos : Fin (words r kind).length
  a : Fin (width kind)
  b : Fin (width kind)
  cap : P455Closure.Cap r ((words r kind).get pos)
  accepted : ∃ g : Guard, g.isFunc = kind ∧ g.anchor.owner = a.val ∧ g.anchor.mate = b.val ∧
    Holds r allow (pairMark a b) ((words r kind).get pos) (g.query r ts)

def Index.T (i : Index r allow ts) := (words r i.kind).get i.pos
def Index.R (i : Index r allow ts) := rules r allow (pairMark i.a i.b)
abbrev Carrier (r : Nat) (allow : Tag → Prop) (ts : Tiles) :=
  (i : Index r allow ts) → P455Quotient.Q i.R i.T

def product (r : Nat) (allow : Tag → Prop) (ts : Tiles) : Model (Carrier r allow ts) where
  op := fun u v i => P455Quotient.mul i.R i.cap (u i) (v i)
  unit := fun i => P455Quotient.ofWord i.R i.T []
  assoc := fun u v w => funext (fun i => P455Quotient.mul_assoc i.R i.cap (u i) (v i) (w i))
  oneL := fun u => funext (fun i => (P455Quotient.unit_laws i.R i.cap (u i)).1)
  oneR := fun u => funext (fun i => (P455Quotient.unit_laws i.R i.cap (u i)).2)

theorem observed {r allow ts u w} (valid : (product r allow ts).Valid u w)
    (i : Index r allow ts) (h : Nat → W) :
    P455Quotient.ofWord i.R i.T (u.flatMap h) = P455Quotient.ofWord i.R i.T (w.flatMap h) := by
  let val : Nat → Carrier r allow ts := fun x j => P455Quotient.ofWord j.R j.T (h x)
  have comp (z : W) : (product r allow ts).eval val z i = P455Quotient.ofWord i.R i.T (z.flatMap h) := by
    induction z with
    | nil => rfl
    | cons a z ih =>
      change P455Quotient.mul i.R i.cap (val a i) _ = _
      rw [ih]; rfl
  exact (comp u).symm.trans ((congrFun (valid val) i).trans (comp w))

theorem test_projects {r allow ts u w} (valid : (product r allow ts).Valid u w)
    (keep : W) {x y : Nat} (ho : x ∈ keep) (hm : y ∈ keep)
    (g : Guard) (n : Bool) (kind : g.isFunc = n) (len : keep.length ≤ width n)
    (xa : g.anchor.owner = keep.idxOf x) (yb : g.anchor.mate = keep.idxOf y)
    (capT : P455Closure.Cap r ((select keep u).map keep.idxOf))
    (test : Holds r allow (markNode g.anchor) ((select keep u).map keep.idxOf) (g.query r ts)) :
    select [x,y] u = select [x,y] w := by
  let T := (select keep u).map keep.idxOf
  have labels : ∀ a ∈ T, a < width n := by
    intro a ha; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (kept hb)) len
  obtain ⟨j,eq⟩ := List.get_of_mem (Problem455Finite.covered (List.range (width n)) _ T
    (capped_length _ T capT labels) (fun a ha => List.mem_range.mpr (labels a ha)))
  let a : Fin (width n) := ⟨keep.idxOf x, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem ho) len⟩
  let b : Fin (width n) := ⟨keep.idxOf y, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm) len⟩
  have fm : markNode g.anchor = pairMark a b := by unfold markNode pairMark; rw [xa,yb]
  let i : Index r allow ts := ⟨n,j,a,b,eq.symm ▸ capT,g,kind,xa,yb,eq.symm ▸ (fm ▸ test)⟩
  have coord := observed valid i (image keep)
  rw [image_word,image_word] at coord
  have eqT : T = i.T := eq.symm
  change P455Quotient.ofWord i.R i.T T = _ at coord
  rw [eqT] at coord
  have good : P455Quotient.Good i.R i.T i.T := ⟨_,.refl _,[],[],by simp⟩
  have path := ((P455Quotient.same_nonzero_class i.R good).mp coord).2
  have pr : select [a.val,b.val] i.T = select [a.val,b.val] ((select keep w).map keep.idxOf) :=
    path.transport (P := fun z => select [a.val,b.val] i.T = select [a.val,b.val] z) rfl
      (fun mv old => old.trans (mv.marked_proj _ _ ⟨rfl,rfl⟩))
  rw [← eqT] at pr
  change select [keep.idxOf x,keep.idxOf y] ((select keep u).map keep.idxOf) = _ at pr
  rw [← binary_select_map keep u ho hm, ← binary_select_map keep w ho hm] at pr
  have k (z : W) (c : Nat) (hc : c ∈ select [x,y] z) : c ∈ keep := by
    rcases (by simpa using kept hc : c=x ∨ c=y) with e|e
    · exact e ▸ ho
    · exact e ▸ hm
  have decoded := congrArg (List.map (decode keep)) pr
  simpa only [decode_map (k u),decode_map (k w)] using decoded

theorem free_all (qs : List Query) (all : ∀ q ∈ qs, markFree q = true) : markFree (allQ qs) = true := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [allQ,markFree,all q (by simp),ih (fun t ht => all t (by simp [ht]))]

theorem free_sep (xs : W) : markFree (differentBlocks xs) = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have every : markFree (allQ (xs.map (Query.separate a))) = true := by
      apply free_all; intro q h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl
    simp [differentBlocks,markFree,ih,every]

theorem free_term (r o i : Nat) (d : SlotDefect) : markFree (terminalSlot r o i d) = true := by
  cases d with
  | deficient => rfl
  | overflow xs =>
    have terms : markFree (allQ (xs.map fun a => Query.both (.count a r) (.slot o i a))) = true := by
      apply free_all; intro q h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl
    simp [terminalSlot,allQ,markFree,terms,free_sep]

theorem free_route (s : SlotCertificate) (r a : Nat) (p : List P455Paths.Step) :
    markFree (route r a p (fun o => terminalSlot r o s.terminalIndex s.defect)) = true := by
  induction p generalizing a with
  | nil => exact free_term .. 
  | cons bc p ih =>
    have ct : markFree (contact r a bc.1 bc.2) = true := by
      cases c : bc.2 with
      | record tag rev => cases rev <;> rfl
      | port phase rev => rfl
    simp [route,markFree,ct,ih]

def Guard.tail (g : Guard) (r : Nat) (ts : Tiles) : Query := match g with
  | .slot s => allQ [.fixed (s.steps.length ≤ 6),route r (picked s) s.steps (fun o => terminalSlot r o s.terminalIndex s.defect)]
  | .func f => allQ [neighbor ts f.anchor f.b f.dir,neighbor ts f.anchor f.c f.dir,
      .separate (if f.distinguishMate then f.b.mate else f.b.owner) (if f.distinguishMate then f.c.mate else f.c.owner)]

theorem tail_free (g : Guard) (r : Nat) (ts : Tiles) : markFree (g.tail r ts) = true := by
  cases g with
  | slot s => simp [Guard.tail,allQ,markFree,free_route]
  | func f => simp [Guard.tail,allQ,markFree,free_neighbor]

theorem split_query (g : Guard) (r : Nat) (ts : Tiles) (b : Bool) :
    (g.withBit b).query r ts = .both (markedNode g.anchor b) (g.tail r ts) := by cases g <;> rfl

theorem replay {r allow ts u v} (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u v)
    (g : Guard) (ok : Holds r allow (markNode g.anchor) u (g.query r ts)) :
    ∃ b, Holds r allow (markNode g.anchor) v ((g.withBit b).query r ts) := by
  have same : g.withBit g.bit = g := by cases g <;> rfl
  have parts := ok
  rw [← same,split_query] at parts
  obtain ⟨ne,length,tag,_,eq⟩ := parts.1
  have recProof : Holds r allow noMark u (typedNode g.anchor) := ⟨ne,length,tag,g.bit,eq⟩
  have obs := path.transport recProof (fun mv old => (query_invariant mv _).mp old)
  obtain ⟨ne',length',tag',b,eq'⟩ := obs
  have tail : Holds r allow noMark u (g.tail r ts) := remark (tail_free ..) parts.2
  have last := path.transport tail (fun mv old => (query_invariant mv _).mp old)
  refine ⟨b,?_⟩
  rw [split_query]
  exact ⟨⟨ne',length',tag',.inl ⟨rfl,rfl⟩,eq'⟩,remark (tail_free ..) last⟩

end P455GuardProduct

end

/- Begin Problem455UniformCross (from finite-semigroup-identity-bases). -/
section




namespace P455UniformCross
open P455Witness P455SourceFamilies P455SourceTheorem P455OriginalWalk
open P455ContactLift P455CrossedSupport P455SingletonEvaluation Problem455.Slots

theorem crossed {r allow mark T} (capT : P455Quotient.Cap r T)
    (ts : Tiles) (c : Certificate) (tester : Holds r allow mark T (c.query r ts))
    (U : List Nat) (uniform : ∀ a ∈ U, U.count a = r) (cmp : Compressed r U)
    (x y : Nat) (flip : ClosedFlip r allow U x y)
    (val : Nat → P455Quotient.Q (rules r allow mark) T) (h : Nat → List Nat)
    (reps : ∀ a ∈ U, P455Quotient.ofWord (rules r allow mark) T (h a) = val a)
    (live : P455Quotient.eval (rules r allow mark) capT val U ≠ P455Quotient.zero (rules r allow mark) T)
    (s : Bool) (cross : Crosses (markedRecord c s) h x y) :
    Violation r allow ts U x y := by
  have capU : P455Closure.Cap r U := by
    intro a
    by_cases ha : a ∈ U
    · exact Nat.le_of_eq (uniform a ha)
    · simp [List.count_eq_zero.mpr ha]
  obtain ⟨hr,cx,cy,_⟩ := flip_counts capU flip
  have pos : 0 < r := by omega
  obtain ⟨seed,side,img⟩ := choose_seed c s false cross
  have source : Supplies U h r seed (startLabel c s false) :=
    ⟨side.elim (fun eq => eq ▸ cx) (fun eq => eq ▸ cy),img⟩
  let ident := fun a : Nat => [a]
  have exp : P455Retained.Expansion U ident (fun _ => True) :=
    ⟨fun _ _ _ => rfl, fun _ _ f => (f True.intro).elim⟩
  have back : U.flatMap ident = U := by simp [ident]
  have guard : OriginalGuard r allow mark (U.flatMap ident) (fun _ => True) seed 6 := by
    rw [back]
    intro t _
    refine ⟨True.intro,?_⟩
    intro i _ a occ
    obtain ⟨j,seen⟩ := occ
    exact ⟨True.intro,uniform a (stamped_mem_label _ _ (a,j) (seen.subset (by simp)))⟩
  obtain ⟨_,_,_,_,_,_,_,read,_⟩ := arbitrary_reps_original_gadget capT val U h reps live ts c tester
    s false seed hr source exp (back.symm ▸ capU) guard
  rw [back] at read
  let R := rules r allow mark
  have ev := P455Quotient.eval_rep R capT val U h reps
  have good := (P455Quotient.nonzero_iff R).mp (ev ▸ live)
  have capH := P455Quotient.good_cap R capT good
  let d := donor U h r
  refine ⟨transferred d c,s,?_,?_⟩
  · rw [changed_anchor]
    rcases cross with ⟨xo,ym⟩|⟨yo,xm⟩
    · exact .inl ⟨donor_eq pos capH ⟨cx,xo⟩,donor_eq pos capH ⟨cy,ym⟩⟩
    · exact .inr ⟨donor_eq pos capH ⟨cy,yo⟩,donor_eq pos capH ⟨cx,xm⟩⟩
  · rw [reindexed_marks]; exact read cmp

theorem crossed_word {r allow mark T} (capT : P455Quotient.Cap r T)
    (ts : Tiles) (c : Certificate) (tester : Holds r allow mark T (c.query r ts))
    (U : List Nat) (uniform : ∀ a ∈ U, U.count a = r) (cmp : Compressed r U)
    (x y : Nat) (flip : ClosedFlip r allow U x y) (h : Nat → List Nat)
    (good : P455Quotient.Good (rules r allow mark) T (U.flatMap h))
    (s : Bool) (cross : Crosses (markedRecord c s) h x y) : Violation r allow ts U x y := by
  let R := rules r allow mark
  let val := fun a => P455Quotient.ofWord R T (h a)
  apply crossed capT ts c tester U uniform cmp x y flip val h (fun _ _ => rfl) _ s cross
  rw [P455Quotient.eval_rep R capT val U h (fun _ _ => rfl)]
  exact (P455Quotient.nonzero_iff R).mpr good

end P455UniformCross

end

/- Begin Problem455PaddedAssembly (from finite-semigroup-identity-bases). -/
section



namespace P455PaddedTiles
open P455Witness
variable {n : Nat} {M : MachineTable n}

theorem neg_of_ne {a b : Bool} (h : a≠b) : b= !a := by
  cases a <;> cases b <;> simp_all

theorem system_laws (n : Nat) : P455GridRows.Laws (system n) where
  horiz := by
    rintro _ _ ⟨p,q,rfl,rfl,ok⟩
    exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,neg_of_ne ok.2.2.2.2.2.1⟩
  vert := by
    rintro _ _ ⟨p,q,rfl,rfl,ok⟩
    exact ⟨ok.1,ok.2.1,ok.2.2.1.symm,ok.2.2.2.1.symm,ok.2.2.2.2.1.symm,neg_of_ne ok.2.2.2.2.2.1⟩

theorem odd_next (i : Nat) : odd (i+1)= !odd i := by
  by_cases p : i%2=1
  · simp [odd,p,show (i+1)%2≠1 by omega]
  · simp [odd,p,show (i+1)%2=1 by omega]

theorem flag_eq {b : Bool} {p : Prop} [Decidable p] (h : b=true ↔ p) : b=decide p := by
  cases b <;> by_cases hp : p <;> simp_all

def from_assembly (A : P455GridAssembly.Rectangle (allowed M) (system n)) :
    Rectangle M (A.width+1) (A.height+1) where
  positiveW := by omega
  positiveH := by omega
  tag := A.tile
  eligible := fun _ iy _ jx => A.allowed _ _ (by omega) (by omega)
  right := fun _ iy _ jx => A.horiz _ _ (by omega) (by omega)
  down := fun _ iy _ jx => A.vert _ _ (by omega) (by omega)
  flags := by
    intro y iy x jx
    have hy : y≤A.height := by omega
    have hx : x≤A.width := by omega
    have tops := A.top y x hy hx
    have lefts := A.left y x hy hx
    refine ⟨flag_eq lefts,flag_eq ((A.right y x hy hx).trans (by omega)),flag_eq tops,
      flag_eq ((A.bottom y x hy hx).trans (by omega)),?_,?_⟩
    · clear tops lefts iy
      induction y with
      | zero =>
        obtain ⟨p,eq,ok⟩ := A.allowed 0 x (by omega) hx
        have top := (A.top 0 x (by omega) hx).mpr rfl
        rw [←eq] at top ⊢
        exact (ok.2.2.2.2.2.1 top).1
      | succ y ih =>
        have pr := (system_laws n).vert _ _ (A.vert y x (by omega) hx)
        rw [pr.2.2.2.2.2,ih (by omega),odd_next]
    · clear tops lefts jx
      induction x with
      | zero =>
        obtain ⟨p,eq,ok⟩ := A.allowed y 0 hy (by omega)
        have left := (A.left y 0 hy (by omega)).mpr rfl
        rw [←eq] at left ⊢
        exact ok.2.2.2.2.1 left
      | succ x ih =>
        have pr := (system_laws n).horiz _ _ (A.horiz y x hy (by omega))
        rw [pr.2.2.2.2.2,ih (by omega),odd_next]

/-- Last row s is the accepting configuration. The trace uses width+1
cells, including when the last column is zero. -/
noncomputable def assembly_trace (A : P455GridAssembly.Rectangle (allowed M) (system n)) :
    AcceptingTrace M (A.width+1) A.height := by
  simpa using read_trace (from_assembly A)

/-- Infinite continuation of literal source-word arrows now yields
a finite accepting trace of the specified transition table. -/
theorem accepts_of_arrows {r : Nat} {mark : Marking} {w : List Nat} (c : Nat → EdgeCertificate)
    (edges : ∀ i, P455GridRows.Arrow r (allowed M) mark w (system n) (c i))
    (cont : ∀ i, (c i).b = (c (i+1)).a)
    (functional : ∀ i, P455GridRows.Functional r (allowed M) mark w (system n) (c i).a) :
    ∃ width s, Nonempty (AcceptingTrace M width s) := by
  obtain ⟨R⟩ := P455GridAssembly.rectangle_of_trace (system_laws n) c edges cont functional
  exact ⟨R.width+1,R.height,⟨assembly_trace R⟩⟩

end P455PaddedTiles

end

/- Begin Problem455PaddedOrders (from finite-semigroup-identity-bases). -/
section


namespace P455PaddedWord
open P455PaddedPorts P455PaddedMatchings P455RectangleRank P455Witness Problem455.Slots

theorem in_stamp (n : Nat→Nat) (w : List Nat) {a j : Nat}
    (lo : n a≤j) (hi : j<n a+w.count a) : (a,j)∈stamp n w := by
  obtain ⟨p,t,e,ct⟩ := P455SlotOrigin.occurrence_cut w a (j-n a) (by omega)
  rw [e,stamp_append,stamp]
  apply List.mem_append_right
  have idx : advance n p a=j := by simp [advance,ct]; omega
  rw [idx]; exact List.mem_cons_self

theorem sees_across (l t : List Nat) (a i b j : Nat) (inL : i<l.count a)
    (inR : l.count b≤j) (both : j<(l++t).count b) : sees (l++t) [(a,i),(b,j)] := by
  unfold sees events
  rw [stamp_append]
  have left : (a,i)∈stamp (fun _=>0) l := in_stamp _ l (by omega) (by simpa using inL)
  have right : (b,j)∈stamp (advance (fun _=>0) l) t := by
    apply in_stamp <;> simp [advance,List.count_append] at * <;> omega
  exact ((List.singleton_sublist.mpr left).append (List.singleton_sublist.mpr right) :
    ([(a,i)]++[(b,j)]).Sublist _)

theorem early_order {h w k : Nat} (size : 1<w*h) (tag : Nat→Tag) (bits : Nat→Bool)
    (allow : Tag→Prop) (mark : Marking) {i j a b e f : Nat} (lt : i<j) (last : j<w*h)
    (ra : a∈roles i) (rb : b∈roles j) (ei : e<3) (fi : f<3) :
    Holds (k+16) allow mark (text h w k tag bits) (earlier a e b f) := by
  refine ⟨?_,?_⟩
  · intro u m
    rcases (show u=(a,e) ∨ u=(b,f) by simpa using m) with rfl|rfl <;> dsimp <;> omega
  · obtain ⟨post,cut⟩ := private_cut tag bits last
    have total := word_count (k:=k) size tag bits j b rb
    rw [if_pos last] at total
    change (text h w k tag bits).count b=_ at total
    rw [cut,List.append_assoc] at total ⊢
    apply sees_across
    · simpa [private_counts i a ra,lt] using ei
    · simp [private_counts j b rb]
    · omega

theorem early_groups {h w k : Nat} (size : 1<w*h) (tag : Nat→Tag) (bits : Nat→Bool)
    (allow : Tag→Prop) (mark : Marking) {i j : Nat} (ne : i≠j) (li : i<w*h) (lj : j<w*h) :
    Holds (k+16) allow mark (text h w k tag bits) (earlyDisjoint (roles i) (roles j)) := by
  by_cases e : i<j
  · apply Or.inl
    exact (P455PortReflection.earlyBefore_iff ..).mpr
      (fun _ ra _ rb => early_order size tag bits allow mark e lj ra rb (by decide) (by decide))
  · apply Or.inr
    exact (P455PortReflection.earlyBefore_iff ..).mpr
      (fun _ ra _ rb => early_order size tag bits allow mark (by omega : j<i) li ra rb (by decide) (by decide))

theorem first_owner {h w k : Nat} (size : 1<w*h) (tag : Nat→Tag) (bits : Nat→Bool)
    (allow : Tag→Prop) (mark : Marking) {i j : Nat} (lt : i<j) (last : j<w*h) :
    Holds (k+16) allow mark (text h w k tag bits) (earlier (owner i) 0 (owner j) 0) :=
  early_order size tag bits allow mark lt last (by simp [roles]) (by simp [roles]) (by decide) (by decide)

theorem adjacent_column_cut {h w y x : Nat} (ly : y<h) (lx : x+1<w) :
    ∃ l t, columnCells h w=l++idAt w y x::idAt w y (x+1)::t := by
  let restRow := List.range' (x+1+1) (w-(x+1+1))
  have ec := range_cut lx
  rw [List.range_succ] at ec
  change List.range w=(List.range x ++ [x]) ++ (x+1) :: restRow at ec
  have er := range_cut ly
  let emit := fun z=>(List.range w).map (idAt w z)
  refine ⟨(List.range y).flatMap emit ++ (List.range x).map (idAt w y),
    restRow.map (idAt w y) ++ (List.range' (y+1) (h-(y+1))).flatMap emit,?_⟩
  unfold columnCells
  rw [er,List.flatMap_append,List.flatMap_cons]
  change _ ++ (emit y ++ _) = _
  have row : emit y=(List.range x).map (idAt w y) ++ idAt w y x :: idAt w y (x+1) :: restRow.map (idAt w y) := by
    unfold emit; rw [ec]; simp [List.map_append,List.append_assoc]
  rw [row]; simp [List.append_assoc,emit]

theorem tags_counts {h w k : Nat} (tag : Nat→Tag) {i a : Nat} (role : a∈roles i) (lt : i<w*h) :
    ((List.range k).flatMap (tagPhase (w*h) tag)).count a=k := by
  have z := suffix_count (h:=h) (w:=w) (k:=k) tag i a role
  rw [if_pos lt,suffix,List.count_append,count_role _ i a (by simpa [roles] using role),
    count_one (columns_unique h w) ((columns_cells h w i).mpr lt)] at z
  omega

/-- True for the left-to-right adjacent coordinates on both row parities.
Their numeric snake IDs may be increasing or decreasing. -/
theorem column_order {h w k : Nat} (size : 1<w*h) (tag : Nat→Tag) (bits : Nat→Bool)
    (allow : Tag→Prop) (mark : Marking) {y x : Nat} (ly : y<h) (lx : x+1<w) :
    Holds (k+16) allow mark (text h w k tag bits)
      (earlier (owner (idAt w y x)) (13+k) (owner (idAt w y (x+1))) (13+k)) := by
  let i := idAt w y x
  let j := idAt w y (x+1)
  have ix : i<w*h := id_bound ly (by omega)
  have jx : j<w*h := id_bound ly lx
  obtain ⟨l,t,cut⟩ := adjacent_column_cut ly lx
  have nd := columns_unique h w
  rw [cut] at nd
  have dedup := List.pairwise_append.mp nd
  have noJ : j∉l ++ [i] := by
    intro m
    rcases List.mem_append.mp m with m|m
    · exact dedup.2.2 j m j (by simp [i,j]) rfl
    · have ne := (List.nodup_cons.mp dedup.2.1).1
      have eq : j=i := by simpa using m
      exact ne (List.mem_cons.mpr (.inl eq.symm))
  let core := (List.range (w*h)).flatMap privateCell ++ portChunks h w 5 ++
    (List.range k).flatMap (tagPhase (w*h) tag)
  let L := core ++ (l++[i]).flatMap roles
  let Z := (j::t).flatMap roles ++ (List.range (w*h)).flatMap (mutableCell bits) ++ tail (w*h)
  have whole : text h w k tag bits=L++Z := by
    change columnCells h w=l++i::j::t at cut
    simp [text,word,middle,suffix,cut,L,Z,core,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have occur (u : Nat) (hu : u<w*h) : core.count (owner u)=13+k := by
    have role : owner u∈roles u := by simp [roles]
    simp [core,List.count_append,private_counts u _ role,chunks_count size 5 u _ role,tags_counts tag role hu,hu]; omega
  have left : 13+k<L.count (owner i) := by
    have one := List.count_pos_iff.mpr (show i∈l++[i] by simp)
    dsimp only [L]
    rw [List.count_append,count_role _ i _ (.inl rfl),occur i ix]; omega
  have right : L.count (owner j)=13+k := by
    dsimp only [L]
    rw [List.count_append,count_role _ j _ (.inl rfl),occur j jx,List.count_eq_zero.mpr noJ,Nat.add_zero]
  have total := word_count (k:=k) size tag bits j (owner j) (by simp [roles])
  rw [if_pos jx] at total
  change (text h w k tag bits).count (owner j)=_ at total
  change Holds (k+16) allow mark (text h w k tag bits) (earlier (owner i) (13+k) (owner j) (13+k))
  rw [whole] at total ⊢
  refine ⟨?_,sees_across _ _ _ _ _ _ left (by omega) (by omega)⟩
  intro e m
  rcases (show e=(_,13+k) ∨ e=(_,13+k) by simpa using m) with rfl|rfl <;> dsimp <;> omega

end P455PaddedWord

end

/- Begin Problem455GuardRename (from finite-semigroup-identity-bases). -/
section




namespace P455GuardRename
open P455Witness P455Paths P455ContactLift P455SourceFamilies P455DefectRename
open P455ContactReflection P455PortReflection Problem455.Slots Problem455Swap

theorem bigram_map (d : Nat → Nat) (inj : Injects d) (a b : Nat) (w : W) :
    bigram (d a) (d b) (w.map d) = bigram a b w := by
  induction w with
  | nil => rfl
  | cons c t ih =>
    cases t with
    | nil => simp [bigram,hit]
    | cons z t =>
      change hit _ _ (some (d c)) (some (d z)) + _ = hit _ _ (some c) (some z) + _
      have ca : d c = d a ↔ c = a := ⟨fun e => inj e,congrArg d⟩
      have zb : d z = d b ↔ z = b := ⟨fun e => inj e,congrArg d⟩
      simp only [hit,Option.some.injEq,ca,zb,← ih,List.map_cons]

theorem link_names {r a b : Nat} {w : W} (hr : 0 < r) (edge : Link r w a b) :
    a ∈ w ∧ b ∈ w := by
  have l := out_bound a b (b+1) (by omega) w
  have r' := in_bound a (a+1) b (by omega) w
  have tail := tail_occ_le b w
  unfold Link at edge
  rw [Problem455BlockBridge.occ_count] at l tail
  rw [Problem455BlockBridge.occ_count] at r'
  rw [Problem455BlockBridge.occ_count] at tail
  exact ⟨List.count_pos_iff.mp (by omega), List.count_pos_iff.mp (by omega)⟩

/-- A renamed walk may be presented with arbitrary intermediate Nat labels.
Positivity forces each intermediate endpoint of each literal link to occur
in the mapped word, hence to have a preimage. -/
theorem sameBlock_reflect {r : Nat} (hr : 0 < r) (d : Nat → Nat) (inj : Injects d)
    (w : W) (a b : Nat) (same : SameBlock r (w.map d) (d a) (d b)) : SameBlock r w a b := by
  obtain ⟨ac,bc,path⟩ := same
  simp only [Problem455BlockBridge.occ_count,count_rename d inj] at ac bc
  refine ⟨Problem455BlockBridge.occ_count .. |>.trans ac,Problem455BlockBridge.occ_count .. |>.trans bc,?_⟩
  have lift (j) (p : Joined (Link r (w.map d)) (d a) j) :
      ∀ b', j = d b' → Joined (Link r w) a b' := by
    induction p with
    | refl => intro b' e; have ab := inj e; exact ab ▸ Joined.refl _
    | @extend y z prev last ih =>
      intro b' eq; subst z
      have mem : y ∈ w.map d := last.elim (fun xy => (link_names hr xy).1) (fun yx => (link_names hr yx).2)
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
      apply Joined.extend (ih c rfl)
      simpa only [Link,bigram_map d inj] using last
  exact lift _ path b rfl

theorem rename_separate {r : Nat} (hr : 0 < r) (d : Nat → Nat) (inj : Injects d)
    (w : W) (a b : Nat) (sep : ¬ SameBlock r w a b) : ¬ SameBlock r (w.map d) (d a) (d b) :=
  fun same => sep (sameBlock_reflect hr d inj w a b same)

theorem rename_slot_atom {r allow src dst w o i a} (d : Nat → Nat) (inj : Injects d)
    (h : Holds r allow src w (.slot o i a)) : Holds r allow dst (w.map d) (.slot (d o) i (d a)) := by
  obtain ⟨idx,j,seen⟩ := h
  exact ⟨idx,j,rename_sees d inj seen⟩

theorem rename_terminal {r allow src dst w o i} (hr : 0 < r) (d : Nat → Nat) (inj : Injects d)
    (kind : SlotDefect) (h : Holds r allow src w (terminalSlot r o i kind)) :
    Holds r allow dst (w.map d) (terminalSlot r (d o) i (sendDefect d kind)) := by
  cases kind with
  | deficient a =>
    exact ⟨rename_slot_atom d inj h.1,by simpa only [Holds,count_rename d inj] using h.2⟩
  | overflow xs =>
    have old := (P455TerminalTransfer.block_separation _).mp h.2.1
    have mapped : ((o :: xs).map d).Pairwise (fun a b => ¬ SameBlock r (w.map d) a b) :=
      old.map d (fun a b sep => rename_separate hr d inj w a b sep)
    refine ⟨by simpa [P455Witness.Holds] using h.1,(P455TerminalTransfer.block_separation _).mpr mapped,?_,True.intro⟩
    apply (allQ_iff _).mpr
    intro q mem
    obtain ⟨b,inList,rfl⟩ := List.mem_map.mp mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp inList
    have orig : Holds r allow src w (.both (.count a r) (.slot o i a)) :=
      ((allQ_iff _).mp h.2.2.1) _ (List.mem_map_of_mem ha)
    exact ⟨(count_rename d inj w a).trans orig.1,rename_slot_atom d inj orig.2⟩

theorem rename_slot {r allow src w} (d : Nat → Nat) (inj : Injects d) (s : SlotCertificate)
    (h : Holds r allow src w (s.query r)) :
    Holds r allow (markNode (sendSlot d s).anchor) (w.map d) ((sendSlot d s).query r) := by
  have length : s.anchor.tag.length + 16 = r := h.1.2.1
  obtain ⟨len,walk,term⟩ := slot_route s h
  have start' : picked (sendSlot d s) = d (picked s) := by
    cases side : s.startAtMate <;> simp [sendSlot,picked,sendNode,side]
  refine ⟨rename_marked d inj s.anchor s.bit h.1,by simpa [sendSlot,relabel,P455Witness.Holds] using len,?_,True.intro⟩
  apply (route_iff ..).mpr
  change Walk _ _ _ _ (picked (sendSlot d s)) (relabel d s.steps) ∧ Holds _ _ _ _
    (terminalSlot r (endpoint (picked (sendSlot d s)) (relabel d s.steps)) s.terminalIndex (sendDefect d s.defect))
  rw [start',endpoint_relabel]
  exact ⟨rename_walk d inj _ _ walk, rename_terminal (by omega) d inj _ term⟩

theorem rename_early {r allow src dst w} (d : Nat → Nat) (inj : Injects d) (xs ys : W)
    (h : Holds r allow src w (earlyBefore xs ys)) :
    Holds r allow dst (w.map d) (earlyBefore (xs.map d) (ys.map d)) := by
  apply (earlyBefore_iff _ _).mpr
  rintro x hx y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  exact rename_order d inj [(a,2),(b,0)] ((earlyBefore_iff _ _).mp h a ha b hb)

theorem rename_port {r allow src dst w} (d : Nat → Nat) (inj : Injects d)
    (phase : Nat) (a b : Node) (port : Holds r allow src w (orientedPort phase a b)) :
    Holds r allow dst (w.map d) (orientedPort phase (sendNode d a) (sendNode d b)) := by
  refine ⟨rename_record d inj port.1,rename_record d inj port.2.1,?_,?_,True.intro⟩
  · rcases port.2.2.1 with f | rev
    · exact Or.inl (rename_early d inj (roles a) (roles b) f)
    · exact Or.inr (rename_early d inj (roles b) (roles a) rev)
  · let i := 3+2*phase
    exact rename_order d inj [(a.owner,i),(a.mate,i),(b.owner,i),(b.mate,i),
      (a.owner,i+1),(a.mate,i+1),(b.owner,i+1),(b.mate,i+1)] port.2.2.2.1

theorem rename_rightward {r allow src dst w} (d : Nat → Nat) (inj : Injects d)
    (ts : Tiles) (a b : Node) (h : Holds r allow src w (rightward ts a b)) :
    Holds r allow dst (w.map d) (rightward ts (sendNode d a) (sendNode d b)) :=
  ⟨h.1,rename_port d inj _ a b h.2.1,rename_order d inj [(a.owner,13+a.tag.length),
    (b.owner,13+a.tag.length)] h.2.2.1,True.intro⟩

theorem rename_downward {r allow src dst w} (d : Nat → Nat) (inj : Injects d)
    (ts : Tiles) (a b : Node) (h : Holds r allow src w (downward ts a b)) :
    Holds r allow dst (w.map d) (downward ts (sendNode d a) (sendNode d b)) :=
  ⟨h.1,rename_port d inj _ a b h.2⟩

theorem rename_neighbor {r allow src dst w} (d : Nat → Nat) (inj : Injects d)
    (ts : Tiles) (a b : Node) (dir : Dir) (h : Holds r allow src w (neighbor ts a b dir)) :
    Holds r allow dst (w.map d) (neighbor ts (sendNode d a) (sendNode d b) dir) := by
  cases dir <;> first | exact rename_rightward d inj _ _ _ h | exact rename_downward d inj _ _ _ h

theorem rename_func {r allow src w} (d : Nat → Nat) (inj : Injects d) (ts : Tiles)
    (f : FunctionalityCertificate) (h : Holds r allow src w (f.query ts)) :
    Holds r allow (markNode (sendFunc d f).anchor) (w.map d) ((sendFunc d f).query ts) := by
  have length : f.anchor.tag.length + 16 = r := h.1.2.1
  refine ⟨rename_marked d inj f.anchor f.bit h.1,rename_neighbor d inj ts f.anchor f.b f.dir h.2.1,
    rename_neighbor d inj ts f.anchor f.c f.dir h.2.2.1,?_,True.intro⟩
  cases e : f.distinguishMate <;> simpa [sendFunc,sendNode,e,Holds] using
    rename_separate (by omega) d inj w _ _ h.2.2.2.1

/-- Use keep.idxOf only on the projected literal alphabet. The total
injective extension may send unused names outside the bounded alphabet. -/
theorem canonical_slot {r allow src u} (keep : W) (s : SlotCertificate)
    (ho : s.anchor.owner ∈ keep) (hm : s.anchor.mate ∈ keep)
    (h : Holds r allow src (select keep u) (s.query r)) :
    ∃ s' : SlotCertificate, s'.anchor.owner = keep.idxOf s.anchor.owner ∧
      s'.anchor.mate = keep.idxOf s.anchor.mate ∧ s'.bit = s.bit ∧
      s'.defect = sendDefect (extend keep) s.defect ∧ Holds r allow (markNode s'.anchor)
      ((select keep u).map keep.idxOf) (s'.query r) := by
  let d := extend keep
  have eq := extend_map (keep := keep) (w := select keep u) (fun _ m => kept m)
  exact ⟨sendSlot d s,by simp [sendSlot,sendNode,d,extend,ho],by simp [sendSlot,sendNode,d,extend,hm],
    rfl,rfl, by simpa only [← eq,d] using rename_slot d (extend_inj keep) s h⟩

theorem canonical_func {r allow src u} (keep : W) (ts : Tiles) (f : FunctionalityCertificate)
    (ho : f.anchor.owner ∈ keep) (hm : f.anchor.mate ∈ keep)
    (h : Holds r allow src (select keep u) (f.query ts)) :
    ∃ f' : FunctionalityCertificate, f'.anchor.owner = keep.idxOf f.anchor.owner ∧
      f'.anchor.mate = keep.idxOf f.anchor.mate ∧ f'.bit = f.bit ∧ Holds r allow (markNode f'.anchor)
      ((select keep u).map keep.idxOf) (f'.query ts) := by
  let d := extend keep
  have eq := extend_map (keep := keep) (w := select keep u) (fun _ m => kept m)
  exact ⟨sendFunc d f,by simp [sendFunc,sendNode,d,extend,ho],by simp [sendFunc,sendNode,d,extend,hm],
    rfl, by simpa only [← eq,d] using rename_func d (extend_inj keep) ts f h⟩

theorem cap_idx {r : Nat} {u keep : W} (h : P455Closure.Cap r (select keep u)) :
    P455Closure.Cap r ((select keep u).map keep.idxOf) := by
  rw [← extend_map (keep := keep) (w := select keep u) (fun _ m => kept m)]
  exact cap_rename _ (extend_inj keep) h

/-- The actual bounded one-mark guard sent to the finite product. The
projected word, marked roles and bound are recovered from the original
certificate for each of the deficient, overflow and duplicate-port cases. -/
theorem bounded_guard {r allow u} (cap : P455Closure.Cap r u) (ts : Tiles)
    (orig : P455GuardProduct.Guard)
    (ok : Holds r allow (markNode orig.anchor) u (orig.query r ts)) :
    ∃ (keep : W) (g : P455GuardProduct.Guard),
      keep.length ≤ P455GuardProduct.width orig.isFunc ∧ orig.anchor.owner ∈ keep ∧
      orig.anchor.mate ∈ keep ∧ g.isFunc = orig.isFunc ∧
      g.anchor.owner = keep.idxOf orig.anchor.owner ∧ g.anchor.mate = keep.idxOf orig.anchor.mate ∧
      P455Closure.Cap r ((select keep u).map keep.idxOf) ∧
      Holds r allow (markNode g.anchor) ((select keep u).map keep.idxOf) (g.query r ts) := by
  cases orig with
  | slot s =>
    change Holds r allow (markNode s.anchor) u (s.query r) at ok
    cases kind : s.defect with
    | deficient bad =>
      obtain ⟨len,walk,term⟩ := slot_route s ok
      rw [kind] at term
      obtain ⟨⟨index,inside⟩,defic⟩ := term
      let last := endpoint (picked s) s.steps
      have near : Near r allow (markNode s.anchor) u (picked s) last 6 := ⟨s.steps,walk,rfl,len⟩
      obtain ⟨keep,s',len',ho,hm,xa,yb,_,_,_,cp,test⟩ :=
        canonical_defect cap s.anchor s.bit s.startAtMate last s.terminalIndex bad ok.1 near index inside defic
      exact ⟨keep,.slot s',Nat.le_trans len' (by decide : 9 ≤ 43),ho,hm,rfl,xa,yb,cp,test⟩
    | overflow xs =>
      have length : s.anchor.tag.length + 16 = r := ok.1.2.1
      obtain ⟨keep,len,ho,hm,_,cp,projected⟩ :=
        P455OtherProjection.bounded_overflow (by omega) cap s xs kind ok
      obtain ⟨s',xa,yb,_,_,test⟩ := canonical_slot keep s ho hm projected
      exact ⟨keep,.slot s',len,ho,hm,rfl,xa,yb,cap_idx cp,test⟩
  | func f =>
    change Holds r allow (markNode f.anchor) u (f.query ts) at ok
    have length : f.anchor.tag.length + 16 = r := ok.1.2.1
    obtain ⟨keep,len,mem,cp,projected⟩ :=
      P455OtherProjection.bounded_functionality (by omega) cap ts f ok
    have ho := mem f.anchor.owner (by simp [roles])
    have hm := mem f.anchor.mate (by simp [roles])
    obtain ⟨f',xa,yb,_,test⟩ := canonical_func keep ts f ho hm projected
    exact ⟨keep,.func f',len,ho,hm,rfl,xa,yb,cap_idx cp,test⟩

end P455GuardRename

end

/- Begin Problem455GuardSubproduct (from finite-semigroup-identity-bases). -/
section




namespace P455GuardSubproduct
open P455Witness P455SlotProduct P455GuardProduct P455DefectProjection
open P455FirstRewrite
abbrev W := List Nat

theorem letters {A : W} {w : W} {k : Nat} (mem : w ∈ Problem455Finite.wordsUpTo A k) :
    ∀ a ∈ w, a ∈ A := by
  induction k generalizing w with
  | zero => simp [Problem455Finite.wordsUpTo] at mem; simp [mem]
  | succ k ih =>
    rcases List.mem_cons.mp mem with e|rest
    · simp [e]
    · obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp rest
      obtain ⟨v,vm,rfl⟩ := List.mem_map.mp m
      exact fun a ha => (List.mem_cons.mp ha).elim (fun e => e ▸ hx) (ih vm a)

theorem represented {r allow ts} (i : P455SlotProduct.Index r allow) :
    ∃ j : P455GuardProduct.Index r allow ts, j.T = i.T ∧ j.a.val = i.a.val ∧ j.b.val = i.b.val := by
  obtain ⟨s,d,_,ax,ay,obs⟩ := i.test
  have pos : i.T ∈ templates r := List.get_mem ..
  have ns (a : Nat) (h : a ∈ i.T) : a < 9 := List.mem_range.mp (letters pos a h)
  have sub (a : Nat) (h : a ∈ i.T) : a < width false := by have := ns a h; change a < 43; omega
  obtain ⟨n,eq⟩ := List.get_of_mem (Problem455Finite.covered (List.range (width false)) _ i.T
    (capped_length _ _ i.cap sub) (fun a ha => List.mem_range.mpr (sub a ha)))
  let a : Fin (width false) := ⟨i.a.val,by have := i.a.isLt; change _ < 43; omega⟩
  let b : Fin (width false) := ⟨i.b.val,by have := i.b.isLt; change _ < 43; omega⟩
  let g : Guard := .slot s
  let j : P455GuardProduct.Index r allow ts := ⟨false,n,a,b,eq.symm ▸ i.cap,
    g,rfl,ax,ay,eq.symm ▸ obs⟩
  exact ⟨j,eq,rfl,rfl⟩

/-- The designated projection valuation is sufficient to force saturation.
    This version only requests validity in the full guard product and uses
    the actual bounded tester produced for the bad slot. -/
theorem uniform {r allow mark ts u w x y} (hr : P455Closure.Cap r u)
    (ident : (product r allow ts).Valid u w) (flip : P455CrossedSupport.ClosedFlip r allow u x y)
    (changed : Problem455.Slots.select [x,y] u ≠ Problem455.Slots.select [x,y] w) :
    P455CrossedSupport.UniformSlots r allow mark u x y := by
  obtain ⟨tag,bit,marked⟩ := flip_anchor hr flip
  let n : Node := ⟨x,y,tag⟩
  intro t near i slot bad occ
  apply Classical.byContradiction
  intro ne
  have lt : u.count bad < r := by have := hr bad; omega
  have route : ∃ s : Bool, P455Paths.Near r allow mark u (if s then n.mate else n.owner) t 6 :=
    near.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨s,h⟩ := route
  obtain ⟨keep,c,len,ho,hm,ax,ay,_,_,_,capT,q⟩ :=
    P455DefectRename.canonical_defect hr n bit s t i bad marked h slot occ lt
  apply changed
  exact test_projects ident keep ho hm (.slot c) false rfl
    (by change keep.length ≤ 43; omega) ax ay capT q

end P455GuardSubproduct

end

/- Begin Problem455ConstantLayout (from finite-semigroup-identity-bases). -/
section




namespace P455ConstantLayout
open P455Witness P455SourceFamilies P455CrossedSupport P455SingletonEvaluation
open P455Uncrossed P455MarkedPath
abbrev W := List Nat

/-- One actual literal frame flip, with its two source names among the
designated cell pairs. All surrounding contexts count as part of the word. -/
def Flip (r : Nat) (allow : Tag → Prop) (used : Nat → Nat → Prop) (s t : W) :=
  ∃ (x y : Nat) (f : P455Closure.Frame Nat) (b : Bool) (l k : W), used x y ∧
    f.p = [x] ∧ f.q = [y] ∧ f.Valid r allow (fun _ _ => False) ∧
    s = side f l k b ∧ t = side f l k (!b)

abbrev Chain (r : Nat) (allow : Tag → Prop) (used : Nat → Nat → Prop) :=
  P455Quotient.Walk (Flip r allow used)

theorem contents {r allow used U V} (path : Chain r allow used U V) (a : Nat) :
    a ∈ U ↔ a ∈ V := by
  induction path with
  | refl => rfl
  | snoc _ mv ih =>
    obtain ⟨x,y,f,b,l,k,_,_,_,_,rfl,rfl⟩ := mv
    exact ih.trans (same_letters f l k b a)

theorem clear_chain {r allow used mark T U V} (capT : P455Quotient.Cap r T)
    (path : Chain r allow used U V) (h : Nat → W)
    (clear : ∀ x y, used x y → Unmarked mark h x y) :
    P455Quotient.ofWord (rules r allow mark) T (U.flatMap h) =
      P455Quotient.ofWord (rules r allow mark) T (V.flatMap h) := by
  induction path with
  | refl => rfl
  | snoc _ mv ih =>
    obtain ⟨x,y,f,b,l,k,pair,hp,hq,valid,rfl,rfl⟩ := mv
    exact ih.trans (uncrossed_words capT f l k b x y hp hq valid h (clear x y pair))

/-- The endpoint choice is shared across all checked pairs. No saturation,
compression, or absence of violations is required at mixed intermediates. -/
structure Layout (r : Nat) (allow : Tag → Prop) (ts : Tiles) (endWord : Bool → W) where
  used : Nat → Nat → Prop
  path : Chain r allow used (endWord false) (endWord true)
  uniform : ∀ b, ∀ a ∈ endWord b, (endWord b).count a = r
  compressed : ∀ b, Compressed r (endWord b)
  frame : ∀ b x y, used x y → ClosedFlip r allow (endWord b) x y
  clean : ∀ b x y, used x y → ¬ Violation r allow ts (endWord b) x y

/-- A generic quotient calculation. A crossing need be ruled out solely at
the live endpoint, for the very same representatives used along the path. -/
theorem compare {r allow used mark T} (capT : P455Quotient.Cap r T)
    (c : Certificate) (only : MarksOnly mark c) (endWord : Bool → W)
    (path : Chain r allow used (endWord false) (endWord true))
    (val : Nat → P455Quotient.Q (rules r allow mark) T)
    (reject : ∀ (b : Bool) (h : Nat → W),
      P455Quotient.Good (rules r allow mark) T ((endWord b).flatMap h) →
      ∀ x y, used x y → ∀ s, ¬ Crosses (markedRecord c s) h x y) :
    P455Quotient.eval (rules r allow mark) capT val (endWord false) =
      P455Quotient.eval (rules r allow mark) capT val (endWord true) := by
  classical
  apply Classical.byContradiction
  intro diff
  let R := rules r allow mark
  have live : ∃ b : Bool, P455Quotient.eval R capT val (endWord b) ≠ P455Quotient.zero R T := by
    by_cases h : P455Quotient.eval R capT val (endWord false) ≠ P455Quotient.zero R T
    · exact ⟨false,h⟩
    · exact ⟨true,fun e => diff ((Classical.not_not.mp h).trans e.symm)⟩
  obtain ⟨b,nz⟩ := live
  have existsRep (a : Nat) (ha : a ∈ endWord b) :=
    P455Quotient.nonzero_representative R (val a) (P455Quotient.live_inputs R capT val _ nz a ha)
  let h (a : Nat) := if yes : a ∈ endWord b then (existsRep a yes).choose else []
  have rep (a) (mem : a ∈ endWord b) : P455Quotient.ofWord R T (h a) = val a := by
    simpa only [h,dif_pos mem] using (existsRep a mem).choose_spec.2
  have value := P455Quotient.eval_rep R capT val _ h rep
  have good := (P455Quotient.nonzero_iff R).mp (value ▸ nz)
  have clear (x y) (use : used x y) : Unmarked mark h x y := by
    intro a ma z mz
    have nope : ¬ (mark a z ∨ mark z a) := by
      intro hit
      obtain ⟨s,cross⟩ := pick_cross only ⟨a,ma,z,mz,hit⟩
      exact reject b h good x y use s cross
    exact ⟨fun e => nope (.inl e),fun e => nope (.inr e)⟩
  have support (s : Bool) (a) (m : a ∈ endWord s) : a ∈ endWord b := by
    cases s <;> cases b
    · exact m
    · exact (contents path a).mp m
    · exact (contents path a).mpr m
    · exact m
  apply diff
  rw [P455Quotient.eval_rep R capT val (endWord false) h (fun a m => rep a (support false a m)),
      P455Quotient.eval_rep R capT val (endWord true) h (fun a m => rep a (support true a m))]
  exact clear_chain capT path h clear

/-- Marked Section 8 identity conditional on the actual finite layout and
its two endpoint geometries. Every live crossed evaluation transfers one
of the three designated tester families to that same constant endpoint. -/
theorem marked_equal {r allow ts mark T} (capT : P455Quotient.Cap r T)
    (endWord : Bool → W) (layout : Layout r allow ts endWord)
    (c : Certificate) (only : MarksOnly mark c) (tester : Holds r allow mark T (c.query r ts))
    (val : Nat → P455Quotient.Q (rules r allow mark) T) :
    P455Quotient.eval (rules r allow mark) capT val (endWord false) =
      P455Quotient.eval (rules r allow mark) capT val (endWord true) := by
  apply compare capT c only endWord layout.path val
  intro b h good x y used s cross
  apply layout.clean b x y used
  exact P455UniformCross.crossed_word capT ts c tester (endWord b) (layout.uniform b)
    (layout.compressed b) x y (layout.frame b x y used) h good s cross

end P455ConstantLayout

end

/- Begin Problem455ActualGuards (from finite-semigroup-identity-bases). -/
section



namespace P455ActualGuards
open P455Witness P455SourceFamilies P455GuardProduct P455SingletonEvaluation
open P455SlotSaturation P455CrossedSupport Problem455.Slots P455Paths P455SupportBound
abbrev W := List Nat

theorem matched_change {x y u w} (n : Node) (m : Matches n x y)
    (diff : select [x,y] u ≠ select [x,y] w) : select [n.owner,n.mate] u ≠ select [n.owner,n.mate] w := by
  rcases m with ⟨a,b⟩|⟨a,b⟩
  · simpa only [a,b] using diff
  · simpa only [a,b,select_pair_symm y x] using diff

theorem no_guard {r allow ts u₀ w v x y} (cap₀ : P455Closure.Cap r u₀)
    (identity : (product r allow ts).Valid u₀ w)
    (changed : select [x,y] u₀ ≠ select [x,y] w)
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ v)
    (g : Guard) (anchor : Matches g.anchor x y) :
    ¬ Holds r allow (markNode g.anchor) v (g.query r ts) := by
  intro bad
  obtain ⟨b,back⟩ := replay (path.symm P455Closure.Move.symm) g bad
  let c := g.withBit b
  have same : c.anchor = g.anchor := by cases g <;> rfl
  have q : Holds r allow (markNode c.anchor) u₀ (c.query r ts) := same.symm ▸ back
  obtain ⟨keep,f,len,ho,hm,kind,ax,ay,capT,read⟩ := P455GuardRename.bounded_guard cap₀ ts c q
  exact (matched_change c.anchor (same ▸ anchor) changed)
    (test_projects identity keep ho hm f c.isFunc kind len ax ay capT read)

theorem capacity {r allow mark ts u₀ w v x y} (cap₀ : P455Closure.Cap r u₀)
    (identity : (product r allow ts).Valid u₀ w)
    (changed : select [x,y] u₀ ≠ select [x,y] w)
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ v)
    (flip₀ : ClosedFlip r allow u₀ x y) (capV : P455Closure.Cap r v) (flipV : ClosedFlip r allow v x y)
    (cmp : Compressed r v) : Capacity r allow mark v x y 4 := by
  have unif : UniformSlots r allow mark v x y :=
    uniform_variant path (P455GuardSubproduct.uniform cap₀ identity flip₀ changed)
  apply capacity_of_no_overflow unif cmp
  intro t ball i sl xs read
  obtain ⟨tag,bit,marked⟩ := P455SlotProduct.flip_anchor capV flipV
  let n : Node := ⟨x,y,tag⟩
  have hit : ∃ side : Bool, Near r allow mark v (if side then n.mate else n.owner) t 6 :=
    ball.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨side,p,walk,ep,len⟩ := hit
  let s : SlotCertificate := ⟨n,bit,side,p,i,.overflow xs⟩
  apply no_guard cap₀ identity changed path (.slot s) (.inl ⟨rfl,rfl⟩)
  refine ⟨marked,len,?_,True.intro⟩
  apply (route_iff ..).mpr
  exact ⟨remark_walk _ _ walk,ep.symm ▸ P455PortReflection.remark (P455GuardProduct.free_term r t i (.overflow xs)) read⟩

def EdgeViolation (r : Nat) (allow : Tag → Prop) (ts : Tiles) (v : W) (x y : Nat) :=
  ∃ (e : EdgeCertificate) (s : Bool), Matches (markedRecord (.edge e) s) x y ∧
    Holds r allow (P455SourceTheorem.sourceMarks id (.edge e)) v (e.query ts)

theorem only_edge {r allow ts u₀ w v x y} (cap₀ : P455Closure.Cap r u₀)
    (identity : (product r allow ts).Valid u₀ w)
    (changed : select [x,y] u₀ ≠ select [x,y] w)
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ v)
    (bad : Violation r allow ts v x y) : EdgeViolation r allow ts v x y := by
  obtain ⟨c,s,anchor,read⟩ := bad
  cases c with
  | slot p => exact False.elim (no_guard cap₀ identity changed path (.slot p) anchor read)
  | functionality f => exact False.elim (no_guard cap₀ identity changed path (.func f) anchor read)
  | edge e => exact ⟨e,s,anchor,read⟩

end P455ActualGuards

end

/- Begin Problem455LocalIdentity (from finite-semigroup-identity-bases). -/
section

/- Every distinguishing marked quotient valuation produces a forbidden
   incident edge on one of the actual source words. The two one-mark
   families have already been excluded by endpoint identity validity. -/
namespace P455LocalIdentity
open P455Witness P455SourceFamilies P455CrossedSupport P455SingletonEvaluation
open P455SlotSaturation P455GuardProduct P455ActualGuards P455Uncrossed
open P455MarkedPath P455Compression Problem455.Slots
abbrev W := List Nat

theorem marked_equal {r allow mark T} (capT : P455Quotient.Cap r T)
    (ts : Tiles) (c : Certificate) (only : MarksOnly mark c) (tester : Holds r allow mark T (c.query r ts))
    (f : P455Closure.Frame Nat) (l k : W) (x y : Nat) (hp : f.p = [x]) (hq : f.q = [y])
    (fv : f.Valid r allow noMark) (capF : P455Closure.Cap r (side f l k false))
    (u₀ w : W) (cap₀ : P455Closure.Cap r u₀) (identity : (product r allow ts).Valid u₀ w)
    (flip₀ : ClosedFlip r allow u₀ x y) (changed : select [x,y] u₀ ≠ select [x,y] w)
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ (side f l k false))
    (cmp : Compressed r (side f l k false))
    (feasible : ∀ b, ¬ EdgeViolation r allow ts (side f l k b) x y)
    (v : Nat → P455Quotient.Q (rules r allow mark) T) :
    let keep := retained r allow noMark (side f l k false) x y
    P455Quotient.eval (rules r allow mark) capT v (small (side f l k false) keep) =
    P455Quotient.eval (rules r allow mark) capT v (small (side f l k true) keep) := by
  let mv : P455Closure.Move r allow noMark (side f l k false) (side f l k true) :=
    ⟨f,false,l,k,fv,rfl,rfl,capF⟩
  have per := P455RetainedVariant.same_retained (mark := noMark) mv x y
  apply Classical.byContradiction
  intro neq
  have diff : P455Quotient.eval (rules r allow mark) capT v (ruleWord r allow noMark (side f l k false) x y) ≠
      P455Quotient.eval (rules r allow mark) capT v (ruleWord r allow noMark (side f l k true) x y) := by
    intro eq
    apply neq
    dsimp only
    rw [P455RetainedVariant.small_congr_names (side f l k true) per]
    exact eq
  obtain ⟨b,bad⟩ := compare_uniform capT ts c only tester f l k x y hp hq fv capF u₀
    (P455GuardSubproduct.uniform cap₀ identity flip₀ changed) path cmp v diff
  have pb : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ (side f l k b) := by
    cases b; exact path; exact .snoc path mv
  exact feasible b (only_edge cap₀ identity changed pb bad)

theorem coordinate_eval (val : Nat → Carrier r allow ts) (i : Index r allow ts) (w : W) :
    (product r allow ts).eval val w i = P455Quotient.eval i.R i.cap (fun x => val x i) w := by
  induction w with
  | nil => rfl
  | cons x w ih => exact congrArg (P455Quotient.mul i.R i.cap (val x i)) ih

theorem guard_coordinate (i : Index r allow ts) : ∃ c : Certificate,
    MarksOnly (P455SlotProduct.pairMark i.a i.b) c ∧
    Holds r allow (P455SlotProduct.pairMark i.a i.b) i.T (c.query r ts) := by
  obtain ⟨g,_,ax,ay,obs⟩ := i.accepted
  cases g with
  | slot s =>
    refine ⟨.slot s,?_,obs⟩
    intro a b h; exact ⟨false,.inl ⟨ax.trans h.1.symm,ay.trans h.2.symm⟩⟩
  | func f =>
    refine ⟨.functionality f,?_,obs⟩
    intro a b h; exact ⟨false,.inl ⟨ax.trans h.1.symm,ay.trans h.2.symm⟩⟩

end P455LocalIdentity

end

/- Begin Problem455PortUnique (from finite-semigroup-identity-bases). -/
section

/- The one-mark guards genuinely give uniqueness of an entire target
   record, including its tag. The graph may therefore use nodes, not
   merely the unordered set of their two variable names. -/
namespace P455PortUnique
open P455Witness P455Paths P455SourceFamilies P455CrossedSupport P455SlotSaturation
open P455SingletonEvaluation P455ActualGuards P455GuardProduct P455PortReflection Problem455.Slots
abbrev W := List Nat

theorem tag_unique {a b : Nat} (ne : a ≠ b) (s t : Tag) (p q : W)
    (len : s.length=t.length) (eq : s.flatMap (pair a b) ++ p = t.flatMap (pair a b) ++ q) : s=t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons x s ih =>
    cases t with
    | nil => simp at len
    | cons y t =>
      have lk : s.length=t.length := by simpa using len
      cases x <;> cases y <;> simp [List.flatMap_cons,pair,List.append_assoc,ne,Ne.symm ne] at eq ⊢
      all_goals exact ih _ lk eq

theorem node_unique {r allow mark w} (a b : Node) (own : a.owner=b.owner) (mate : a.mate=b.mate)
    (oa : Holds r allow mark w (typedNode a)) (ob : Holds r allow mark w (typedNode b)) : a=b := by
  obtain ⟨x,y,s⟩ := a; obtain ⟨z,t,v⟩ := b
  dsimp at own mate; subst z; subst t
  obtain ⟨ne,len,_,i,hi⟩ := oa
  obtain ⟨_,len',_,j,hj⟩ := ob
  change s.length+16=r at len; change v.length+16=r at len'
  have e : profile x y s i = profile x y v j := hi.symm.trans hj
  let pre := [x,x,y,x,y,y] ++ (List.replicate 5 [x,y,x,y]).flatten
  let post := fun bit => [x,y] ++ (pair x y bit ++ [x,y])
  have eq : pre ++ (s.flatMap (pair x y) ++ post i) = pre ++ (v.flatMap (pair x y) ++ post j) := by
    simpa only [pre,post,profile,profilePrefix,List.append_assoc] using e
  have := tag_unique ne s v _ _ (by omega) (List.append_cancel_left eq)
  cases this; rfl

theorem functional {r allow mark ts u₀ w v x y} (cap₀ : P455Closure.Cap r u₀)
    (valid : (product r allow ts).Valid u₀ w) (changed : select [x,y] u₀ ≠ select [x,y] w)
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ v)
    (cmp : Compressed r v) (n : Node) (side : Matches n x y)
    (recProof : Holds r allow mark v (typedNode n)) : P455GridRows.Functional r allow mark v ts n := by
  intro dir a b nb nc
  obtain ⟨ne,len,tag,bit,proj⟩ := recProof
  have anchor : Holds r allow (markNode n) v (markedNode n bit) := ⟨ne,len,tag,.inl ⟨rfl,rfl⟩,proj⟩
  have roleeq (k : Bool) : roleOf k a = roleOf k b := by
    apply Classical.byContradiction; intro d
    let f : FunctionalityCertificate := ⟨n,bit,a,b,dir,k⟩
    exact no_guard cap₀ valid changed path (.func f) side
      ⟨anchor,neighbor_remark nb,neighbor_remark nc,compressed_separates cmp d,True.intro⟩
  exact node_unique a b (roleeq false) (roleeq true) (neighbor_target_record nb) (neighbor_target_record nc)

end P455PortUnique

end

/- Begin Problem455BinaryEquality (from finite-semigroup-identity-bases). -/
section




namespace P455BinaryEquality
open P455Witness P455Closure P455Uncrossed P455SlotSaturation P455FirstTesters
open Problem455.Slots
abbrev W := List Nat

def BinaryNames (T : W) := ∀ a ∈ T, a=0 ∨ a=1
def IsProfile (r : Nat) (allow : Tag → Prop) (T : W) :=
  ∃ a b tag bit, a ≠ b ∧ tag.length+16 = r ∧ allow tag ∧ T = profile a b tag bit

theorem binary_move_profile {r allow T V} (h : Move r allow noMark T V)
    (two : BinaryNames T) : IsProfile r allow T := by
  obtain ⟨f,bit,l,k,ok,rfl,_,cap⟩ := h
  let a := f.pHead
  let b := f.qLast
  have ap : a ∈ f.p := by simp [a,Frame.p]
  have bq : b ∈ f.q := by simp [b,Frame.q]
  have ab := fun e : a = b => ok.2.2.2.2.2.1 a ap (e ▸ bq)
  have hr : 0 < r := by have := ok.1; omega
  have mem (z : Nat) (hz : z ∈ f.p ∨ z ∈ f.q) : z ∈ l ++ f.core bit ++ k := by
    have count : (f.core bit).count z = r := by
      have cz := ok.2.2.2.2.2.2.2 z hz
      cases bit; exact cz; exact (f.count_core z true).trans cz
    have ins := List.count_pos_iff.mp (count.symm ▸ hr)
    simp [ins]
  have az := two _ (mem a (.inl ap))
  have bz := two _ (mem b (.inr bq))
  have all : ∀ z ∈ l ++ f.core bit ++ k, z=a ∨ z=b := by
    intro z hz; rcases az with ha|ha <;> rcases bz with hb|hb <;> rcases two _ hz with h|h <;> simp_all
  have pr := f.cross_projection ok bit l k cap a b ap bq
  have eq : (l ++ f.core bit ++ k).filter (fun z => decide (z=a ∨ z=b)) = _ :=
    List.filter_eq_self.mpr (fun z hz => decide_eq_true (all z hz))
  rw [eq,P455SlotProduct.profile_eq] at pr
  exact ⟨a,b,f.tag,bit,ab,by have := ok.1; omega,ok.2.1,pr⟩

theorem no_move_in_factor {r allow U V T} (capT : Cap r T) (two : BinaryNames T)
    (plainT : ¬ IsProfile r allow T) (factor : P455Quotient.Factor U T) : ¬ Move r allow noMark U V := by
  rintro mv
  obtain ⟨l,k,rfl⟩ := factor
  exact plainT (binary_move_profile (mv.extend_of_cap l k capT) two)

theorem plain_good {r T U} (g : P455Quotient.Good (plain r) T U) : P455Quotient.Factor U T := by
  obtain ⟨v,p,h⟩ := g
  have eq : T=v := by
    induction p with
    | refl => rfl
    | snoc _ bad _ => exact False.elim bad
  exact eq ▸ h

/-- No source cap is assumed. Liveness provides the cap in the actual
    binary component and forces all assigned representatives to be honest
    factors, including units. -/
theorem plain_equal {r allow T} (capT : Cap r T) (two : BinaryNames T) (plainT : ¬ IsProfile r allow T)
    (f : Frame Nat) (l k : W) (x y : Nat) (hp : f.p = [x]) (hq : f.q = [y])
    (v : f.Valid r allow noMark) (val : Nat → P455Quotient.Q (plain r) T) :
    P455Quotient.eval (plain r) capT val (side f l k false) =
    P455Quotient.eval (plain r) capT val (side f l k true) := by
  classical
  let R := plain r
  let E := fun b => P455Quotient.eval R capT val (side f l k b)
  have one (b : Bool) (nz : E b ≠ P455Quotient.zero R T) : E b = E (!b) := by
    have rep (a) (h : a ∈ side f l k b) :=
      P455Quotient.nonzero_representative R _ (P455Quotient.live_inputs R capT val _ nz a h)
    let h a := if m : a ∈ side f l k b then (rep a m).choose else []
    have reps (a) (m : a ∈ side f l k b) : P455Quotient.ofWord R T (h a) = val a := by
      simpa only [h,dif_pos m] using (rep a m).choose_spec.2
    have eq := P455Quotient.eval_rep R capT val _ h reps
    change P455Quotient.eval R capT val (side f l k b) ≠ _ at nz
    have good := (P455Quotient.nonzero_iff R).mp (eq ▸ nz)
    have cap := P455Quotient.good_cap R capT good
    rcases equal_or_move f l k b x y hp hq v h (mark := noMark) (fun _ _ _ _ => ⟨id,id⟩) cap with raw|move
    · change P455Quotient.eval R capT val _ = P455Quotient.eval R capT val _
      rw [eq,raw,P455Quotient.eval_rep R capT val (side f l k (!b)) h
        (fun a m => reps a ((same_letters f l k b a).mpr m))]
    · exact False.elim (no_move_in_factor capT two plainT (plain_good good) move)
  by_cases zero : E false = P455Quotient.zero R T
  · by_cases z : E true = P455Quotient.zero R T
    · exact zero.trans z.symm
    · exact (one true z).symm
  · exact one false zero

end P455BinaryEquality

end

/- Begin Problem455MarkedRank (from finite-semigroup-identity-bases). -/
section



namespace P455MarkedRank
open P455Witness P455SourceFamilies P455CrossedSupport P455SingletonEvaluation
open P455SlotSaturation P455ActualGuards P455Uncrossed P455Compression P455FirstRewrite
open P455FirstTesters P455SupportBound Problem455.Slots
abbrev W := List Nat

def model (r : Nat) (allow : Tag → Prop) (ts : Tiles) :=
  combine (P455GuardProduct.product r allow ts) (P455EdgeProduct.product r allow ts)

theorem eval_pair {A B : Type} (M : Model A) (N : Model B) (v : Nat → A × B) (w : W) :
    (combine M N).eval v w = (M.eval (fun a => (v a).1) w,N.eval (fun a => (v a).2) w) := by
  induction w with
  | nil => rfl
  | cons a w ih => change (_,_) = (_,_); rw [ih]; rfl

theorem valid_pair {A B : Type} (M : Model A) (N : Model B) (u v : W) :
    (combine M N).Valid u v ↔ M.Valid u v ∧ N.Valid u v := by
  constructor
  · intro h; refine ⟨valid_left M N h,?_⟩
    intro f
    have e := h (fun a => (M.unit,f a))
    simpa only [eval_pair,Prod.mk.injEq] using (congrArg Prod.snd e)
  · rintro ⟨m,n⟩ val
    rw [eval_pair,eval_pair,m,n]

theorem endpoint_feasible {r allow ts u w x y} (cap : P455Closure.Cap r u)
    (ident : (model r allow ts).Valid u w) (changed : select [x,y] u ≠ select [x,y] w) :
    ¬ EdgeViolation r allow ts u x y := by
  rintro ⟨e,s,match',read⟩
  have obs := P455EdgeProduct.endpoint_observed cap ((valid_pair ..).mp ident).2 e read
  have diff := matched_change _ match' changed
  cases s
  · exact diff obs.1
  · exact diff obs.2

theorem edge_eval {r allow ts} (v : Nat → P455EdgeProduct.Carrier r allow ts)
    (i : P455EdgeProduct.Index r allow ts) (w : W) :
    (P455EdgeProduct.product r allow ts).eval v w i = P455Quotient.eval i.R i.cap (fun a => v a i) w := by
  induction w with
  | nil => rfl
  | cons x _ ih => exact congrArg (P455Quotient.mul i.R i.cap (v x i)) ih

theorem edge_coordinate {r allow ts} (i : P455EdgeProduct.Index r allow ts) : ∃ c : Certificate,
    MarksOnly (P455EdgeProduct.marks i.a i.b i.c i.d) c ∧
    Holds r allow (P455EdgeProduct.marks i.a i.b i.c i.d) i.T (c.query r ts) := by
  obtain ⟨e,ea,eb,ec,ed,_,obs⟩ := i.test
  refine ⟨.edge e,?_,obs⟩
  intro a b h
  rcases h with h|h
  · exact ⟨false,.inl ⟨ea.trans h.1.symm,eb.trans h.2.symm⟩⟩
  · exact ⟨true,.inl ⟨ec.trans h.1.symm,ed.trans h.2.symm⟩⟩

def boundN := 2*(1+28)*geometric 28 6
def bound (r : Nat) := boundN + r*boundN + 1

theorem small_valid {r allow ts} (f : P455Closure.Frame Nat) (l k : W) (x y : Nat)
    (hp : f.p = [x]) (hq : f.q = [y]) (fv : f.Valid r allow noMark)
    (capF : P455Closure.Cap r (side f l k false))
    (u₀ w : W) (cap₀ : P455Closure.Cap r u₀)
    (identity : (P455GuardProduct.product r allow ts).Valid u₀ w)
    (flip₀ : ClosedFlip r allow u₀ x y) (changed : select [x,y] u₀ ≠ select [x,y] w)
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ (side f l k false))
    (cmp : Compressed r (side f l k false)) (feasible : ∀ b, ¬ EdgeViolation r allow ts (side f l k b) x y) :
    let keep := retained r allow noMark (side f l k false) x y
    (model r allow ts).Valid (small (side f l k false) keep) (small (side f l k true) keep) := by
  dsimp only
  apply (valid_pair ..).mpr
  constructor
  · intro val; funext i
    obtain ⟨c,only,test⟩ := P455LocalIdentity.guard_coordinate i
    rw [P455LocalIdentity.coordinate_eval,P455LocalIdentity.coordinate_eval]
    exact P455LocalIdentity.marked_equal i.cap ts c only test f l k x y hp hq fv capF
      u₀ w cap₀ identity flip₀ changed path cmp feasible _
  · intro val; funext i
    obtain ⟨c,only,test⟩ := edge_coordinate i
    rw [edge_eval,edge_eval]
    exact P455LocalIdentity.marked_equal i.cap ts c only test f l k x y hp hq fv capF
      u₀ w cap₀ identity flip₀ changed path cmp feasible _

theorem bounded_step {r allow ts} (f : P455Closure.Frame Nat) (l k : W) (x y : Nat)
    (hp : f.p = [x]) (hq : f.q = [y]) (fv : f.Valid r allow noMark)
    (capF : P455Closure.Cap r (side f l k false))
    (u₀ w : W) (cap₀ : P455Closure.Cap r u₀) (ident : (model r allow ts).Valid u₀ w)
    (flip₀ : ClosedFlip r allow u₀ x y) (changed : select [x,y] u₀ ≠ select [x,y] w)
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ (side f l k false))
    (cmp : Compressed r (side f l k false)) (feasible : ∀ b, ¬ EdgeViolation r allow ts (side f l k b) x y) :
    P455FirstRewrite.Step (fun a b => (model r allow ts).Valid a b ∧ rank a b ≤ bound r)
      (side f l k false) (side f l k true) := by
  have idG := ((valid_pair ..).mp ident).1
  apply bounded_step_of_capacity (model r allow ts) (mark := noMark) f l k hp hq fv false capF
  · exact capacity cap₀ idG changed path flip₀ capF ⟨f,false,l,k,hp,hq,fv,rfl⟩ cmp
  · exact small_valid f l k x y hp hq fv capF u₀ w cap₀ idG flip₀ changed path cmp feasible

end P455MarkedRank

end

/- Begin Problem455BinaryProduct (from finite-semigroup-identity-bases). -/
section

/- Finite binary coordinates. Profile coordinates use their actual marked-
   move quotient with the empty set of marks. All other binary templates
   use the plain factor monoid. The unary power is included explicitly. -/
namespace P455BinaryProduct
open P455Witness P455FirstRewrite P455FirstTesters P455BinaryEquality P455SlotSaturation
open P455Uncrossed Problem455.Slots
abbrev W := List Nat

structure Index (r : Nat) (allow : Tag → Prop) where
  num : Fin (Problem455Finite.wordsUpTo [0,1] (2*r)).length
  prof : Bool
  cap : P455Closure.Cap r ((Problem455Finite.wordsUpTo [0,1] (2*r)).get num)
  ok : let T := (Problem455Finite.wordsUpTo [0,1] (2*r)).get num
       (T = power r ∨ (0 < T.count 0 ∧ 0 < T.count 1)) ∧ (prof = true ↔ IsProfile r allow T)

def Index.T (i : Index r allow) := (Problem455Finite.wordsUpTo [0,1] (2*r)).get i.num
def Index.R (i : Index r allow) := if i.prof then rules r allow noMark else plain r
theorem Index.bound (i : Index r allow) : P455Quotient.Cap i.R.r i.T := by
  cases b : i.prof <;> simpa [Index.R,Index.T,b,plain,rules,Problem455Finite.rules,P455Quotient.Cap,P455Closure.Cap] using i.cap

abbrev Carrier (r : Nat) (allow : Tag → Prop) := (i : Index r allow) → P455Quotient.Q i.R i.T
def model (r : Nat) (allow : Tag → Prop) : Model (Carrier r allow) where
  op := fun x y i => P455Quotient.mul i.R i.bound (x i) (y i)
  unit := fun i => P455Quotient.ofWord i.R i.T []
  assoc := fun x y z => funext (fun i => P455Quotient.mul_assoc i.R i.bound (x i) (y i) (z i))
  oneL := fun x => funext (fun i => (P455Quotient.unit_laws i.R i.bound (x i)).1)
  oneR := fun x => funext (fun i => (P455Quotient.unit_laws i.R i.bound (x i)).2)

theorem eval_at (i : Index r allow) (v : Nat → Carrier r allow) (w : W) :
    (model r allow).eval v w i = P455Quotient.eval i.R i.bound (fun x => v x i) w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (P455Quotient.mul i.R i.bound (v a i)) ih

theorem empty_mark_eval {r allow T} (cap : P455Closure.Cap r T)
    (f : P455Closure.Frame Nat) (l k : W) (x y : Nat) (hp : f.p = [x]) (hq : f.q = [y])
    (fv : f.Valid r allow noMark) (val : Nat → P455Quotient.Q (rules r allow noMark) T) :
    P455Quotient.eval (rules r allow noMark) cap val (side f l k false) =
    P455Quotient.eval (rules r allow noMark) cap val (side f l k true) := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨b,_,⟨h,rep⟩,_⟩ := difference_live_representatives cap f l k val diff
  have eq := uncrossed_eval cap f l k b x y hp hq fv val h (fun a m => (rep a m).2)
    (fun _ _ _ _ => ⟨id,id⟩)
  cases b
  · exact diff eq
  · exact diff eq.symm

theorem identity {r allow} (f : P455Closure.Frame Nat) (l k : W) (x y : Nat)
    (hp : f.p = [x]) (hq : f.q = [y]) (fv : f.Valid r allow noMark) :
    (model r allow).Valid (side f l k false) (side f l k true) := by
  intro val; funext i; rw [eval_at,eval_at]
  have names : BinaryNames i.T := by
    intro a ha; have h := P455GuardSubproduct.letters (List.get_mem _ i.num) a ha
    simpa using h
  let w := side f l k
  have coord (R : P455Quotient.Rules Nat) (cap : P455Quotient.Cap R.r i.T)
      (eq : R = i.R) (any : ∀ v : Nat → P455Quotient.Q R i.T,
       P455Quotient.eval R cap v (w false) = P455Quotient.eval R cap v (w true)) :
      P455Quotient.eval i.R i.bound (fun x => val x i) (w false) =
        P455Quotient.eval i.R i.bound (fun x => val x i) (w true) := by subst R; exact any _
  cases bit : i.prof with
  | false =>
    apply coord (plain r) i.cap (by simp [Index.R,bit])
    exact plain_equal i.cap names (fun h => by have := i.ok.2.mpr h; simp_all) f l k x y hp hq fv
  | true =>
    apply coord (rules r allow noMark) i.cap (by simp [Index.R,bit])
    exact empty_mark_eval i.cap f l k x y hp hq fv

end P455BinaryProduct

end

/- Begin Problem455FullSingleton (from finite-semigroup-identity-bases). -/
section




namespace P455FullSingleton
open P455Witness P455SourceFamilies P455CrossedSupport P455ActualGuards
open P455MarkedRank P455Uncrossed P455Compression P455FirstRewrite
open P455FirstTesters P455SlotSaturation P455SupportBound Problem455.Slots
abbrev W := List Nat

def model (r : Nat) (allow : Tag → Prop) (ts : Tiles) :=
  combine (product r) (combine (P455MarkedRank.model r allow ts)
    (combine (P455BinaryProduct.model r allow) (P455StructuralProduct.product r allow)))

theorem short {r : Nat} (hr : 0 < r) (i : P455FirstTesters.Index r) : i.val.length < 2*r := by
  rcases i.property with p|b
  · rw [p,power,List.length_replicate]; omega
  · have count {w : W} (names : ∀ x ∈ w, x=0 ∨ x=1) : w.length = w.count 0 + w.count 1 := by
      induction w with
      | nil => rfl
      | cons x t ih =>
        have tail := ih (fun a m => names a (List.mem_cons_of_mem _ m))
        rcases names x List.mem_cons_self with h|h <;> simp [h,tail,List.count_cons] <;> omega
    have len := count b.1
    have ac := b.2.1 0; have bc := b.2.1 1; have under := b.2.2.2.2
    omega

theorem primitive_identity {r allow} (f : P455Closure.Frame Nat) (l k : W) (x y : Nat)
    (hp : f.p = [x]) (hq : f.q = [y]) (fv : f.Valid r allow noMark) :
    (product r).Valid (side f l k false) (side f l k true) := by
  have hr : 0 < r := by have := fv.1; omega
  intro val; funext i
  have eq (w : W) : (product r).eval val w i = P455Quotient.eval (plain r) i.cap (fun x => val x i) w := by
    induction w with
    | nil => rfl
    | cons a w ih => exact congrArg (P455Quotient.mul (plain r) i.cap (val a i)) ih
  rw [eq,eq]
  have binary : P455BinaryEquality.BinaryNames i.val := by
    rcases i.property with e|b
    · intro a m; rw [e] at m; exact .inl (List.eq_of_mem_replicate m)
    · exact b.1
  have notProf : ¬ P455BinaryEquality.IsProfile r allow i.val := by
    rintro ⟨a,b,t,bit,_,len,_,profileEq⟩
    have lt := short hr i
    rw [profileEq,P455ProfileComponent.profile_length,len] at lt; omega
  exact P455BinaryEquality.plain_equal i.cap binary notProf f l k x y hp hq fv _

theorem guard_valid {r allow ts u v} (valid : (model r allow ts).Valid u v) :
    (P455GuardProduct.product r allow ts).Valid u v :=
  ((valid_pair ..).mp (((valid_pair ..).mp ((valid_pair ..).mp valid).2).1)).1

theorem small_valid {r allow ts} (f : P455Closure.Frame Nat) (l k : W) (x y : Nat)
    (hp : f.p = [x]) (hq : f.q = [y]) (fv : f.Valid r allow noMark)
    (capF : P455Closure.Cap r (side f l k false))
    (u₀ w : W) (cap₀ : P455Closure.Cap r u₀) (valid : (model r allow ts).Valid u₀ w)
    (flip₀ : ClosedFlip r allow u₀ x y) (changed : select [x,y] u₀ ≠ select [x,y] w)
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ (side f l k false))
    (cmp : Compressed r (side f l k false)) (feasible : ∀ b, ¬ EdgeViolation r allow ts (side f l k b) x y) :
    let keep := retained r allow noMark (side f l k false) x y
    (model r allow ts).Valid (small (side f l k false) keep) (small (side f l k true) keep) := by
  let u := side f l k false
  let keep := retained r allow noMark u x y
  obtain ⟨lt,cx,cy,_⟩ := flip_counts capF (show ClosedFlip r allow u x y from ⟨f,false,l,k,hp,hq,fv,rfl⟩)
  have hx : x ∈ keep := mem_retained.mpr ⟨List.count_pos_iff.mp (cx.symm ▸ (by omega : 0 < r)),.inl (.inl (P455Paths.near_self ..))⟩
  have hy : y ∈ keep := mem_retained.mpr ⟨List.count_pos_iff.mp (cy.symm ▸ (by omega : 0 < r)),.inl (.inr (P455Paths.near_self ..))⟩
  obtain ⟨g,L,K,gp,gq,gv,both,_⟩ := P455CompressedFrame.canonical_pair f l k keep hx hy hp hq fv false capF
  change (model r allow ts).Valid (small (side f l k false) keep) (small (side f l k true) keep)
  have mark := P455MarkedRank.small_valid f l k x y hp hq fv capF u₀ w cap₀ (guard_valid valid)
    flip₀ changed path cmp feasible
  refine (valid_pair ..).mpr ⟨?_,(valid_pair ..).mpr ⟨mark,(valid_pair ..).mpr ⟨?_,?_⟩⟩⟩
  · rw [both,both]; exact primitive_identity g L K x y gp gq gv
  · rw [both,both]; exact P455BinaryProduct.identity g L K x y gp gq gv
  · rw [both,both]; exact P455StructuralProduct.identity g L K x y gp gq gv

/-- The small identity is semantically proved in every coordinate above.
    Applying its common nonempty substitution is one ordinary semigroup
    deduction step on the actual source words. -/
theorem bounded_step {r allow ts} (f : P455Closure.Frame Nat) (l k : W) (x y : Nat)
    (hp : f.p = [x]) (hq : f.q = [y]) (fv : f.Valid r allow noMark)
    (capF : P455Closure.Cap r (side f l k false))
    (u₀ w : W) (cap₀ : P455Closure.Cap r u₀) (ident : (model r allow ts).Valid u₀ w)
    (flip₀ : ClosedFlip r allow u₀ x y) (changed : select [x,y] u₀ ≠ select [x,y] w)
    (path : P455Quotient.Walk (P455Closure.Move r allow noMark) u₀ (side f l k false))
    (cmp : Compressed r (side f l k false)) (feasible : ∀ b, ¬ EdgeViolation r allow ts (side f l k b) x y) :
    P455FirstRewrite.Step (fun a b => (model r allow ts).Valid a b ∧ rank a b ≤ bound r)
      (side f l k false) (side f l k true) := by
  apply bounded_step_of_capacity (model r allow ts) (mark := noMark) f l k hp hq fv false capF
  · exact capacity cap₀ (guard_valid ident) changed path flip₀ capF ⟨f,false,l,k,hp,hq,fv,rfl⟩ cmp
  · exact small_valid f l k x y hp hq fv capF u₀ w cap₀ ident flip₀ changed path cmp feasible

theorem no_basis_of_witnesses {r allow ts} (hr : 0 < r)
    (unbounded : ∀ k, ∃ U V D, RankWitness (model r allow ts) r U V D ∧ k < D.length)
    (basis : List (W × W)) (sound : ∀ u v, (u,v) ∈ basis → (model r allow ts).Valid u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (model r allow ts).Valid U V ∧ ¬ Derives (fun u v => (u,v) ∈ basis) U V :=
  first_change_no_finite_basis _ r hr unbounded basis sound

end P455FullSingleton

end

/- Begin Problem455FiniteModel (from finite-semigroup-identity-bases). -/
section





namespace P455FiniteModel
open P455FirstRewrite

def Covered (α : Type) := ∃ xs : List α, ∀ a, a ∈ xs

theorem from_codes {α β : Type} (f : α → β) (inj : ∀ a b, f a=f b → a=b)
    (xs : List β) (all : ∀ a, f a∈xs) : Covered α := by
  classical
  let pick (b : β) := if h : ∃ a, f a=b then [Classical.choose h] else []
  refine ⟨xs.flatMap pick,fun a => List.mem_flatMap.mpr ⟨f a,all a,?_⟩⟩
  have h : ∃ z, f z=f a := ⟨a,rfl⟩
  simp [pick,h,inj _ _ (Classical.choose_spec h)]

theorem fin (n : Nat) : Covered (Fin n) :=
  ⟨List.finRange n,fun a => by
    have h : a.val<(List.finRange n).length := by simp
    simpa using (List.getElem_mem (l := List.finRange n) h)⟩
theorem bool : Covered Bool := ⟨[false,true],fun b => by cases b <;> simp⟩

theorem sigma {ι : Type} {F : ι → Type} (base : Covered ι) (each : ∀ i, Covered (F i)) :
    Covered (Sigma F) := by
  obtain ⟨indices,all⟩ := base
  let vals (i) := Classical.choose (each i)
  refine ⟨indices.flatMap (fun i => (vals i).map (Sigma.mk i)),?_⟩
  rintro ⟨i,x⟩
  exact List.mem_flatMap.mpr ⟨i,all i,List.mem_map.mpr ⟨x,Classical.choose_spec (each i) x,rfl⟩⟩

theorem prod {α β : Type} (a : Covered α) (b : Covered β) : Covered (α×β) := by
  obtain ⟨xs,h⟩ := a; obtain ⟨ys,k⟩ := b
  exact ⟨xs.flatMap (fun x => ys.map (fun y => (x,y))),fun (x,y) =>
    List.mem_flatMap.mpr ⟨x,h x,List.mem_map.mpr ⟨y,k y,rfl⟩⟩⟩

theorem pi {ι : Type} {F : ι → Type} (base : Covered ι) (each : ∀ i, Covered (F i))
    (zero : ∀ i,F i) : Covered ((i : ι) → F i) := by
  classical
  obtain ⟨indices,all⟩ := base
  let set (f : (i : ι) → F i) (j : ι) (v : F j) := fun i : ι => if e : j=i then e ▸ v else f i
  have build (xs : List ι) : ∃ vs : List ((i : ι) → F i), ∀ f : (i : ι) → F i,
      ∃ g∈vs, ∀ i∈xs, g i=f i := by
    induction xs with
    | nil => exact ⟨[zero],fun _ => ⟨zero,by simp,by simp⟩⟩
    | cons j xs ih =>
      obtain ⟨gs,good⟩ := ih
      obtain ⟨ys,full⟩ := each j
      refine ⟨gs.flatMap (fun g => ys.map (set g j)),?_⟩
      intro f
      obtain ⟨g,mg,match'⟩ := good f
      refine ⟨set g j (f j),List.mem_flatMap.mpr ⟨g,mg,List.mem_map_of_mem (full _)⟩,?_⟩
      intro i mi
      by_cases e : j=i
      · subst i; simp [set]
      · simpa [set,e] using match' i ((List.mem_cons.mp mi).resolve_left (Ne.symm e))
  obtain ⟨gs,h⟩ := build indices
  refine ⟨gs,?_⟩; intro f
  obtain ⟨g,mg,agree⟩ := h f
  exact (funext (fun i => agree i (all i))) ▸ mg

theorem from_covered {α β : Type} (code : α → β) (inj : ∀ a b, code a=code b → a=b)
    (cov : Covered β) : Covered α := by
  obtain ⟨xs,h⟩ := cov
  exact from_codes code inj xs (fun _ => h _)

theorem coordinate {ι : Type} (inds : Covered ι) (rs : ι → P455Quotient.Rules Nat)
    (ts : ι → List Nat) : Covered ((i : ι) → P455Quotient.Q (rs i) (ts i)) :=
  pi inds (fun i => ⟨_,Problem455Finite.carrier_complete (rs i) (ts i)⟩)
    (fun i => P455Quotient.zero (rs i) (ts i))

theorem primitive (r : Nat) : Covered (P455FirstTesters.Carrier r) :=
  coordinate (from_codes Subtype.val (fun _ _ => Subtype.ext) _ P455FirstTesters.index_covered) _ _

theorem binary (r allow) : Covered (P455BinaryProduct.Carrier r allow) := by
  apply coordinate (from_covered (fun i : P455BinaryProduct.Index r allow => (i.num,i.prof)) _ (prod (fin _) bool))
  intro i j; cases i; cases j; simp

theorem structural (r allow) : Covered (P455StructuralProduct.Carrier r allow) := by
  apply coordinate (from_covered (fun i : P455StructuralProduct.Index r allow => i.pos) _ (fin _))
  intro i j; cases i; cases j; simp

abbrev GCode (r : Nat) := (k : Bool) ×
  (Fin (P455GuardProduct.words r k).length × Fin (P455GuardProduct.width k) × Fin (P455GuardProduct.width k))

theorem guard (r allow ts) : Covered (P455GuardProduct.Carrier r allow ts) := by
  let f (i : P455GuardProduct.Index r allow ts) : GCode r := ⟨i.kind,i.pos,i.a,i.b⟩
  apply coordinate (from_covered f _ (sigma bool (fun _ => prod (fin _) (prod (fin _) (fin _)))))
  intro i j eq
  cases i with
  | mk k i a b cp ok =>
    cases j with
    | mk m j c d cq oq =>
      obtain km : k=m := congrArg Sigma.fst eq
      subst m
      have e : (i,a,b)=(j,c,d) := eq_of_heq (Sigma.mk.inj eq).2
      simpa using e

theorem edge (r allow ts) : Covered (P455EdgeProduct.Carrier r allow ts) := by
  apply coordinate (from_covered
    (fun i : P455EdgeProduct.Index r allow ts => (i.num,i.a,i.b,i.c,i.d)) _
    (prod (fin _) (prod (fin _) (prod (fin _) (prod (fin _) (fin _))))))
  intro i j; cases i; cases j; simp

/-- An actual finite cover for the very type underlying the monoid used
    in both rank directions. No computability of a Prop-valued tile
    predicate is asserted by this classical cover. -/
theorem fixed_product (r allow ts) :
    Covered (P455FirstTesters.Carrier r ×
      ((P455GuardProduct.Carrier r allow ts × P455EdgeProduct.Carrier r allow ts) ×
       (P455BinaryProduct.Carrier r allow × P455StructuralProduct.Carrier r allow))) :=
  prod (primitive r) (prod (prod (guard ..) (edge ..)) (prod (binary ..) (structural ..)))

end P455FiniteModel

end

/- Begin Problem455PrefixValidity (from finite-semigroup-identity-bases). -/
section



namespace P455Prefix
open P455FirstRewrite P455FirstTesters P455Quotient

abbrev Word := List Nat
def dropName (x : Nat) (u : Word) := u.filter (· != x)

/-- In a live product of arbitrary representatives in a capped coordinate,
    an input occurring too often must represent the unit. -/
theorem overflow_unit {R : Rules Nat} {T : Word} (cap : Cap R.r T)
    (v : Nat → Q R T) (u : Word) (x : Nat) (many : R.r < u.count x)
    (live : eval R cap v u ≠ zero R T) : v x = ofWord R T [] := by
  classical
  have mem : x ∈ u := List.count_pos_iff.mp (by omega)
  have reps (z) (hz : z ∈ u) := nonzero_representative R (v z) (live_inputs R cap v u live z hz)
  let h : Nat → Word := fun z => if hz : z ∈ u then (reps z hz).choose else []
  have rep (z) (hz : z ∈ u) : ofWord R T (h z) = v z := by
    simpa [h,hz] using (reps z hz).choose_spec.2
  have g := (nonzero_iff R).mp ((eval_rep R cap v u h rep) ▸ live)
  have bounded := good_cap R cap g
  have empty : h x = [] := by
    cases e : h x with
    | nil => rfl
    | cons a t =>
      have c : 1 ≤ (h x).count a := by rw [e]; simp
      have l := Nat.mul_le_mul_left (u.count x) c
      have split := P455DonorInterval.split_contributions h u x a
      have b := bounded a
      simp only [Nat.mul_one] at l
      omega
  simpa [empty] using (rep x mem).symm

theorem unit_drop {R : Rules Nat} {T : Word} (cap : Cap R.r T)
    (v : Nat → Q R T) (x : Nat) (unit : v x = ofWord R T []) (u : Word) :
    eval R cap v u = eval R cap v (dropName x u) := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    by_cases e : a = x
    · subst a; simpa [dropName,eval,unit,(unit_laws R cap _).1] using ih
    · simpa [dropName,eval,e] using congrArg (mul R cap (v a)) ih

theorem overflow_coordinate {R : Rules Nat} {T : Word} (cap : Cap R.r T)
    (v : Nat → Q R T) {u w : Word} {x : Nat}
    (cu : R.r < u.count x) (cw : R.r < w.count x)
    (same : dropName x u = dropName x w) : eval R cap v u = eval R cap v w := by
  by_cases hu : v x = ofWord R T []
  · rw [unit_drop cap v x hu u, unit_drop cap v x hu w,same]
  · have z (a : Word) (c : R.r < a.count x) : eval R cap v a = zero R T :=
      Classical.byContradiction (fun nz => hu (overflow_unit cap v a x c nz))
    rw [z u cu,z w cw]

theorem power_eval {r : Nat} (i : Index r) (v : Nat → Carrier r) (w : Word) :
    (product r).eval v w i = eval (plain r) i.cap (fun a => v a i) w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (mul (plain r) i.cap (v a i)) ih

/-- The erasure identity holds in the actual fixed product including all
    marked and unmarked coordinates. All variable evaluations are arbitrary. -/
theorem overflow_valid {r allow ts} {u w : Word} {x : Nat}
    (cu : r < u.count x) (cw : r < w.count x) (same : dropName x u = dropName x w) :
    (P455FullSingleton.model r allow ts).Valid u w := by
  apply (P455MarkedRank.valid_pair ..).mpr
  refine ⟨?_,(P455MarkedRank.valid_pair ..).mpr ⟨(P455MarkedRank.valid_pair ..).mpr ⟨?_,?_⟩,
    (P455MarkedRank.valid_pair ..).mpr ⟨?_,?_⟩⟩⟩
  · intro v; funext i; rw [power_eval,power_eval]
    exact overflow_coordinate i.cap _ cu cw same
  · intro v; funext i; rw [P455LocalIdentity.coordinate_eval,P455LocalIdentity.coordinate_eval]
    exact overflow_coordinate (R := i.R) (T := i.T) i.cap _ cu cw same
  · intro v; funext i; rw [P455MarkedRank.edge_eval,P455MarkedRank.edge_eval]
    exact overflow_coordinate (R := i.R) (T := i.T) i.cap _ cu cw same
  · intro v; funext i; rw [P455BinaryProduct.eval_at,P455BinaryProduct.eval_at]
    have capr : i.R.r = r := by
      cases h : i.prof <;> simp [P455BinaryProduct.Index.R,h,plain,P455Witness.rules,Problem455Finite.rules]
    exact overflow_coordinate i.bound _ (by simpa [capr] using cu) (by simpa [capr] using cw) same
  · intro v; funext i; rw [P455StructuralProduct.coordinate,P455StructuralProduct.coordinate]
    exact overflow_coordinate (R := plain r) (T := i.T) i.cap _ cu cw same

end P455Prefix

end

/- Begin Problem455ReductionBoundary (from finite-semigroup-identity-bases). -/
section

/- These two conditional implications use the very same tester product.
   The geometric data required to apply them are exhibited in the types. -/
namespace P455ReductionBoundary
open P455Witness P455FirstRewrite P455CrossedSupport P455SourceFamilies P455SlotSaturation
open P455ActualGuards P455Uncrossed P455FullSingleton P455Schedule Problem455.Slots
abbrev W := List Nat

theorem sym_step {G : W → W → Prop} {u v} (st : Step G u v) : Step G v u := by
  obtain ⟨a,b,l,k,h,rule,an,bn,hn,lo,hi⟩ := st
  exact ⟨b,a,l,k,h,rule.symm,bn,an,hn,hi,lo⟩

/-- Data on a scheduled local change. Independent intermediate words need
    no assumed algebraic validity. The changed pair and path refer back
    to the original endpoint identity U,V. -/
structure Layout (r : Nat) (allow : Tag → Prop) (ts : Tiles) (U V A B : W) where
  x : Nat
  y : Nat
  f : P455Closure.Frame Nat
  l : W
  k : W
  bit : Bool
  hp : f.p = [x]
  hq : f.q = [y]
  frame : f.Valid r allow noMark
  cap : P455Closure.Cap r (side f l k false)
  anchor : ClosedFlip r allow U x y
  changed : select [x,y] U ≠ select [x,y] V
  path : P455Quotient.Walk (P455Closure.Move r allow noMark) U (side f l k bit)
  compressed : Compressed r (side f l k bit)
  legal : ∀ b, ¬ EdgeViolation r allow ts (side f l k b) x y
  fromWord : A = side f l k bit
  toWord : B = side f l k (!bit)

theorem Layout.step {r allow ts U V A B} (g : Layout r allow ts U V A B)
    (capU : P455Closure.Cap r U) (idUV : (model r allow ts).Valid U V) :
    Step (fun a b => (model r allow ts).Valid a b ∧ rank a b ≤ P455MarkedRank.bound r) A B := by
  have mv : P455Closure.Move r allow noMark (side g.f g.l g.k false) (side g.f g.l g.k true) :=
    ⟨g.f,false,g.l,g.k,g.frame,rfl,rfl,g.cap⟩
  have path0 : P455Quotient.Walk (P455Closure.Move r allow noMark) U (side g.f g.l g.k false) := by
    cases h : g.bit
    · simpa [h] using g.path
    · exact .snoc (by simpa [h] using g.path) mv.symm
  have cmp0 : Compressed r (side g.f g.l g.k false) := by
    cases h : g.bit
    · simpa [h] using g.compressed
    · have cmp := g.compressed; rw [h] at cmp
      exact fun a b link => cmp a b ((Problem455BlockBridge.move_link mv a b).mp link)
  have st := bounded_step g.f g.l g.k g.x g.y g.hp g.hq g.frame g.cap U V capU idUV g.anchor
    g.changed path0 cmp0 g.legal
  have transport {a b c d : W} {G : W → W → Prop} (h : a=c) (j : b=d) (s : Step G c d) :
      Step G a b := by subst c; subst d; exact s
  apply transport g.fromWord g.toWord
  cases g.bit
  · exact st
  · exact sym_step st

theorem scheduled_deduction {r allow ts C E} (acy : Acyclic C E) (A B : Bits)
    (start : Good C E A) (finish : Good C E B) (fixed : ∀ a, A a ≠ B a → a ∈ C)
    (word : Bits → W) (cap : P455Closure.Cap r (word A))
    (valid : (model r allow ts).Valid (word A) (word B))
    (geometry : ∀ s t, Toward C E B s t → Nonempty (Layout r allow ts (word A) (word B) (word s) (word t))) :
    Derives (fun a b => (model r allow ts).Valid a b ∧ rank a b ≤ P455MarkedRank.bound r) (word A) (word B) :=
  derivation acy A B start finish fixed word _ (fun s t move => (geometry s t move).elim
    (fun g => g.step cap valid))

/-- The size parameter is inside the quantifier for one fixed monoid.
    The profile-geometry and semantic inputs are explicit, especially
    the constant identity and the complete class of the all-zero word. -/
theorem rectangle_family_no_basis {r allow ts} (hr : 0 < r)
    (padding : ∀ k : Nat, ∃ (t : Nat) (middle tail : W), k < 2*t ∧
      (∀ x ∈ middle ++ tail, x < 2*t) ∧ P455Quotient.Cap r (P455RectangleRank.word t middle tail
        (P455RectangleRank.constant false)) ∧
      (model r allow ts).Valid (P455RectangleRank.word t middle tail (P455RectangleRank.constant false))
        (P455RectangleRank.word t middle tail (P455RectangleRank.constant true)) ∧
      (∀ w, (model r allow ts).Valid (P455RectangleRank.word t middle tail (P455RectangleRank.constant false)) w →
        ∃ b, w = P455RectangleRank.word t middle tail b) ∧
      (∀ b, (model r allow ts).Valid (P455RectangleRank.word t middle tail (P455RectangleRank.constant false))
        (P455RectangleRank.word t middle tail b) →
        (∀ i, i+1 < t → b i = true → b (i+1) = true) ∧ (0 < t → b (t-1) = true → b 0 = true)))
    (basis : List (W × W)) (sound : ∀ u v, (u,v) ∈ basis → (model r allow ts).Valid u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (model r allow ts).Valid U V ∧ ¬ Derives (fun u v => (u,v) ∈ basis) U V := by
  apply no_basis_of_witnesses hr _ basis sound
  intro k
  obtain ⟨t,m,z,big,letters,cap,eq,all,edges⟩ := padding k
  exact ⟨_,_,_,P455RectangleRank.witness hr (by omega) m z letters cap eq all edges,by simpa using big⟩

end P455ReductionBoundary

end

/- Begin Problem455StructuralReflection (from finite-semigroup-identity-bases). -/
section



namespace P455StructuralReflection
open P455Structural P455Witness P455SourceFamilies P455DefectRename P455SlotProduct
open P455FirstTesters P455FirstRewrite P455Quotient Problem455.Slots Problem455Swap

theorem map_edge {r allow w a b} (f : Nat → Nat) (inj : Injects f)
    (edge : Edge w r allow a b) : Edge (w.map f) r allow (f a) (f b) := by
  rcases edge with ⟨tag,recProof⟩|⟨tag,recProof⟩
  · exact .inl ⟨tag,rename_record f inj recProof⟩
  · exact .inr ⟨tag,rename_record f inj recProof⟩

theorem rename_test {r allow w} (f : Nat → Nat) (inj : Injects f)
    (test : Structural w r allow) : Structural (w.map f) r allow := by
  have width {k} (ww : Width k w) : Width k (w.map f) := by
    obtain ⟨c,len,covers⟩ := ww
    refine ⟨c.map f,by simpa using len,?_⟩
    intro a m
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
    exact List.mem_map_of_mem (covers b mb)
  rcases test with ⟨ww,o,p,q,op,oq,pq,ep,eq⟩|⟨ww,o,p,z,j,op,zo,zp,⟨tag,recProof⟩,see⟩
  · exact .inl ⟨width ww,f o,f p,f q,fun h => op (inj h),fun h => oq (inj h),
      fun h => pq (inj h),map_edge f inj ep,map_edge f inj eq⟩
  · exact .inr ⟨width ww,f o,f p,f z,j,fun h => op (inj h),fun h => zo (inj h),
      fun h => zp (inj h),⟨tag,rename_record f inj recProof⟩,rename_sees f inj see⟩

theorem bigram_map (f : Nat → Nat) (inj : Injects f) (x y : Nat) (w : List Nat) :
    bigram (f x) (f y) (w.map f)=bigram x y w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [bigram,hit]
    | cons b t =>
      change hit _ _ (some (f a)) (some (f b)) + _ = hit _ _ (some a) (some b) + _
      have left : f a=f x ↔ a=x := ⟨fun e => inj e,congrArg f⟩
      have right : f b=f y ↔ b=y := ⟨fun e => inj e,congrArg f⟩
      simp only [hit,Option.some.injEq,left,right,← ih,List.map_cons]

theorem rename_compressed {r w} (hr : 0<r) (f : Nat → Nat) (inj : Injects f)
    (cmp : Compressed r w) : Compressed r (w.map f) := by
  intro a b h
  have le := out_bound a b (b+1) (by omega) (w.map f)
  have ri := in_bound a (a+1) b (by omega) (w.map f)
  have up := tail_occ_le b (w.map f)
  simp only [Problem455BlockBridge.occ_count] at le ri up
  change bigram a b (w.map f)=r at h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp (show 0<(w.map f).count a by omega))
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp (show 0<(w.map f).count b by omega))
  exact cmp x y ((bigram_map f inj x y w).symm.trans h)

theorem literal_projection {r allow ts u v} (hr : 0 < r) (cap : P455Closure.Cap r u)
    (ident : (P455FullSingleton.model r allow ts).Valid u v) (keep : List Nat) (width : keep.length ≤ 4)
    (test : Structural (select keep u) r allow) (cmp : Compressed r (select keep u)) :
    select keep u = select keep v := by
  let T := (select keep u).map keep.idxOf
  have eq : (select keep u).map (extend keep)=T := extend_map (fun _ mem => kept mem)
  have cp : P455Closure.Cap r T := eq ▸ cap_rename _ (extend_inj keep) (P455DefectProjection.select_cap keep cap)
  have st : Structural T r allow := eq ▸ rename_test _ (extend_inj keep) test
  have nc : Compressed r T := eq ▸ rename_compressed hr _ (extend_inj keep) cmp
  have low (x) (mem : x∈T) : x<4 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (kept ha)) width
  have found := Problem455Finite.covered (List.range 4) (4*r) T (capped_length 4 T cp low)
    (fun x mem => List.mem_range.mpr (low x mem))
  obtain ⟨idx,pos⟩ := List.get_of_mem found
  let i : P455StructuralProduct.Index r allow := ⟨idx,pos.symm ▸ cp,pos.symm ▸ nc,pos.symm ▸ st⟩
  have iden := ((P455MarkedRank.valid_pair ..).mp
    (((P455MarkedRank.valid_pair ..).mp ((P455MarkedRank.valid_pair ..).mp ident).2).2)).2
  let vname (a : Nat) (j : P455StructuralProduct.Index r allow) := ofWord (plain r) j.T (image keep a)
  have observed := congrFun (iden vname) i
  rw [P455StructuralProduct.coordinate,P455StructuralProduct.coordinate] at observed
  have product (w : List Nat) : eval (plain r) i.cap (fun a => vname a i) w =
      ofWord (plain r) i.T ((select keep w).map keep.idxOf) :=
    (eval_rep _ _ _ _ (image keep) (fun _ _ => rfl)).trans (congrArg _ (image_word keep w))
  rw [product,product] at observed
  have sameT : i.T=T := pos
  rw [sameT] at observed
  have live : Good (plain r) T T := ⟨T,.refl _,[],[],by simp⟩
  have walk := ((same_nonzero_class _ live).mp observed).2
  have identical := walk.transport (P := fun w => T=w) rfl (fun bad _ => False.elim bad)
  exact (decode_map (fun _ mem => kept mem)).symm.trans
    ((congrArg (List.map (decode keep)) identical).trans (decode_map (fun _ mem => kept mem)))

end P455StructuralReflection

end

/- Begin Problem455EnumBasic (from finite-semigroup-identity-bases). -/
section
 
namespace P455Enum
open P455PaddedTiles P455Witness Problem455.Slots
structure Cover (α : Type) where
  list : List α
  mem : ∀ x, x ∈ list

def Cover.map (s : Cover α) (f : α → β) (sur : ∀ y, ∃ x, f x=y) : Cover β :=
  ⟨s.list.map f,fun y => let ⟨x,e⟩ := sur y; List.mem_map.mpr ⟨x,s.mem x,e⟩⟩

def Cover.bind (s : Cover α) (f : α → Cover β) (g : α → β → γ)
    (sur : ∀ y, ∃ a b, g a b=y) : Cover γ :=
  ⟨s.list.flatMap fun a => (f a).list.map (g a),fun y => by
    obtain ⟨a,b,e⟩ := sur y
    exact List.mem_flatMap.mpr ⟨a,s.mem a,List.mem_map.mpr ⟨b,(f a).mem b,e⟩⟩⟩

def selectSub (xs : List α) (p : α → Prop) [DecidablePred p] := (xs.filter p).attach.map
  (fun t => (⟨t.val,by simpa using (List.mem_filter.mp t.property).2⟩ : Subtype p))

theorem selectSub_full {xs : List α} {p : α → Prop} [DecidablePred p] (x : Subtype p)
    (m : x.val ∈ xs) : x ∈ selectSub xs p := by
  have yes : x.val ∈ xs.filter p := List.mem_filter.mpr ⟨m,decide_eq_true x.property⟩
  unfold selectSub
  apply List.mem_map.mpr
  exact ⟨⟨x.val,yes⟩,List.mem_attach ..,Subtype.ext rfl⟩

def bools : Cover Bool := ⟨[false,true],fun b=>by cases b <;> simp⟩
def fins (n : Nat) : Cover (Fin n) :=
  ⟨List.finRange n,fun a => by
    have h : a.val < (List.finRange n).length := by simp
    simpa using List.getElem_mem (l := List.finRange n) h⟩
def options (s : Cover α) : Cover (Option α) :=
  ⟨none::s.list.map some,fun x=>by cases x with
    | none => simp
    | some a => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (s.mem a))⟩
def tiles (n : Nat) : Cover (Tile n) :=
  let bs := bools.list
  let plain := (fins n).list
  let opt := (options (fins n)).list
  ⟨(bs.flatMap fun a => (bs.flatMap fun b => (bs.flatMap fun c => (bs.flatMap fun d => (bs.flatMap fun e => (bs.flatMap fun f => (opt.flatMap fun l => (plain.flatMap fun v => (opt.flatMap fun r => (plain.map fun z => ⟨a,b,c,d,e,f,l,v,r,z⟩)))))))))), by
     intro p
     cases p with
     | mk a b c d e f l v r z =>
       simp only [List.mem_flatMap,List.mem_map]
       exact ⟨a,bools.mem _,b,bools.mem _,c,bools.mem _,d,bools.mem _,e,bools.mem _,f,bools.mem _,
          l,(options (fins n)).mem _,v,(fins n).mem _,r,(options (fins n)).mem _,z,(fins n).mem _,rfl⟩⟩

def search (s : List α) (p : α → Prop) [DecidablePred p]
    (bound : ∀ x, p x → x∈s) : Decidable (∃ x,p x) :=
  decidable_of_iff (∃ x∈s,p x) ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,bound x h,h⟩⟩
def Cover.existsD (s : Cover α) (p : α → Prop) [DecidablePred p] : Decidable (∃ x,p x) :=
  search s.list p (fun x _ => s.mem x)
instance admittedD (M : MachineTable n) (p : Tile n) : Decidable (Admitted M p) := by
  unfold Admitted; infer_instance
def tags (M : MachineTable n) := ((tiles n).list.filter (Admitted M)).map code
theorem mem_tags {M : MachineTable n} {tag} : tag∈tags M ↔ allowed M tag := by
  simp only [tags,List.mem_map,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨p,⟨_,h⟩,e⟩=>⟨p,e,h⟩,fun ⟨p,e,h⟩=>⟨p,⟨(tiles n).mem p,h⟩,e⟩⟩
instance allowedD (M : MachineTable n) (t) : Decidable (allowed M t) :=
  decidable_of_iff _ mem_tags
instance horizontalD (n : Nat) (s t) : Decidable ((system n).horizontal s t) := by
  unfold system Horizontal
  exact @Cover.existsD _ (tiles n) _ (fun p => @Cover.existsD _ (tiles n) _ (fun q => inferInstance))
instance verticalD (n : Nat) (s t) : Decidable ((system n).vertical s t) := by
  unfold system Vertical
  exact @Cover.existsD _ (tiles n) _ (fun p => @Cover.existsD _ (tiles n) _ (fun q => inferInstance))

def capD (r : Nat) (w : List Nat) : Decidable (P455Closure.Cap r w) :=
  decidable_of_iff (∀ x∈w,w.count x≤r) ⟨fun h x => by
    by_cases m : x∈w
    · exact h x m
    · simp [List.count_eq_zero.mpr m],fun h x _ => h x⟩
def primitive (r : Nat) : Cover (P455FirstTesters.Index r) :=
  let xs := Problem455Finite.wordsUpTo [0,1] (2*r)
  letI : DecidablePred (fun w : List Nat => w=P455FirstTesters.power r ∨ P455FirstTesters.Binary r w) := fun w => by
    letI : Decidable (P455Quotient.Cap r w) := capD r w
    unfold P455FirstTesters.Binary
    infer_instance
  ⟨selectSub xs _,fun i => selectSub_full i (P455FirstTesters.index_covered i)⟩
end P455Enum

end

/- Begin Problem455PrefixNormalize (from finite-semigroup-identity-bases). -/
section



namespace P455Prefix
open P455FirstRewrite P455Compression P455Quotient

def gather (r x : Nat) (u : Word) := List.replicate (r+1) x ++ dropName x u
def Steps (r : Nat) (allow : P455Witness.Tag → Prop) (ts : P455Witness.Tiles) (u v : Word) :=
  (P455FullSingleton.model r allow ts).Valid u v ∧ rank u v ≤ 2*(r+2)+1

@[simp] theorem drop_mem (a x : Nat) (u : Word) : a ∈ dropName x u ↔ a ∈ u ∧ a ≠ x := by
  simp [dropName]

@[simp] theorem drop_count (a x : Nat) (u : Word) :
    (dropName x u).count a = if a = x then 0 else u.count a := by
  by_cases h : a = x
  · rw [if_pos h]; exact List.count_eq_zero.mpr (fun m => ((drop_mem ..).mp m).2 h)
  · simp [dropName,List.count_filter,h]

@[simp] theorem gather_drop (r x : Nat) (u : Word) :
    dropName x (gather r x u) = dropName x u := by
  simp [gather,dropName,List.filter_append,List.filter_filter]

@[simp] theorem gather_count (r x : Nat) (u : Word) : (gather r x u).count x = r+1 := by
  simp [gather]

theorem code_len (n : Nat) (cs : List Piece) : (code n cs).length = cs.length := by
  induction cs generalizing n with
  | nil => rfl
  | cons p cs ih => cases p <;> simp [code,ih]

theorem compact_length (x : Nat) :
    ∀ cs : List Piece, noTouch cs → (∀ p ∈ cs, good [x] p) →
      cs.length ≤ 2*(cs.flatMap body).count x+1
  | [],_,_ => by simp
  | .literal b :: cs,ok,g => by
    have bx : b = x := List.mem_singleton.mp (g _ List.mem_cons_self)
    have tail := compact_length x cs ok (fun p h => g _ (List.mem_cons_of_mem _ h))
    subst b
    simp [body,List.count_cons]; omega
  | [.gap a],_,_ => by simp [body]
  | .gap a :: .literal b :: cs,ok,g => by
    have bx : b = x := List.mem_singleton.mp (g (.literal b) (by simp))
    have tail := compact_length x cs ok (fun p h => g _ (by simp [h]))
    subst b
    simp [body,List.count_cons]; omega
  | .gap _ :: .gap _ :: _,ok,_ => False.elim ok

theorem small_len (u : Word) (x : Nat) : (small u [x]).length ≤ 2*u.count x+1 := by
  have h := compact_length x (pieces [x] u) (maximal [x] u) (pieces_good [x] u)
  rw [decoded] at h
  simpa only [small,code_len] using h

theorem expand_drop {s : Word} {e : Nat → Word} {x : Nat}
    (exp : P455Retained.Expansion s e (fun a => a ∈ [x])) :
    ∀ (t : Word), (∀ a ∈ t, a ∈ s) → (dropName x t).flatMap e = dropName x (t.flatMap e) := by
  intro t sub
  induction t with
  | nil => rfl
  | cons a t ih =>
    have inc (b) (h : b ∈ t) := sub b (List.mem_cons_of_mem _ h)
    have eq := ih inc
    have m := sub a List.mem_cons_self
    by_cases same : a = x
    · subst a
      simpa [dropName,List.filter_append,exp.literal x m (by simp)] using eq
    · have gap := exp.gaps a m (by simpa using same)
      have all : (e a).filter (· != x) = e a := List.filter_eq_self.mpr (fun b hb => by
        simpa using gap.2.2 b hb)
      simpa [dropName,List.filter_append,same,all] using congrArg (List.append (e a)) eq

theorem map_reps (k x : Nat) (e : Nat → Word) (fixed : e x = [x]) :
    (List.replicate k x).flatMap e = List.replicate k x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,fixed,ih]

/-- If at most r+2 copies are present, the entire collection and truncation
    of this name takes a single rule instance with at most 2(r+2)+1 names,
    regardless of the length or multiplicities of the intervening gaps. -/
theorem gather_step {r allow ts x} (u : Word) (lo : r < u.count x) (hi : u.count x ≤ r+2) :
    Step (Steps r allow ts) u (gather r x u) := by
  let s := small u [x]
  let e := expand u [x]
  have cnt : s.count x = u.count x := counts_retained u [x] x (by simp)
  have xs : x ∈ s := List.count_pos_iff.mp (by omega)
  have expanded : s.flatMap e = u := recover u [x]
  have exp := canonical u [x]
  have fixed : e x = [x] := exp.literal x xs (by simp)
  have right : (gather r x s).flatMap e = gather r x u := by
    rw [gather,List.flatMap_append,map_reps _ _ _ fixed, expand_drop exp s (fun _ m => m),expanded]
    rfl
  have covers (a : Nat) (h : a ∈ gather r x s) : a ∈ s := by
    rcases List.mem_append.mp h with h|h
    · exact (List.eq_of_mem_replicate h) ▸ xs
    · exact ((drop_mem ..).mp h).1
  have rankBound : rank s (gather r x s) ≤ s.length := by
    apply size_le (names_distinct _)
    intro a ha
    exact (List.mem_append.mp ((mem_names ..).mp ha)).elim id (covers a)
  have short := small_len u x
  change s.length ≤ _ at short
  have valid := overflow_valid (allow := allow) (ts := ts) (x := x) (u := s) (w := gather r x s)
    (by omega : r < s.count x) (by simp) (gather_drop r x s).symm
  refine ⟨s,gather r x s,[],[],e,.inl ⟨valid,by omega⟩,fun h => ?_,?_,
    P455SmallRank.expansion_nonempty u [x],by simpa using expanded.symm,by simpa using right.symm⟩
  · simp [h] at xs
  · simp [gather,List.replicate_succ]

theorem context_step {G : Word → Word → Prop} {u v : Word} (p q : Word) (s : Step G u v) :
    Step G (p ++ u ++ q) (p ++ v ++ q) := by
  obtain ⟨a,b,l,t,h,rule,an,bn,hn,rfl,rfl⟩ := s
  exact ⟨a,b,p++l,t++q,h,rule,an,bn,hn,by simp [List.append_assoc],by simp [List.append_assoc]⟩

theorem context_derives {G : Word → Word → Prop} {u v : Word} (p q : Word) (s : Derives G u v) :
    Derives G (p ++ u ++ q) (p ++ v ++ q) := by
  induction s with
  | refl => exact .refl _
  | snoc _ step ih => exact .snoc ih (context_step p q step)

/-- All high multiplicities, including arbitrarily large ones. -/
theorem gather_deduction {r allow ts x} (u : Word) (sat : r < u.count x) :
    Derives (Steps r allow ts) u (gather r x u) := by
  induction u with
  | nil => simp at sat
  | cons a t ih =>
    by_cases tail : r < t.count x
    · have path := context_derives [a] [] (ih tail)
      have low : r < (a :: gather r x t).count x := by simp [List.count_cons]; omega
      have high : (a :: gather r x t).count x ≤ r+2 := by simp [List.count_cons]; split <;> omega
      have step := gather_step (allow := allow) (ts := ts) _ low high
      have eq : gather r x (a::gather r x t) = gather r x (a::t) := by
        by_cases same : a=x <;> simp [gather,dropName,List.filter_append,List.filter_filter,same]
      exact (show Derives (Steps r allow ts) (a::t) (a::gather r x t) by simpa using path).snoc (eq ▸ step)
    · have high : (a :: t).count x ≤ r+2 := by simp only [List.count_cons]; split <;> omega
      exact .snoc (.refl _) (gather_step _ sat high)

end P455Prefix

end

/- Begin Problem455ConstantProduct (from finite-semigroup-identity-bases). -/
section

/- The checked geometric constant-layout implication at the same monoid
   as the finite-basis rank bounds. The mixed bit assignments need no
   assumption of validity, goodness, or membership in a two-word class. -/
namespace P455ConstantProduct
open P455Witness P455FirstRewrite P455Uncrossed P455FirstTesters P455MarkedRank
open P455ConstantLayout
abbrev W := List Nat

theorem ordinary_chain {A : Type} (M : Model A) {r allow used U V}
    (each : ∀ (f : P455Closure.Frame Nat) (l k : W) (x y : Nat), f.p=[x] → f.q=[y] →
      f.Valid r allow (fun _ _ => False) → M.Valid (side f l k false) (side f l k true))
    (p : Chain r allow used U V) : M.Valid U V := by
  induction p with
  | refl => intro _; rfl
  | snoc _ flip ih =>
    obtain ⟨x,y,f,b,l,k,_,hp,hq,valid,rfl,rfl⟩ := flip
    intro val
    have eq := each f l k x y hp hq valid val
    cases b
    · exact (ih val).trans eq
    · exact (ih val).trans eq.symm

theorem identity {r allow ts} (endWord : Bool → W) (layout : Layout r allow ts endWord) :
    (P455FullSingleton.model r allow ts).Valid (endWord false) (endWord true) := by
  refine (valid_pair ..).mpr ⟨ordinary_chain _ P455FullSingleton.primitive_identity layout.path,
    (valid_pair ..).mpr ⟨(valid_pair ..).mpr ⟨?_,?_⟩,
      (valid_pair ..).mpr ⟨ordinary_chain _ P455BinaryProduct.identity layout.path,
        ordinary_chain _ P455StructuralProduct.identity layout.path⟩⟩⟩
  · intro val; funext i
    obtain ⟨c,only,obs⟩ := P455LocalIdentity.guard_coordinate i
    rw [P455LocalIdentity.coordinate_eval,P455LocalIdentity.coordinate_eval]
    exact marked_equal i.cap endWord layout c only obs _
  · intro val; funext i
    obtain ⟨c,only,obs⟩ := edge_coordinate i
    rw [edge_eval,edge_eval]; exact marked_equal i.cap endWord layout c only obs _

theorem rectangle_no_basis {r allow ts} (hr : 0 < r)
    (padding : ∀ k : Nat, ∃ (t : Nat) (middle tail : W), k < 2*t ∧
      (∀ x ∈ middle ++ tail, x < 2*t) ∧
      Nonempty (Layout r allow ts (fun b => P455RectangleRank.word t middle tail (P455RectangleRank.constant b))) ∧
      (∀ w, (P455FullSingleton.model r allow ts).Valid (P455RectangleRank.word t middle tail (P455RectangleRank.constant false)) w →
        ∃ b, w = P455RectangleRank.word t middle tail b) ∧
      (∀ b, (P455FullSingleton.model r allow ts).Valid (P455RectangleRank.word t middle tail (P455RectangleRank.constant false))
        (P455RectangleRank.word t middle tail b) →
        (∀ i, i+1<t → b i=true → b (i+1)=true) ∧ (0<t → b (t-1)=true → b 0=true)))
    (basis : List (W × W)) (sound : ∀ u v, (u,v) ∈ basis → (P455FullSingleton.model r allow ts).Valid u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (P455FullSingleton.model r allow ts).Valid U V ∧
      ¬ Derives (fun u v => (u,v) ∈ basis) U V := by
  apply P455ReductionBoundary.rectangle_family_no_basis hr _ basis sound
  intro k
  obtain ⟨t,m,z,large,bounded,⟨layout⟩,represent,edges⟩ := padding k
  have cap : P455Quotient.Cap r (P455RectangleRank.word t m z (P455RectangleRank.constant false)) := by
    intro a; by_cases mem : a ∈ P455RectangleRank.word t m z (P455RectangleRank.constant false)
    · exact Nat.le_of_eq (layout.uniform false a mem)
    · simp [List.count_eq_zero.mpr mem]
  exact ⟨t,m,z,large,bounded,cap,identity _ layout,represent,edges⟩

end P455ConstantProduct

end

/- Begin Problem455GraphReduction (from finite-semigroup-identity-bases). -/
section




namespace P455GraphReduction
open P455GridAssembly P455GridRows P455Witness P455Schedule P455FirstRewrite

def WordEdge (r : Nat) (allow : Tag → Prop) (mark : Marking) (w : List Nat)
    (ts : Tiles) (nodes : Nat → Node) : Edges :=
  fun a b => ∃ e : EdgeCertificate, e.a=nodes a ∧ e.b=nodes b ∧ Arrow r allow mark w ts e

theorem path_list {R : Edges} {a b} (p : Path R a b) :
    ∃ (n : Nat) (v : Nat → Nat), 0<n ∧ v 0=a ∧ v n=b ∧ ∀ i, i<n → R (v i) (v (i+1)) := by
  induction p with
  | @edge a b ed =>
    exact ⟨1,fun i => if i=0 then a else b,by decide,by simp,by simp,by
      intro i lt
      have eq : i=0 := by omega
      simpa [eq] using ed⟩
  | @join a b c _ _ left right =>
    obtain ⟨n,v,np,v0,vn,vs⟩ := left
    obtain ⟨m,q,mp,q0,qm,qs⟩ := right
    let f (i : Nat) := if i<n then v i else q (i-n)
    have atN : f n=v n := by simp [f,q0,vn]
    refine ⟨n+m,f,by omega,by simp [f,np,v0],by simp [f,qm,show ¬n+m<n by omega,show n+m-n=m by omega],?_⟩
    intro i il
    by_cases lt : i<n
    · by_cases before : i+1<n
      · simpa [f,lt,before] using vs i lt
      · have eq : i+1=n := by omega
        have found := vs i lt
        rw [eq,← atN] at found
        simpa only [eq,show f i=v i by simp [f,lt]] using found
    · have step := qs (i-n) (by omega)
      have su : i+1-n=(i-n)+1 := by omega
      simpa [f,lt,show ¬i+1<n by omega,su] using step

/-- The no-rectangle hypothesis excludes actual graph cycles on any set C
    where ports at its indexed records are functional. The indexed records
    need not be distinct. The proof repeats a concrete nonempty finite path. -/
theorem rectangle_of_cycle {r allow mark w ts} (law : Laws ts)
    (nodes : Nat → Node) (C : List Nat)
    (funct : ∀ a ∈ C, Functional r allow mark w ts (nodes a))
    {a} (loop : Path (induced C (WordEdge r allow mark w ts nodes)) a a) :
    Nonempty (Rectangle allow ts) := by
  classical
  obtain ⟨n,v,positive,first,last,steps⟩ := path_list loop
  have chooseEdge (i : Nat) : ∃ e : EdgeCertificate, e.a=nodes (v (i%n)) ∧
      e.b=nodes (v ((i%n)+1)) ∧ Arrow r allow mark w ts e := (steps _ (Nat.mod_lt _ positive)).2.2
  let c (i : Nat) := Classical.choose (chooseEdge i)
  have spec (i : Nat) := Classical.choose_spec (chooseEdge i)
  apply rectangle_of_trace law c
  · intro i; exact (spec i).2.2
  · intro i
    change (Classical.choose (chooseEdge i)).b=(Classical.choose (chooseEdge (i+1))).a
    rw [(spec i).2.1,(spec (i+1)).1]
    have lt := Nat.mod_lt i positive
    rw [← Nat.mod_add_mod i n 1]
    by_cases small : i%n+1<n
    · rw [Nat.mod_eq_of_lt small]
    · have eq : i%n+1=n := by omega
      simp [eq,last,first]
  · intro i
    change Functional r allow mark w ts (Classical.choose (chooseEdge i)).a
    rw [(spec i).1]
    exact funct _ (steps _ (Nat.mod_lt _ positive)).1

/-- The geometric alternative no longer takes acyclicity as a premise.
    A specified family of legal local changes in an actual word graph
    either admits a bounded-rank deduction or supplies a legal rectangle. -/
theorem deduction_or_rectangle {r allow w ts} (law : Laws ts) (nodes : Nat → Node)
    (C : List Nat) (A B : Bits) (word : Bits → List Nat)
    (funct : ∀ a ∈ C, Functional r allow P455SlotSaturation.noMark w ts (nodes a))
    (start : Good C (WordEdge r allow P455SlotSaturation.noMark w ts nodes) A)
    (finish : Good C (WordEdge r allow P455SlotSaturation.noMark w ts nodes) B)
    (fixed : ∀ a, A a ≠ B a → a ∈ C) (cap : P455Closure.Cap r (word A))
    (valid : (P455FullSingleton.model r allow ts).Valid (word A) (word B))
    (localChange : ∀ s t, Toward C (WordEdge r allow P455SlotSaturation.noMark w ts nodes) B s t →
      Nonempty (P455ReductionBoundary.Layout r allow ts (word A) (word B) (word s) (word t))) :
    Derives (fun u v => (P455FullSingleton.model r allow ts).Valid u v ∧
        rank u v ≤ P455MarkedRank.bound r) (word A) (word B) ∨ Nonempty (Rectangle allow ts) := by
  classical
  by_cases existsLoop : ∃ a, Path (induced C (WordEdge r allow P455SlotSaturation.noMark w ts nodes)) a a
  · obtain ⟨a,loop⟩ := existsLoop
    exact .inr (rectangle_of_cycle law nodes C funct loop)
  · exact .inl (P455ReductionBoundary.scheduled_deduction
      (fun a p => existsLoop ⟨a,p⟩) A B start finish fixed word cap valid localChange)

end P455GraphReduction

end

/- Begin Problem455EnumQueries (from finite-semigroup-identity-bases). -/
section
namespace P455Enum
open P455Witness Problem455.Slots Problem455Swap
theorem linkNames {r a b} {w : List Nat} (hr : 0<r) (edge : Link r w a b) : a∈w ∧ b∈w := by
  have l := out_bound a b (b+1) (by omega) w
  have u := in_bound a (a+1) b (by omega) w
  have t := tail_occ_le b w
  unfold Link at edge
  simp only [Problem455BlockBridge.occ_count] at l u t
  exact ⟨List.count_pos_iff.mp (by omega),List.count_pos_iff.mp (by omega)⟩

instance linkD (r) (w : List Nat) (a b) : Decidable (Link r w a b) := by unfold Link; infer_instance

def stable (r) (w s : List Nat) := ∀ a∈s, ∀ b∈w, (Link r w a b ∨ Link r w b a) → b∈s
instance stableD (r w s) : Decidable (stable r w s) := by unfold stable; infer_instance

def joinedD {r} (hr : 0<r) (w : List Nat) (x y : Nat) : Decidable (Joined (Link r w) x y) :=
  let vertices := x::w
  let subsets := Problem455Finite.wordsUpTo vertices vertices.length
  decidable_of_iff (∀ s∈subsets, x∈s → stable r w s → y∈s) (by
    constructor
    · intro closed
      classical
      let s := vertices.filter (fun a => decide (Joined (Link r w) x a))
      have mem {a} : a∈s ↔ a∈vertices ∧ Joined (Link r w) x a := by simp [s]
      have ins : s∈subsets := Problem455Finite.covered _ _ _ (List.length_filter_le ..) (fun a m => (mem.mp m).1)
      have st : stable r w s := fun a ma b mb ed =>
        mem.mpr ⟨List.mem_cons_of_mem _ mb,.extend (mem.mp ma).2 ed⟩
      exact (mem.mp (closed s ins (mem.mpr ⟨List.mem_cons_self,.refl _⟩) st)).2
    · intro path s _ start st
      induction path with
      | refl => exact start
      | extend p ed ih =>
        exact st _ ih _ (ed.elim (fun h => (linkNames hr h).2) (fun h => (linkNames hr h).1)) ed)

def blockD {r} (hr : 0<r) (w : List Nat) (a b) : Decidable (SameBlock r w a b) := by
  letI := joinedD hr w a b
  unfold SameBlock
  infer_instance

instance seesD (w pat) : Decidable (sees w pat) := by unfold sees; infer_instance
instance slotStartD (i) : Decidable (slotStart i) := by unfold slotStart; infer_instance
instance occupiesD (w o i a) : Decidable (occupies w o i a) :=
  @search _ ((events w).map Prod.snd) _ (fun _ => seesD ..) (fun j h =>
     List.mem_map.mpr ⟨(a,j),h.subset (by simp),rfl⟩)
instance typedD (w a b tag) : Decidable (typed w a b tag) := by unfold typed; infer_instance

/-- Only static propositions require a certificate-specific decision procedure. -/
def Stat : Query → Type
  | .fixed p => Decidable p
  | .both a b | .either a b => Stat a × Stat b
  | _ => Unit
def holdsD {r} (hr : 0<r) (allow : Tag → Prop) [DecidablePred allow]
    (mark : Marking) [DecidableRel mark] (w : List Nat) : (q : Query) → Stat q → Decidable (Holds r allow mark w q)
  | .fixed _, s => s
  | .count ..,_ | .deficient ..,_ | .record ..,_ | .markedBit ..,_ | .order ..,_ | .slot ..,_ => by unfold Holds; infer_instance
  | .separate a b,_ => by letI := blockD hr w a b; unfold Holds; infer_instance
  | .both a b,s | .either a b,s => by
    letI := holdsD hr allow mark w a s.1
    letI := holdsD hr allow mark w b s.2
    unfold Holds
    infer_instance

def statAll {qs : List Query} (f : ∀ q∈qs, Stat q) : Stat (allQ qs) :=
  match qs with
  | [] => isTrue trivial
  | q::_ => (f q List.mem_cons_self,statAll (fun a m => f a (List.mem_cons_of_mem _ m)))
def statMap {α} {xs : List α} (f : α→Query) (g : ∀ x, Stat (f x)) : Stat (allQ (xs.map f)) :=
  match xs with
  | [] => isTrue trivial
  | x::xs => (g x,@statMap _ xs f g)
def statAppend (xs ys : List Query) (h : Stat (allQ xs)) (k : Stat (allQ ys)) :
    Stat (allQ (xs++ys)) := match xs with
  | [] => k
  | _::xs => (h.1,statAppend xs ys h.2 k)
def statEarly (xs ys : List Nat) : Stat (earlyBefore xs ys) :=
  match xs with
  | [] => isTrue trivial
  | x::xs => statAppend _ _ (statMap (fun y=>earlier x 2 y 0) (xs:=ys) (fun _=>())) (statEarly xs ys)
def statContact (r a b) (c : ContactChoice) : Stat (contact r a b c) := by
  cases c with
  | record t rev => cases rev <;> exact ()
  | port p rev => exact (inferInstanceAs (Decidable _),(),(),(statEarly _ _,statEarly _ _),(),isTrue trivial)
def statDiff (xs : List Nat) : Stat (differentBlocks xs) :=
  match xs with
  | [] => isTrue trivial
  | _::xs => (statMap _ (fun _=>()),statDiff xs)
def statTerminal (r o i) (d : SlotDefect) : Stat (terminalSlot r o i d) := by
  cases d with
  | deficient a => exact ((),())
  | overflow xs => exact (inferInstanceAs (Decidable _),statDiff _,statMap _ (fun _=>((),())),isTrue trivial)
def statRoute (r o : Nat) (xs : List (Nat × ContactChoice)) (f : Nat→Query)
    (sf : ∀ i, Stat (f i)) : Stat (route r o xs f) :=
  match xs with
  | [] => sf o
  | (b,c)::xs => (statContact r o b c,statRoute r b xs f sf)
def statSlot (r) (s : SlotCertificate) : Stat (s.query r) :=
  ((),inferInstanceAs (Decidable _),statRoute _ _ _ _ (fun _ => statTerminal ..),isTrue trivial)
def statPort (p) (a b : Node) : Stat (orientedPort p a b) :=
  ((),(),(statEarly ..,statEarly ..),(),isTrue trivial)
def statRight (n) (a b : Node) : Stat (rightward (P455PaddedTiles.system n) a b) :=
  (horizontalD ..,statPort ..,(),isTrue trivial)
def statDown (n) (a b : Node) : Stat (downward (P455PaddedTiles.system n) a b) :=
  (verticalD ..,statPort ..)
def statNeighbor (n) (a b : Node) : (d : Dir) → Stat (neighbor (P455PaddedTiles.system n) a b d)
  | .right | .left => statRight ..
  | .down | .up => statDown ..
def statFunc (n) (f : FunctionalityCertificate) : Stat (f.query (P455PaddedTiles.system n)) :=
  ((),statNeighbor ..,statNeighbor ..,(),isTrue trivial)
def statFlag (b : Bool) {q : Query} (s : Stat q) : Stat (flagQ b q) := by cases b <;> first | exact s | exact isTrue trivial
def statEdge (n) (e : EdgeCertificate) : Stat (e.query (P455PaddedTiles.system n)) := by
  refine ((),(),?_,?_,isTrue trivial)
  · exact (statFlag _ (statRight ..),statFlag _ (statRight ..),statFlag _ (statDown ..),
      statFlag _ (statDown ..),statFlag _ (statDown ..,statRight ..),isTrue trivial)
  · unfold chosenSuccessor
    dsimp only
    split
    · exact (inferInstanceAs (Decidable _),(statPort ..,statPort ..),(),isTrue trivial)
    · exact (inferInstanceAs (Decidable _),())
end P455Enum

end

/- Begin Problem455PrefixCommon (from finite-semigroup-identity-bases). -/
section



namespace P455Prefix
open P455FirstRewrite P455FirstTesters P455Quotient

def highNames (r : Nat) (u : Word) := (names u).filter (fun x => decide (r < u.count x))
def headPowers (r : Nat) (xs : Word) := xs.flatMap (List.replicate (r+1))
def residual (xs u : Word) := u.filter (fun a => decide (a ∉ xs))

@[simp] theorem mem_high (r x : Nat) (u : Word) : x ∈ highNames r u ↔ r < u.count x := by
  simp only [highNames,List.mem_filter,mem_names,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨List.count_pos_iff.mp (by omega),h⟩⟩

@[simp] theorem residual_count (xs u : Word) (a : Nat) :
    (residual xs u).count a = if a ∈ xs then 0 else u.count a := by
  by_cases h : a ∈ xs
  · rw [if_pos h]; exact List.count_eq_zero.mpr (fun m => by simp [residual,h] at m)
  · simp [residual,List.count_filter,h]

theorem residual_step (x : Nat) (xs u : Word) :
    residual xs (dropName x u) = residual (x::xs) u := by
  simp only [residual,dropName,List.filter_filter]
  apply List.filter_congr
  intro a _
  by_cases e : a = x <;> by_cases m : a ∈ xs <;> simp [e,m]

theorem handle_names {r allow ts} (xs u : Word) (dis : xs.Nodup)
    (many : ∀ x ∈ xs, r < u.count x) :
    Derives (Steps r allow ts) u (headPowers r xs ++ residual xs u) := by
  induction xs generalizing u with
  | nil =>
    have empty : residual [] u = u := List.filter_eq_self.mpr (by simp)
    simpa only [headPowers,List.flatMap_nil,List.nil_append,empty] using (Walk.refl (s := Step (Steps r allow ts)) u)
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp dis
    have p := gather_deduction (allow := allow) (ts := ts) u (many x List.mem_cons_self)
    have sat (a : Nat) (m : a ∈ xs) : r < (dropName x u).count a := by
      have ne : a ≠ x := fun e => fresh (e ▸ m)
      simpa only [drop_count,if_neg ne] using many a (List.mem_cons_of_mem _ m)
    have tailD := ih (dropName x u) tail sat
    have q := context_derives (List.replicate (r+1) x) [] tailD
    apply p.trans
    simpa only [headPowers,List.flatMap_cons,List.append_assoc,List.append_nil,residual_step,gather] using q

theorem residual_instance (xs u : Word) :
    u.flatMap (fun a => if a ∈ xs then [] else [a]) = residual xs u := by
  induction u with
  | nil => rfl
  | cons a t ih => by_cases h : a ∈ xs <;> simp [residual,h,ih]

theorem residual_valid {A : Type} (M : Model A) (xs : Word) {u v : Word} (h : M.Valid u v) :
    M.Valid (residual xs u) (residual xs v) := by
  intro f
  rw [← residual_instance,← residual_instance,M.eval_instance,M.eval_instance]
  exact h _

/-- No input beyond validity of the original identity. The high names are
    explicitly computed on its left side and used in the same order on both. -/
theorem arbitrary_prefix {r allow ts} {u v : Word}
    (valid : (P455FullSingleton.model r allow ts).Valid u v) :
    let xs := highNames r u
    let p := headPowers r xs
    let a := residual xs u
    let b := residual xs v
    Derives (Steps r allow ts) u (p ++ a) ∧
    Derives (Steps r allow ts) v (p ++ b) ∧
    Cap r a ∧ Cap r b ∧ (P455FullSingleton.model r allow ts).Valid a b ∧
    (∀ z, a.count z = b.count z) ∧ (a = [] ↔ b = []) := by
  dsimp only
  have power := tester_rule (valid_left _ _ valid)
  let xs := highNames r u
  have high (x : Nat) : r < u.count x ↔ r < v.count x := by
    have := power.unary x; omega
  have distinct : xs.Nodup := (names_distinct u).filter _
  have cA : Cap r (residual xs u) := by
    intro a; rw [residual_count]; by_cases h : a ∈ xs
    · simp [h]
    · have lo : ¬ r < u.count a := fun n => h ((mem_high ..).mpr n)
      simp [h]; omega
  have cB : Cap r (residual xs v) := by
    intro a; rw [residual_count]; by_cases h : a ∈ xs
    · simp [h]
    · have lo : ¬ r < v.count a := fun n => h ((mem_high ..).mpr ((high a).mpr n))
      simp [h]; omega
  have h := residual_valid _ xs valid
  have categories := tester_rule (valid_left _ _ h)
  have count (a : Nat) : (residual xs u).count a = (residual xs v).count a := by
    have := categories.unary a; have := cA a; have := cB a; omega
  refine ⟨handle_names xs u distinct (fun a m => (mem_high ..).mp m),
    handle_names xs v distinct (fun a m => (high a).mp ((mem_high ..).mp m)),
    cA,cB,h,count,?_⟩
  exact ⟨fun e => (List.Perm.nil_eq (e ▸ List.perm_iff_count.mpr count)).symm,
    fun e => (List.Perm.nil_eq (e ▸ (List.perm_iff_count.mpr count).symm)).symm⟩

theorem lift_deduction {G H : Word → Word → Prop} (sub : ∀ a b, G a b → H a b)
    {u v : Word} (p : Derives G u v) : Derives H u v := by
  induction p with
  | refl => exact .refl _
  | snoc _ step ih =>
    obtain ⟨a,b,l,k,f,rule,an,bn,hn,left,right⟩ := step
    exact .snoc ih ⟨a,b,l,k,f,rule.imp (sub a b) (sub b a),an,bn,hn,left,right⟩

/-- Restore the common saturated prefix, inside an ordinary multiplication-only
    deduction, after any bounded derivation of the two capped suffixes. -/
theorem reassemble {r allow ts k} {u v : Word}
    (valid : (P455FullSingleton.model r allow ts).Valid u v)
    (suffixes : Derives (fun a b => (P455FullSingleton.model r allow ts).Valid a b ∧ rank a b ≤ k)
      (residual (highNames r u) u) (residual (highNames r u) v)) :
    Derives (fun a b => (P455FullSingleton.model r allow ts).Valid a b ∧ rank a b ≤ max k (2*(r+2)+1)) u v := by
  obtain ⟨left,right,_⟩ := arbitrary_prefix valid
  let H : Word → Word → Prop := fun a b => (P455FullSingleton.model r allow ts).Valid a b ∧
    rank a b ≤ max k (2*(r+2)+1)
  have widen (a b) (h : Steps r allow ts a b) : H a b := ⟨h.1,Nat.le_trans h.2 (Nat.le_max_right ..)⟩
  have a := lift_deduction widen left
  have b := lift_deduction widen right
  have middle := context_derives (headPowers r (highNames r u)) []
    (lift_deduction (H := H) (fun _ _ h => ⟨h.1,Nat.le_trans h.2 (Nat.le_max_left ..)⟩) suffixes)
  have backwards := b.symm (fun step => P455ReductionBoundary.sym_step step)
  exact (a.trans (by simpa only [List.append_nil] using middle)).trans backwards

end P455Prefix

end

/- Begin Problem455CellClassBinary (from finite-semigroup-identity-bases). -/
section



namespace P455CellClassBinary
open Problem455.Slots P455Witness P455FirstTesters P455FirstRewrite P455MarkedRank
open P455BinaryEquality P455BinaryProduct P455SlotSaturation P455ProfileComponent
abbrev W := List Nat

theorem exact_counts {r allow ts U V} (cap : P455Quotient.Cap r U)
    (h : (P455FullSingleton.model r allow ts).Valid U V) (x : Nat) :
    U.count x = V.count x := by
  have ct := (tester_rule (valid_left _ _ h)).unary x
  have bd := cap x
  omega

theorem named {r allow ts U V} (h : (P455FullSingleton.model r allow ts).Valid U V)
    (i : P455BinaryProduct.Index r allow) (f : Nat → W) :
    P455Quotient.ofWord i.R i.T (U.flatMap f) = P455Quotient.ofWord i.R i.T (V.flatMap f) := by
  have idBin := ((valid_pair ..).mp (((valid_pair ..).mp ((valid_pair ..).mp h).2).2)).1
  let g (a : Nat) (j : P455BinaryProduct.Index r allow) := P455Quotient.ofWord j.R j.T (f a)
  have eq := congrFun (idBin g) i
  rw [eval_at,eval_at,P455Quotient.eval_rep i.R i.bound _ U f (fun _ _ => rfl),
    P455Quotient.eval_rep i.R i.bound _ V f (fun _ _ => rfl)] at eq
  exact eq

theorem encoding (i j : Nat) (ne : i ≠ j) (U : W) :
    let E := U.flatMap (code i j)
    (∀ x ∈ E, x=0 ∨ x=1) ∧ E.count 0 = U.count i ∧ E.count 1 = U.count j ∧
    E.length = U.count i + U.count j ∧ E.map (fun z => if z=0 then i else j) = select [i,j] U := by
  induction U with
  | nil => simp [select]
  | cons a U ih =>
    obtain ⟨names,lo,hi,len,back⟩ := ih
    by_cases ai : a=i <;> by_cases aj : a=j <;>
      simp_all [List.flatMap_cons,code,List.count_cons,select,List.mem_cons, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] <;> exact names

/-- A change of two-name projection in a capped word is necessarily the
    change of the single bit of one admitted binary profile. Either input
    name can be its owner. All other names of V are unrestricted. -/
theorem changed {r allow ts U V} (cap : P455Quotient.Cap r U)
    (h : (P455FullSingleton.model r allow ts).Valid U V) {x y : Nat} (ne : x ≠ y)
    (diff : select [x,y] U ≠ select [x,y] V) :
    ∃ a b tag bit, ((a=x ∧ b=y) ∨ (a=y ∧ b=x)) ∧ tag.length+16=r ∧ allow tag ∧
      select [x,y] U = profile a b tag bit ∧ select [x,y] V = profile a b tag (!bit) := by
  classical
  let f := code x y
  let T := U.flatMap f
  let S := V.flatMap f
  let d := fun z : Nat => if z=0 then x else y
  obtain ⟨names,c0,c1,len,decU⟩ := encoding x y ne U
  obtain ⟨_,_,_,_,decV⟩ := encoding x y ne V
  change T.map d = _ at decU
  change S.map d = _ at decV
  have neq : T ≠ S := fun same => diff (decU.symm.trans ((congrArg (List.map d) same).trans decV))
  change T.length = U.count x + U.count y at len
  have capT : P455Quotient.Cap r T := by
    intro z; by_cases mem : z ∈ T
    · rcases names z mem with rfl|rfl
      · exact c0 ▸ cap x
      · exact c1 ▸ cap y
    · simp [List.count_eq_zero.mpr mem]
  have capV : P455Quotient.Cap r V := fun i => (exact_counts cap h i) ▸ cap i
  have pr (a b : Nat) (w : W) : proj a b w = select [a,b] w := by simp [proj,select]
  have pos (a b : Nat) (dif : proj a b U ≠ proj a b V) :
      0 < U.count a ∧ 0 < U.count b := by
    obtain ⟨ea,eb⟩ := (tester_rule (valid_left _ _ h)).binary cap capV a b dif
    rcases Nat.eq_zero_or_pos r with zero|positive
    · have empty (u : W) (cp : P455Quotient.Cap r u) : u=[] := by
        cases u with
        | nil => rfl
        | cons z w => have := cp z; simp [zero] at this
      exact False.elim (dif (by rw [empty U cap, empty V capV]))
    · exact ⟨ea ▸ positive,eb ▸ positive⟩
  obtain ⟨px,py⟩ := pos x y (by simpa only [pr] using diff)
  have covered := Problem455Finite.covered [0,1] (2*r) T (by have := cap x; have := cap y; omega)
    (fun z m => by simpa using names z m)
  obtain ⟨n,en⟩ := List.get_of_mem covered
  let i : P455BinaryProduct.Index r allow := ⟨n,decide (IsProfile r allow T),en.symm ▸ capT,by
    rw [en]; exact ⟨.inr ⟨c0 ▸ px,c1 ▸ py⟩,decide_eq_true_iff⟩⟩
  have iT : i.T = T := en
  have ip : i.prof = decide (IsProfile r allow T) := rfl
  have same := named h i f
  change P455Quotient.ofWord i.R i.T T = P455Quotient.ofWord i.R i.T S at same
  have ps : IsProfile r allow T := by
    apply Classical.byContradiction
    intro no
    have rr : i.R = plain r := by simp [P455BinaryProduct.Index.R,ip,no]
    rw [iT,rr] at same
    have ok : P455Quotient.Good (plain r) T T := ⟨T,.refl _,[],[],by simp⟩
    have path := ((P455Quotient.same_nonzero_class _ ok).mp same).2
    exact neq (path.transport (P := fun z => T=z) rfl (fun bad _ => False.elim bad))
  have rr : i.R = rules r allow noMark := by simp [P455BinaryProduct.Index.R,ip,ps]
  rw [iT,rr] at same
  obtain ⟨a,b,tag,bit,ab,tl,ok,et⟩ := ps
  have live : P455Quotient.Good (rules r allow noMark) T T := ⟨T,.refl _,[],[],by simp⟩
  have path := ((P455Quotient.same_nonzero_class _ live).mp same).2
  rw [et] at path
  obtain ⟨v,es⟩ := (variants ab tl ok bit S).mp path
  have opp : v = !bit := by cases v <;> cases bit <;> simp_all
  have az := names a (show a ∈ T by simp [et,profile,profilePrefix])
  have bz := names b (show b ∈ T by simp [et,profile,profilePrefix])
  refine ⟨d a,d b,tag,bit,?_,tl,ok,?_,?_⟩
  · rcases az with h1|h1 <;> rcases bz with h2|h2 <;> simp_all [d]
  · exact decU.symm.trans ((congrArg (List.map d) et).trans (P455ContactReflection.map_profile ..))
  · rw [← decV,es,opp,P455ContactReflection.map_profile]

end P455CellClassBinary

end

/- Begin Problem455WordChart (from finite-semigroup-identity-bases). -/
section




namespace P455WordChart
open P455Witness P455Paths P455GridRows P455GraphReduction P455GridAssembly
open P455SourceFamilies P455CrossedSupport P455ActualGuards P455SingletonEvaluation
open P455SlotSaturation P455Uncrossed P455PortReflection P455Schedule P455FirstRewrite Problem455.Slots
abbrev W := List Nat
abbrev Walk (r : Nat) (allow : Tag → Prop) := P455Quotient.Walk (P455Closure.Move r allow noMark)

theorem free_if (p : Bool) (q : Query) (hq : markFree q=true) :
    markFree (flagQ p q)=true := by cases p <;> simp [flagQ,markFree,hq]

theorem free_local (ts : Tiles) (e : EdgeCertificate) : markFree (localCert ts e)=true := by
  have hr (a b : Node) : markFree (rightward ts a b)=true := rfl
  have hd (a b : Node) : markFree (downward ts a b)=true := rfl
  simp only [localCert,allQ,markFree,free_if _ _ (hr ..),free_if _ _ (hd ..)]
  rw [free_if _ _ (show markFree (.both (downward ts e.right e.diagonal)
    (rightward ts e.down e.diagonal))=true from rfl)]
  rfl

theorem free_successor (ts : Tiles) (e : EdgeCertificate) : markFree (chosenSuccessor ts e)=true := by
  dsimp only [chosenSuccessor]; split <;> rfl

theorem remark_arrow {r allow mark mark' w ts e} (a : Arrow r allow mark w ts e) :
    Arrow r allow mark' w ts e :=
  ⟨a.1,a.2.1,remark (free_local ..) a.2.2.1,remark (free_successor ..) a.2.2.2⟩

theorem walk_query {r allow u v} (p : Walk r allow u v) (q : Query) :
    Holds r allow noMark u q ↔ Holds r allow noMark v q := by
  induction p with
  | refl => rfl
  | snoc _ step ih => exact ih.trans (query_invariant step q)

theorem walk_arrow {r allow u v ts e} (p : Walk r allow u v) :
    Arrow r allow noMark u ts e ↔ Arrow r allow noMark v ts e := by
  simp only [Arrow,← walk_query p]

def Read (s : Bits) (nodes : Nat → Node) (r : Nat) (allow : Tag → Prop) (w : W) :=
  ∀ i, Holds r allow noMark w (typedNode (nodes i)) →
    select [(nodes i).owner,(nodes i).mate] w = profile (nodes i).owner (nodes i).mate (nodes i).tag (s i)

theorem true_false_query {r allow ts u e} (edge : Arrow r allow noMark u ts e)
    (a : select [e.a.owner,e.a.mate] u = profile e.a.owner e.a.mate e.a.tag true)
    (b : select [e.b.owner,e.b.mate] u = profile e.b.owner e.b.mate e.b.tag false) :
    Holds r allow (fun _ _ => True) u (e.query ts) := by
  have h := remark_arrow (mark' := fun _ _ => True) edge
  exact ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1,.inl trivial,a⟩,
    ⟨h.2.1.1,h.2.1.2.1,h.2.1.2.2.1,.inl trivial,b⟩,h.2.2.1,h.2.2.2,trivial⟩

def Changed (u v : W) (n : Node) := select [n.owner,n.mate] u ≠ select [n.owner,n.mate] v

/-- The endpoint inequalities follow by looking at the actual edge tester
    of a hypothetical descending edge. No opposite-word shape is needed. -/
theorem good_of_identity {r allow ts U V w A} (nodes : Nat → Node) (C : List Nat)
    (cap : P455Closure.Cap r U) (valid : (P455FullSingleton.model r allow ts).Valid U V)
    (graph : Walk r allow w U) (read : Read A nodes r allow U)
    (diff : ∀ i ∈ C, Changed U V (nodes i)) :
    Good C (WordEdge r allow noMark w ts nodes) A := by
  intro a b ed member on
  obtain ⟨e,ea,eb,aU⟩ := ed
  have atU := (walk_arrow graph).mp aU
  have left := read a (ea ▸ atU.1)
  have right := read b (eb ▸ atU.2.1)
  rw [← ea,on] at left
  rw [← eb] at right
  cases off : A b with
  | true => rfl
  | false =>
    rw [off] at right
    have mark := ((P455MarkedRank.valid_pair ..).mp ((P455MarkedRank.valid_pair ..).mp valid).2).1
    have edge := ((P455MarkedRank.valid_pair ..).mp mark).2
    have obs := P455EdgeProduct.endpoint_observed cap edge e (true_false_query atU left right)
    rcases member with mem|mem
    · exact False.elim (diff a mem (ea ▸ obs.1))
    · exact False.elim (diff b mem (eb ▸ obs.2))

theorem bit_inj {a b : Nat} (ne : a≠b) (tag : Tag) {i j : Bool}
    (e : profile a b tag i = profile a b tag j) : i=j := by
  cases i <;> cases j <;> simp_all [profile,pair]

/-- Ordered roles are determined by a record on the unordered pair.
    Reversal would require both distinct letters to head the same projection. -/
theorem match_unique {r allow w} {n m : Node} (ok : Holds r allow noMark w (typedNode n))
    (other : Holds r allow noMark w (typedNode m)) (match' : Matches m n.owner n.mate) : m=n := by
  rcases match' with ⟨x,y⟩|⟨x,y⟩
  · exact P455PortUnique.node_unique m n x y other ok
  · obtain ⟨b,ob⟩ := ok.2.2.2
    obtain ⟨c,oc⟩ := other.2.2.2
    rw [x,y,select_pair_symm,ob] at oc
    have same := congrArg List.head? oc
    exact False.elim (ok.1 (by simpa [profile,profilePrefix] using same))

/-- Convert any failing incident marked edge into an actual descending
    graph edge. Coverage concerns typed records in the original word. -/
theorem feasible {r allow w ts v} (nodes : Nat → Node) (C : List Nat) (s : Bits)
    (p : Walk r allow w v) (read : Read s nodes r allow v)
    (cover : ∀ n, Holds r allow noMark w (typedNode n) → ∃ j, nodes j=n)
    (good : Good C (WordEdge r allow noMark w ts nodes) s)
    {i : Nat} (mem : i ∈ C) (typed : Holds r allow noMark w (typedNode (nodes i))) :
    ¬ EdgeViolation r allow ts v (nodes i).owner (nodes i).mate := by
  rintro ⟨e,side,mt,h⟩
  have typedA : Holds r allow noMark v (typedNode e.a) :=
    ⟨h.1.1,h.1.2.1,h.1.2.2.1,_,h.1.2.2.2.2⟩
  have typedB : Holds r allow noMark v (typedNode e.b) :=
    ⟨h.2.1.1,h.2.1.2.1,h.2.1.2.2.1,_,h.2.1.2.2.2.2⟩
  have arrV : Arrow r allow noMark v ts e :=
    ⟨typedA,typedB,remark (free_local ..) h.2.2.1,remark (free_successor ..) h.2.2.2.1⟩
  have arr := (walk_arrow p).mpr arrV
  have typedI := (walk_query p _).mp typed
  obtain ⟨a,b,ea,eb,incident⟩ : ∃ a b, nodes a=e.a ∧ nodes b=e.b ∧ (a∈C ∨ b∈C) := by
    cases side with
    | false =>
      obtain ⟨b,hb⟩ := cover _ arr.2.1
      exact ⟨i,b,(match_unique typedI typedA mt).symm,hb,.inl mem⟩
    | true =>
      obtain ⟨a,ha⟩ := cover _ arr.1
      exact ⟨a,i,ha,(match_unique typedI typedB mt).symm,.inr mem⟩
  have la := read a (ea ▸ typedA)
  have lb := read b (eb ▸ typedB)
  rw [ea] at la
  rw [eb] at lb
  have one := bit_inj typedA.1 _ (la.symm.trans h.1.2.2.2.2)
  have zero := bit_inj typedB.1 _ (lb.symm.trans h.2.1.2.2.2.2)
  have twice := good a b ⟨e,ea.symm,eb.symm,arr⟩ incident one
  simp [zero] at twice

end P455WordChart

end

/- Begin Problem455EnumStructural (from finite-semigroup-identity-bases). -/
section
namespace P455Enum
open P455Witness P455Structural P455PaddedTiles P455BinaryEquality Problem455.Slots
theorem profile_names {a b tag bit} : a∈profile a b tag bit ∧ b∈profile a b tag bit := by
  simp [profile,profilePrefix]
def profileD (r) (M : MachineTable n) (w : List Nat) : Decidable (IsProfile r (allowed M) w) :=
  decidable_of_iff (∃ a∈w, ∃ b∈w, ∃ t∈tags M, ∃ bit : Bool,
    a≠b ∧ t.length+16=r ∧ w=profile a b t bit) (by
      constructor
      · rintro ⟨a,_,b,_,t,mt,v,ne,len,eq⟩; exact ⟨a,b,t,v,ne,len,mem_tags.mp mt,eq⟩
      · rintro ⟨a,b,t,v,ne,len,mt,rfl⟩
        exact ⟨a,profile_names.1,b,profile_names.2,t,mem_tags.mpr mt,v,ne,len,rfl⟩)
def pairCover (a : Cover α) (b : Cover β) : Cover (α×β) :=
  a.bind (fun _=>b) Prod.mk (fun ⟨x,y⟩=>⟨x,y,rfl⟩)
def coverSub (s : Cover α) (p : α→Prop) [DecidablePred p] : Cover (Subtype p) :=
  ⟨selectSub s.list p,fun i=>selectSub_full i (s.mem _)⟩

def binary (r) (M : MachineTable n) : Cover (P455BinaryProduct.Index r (allowed M)) :=
  let xs := Problem455Finite.wordsUpTo [0,1] (2*r)
  let p (c : Fin xs.length × Bool) := let T:=xs.get c.1; P455Closure.Cap r T ∧
    (T=P455FirstTesters.power r ∨ 0<T.count 0 ∧ 0<T.count 1) ∧ (c.2=true ↔ IsProfile r (allowed M) T)
  letI : DecidablePred p := fun c => by
    letI := capD r (xs.get c.1)
    letI := profileD r M (xs.get c.1)
    unfold p; dsimp only; infer_instance
  (coverSub (pairCover (fins _) bools) p).map
    (fun c=>⟨c.val.1,c.val.2,c.property.1,c.property.2⟩)
    (fun ⟨i,b,cp,ok⟩=>⟨⟨(i,b),cp,ok⟩,rfl⟩)

theorem rec_names {r allow w a b} (h : Rec w r allow a b) : a∈w ∧ b∈w := by
  obtain ⟨t,_,_,_,bit,eq⟩ := h
  have m := @profile_names a b t bit
  rw [←eq] at m
  exact ⟨(List.mem_filter.mp m.1).1,(List.mem_filter.mp m.2).1⟩
theorem edge_names {r allow w a b} (h : Edge w r allow a b) : a∈w ∧ b∈w :=
  h.elim rec_names (fun z => ⟨(rec_names z).2,(rec_names z).1⟩)
instance recD (r) (M : MachineTable n) (w a b) : Decidable (Rec w r (allowed M) a b) := by
  unfold Rec
  exact @search _ (tags M) _ (fun t => by unfold Holds; infer_instance)
    (fun t z => mem_tags.mpr z.2.2.1)
instance edgeD (r) (M : MachineTable n) (w a b) : Decidable (Edge w r (allowed M) a b) := by
  unfold Edge; infer_instance
theorem words_bound {α : Type} (alphabet : List α) (k) {w : List α}
    (mem : w∈Problem455Finite.wordsUpTo alphabet k) : w.length≤k := by
  induction k generalizing w with
  | zero => simpa [Problem455Finite.wordsUpTo] using mem
  | succ k ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · simp
    obtain ⟨a,_,hit⟩ := List.mem_flatMap.mp tail
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp hit
    exact Nat.succ_le_succ (ih m)
def widthD (k : Nat) (w : List Nat) : Decidable (Width k w) :=
  decidable_of_iff (∃ C∈Problem455Finite.wordsUpTo w k,∀ x∈w,x∈C) (by
    constructor
    · rintro ⟨C,h,c⟩
      exact ⟨C,words_bound _ _ h,c⟩
    · rintro ⟨C,len,c⟩
      let V := C.filter (fun x=>x∈w)
      have toV (x) (m : x∈w) : x∈V := by simp [V,c _ m,m]
      exact ⟨V,Problem455Finite.covered _ _ _ (Nat.le_trans (List.length_filter_le ..) len)
        (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2),toV⟩)
def overlapD (r) (M : MachineTable n) (w) : Decidable (Overlap w r (allowed M)) :=
  decidable_of_iff (∃ o∈w, ∃ p∈w, ∃ q∈w, o≠p ∧ o≠q ∧ p≠q ∧ Edge w r (allowed M) o p ∧ Edge w r (allowed M) o q)
    ⟨fun ⟨o,_,p,_,q,_,h⟩=>⟨o,p,q,h⟩,fun ⟨o,p,q,h⟩ =>
      ⟨o,(edge_names h.2.2.2.1).1,p,(edge_names h.2.2.2.1).2,q,(edge_names h.2.2.2.2).2,h⟩⟩
def intrusionD (r) (M : MachineTable n) (w) : Decidable (Intrusion w r (allowed M)) :=
  decidable_of_iff (∃ o∈w, ∃ p∈w, ∃ e∈events w, o≠p ∧ e.1≠o ∧ e.1≠p ∧ Rec w r (allowed M) o p ∧
    sees w [(o,0),e,(p,2)]) ⟨fun ⟨o,_,p,_,e,_,h⟩=>⟨o,p,e.1,e.2,h⟩,fun ⟨o,p,z,j,h⟩=>
      ⟨o,(rec_names h.2.2.2.1).1,p,(rec_names h.2.2.2.1).2,(z,j),h.2.2.2.2.subset (by simp),h⟩⟩
def compressedD {r} (hr : 0<r) (w) : Decidable (P455SourceFamilies.Compressed r w) :=
  decidable_of_iff (∀ a∈w,∀ b∈w,¬Problem455Swap.Link r w a b)
    ⟨fun f _ _ lk=>f _ (linkNames hr lk).1 _ (linkNames hr lk).2 lk,fun f a _ b _=>f a b⟩
def structural {r} (hr : 0<r) (M : MachineTable n) : Cover (P455StructuralProduct.Index r (allowed M)) :=
  let xs := P455StructuralProduct.templates r
  let p (i : Fin xs.length) := let w:=xs.get i; P455Closure.Cap r w ∧ P455SourceFamilies.Compressed r w ∧ Structural w r (allowed M)
  letI : DecidablePred p := fun i => by
    let w:=xs.get i
    letI := capD r w; letI := compressedD hr w
    letI := widthD 4 w; letI := widthD 3 w; letI := overlapD r M w; letI := intrusionD r M w
    unfold p Structural; dsimp only; infer_instance
  (coverSub (fins _) p).map (fun c=>⟨c.val,c.property.1,c.property.2.1,c.property.2.2⟩)
    (fun ⟨i,cp,cmp,st⟩=>⟨⟨i,cp,cmp,st⟩,rfl⟩)
end P455Enum

end

/- Begin Problem455PrefixBlocks (from finite-semigroup-identity-bases). -/
section



namespace P455Prefix
open P455FirstRewrite P455Quotient
open Problem455Swap (Link bigram hit)

def openPair (a b z : Nat) : Word := if z = a then [a,b] else [z]

theorem out_le (a b : Nat) (w : Word) : bigram a b w ≤ w.count a := by
  have h := Problem455Swap.out_bound a b (b+1) (by omega) w
  rw [Problem455BlockBridge.occ_count] at h; omega

theorem in_le (a b : Nat) (w : Word) : bigram a b w ≤ w.tail.count b := by
  have h := Problem455Swap.in_bound a (a+1) b (by omega) w
  rw [Problem455BlockBridge.occ_count] at h; omega

theorem link_counts {r a b} {w : Word} (c : Cap r w) (l : Link r w a b) :
    w.count a = r ∧ w.count b = r := by
  have h := out_le a b w
  have j := in_le a b w
  have t := Problem455Swap.tail_occ_le b w
  simp only [Problem455BlockBridge.occ_count] at t
  have ca := c a; have cb := c b
  change bigram a b w = r at l
  omega

theorem parse {a b : Nat} (w : Word)
    (ca : bigram a b w = w.count a) (cb : bigram a b w = w.count b) :
    (dropName b w).flatMap (openPair a b) = w := by
  cases w with
  | nil => rfl
  | cons z t =>
    have nb : z ≠ b := by
      rintro rfl
      have h := in_le a z (z::t)
      simp [List.count_cons] at cb h; omega
    by_cases za : z = a
    · subst z
      cases t with
      | nil => simp [bigram,hit,List.count_cons] at ca
      | cons c s =>
        have next : c = b := by
          apply Classical.byContradiction; intro h
          have lower := out_le a b (c::s)
          simp [bigram,hit,h,List.count_cons] at ca
          simp [bigram,hit,List.count_cons] at lower
          omega
        subst c
        have size : bigram a b (a::b::s) = 1+bigram a b s := by simp [bigram,hit,Ne.symm nb]
        rw [size] at ca cb
        simp [List.count_cons,nb,Ne.symm nb] at ca cb
        have eq := parse s (by omega : bigram a b s = s.count a) (by omega : bigram a b s = s.count b)
        simpa [dropName,openPair,nb] using congrArg (List.cons a ∘ List.cons b) eq
    · have same : bigram a b (z::t) = bigram a b t := by simp [bigram,hit,za]
      rw [same] at ca cb
      simp [List.count_cons,za,nb] at ca cb
      simpa [dropName,openPair,za,nb] using congrArg (List.cons z) (parse t ca cb)
termination_by w.length

theorem recover_link {r a b} {w : Word} (cap : Cap r w) (l : Link r w a b) :
    (dropName b w).flatMap (openPair a b) = w := by
  obtain ⟨p,q⟩ := link_counts cap l
  exact parse w (l.trans p.symm) (l.trans q.symm)

theorem drop_length (b : Nat) (w : Word) :
    (dropName b w).length + w.count b = w.length := by
  induction w with
  | nil => rfl
  | cons a t ih => by_cases e : a=b <;> simp_all [dropName,List.count_cons] <;> omega

theorem drop_cap {r} (b : Nat) {w : Word} (cap : Cap r w) : Cap r (dropName b w) := by
  intro a; rw [drop_count]; split
  · omega
  · exact cap a

theorem drop_valid {A : Type} (M : Model A) (b : Nat) {u v : Word} (h : M.Valid u v) :
    M.Valid (dropName b u) (dropName b v) := by
  have eq (z : Word) : residual [b] z = dropName b z := by
    unfold residual dropName; apply List.filter_congr; intro a _; by_cases e : a=b <;> simp [e]
  simpa only [eq] using residual_valid M [b] h

theorem nonempty_composition {f g : Nat → Word} (hf : ∀ z, f z ≠ []) (hg : ∀ z, g z ≠ [])
    (z : Nat) : (f z).flatMap g ≠ [] := by
  obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ (hf z)
  exact fun nil => hg a ((List.flatMap_eq_nil_iff.mp nil) a m)

def Asymmetric (r : Nat) (u v : Word) : Prop := ∃ a b,
    (Link r u a b ∧ ¬ Link r v a b) ∨ (Link r v a b ∧ ¬ Link r u a b)

/-- During contraction new projected links need not be predicted in advance.
    Recompute common links, decrease length, and compose their nonempty inverses. -/
theorem contract_common {r allow ts} (hr : 0 < r) (u v : Word) (cu : Cap r u) (cv : Cap r v)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) :
    ∃ A B : Word, ∃ h : Nat → Word, (∀ x, h x ≠ []) ∧ A.flatMap h = u ∧ B.flatMap h = v ∧
      Cap r A ∧ Cap r B ∧ (P455FullSingleton.model r allow ts).Valid A B ∧
      (∀ a b, ¬ (Link r A a b ∧ Link r B a b)) ∧
      ((P455SourceFamilies.Compressed r A ∧ P455SourceFamilies.Compressed r B) ∨ Asymmetric r A B) := by
  classical
  by_cases common : ∃ a b, Link r u a b ∧ Link r v a b
  · obtain ⟨a,b,ul,vl⟩ := common
    have hlt : (dropName b u).length < u.length := by
      have c := (link_counts cu ul).2; have l := drop_length b u; omega
    obtain ⟨A,B,h,non,hu,hv,ca,cb,hvld,last,done⟩ := contract_common hr (dropName b u) (dropName b v)
      (drop_cap b cu) (drop_cap b cv) (drop_valid _ b valid)
    have op (z) : openPair a b z ≠ [] := by by_cases e : z=a <;> simp [openPair,e]
    refine ⟨A,B,fun z => (h z).flatMap (openPair a b),nonempty_composition non op,?_,?_,ca,cb,hvld,last,done⟩
    · rw [← List.flatMap_assoc,hu,recover_link cu ul]
    · rw [← List.flatMap_assoc,hv,recover_link cv vl]
  · have no (a b : Nat) := fun both => common ⟨a,b,both⟩
    refine ⟨u,v,fun a => [a],by simp,by simp,by simp,cu,cv,valid,no,?_⟩
    by_cases all : P455SourceFamilies.Compressed r u ∧ P455SourceFamilies.Compressed r v
    · exact .inl all
    · right
      by_cases one : ∃ a b, Link r u a b
      · obtain ⟨a,b,l⟩ := one; exact ⟨a,b,.inl ⟨l,fun j => no a b ⟨l,j⟩⟩⟩
      · by_cases two : ∃ a b, Link r v a b
        · obtain ⟨a,b,l⟩ := two; exact ⟨a,b,.inr ⟨l,fun j => no a b ⟨j,l⟩⟩⟩
        · exact (all ⟨fun a b l => one ⟨a,b,l⟩,fun a b l => two ⟨a,b,l⟩⟩).elim
termination_by u.length

/-- Apply an inverse block expansion throughout a semigroup derivation even
    when its rule substitutions already have multi-letter images. -/
theorem substitute_deduction {G : Word → Word → Prop} (h : Nat → Word) (non : ∀ x, h x ≠ [])
    {A B : Word} (d : Derives G A B) : Derives G (A.flatMap h) (B.flatMap h) := by
  induction d with
  | refl => exact .refl _
  | snoc _ step ih =>
    obtain ⟨a,b,l,k,f,rule,an,bn,fn,rfl,rfl⟩ := step
    exact .snoc ih ⟨a,b,l.flatMap h,k.flatMap h,fun z => (f z).flatMap h,rule,an,bn,
      nonempty_composition fn non,by simp [List.flatMap_assoc],by simp [List.flatMap_assoc]⟩

end P455Prefix

end

/- Begin Problem455Alignment (from finite-semigroup-identity-bases). -/
section

/- A matching of inverted comparisons of indexed positions forces literal
   adjacent transpositions. This argument works directly on arbitrary
   permutations, without choosing a pre-existing cell layout. -/
namespace P455Alignment
open P455Witness P455Paths P455ContactReflection Problem455.Slots

def Inverted {α : Type} (u v : List α) (a b : α) := [a,b].Sublist u ∧ [b,a].Sublist v

inductive Blocks {α : Type} (mates : α → α → Prop) : List α → List α → Prop where
  | nil : Blocks mates [] []
  | fixed (x) {u v} : Blocks mates u v → Blocks mates (x::u) (x::v)
  | pair (x y) {u v} : mates x y → Blocks mates u v → Blocks mates (x::y::u) (y::x::v)

theorem prep {α : Type} (a : α) {b : α} {w : List α} (inW : b ∈ w) :
    [a,b].Sublist (a::w) := (List.singleton_sublist.mpr inW).cons₂ a

theorem second {α : Type} [DecidableEq α] {a b : α} {u v : List α}
    (neq : a≠b) (distinct : (a::u).Nodup) (same : (a::u).Perm (b::v))
    (M : α → α → Prop) (sym : ∀ {x y}, M x y → M y x) (unique : ∀ {x y z}, M x y → M x z → y=z)
    (cross : ∀ x y, Inverted (a::u) (b::v) x y → M x y) : ∃ t, u=b::t := by
  have bu := (List.mem_cons.mp (same.mem_iff.mpr (List.mem_cons_self : b ∈ b::v))).resolve_left (Ne.symm neq)
  have av := (List.mem_cons.mp (same.mem_iff.mp (List.mem_cons_self : a ∈ a::u))).resolve_left neq
  have ba := sym (cross _ _ ⟨prep _ bu,prep _ av⟩)
  cases u with
  | nil => contradiction
  | cons c t =>
    by_cases e : c=b
    · exact ⟨t,by rw [e]⟩
    have bt := (List.mem_cons.mp bu).resolve_left (Ne.symm e)
    have cv := (List.mem_cons.mp (same.mem_iff.mp (show c∈a::c::t by simp))).resolve_left e
    have bc := sym (cross _ _ ⟨(prep c bt).cons a,prep b cv⟩)
    have ca := unique bc ba
    exact False.elim ((List.nodup_cons.mp distinct).1 (ca ▸ List.mem_cons_self))

/-- If each inverted pair is an edge of a matching, the original words
    split into the same sequence of singles and disjoint transposed pairs. -/
theorem align {α : Type} [DecidableEq α] (M : α → α → Prop)
    (sym : ∀ {x y}, M x y → M y x) (unique : ∀ {x y z}, M x y → M x z → y=z)
    (u v : List α) (distinct : u.Nodup) (same : u.Perm v)
    (cross : ∀ x y, Inverted u v x y → M x y) : Blocks M u v := by
  cases u with
  | nil => obtain rfl := same.nil_eq; exact .nil
  | cons a u =>
    cases v with
    | nil => cases same.length_eq
    | cons b v =>
      by_cases eq : a=b
      · subst b
        exact .fixed a (align M sym unique u v (List.nodup_cons.mp distinct).2
          ((List.perm_cons _).mp same) (fun x y e => cross x y ⟨e.1.cons a,e.2.cons a⟩))
      · obtain ⟨u',rfl⟩ := second eq distinct same M sym unique cross
        obtain ⟨v',rfl⟩ := second (Ne.symm eq) (same.nodup_iff.mp distinct) same.symm M sym unique
          (fun x y h => sym (cross y x ⟨h.2,h.1⟩))
        have aligned : (a::b::u').Perm (a::b::v') := same.trans (.swap _ _ _)
        have common := (List.perm_cons _).mp ((List.perm_cons _).mp aligned)
        have pair := cross a b ⟨prep _ List.mem_cons_self,prep _ List.mem_cons_self⟩
        exact .pair a b pair (align M sym unique u' v' ((List.nodup_cons.mp
          (List.nodup_cons.mp distinct).2).2) common (fun x y e =>
            cross x y ⟨(e.1.cons b).cons a,(e.2.cons a).cons b⟩))
termination_by u.length

end P455Alignment

end

/- Begin Problem455CellClass (from finite-semigroup-identity-bases). -/
section

/- Reconstruct every word identical to the zero-bit word from its binary
   projections. The only final-phase assumption is a literal projection
   of the given tail; it holds for the canonical final phase. -/
namespace P455CellClass
open P455RectangleRank P455FirstRewrite P455Witness P455Structural Problem455.Slots
abbrev W := List Nat
def samePair (x y i : Nat) : Prop :=
  (x = owner i ∧ y = mate i) ∨ (x = mate i ∧ y = owner i)

theorem roles (x : Nat) : x = owner (x/2) ∨ x = mate (x/2) := by
  unfold owner mate; omega

theorem private_closed {t i} (ix : i < t) (middle tail : W) (bit : Nat → Bool) :
    Closed (word t middle tail bit) (owner i) (mate i) := by
  let lower := (List.range i).flatMap privateCell
  let higher := ((List.range (t-(i+1))).map (fun x => i+1+x)).flatMap privateCell
  have eq : List.range t = (List.range i ++ [i]) ++
      (List.range (t-(i+1))).map (fun x => i+1+x) := by
    conv => lhs; arg 1; rw [show t=(i+1)+(t-(i+1)) by omega]
    rw [List.range_add,List.range_succ]
  have pre (x : Nat) (inside : x=owner i ∨ x=mate i) : x ∉ lower := by
    intro m
    obtain ⟨j,mj,h⟩ := List.mem_flatMap.mp m
    have lt := List.mem_range.mp mj
    have rr : x=owner j ∨ x=mate j := by simpa [privateCell,or_assoc,or_left_comm,or_comm] using h
    unfold owner mate at *; omega
  refine ⟨by simp [owner,mate],lower,higher ++ middle ++ (List.range t).flatMap (mutableCell bit) ++ tail,?_,
    pre _ (.inl rfl),pre _ (.inr rfl)⟩
  unfold word
  conv => lhs; arg 1; arg 1; arg 1; rw [eq]
  simp [lower,higher,early,privateCell,List.append_assoc,List.flatMap_append]

theorem only_cell {r allow ts t middle tail V} (small : ∀ x ∈ middle ++ tail, x < 2*t)
    (cap : P455Quotient.Cap r (word t middle tail (constant false)))
    (ident : (P455FullSingleton.model r allow ts).Valid (word t middle tail (constant false)) V)
    {x y} (ne : x ≠ y)
    (diff : select [x,y] (word t middle tail (constant false)) ≠ select [x,y] V) :
    ∃ i < t, samePair x y i := by
  let U := word t middle tail (constant false)
  obtain ⟨a,b,tag,bit,order,len,allowT,src,_⟩ := P455CellClassBinary.changed cap ident ne diff
  have edge : Edge U r allow x y := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨tag,ne,len,allowT,bit,src⟩
    · exact .inr ⟨tag,Ne.symm ne,len,allowT,bit,(select_pair_symm _ _ _).trans src⟩
  have xproj : x ∈ select [x,y] (word t middle tail (constant false)) := by
    rw [src]; rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [profile,profilePrefix]
  have xlt := word_names _ small x (List.mem_filter.mp xproj).1
  have lt : x/2 < t := by omega
  have xc := roles x
  have yc : y=owner (x/2) ∨ y=mate (x/2) := by
    apply Classical.byContradiction; intro bad
    exact (no_external_record (private_closed lt middle tail _) xc
      ⟨fun h => bad (.inl h),fun h => bad (.inr h)⟩) edge
  exact ⟨x/2,lt,by unfold samePair; omega⟩

theorem mutable_own (cells : List Nat) (nd : cells.Nodup) (bit : Nat → Bool) (i : Nat) :
    select [owner i,mate i] (cells.flatMap (mutableCell bit)) =
      (if i ∈ cells then mutableCell bit i else []) := by
  induction cells with
  | nil => simp [select]
  | cons j cells ih =>
    rw [List.flatMap_cons,select_append,ih (List.nodup_cons.mp nd).2]
    by_cases eq : i=j
    · subst j
      have fresh := (List.nodup_cons.mp nd).1
      cases b : bit i <;> simp [mutableCell,b,fresh,select]
    · have no : select [owner i,mate i] (mutableCell bit j) = [] := by
        apply select_nil
        intro z m
        have either : z=owner j ∨ z=mate j := by
          cases b : bit j <;> simpa [mutableCell,b,or_comm] using m
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        unfold owner mate at *; omega
      simp [no,eq]

def stem (t : Nat) (middle : W) :=
  (List.range t).flatMap privateCell ++ middle

theorem own {t i} (ix : i<t) (middle tail : W) (bit : Nat → Bool)
    (finalPair : select [owner i,mate i] tail = [owner i,mate i]) :
    select [owner i,mate i] (word t middle tail bit) =
      select [owner i,mate i] (stem t middle) ++
        (mutableCell bit i ++ [owner i,mate i]) := by
  unfold word stem
  rw [select_append,select_append,mutable_own _ List.nodup_range,if_pos (List.mem_range.mpr ix),finalPair,
    List.append_assoc]

theorem kept_other (x y i : Nat) (outside : ¬ samePair x y i) (bit : Nat → Bool) :
    select [x,y] (mutableCell bit i) = select [x,y] (mutableCell (constant false) i) := by
  by_cases b : bit i
  · have emptySide : (∀ a ∈ [owner i], a ∉ [x,y]) ∨ (∀ a ∈ [mate i], a ∉ [x,y]) := by
      simp only [List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false,forall_eq]
      unfold samePair owner mate at *; omega
    have sw := selected_swap [x,y] [] [owner i] [mate i] [] emptySide
    simpa [mutableCell,constant,b] using sw.symm
  · simp [mutableCell,constant,b]

theorem other {t x y} (middle tail : W) (bit : Nat → Bool)
    (none : ∀ i<t, ¬samePair x y i) :
    select [x,y] (word t middle tail bit) = select [x,y] (word t middle tail (constant false)) := by
  have go (cells : List Nat) (all : ∀ i ∈ cells, ¬ samePair x y i) :
      select [x,y] (cells.flatMap (mutableCell bit)) =
        select [x,y] (cells.flatMap (mutableCell (constant false))) := by
    induction cells with
    | nil => rfl
    | cons i cells ih =>
      simp only [List.flatMap_cons, select_append]
      rw [kept_other x y i (all i List.mem_cons_self) bit,
        ih (fun j hj => all j (List.mem_cons_of_mem _ hj))]
  unfold word
  simp only [select_append,go _ (fun i m => none i (List.mem_range.mp m))]

theorem reverse_names (w : W) (x y : Nat) : select [x,y] w = select [y,x] w := by
  exact select_pair_symm _ _ _

theorem mono (w : W) (x : Nat) : select [x,x] w = List.replicate (w.count x) x := by
  induction w with
  | nil => simp [select]
  | cons z w ih => by_cases eq : z=x <;> simp_all [select,List.count_cons,List.replicate_succ]

/-- No restriction is imposed on the comparison word. The middle may
    contain arbitrary occurrences on the prescribed cell names. -/
theorem represent {r allow ts t middle tail V} (small : ∀ x ∈ middle ++ tail, x < 2*t)
    (cap : P455Quotient.Cap r (word t middle tail (constant false)))
    (finalPair : ∀ i < t, select [owner i,mate i] tail = [owner i,mate i])
    (valid : (P455FullSingleton.model r allow ts).Valid (word t middle tail (constant false)) V) :
    ∃ bit, V = word t middle tail bit := by
  classical
  let U := word t middle tail (constant false)
  let bit := fun i => decide (select [owner i,mate i] U ≠ select [owner i,mate i] V)
  have sameCell (i : Nat) (ix : i<t) :
      select [owner i,mate i] V = select [owner i,mate i] (word t middle tail bit) := by
    let x := owner i
    let y := mate i
    let K := select [x,y] (stem t middle)
    have ne : x ≠ y := by simp [x,y,owner,mate]
    have source : select [x,y] U = K ++ [x,y,x,y] := by
      simpa [K,U,x,y,mutableCell,constant] using own ix middle tail (constant false) (finalPair i ix)
    by_cases eq : select [x,y] U = select [x,y] V
    · have hb : bit i=false := by
        change decide (select [x,y] U ≠ select [x,y] V) = false
        simp [eq]
      rw [own ix middle tail bit (finalPair i ix)]
      exact eq.symm.trans (by simpa [mutableCell,hb] using source)
    · have hb : bit i=true := by exact decide_eq_true eq
      obtain ⟨a,b,tag,c,order,_,_,orig,comp⟩ := P455CellClassBinary.changed cap valid ne eq
      have e : K ++ [x,y,x,y] = profilePrefix a b tag ++ (pair a b c ++ [a,b]) :=
        source.symm.trans orig
      have len := congrArg List.length e
      have kl : K.length = (profilePrefix a b tag).length := by
        cases c <;> simp only [pair,if_true,if_false,List.length_append,List.length_cons,
          List.length_nil,Bool.false_eq_true] at len <;> omega
      obtain ⟨ke,rest⟩ := List.append_inj e kl
      have ab : a=x ∧ b=y ∧ c=false := by
        cases c <;> simp [pair] at rest ⊢ <;> omega
      obtain ⟨rfl,rfl,rfl⟩ := ab
      rw [own ix middle tail bit (finalPair i ix)]
      simpa [profile,pair,mutableCell,hb,K,x,y] using comp.trans (by
        change profile x y tag true = K ++ [y,x,x,y]
        rw [ke]; rfl)
  refine ⟨bit,P455BlockSeparators.pair_ext (fun x y => ?_)⟩
  by_cases used : ∃ i<t, samePair x y i
  · obtain ⟨i,ix,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := used
    · exact sameCell i ix
    · exact (reverse_names _ _ _).trans ((sameCell i ix).trans (reverse_names _ _ _))
  · have notUsed : ∀ i<t, ¬ samePair x y i := fun i ix yes => used ⟨i,ix,yes⟩
    rw [other middle tail bit notUsed]
    by_cases eq : x=y
    · subst y; rw [mono,mono,P455CellClassBinary.exact_counts cap valid x]
    · apply Classical.byContradiction; intro diff
      exact used (only_cell small cap valid eq (Ne.symm diff))

theorem canonical_final (t i : Nat) (ix : i < t) :
    select [owner i,mate i] ((List.range t).flatMap (mutableCell (constant false))) = [owner i,mate i] := by
  rw [mutable_own _ List.nodup_range,if_pos (List.mem_range.mpr ix)]; rfl

theorem bit_change {t i : Nat} (ix : i<t) (middle tail : W) (bit : Nat → Bool)
    (yes : bit i=true) (finalPair : select [owner i,mate i] tail=[owner i,mate i]) :
    select [owner i,mate i] (word t middle tail bit) ≠
      select [owner i,mate i] (word t middle tail (constant false)) := by
  rw [own ix middle tail bit finalPair,own ix middle tail (constant false) finalPair]
  simp [mutableCell,constant,yes,owner,mate]

/-- An admitted type read at the cell has exactly the bit used in its
    displayed mutable pair. The tag itself may be supplied by a tester. -/
theorem read_bit {t i : Nat} (ix : i<t) (middle tail : W) (bit : Nat → Bool)
    (endPair : select [owner i,mate i] tail=[owner i,mate i]) (tag : Tag)
    (record : typed (word t middle tail bit) (owner i) (mate i) tag) :
    select [owner i,mate i] (word t middle tail bit) = profile (owner i) (mate i) tag (bit i) := by
  obtain ⟨value,eq⟩ := record
  have ne : owner i ≠ mate i := by simp [owner,mate]
  have parts := (own ix middle tail bit endPair).symm.trans eq
  unfold profile at parts
  have len := congrArg List.length parts
  have ends := List.append_inj_right parts (by
    cases bi : bit i <;> cases value <;> simp [mutableCell,bi,pair] at len <;> omega)
  have matchBit : value=bit i := by
    cases bi : bit i <;> cases value <;> simp_all [mutableCell,pair]
  exact matchBit ▸ eq

end P455CellClass

end

/- Begin Problem455ChartSchedule (from finite-semigroup-identity-bases). -/
section




namespace P455ChartSchedule
open P455Witness P455FirstRewrite P455GraphReduction P455GridAssembly P455GridRows
open P455SourceFamilies P455SlotSaturation P455Schedule P455Uncrossed P455CrossedSupport
open P455ReductionBoundary P455WordChart P455ActualGuards Problem455.Slots
abbrev W := List Nat

def switch (s : Bits) (i : Nat) : Bits := fun j => if j=i then !s j else s j
def Off (C : List Nat) (A s : Bits) := ∀ j, j ∉ C → s j=A j

structure Literal (r : Nat) (allow : Tag → Prop) (u v : W) (n : Node) where
  f : P455Closure.Frame Nat
  bit : Bool
  l : W
  k : W
  owner : f.p=[n.owner]
  mate : f.q=[n.mate]
  shape : f.Valid r allow noMark
  source : u=side f l k bit
  target : v=side f l k (!bit)

theorem Literal.step {r allow u v n} (g : Literal r allow u v n) (cp : P455Closure.Cap r u) :
    P455Closure.Move r allow noMark u v := ⟨g.f,g.bit,g.l,g.k,g.shape,g.source,g.target,cp⟩

theorem walk_cap {r allow u v} (h : P455WordChart.Walk r allow u v) (cap : P455Closure.Cap r u) :
    P455Closure.Cap r v := h.transport cap (fun mv _ => mv.cap_right)

theorem walk_compressed {r allow u v} (h : P455WordChart.Walk r allow u v) (cmp : Compressed r u) :
    Compressed r v := h.transport cmp (fun mv old a b link => old a b ((Problem455BlockBridge.move_link mv a b).mpr link))

/-- Only assignments which agree with A on fixed records are represented.
    A one-bit change is a word equation describing factors and contexts,
    with no claim that the change is a valid identity in the monoid. -/
structure Geometry (r : Nat) (allow : Tag → Prop) (C : List Nat) (A : Bits)
    (word : Bits → W) (nodes : Nat → Node) : Prop where
  cover : ∀ n, Holds r allow noMark (word A) (typedNode n) → ∃ j, nodes j=n
  active : ∀ i ∈ C, Holds r allow noMark (word A) (typedNode (nodes i))
  value : ∀ s, Off C A s → Read s nodes r allow (word s)
  flip : ∀ s, Off C A s → ∀ i ∈ C,
    Nonempty (Literal r allow (word s) (word (switch s i)) (nodes i))

theorem off_switch {A s C i} (off : Off C A s) (mem : i ∈ C) : Off C A (switch s i) := by
  intro j nj
  have ne : j≠i := fun e => nj (e ▸ mem)
  simpa [switch,ne] using off j nj

/-- Reach any prescribed bit assignment by literal unmarked moves. The
    cap is propagated through real moves and repeated indices in C are harmless. -/
theorem reach {r allow C A word nodes} (g : Geometry r allow C A word nodes) (B : Bits)
    (offB : Off C A B) (cp : P455Closure.Cap r (word A)) : P455WordChart.Walk r allow (word A) (word B) := by
  have fill (xs : List Nat) (sub : ∀ i∈xs, i∈C) : ∃ s, Off C A s ∧
      P455WordChart.Walk r allow (word A) (word s) ∧ ∀ i∈xs, s i=B i := by
    induction xs with
    | nil => exact ⟨A,fun _ _ => rfl,.refl _,by simp⟩
    | cons i xs ih =>
      obtain ⟨s,off,path,eq⟩ := ih (fun j mem => sub j (List.mem_cons_of_mem i mem))
      by_cases done : s i=B i
      · exact ⟨s,off,path,fun j mem => (List.mem_cons.mp mem).elim (fun ji => ji ▸ done) (eq j)⟩
      have ci := sub i List.mem_cons_self
      obtain ⟨f⟩ := g.flip s off i ci
      refine ⟨switch s i,off_switch off ci,.snoc path (f.step (walk_cap path cp)),?_⟩
      intro j mem
      by_cases ji : j=i
      · subst j; cases h : s i <;> cases z : B i <;> simp_all [switch]
      · simpa [switch,ji] using eq j ((List.mem_cons.mp mem).resolve_left ji)
  obtain ⟨s,off,path,hit⟩ := fill C (fun _ h => h)
  have eq : s=B := funext fun i => by
    by_cases hi : i∈C
    · exact hit i hi
    · exact (off i hi).trans (offB i hi).symm
  exact eq ▸ path

/-- No acyclicity, functionality, admissibility of a mixed bit word,
    edge inequalities or bounded deductions are input hypotheses. -/
theorem normalize_layout {r allow ts C A B word nodes} (law : Laws ts)
    (g : Geometry r allow C A word nodes) (offB : Off C A B)
    (different : ∀ i∈C, A i≠B i)
    (cap : P455Closure.Cap r (word A)) (cmp : Compressed r (word A))
    (valid : (P455FullSingleton.model r allow ts).Valid (word A) (word B)) :
    Derives (fun u v => (P455FullSingleton.model r allow ts).Valid u v ∧ rank u v ≤ P455MarkedRank.bound r)
      (word A) (word B) ∨ Nonempty (Rectangle allow ts) := by
  classical
  let E := WordEdge r allow noMark (word A) ts nodes
  have allA : Off C A A := fun _ _ => rfl
  have AB := reach g B offB cap
  have diff (i : Nat) (hi : i∈C) : Changed (word A) (word B) (nodes i) := by
    have typed := g.active i hi
    have left := g.value A allA i typed
    have right := g.value B offB i ((walk_query AB _).mp typed)
    intro eq
    have cross := left.symm.trans (eq.trans right)
    have distinct := different i hi
    cases x : A i <;> cases y : B i <;> simp_all [profile,pair,typed.1,Ne.symm typed.1]
  have funct (i : Nat) (mem : i∈C) : Functional r allow noMark (word A) ts (nodes i) :=
    P455PortUnique.functional cap (P455FullSingleton.guard_valid valid) (diff i mem)
      (.refl _) cmp _ (.inl ⟨rfl,rfl⟩) (g.active i mem)
  by_cases loop : ∃ a, Path (induced C E) a a
  · obtain ⟨a,p⟩ := loop
    exact .inr (rectangle_of_cycle law nodes C funct p)
  have goodA : Good C E A := good_of_identity nodes C cap valid (.refl _) (g.value _ allA) diff
  have goodB : Good C E B := good_of_identity nodes C (walk_cap AB cap) (fun f => (valid f).symm) AB
    (g.value _ offB) (fun i h eq => diff i h eq.symm)
  have fixed (a : Nat) (ne : A a≠B a) : a∈C := by
    apply Classical.byContradiction; intro out; exact ne (offB a out).symm
  have sched := schedule (C := C) (E := E) (fun a p => loop ⟨a,p⟩) A B goodA goodB fixed
  have steps (s : Bits) (path : P455Quotient.Walk (Toward C E B) A s) : Off C A s ∧
      Derives (fun u v => (P455FullSingleton.model r allow ts).Valid u v ∧ rank u v ≤ P455MarkedRank.bound r)
        (word A) (word s) := by
    induction path with
    | refl => exact ⟨allA,.refl _⟩
    | @snoc s t _ flip ih =>
      obtain ⟨gs,gt,i,mem,_,ne,others⟩ := flip
      have alt : t = switch s i := funext fun j => by
        by_cases ji : j=i
        · subst j; cases x : s i <;> cases y : t i <;> simp_all [switch]
        · simpa [switch,ji] using (others j ji).symm
      have ot : Off C A t := alt ▸ off_switch ih.1 mem
      have ps := reach g s ih.1 cap
      have pt := reach g t ot cap
      obtain ⟨f⟩ := g.flip s ih.1 i mem
      obtain ⟨f0⟩ := g.flip A allA i mem
      have tgt : word t=side f.f f.l f.k (!f.bit) := alt ▸ f.target
      have cs := walk_cap ps cap
      have ct := walk_cap pt cap
      have pair0 : P455Closure.Cap r (side f.f f.l f.k false) := by
        cases b : f.bit
        · simpa only [f.source,b] using cs
        · simpa only [tgt,b,Bool.not_true] using ct
      have noS := feasible nodes C s ps (g.value s ih.1) g.cover gs mem (g.active i mem)
      have noT := feasible nodes C t pt (g.value t ot) g.cover gt mem (g.active i mem)
      have localok (b : Bool) : ¬EdgeViolation r allow ts (side f.f f.l f.k b)
          (nodes i).owner (nodes i).mate := by
        rw [f.source] at noS; rw [tgt] at noT
        cases fb : f.bit <;> cases b <;> simp_all
      let layout : P455ReductionBoundary.Layout r allow ts (word A) (word B) (word s) (word t) :=
        ⟨(nodes i).owner,(nodes i).mate,f.f,f.l,f.k,f.bit,f.owner,f.mate,f.shape,pair0,
          ⟨f0.f,f0.bit,f0.l,f0.k,f0.owner,f0.mate,f0.shape,f0.source⟩,diff i mem,
          f.source ▸ ps,f.source ▸ walk_compressed ps cmp,localok,f.source,tgt⟩
      exact ⟨ot,.snoc ih.2 (layout.step cap valid)⟩
  exact .inl (steps B sched).2

end P455ChartSchedule

end

/- Begin Problem455EnumGuards (from finite-semigroup-identity-bases). -/
section
namespace P455Enum
open P455Witness P455Paths P455PaddedTiles P455CatalogueBounds P455GuardProduct Problem455.Slots
def choices (ts : List Tag) : List ContactChoice :=
  ts.flatMap (fun t => bools.list.map (.record t)) ++ (fins 5).list.flatMap (fun p=>bools.list.map (.port p))
def steps (w : List Nat) (ts : List Tag) : List Step :=
  w.flatMap fun b => (choices ts).map (Prod.mk b)
theorem occMem {w o i a} (h : occupies w o i a) : a∈w := by
  obtain ⟨j,pat⟩ := h
  exact Problem455.Slots.stamped_mem_label _ _ (a,j) (pat.subset (by simp))
theorem step_mem {r w mark a b c} (M : MachineTable n) (h : Holds r (allowed M) mark w (contact r a b c)) :
    (b,c)∈steps w (tags M) := by
  have cell := P455ContactGeometry.contact_slot h
  obtain ⟨_,_,occ⟩ := cell
  apply List.mem_flatMap.mpr
  refine ⟨b,occMem occ,List.mem_map.mpr ⟨c,?_,rfl⟩⟩
  unfold choices
  cases c with
  | port p v => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,(fins 5).mem _,List.mem_map_of_mem (bools.mem v)⟩)
  | record t v =>
    have allow : allowed M t := by cases v <;> exact h.2.2.1
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,mem_tags.mpr allow,List.mem_map_of_mem (bools.mem v)⟩)
theorem walk_steps {r w mark start} (M : MachineTable n) (p : List Step)
    (walk : Walk r (allowed M) mark w start p) : ∀ e∈p,e∈steps w (tags M) := by
  induction p generalizing start with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨b,c⟩
    intro z mz
    exact (List.mem_cons.mp mz).elim (fun eq=>eq ▸ step_mem M walk.1) (ih walk.2 z)
def defects (w : List Nat) :=
  w.map SlotDefect.deficient ++ (Problem455Finite.wordsUpTo w 5).map SlotDefect.overflow
theorem defect_mem {r allow mark w o i} (d : SlotDefect) (valid : Holds r allow mark w (terminalSlot r o i d)) :
    d∈defects w := by
  cases d with
  | deficient a => exact List.mem_append_left _ (List.mem_map_of_mem (occMem valid.1.2))
  | overflow xs =>
    have pos (a) (m : a∈xs) : w.count a=r ∧ slotStart i ∧ occupies w o i a :=
      (allQ_iff _).mp valid.2.2.1 _ (List.mem_map_of_mem m)
    exact List.mem_append_right _ (List.mem_map_of_mem (Problem455Finite.covered _ _ xs
      (Nat.le_of_eq valid.1) (fun a m => occMem (pos a m).2.2)))
def slots (w : List Nat) (ts : List Tag) : List SlotCertificate :=
  (pool w ts).flatMap fun a=>bools.list.flatMap fun b=>bools.list.flatMap fun role=>
    (Problem455Finite.wordsUpTo (steps w ts) 6).flatMap fun p=>(List.range 12).flatMap fun i=>
      (defects w).map fun d=>⟨a,b,role,p,i,d⟩
theorem slot_mem {r mark w} (M : MachineTable n) (s : SlotCertificate) (h : Holds r (allowed M) mark w (s.query r)) :
    s∈slots w (tags M) := by
  obtain ⟨len,walk,term⟩ := slot_route s h
  have a := record_in_pool (tags M) (fun _ h=>mem_tags.mpr h) _ (marked_typed h.1)
  have i := P455SourceFamilies.valid_slot _ term
  have ilt : s.terminalIndex <12 := by unfold slotStart at i; omega
  have pp := Problem455Finite.covered _ _ _ len (walk_steps M _ walk)
  simp only [slots,List.mem_flatMap,List.mem_map]
  exact ⟨_,a,_,bools.mem _,_,bools.mem _,_,pp,_,List.mem_range.mpr ilt,_,defect_mem _ term,rfl⟩
def directions : Cover Dir := ⟨[.right,.left,.down,.up],fun d=>by cases d <;> simp⟩
def functionalities (w : List Nat) (ts : List Tag) : List FunctionalityCertificate :=
  let nodes:=pool w ts
  nodes.flatMap fun a=>bools.list.flatMap fun bit=>nodes.flatMap fun b=>nodes.flatMap fun c=>
    directions.list.flatMap fun d=>bools.list.map fun role=>⟨a,bit,b,c,d,role⟩
theorem func_mem {r mark w} (M : MachineTable n) (f : FunctionalityCertificate)
    (ok : Holds r (allowed M) mark w (f.query (system n))) : f∈functionalities w (tags M) := by
  obtain ⟨a,b,c⟩ := bounded_functionality (tags M) (fun _ h=>mem_tags.mpr h) _ ok
  simp only [functionalities,List.mem_flatMap,List.mem_map]
  exact ⟨_,a,_,bools.mem _,_,b,_,c,_,directions.mem _,_,bools.mem _,rfl⟩
def guards (w : List Nat) (ts : List Tag) : List Guard :=
  (slots w ts).map .slot ++ (functionalities w ts).map .func
instance pairD (a b : Nat) : DecidableRel (P455SlotProduct.pairMark a b) := by
  intro x y; unfold P455SlotProduct.pairMark; infer_instance
def guardOK {r} (hr : 0<r) (M : MachineTable n) (w : List Nat) (kind : Bool) (a b : Nat) :
    Decidable (∃ g : Guard, g.isFunc=kind ∧ g.anchor.owner=a ∧ g.anchor.mate=b ∧
      Holds r (allowed M) (P455SlotProduct.pairMark a b) w (g.query r (system n))) := by
  refine @search _ (guards w (tags M)) _ ?_ ?_
  · intro g
    letI := holdsD hr (allowed M) (P455SlotProduct.pairMark a b) w (g.query r (system n))
      (by cases g with | slot s => exact statSlot r s | func f => exact statFunc n f)
    infer_instance
  · intro g h
    cases g with
    | slot s => exact List.mem_append_left _ (List.mem_map_of_mem (slot_mem M s h.2.2.2))
    | func f => exact List.mem_append_right _ (List.mem_map_of_mem (func_mem M f h.2.2.2))

def sigmaCover (s : Cover α) (b : α→Type) (t : (i : α)→Cover (b i)) : Cover (Sigma b) :=
  ⟨s.list.flatMap (fun i => (t i).list.map (Sigma.mk i)),fun ⟨i,v⟩ =>
    List.mem_flatMap.mpr ⟨i,s.mem _,List.mem_map_of_mem ((t i).mem v)⟩⟩
abbrev GuardKey (r : Nat) := (k : Bool) × (Fin (words r k).length × Fin (width k) × Fin (width k))
def guard {r} (hr : 0<r) (M : MachineTable n) : Cover (Index r (allowed M) (system n)) :=
  let p (key : GuardKey r) := let w:=(words r key.1).get key.2.1
    P455Closure.Cap r w ∧ ∃g : Guard, g.isFunc=key.1 ∧ g.anchor.owner=key.2.2.1.val ∧ g.anchor.mate=key.2.2.2.val ∧
      Holds r (allowed M) (P455SlotProduct.pairMark key.2.2.1 key.2.2.2) w (g.query r (system n))
  letI : DecidablePred p := fun key => by
    let w:=(words r key.1).get key.2.1
    letI := capD r w; letI := guardOK hr M w key.1 key.2.2.1 key.2.2.2
    unfold p; dsimp only; infer_instance
  let keys : Cover (GuardKey r) := sigmaCover bools _ (fun k => pairCover (fins _) (pairCover (fins _) (fins (width k))))
  (coverSub keys p).map (fun c=>⟨c.val.1,c.val.2.1,c.val.2.2.1,c.val.2.2.2,c.property.1,c.property.2⟩)
    (fun ⟨k,i,a,b,cp,ok⟩=>⟨⟨⟨k,i,a,b⟩,cp,ok⟩,rfl⟩)
end P455Enum

end

/- Begin Problem455FiniteBasis (from finite-semigroup-identity-bases). -/
section

/- Conversion from bounded equational rank to a finite ordinary semigroup
   basis. Rule terms and every substitution term are nonempty. -/
namespace P455FiniteBasis
open P455FirstRewrite P455FiniteModel
abbrev W := List Nat
def Limited (k : Nat) (w : W) := ∀ x∈w, x<k
def Basis {S : Type} (M : Model S) (rules : List (W × W)) :=
  (∀ u v, (u,v)∈rules → u≠[] ∧ v≠[] ∧ M.Valid u v) ∧
  ∀ u v, u≠[] → v≠[] → M.Valid u v → Derives (fun u v => (u,v)∈rules) u v

theorem agree {S : Type} (M : Model S) (w : W) (f g : Nat → S)
    (h : ∀ x∈w, f x=g x) : M.eval f w=M.eval g w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [Model.eval,h a List.mem_cons_self,ih (fun x m => h x (List.mem_cons_of_mem a m))]

def table {S : Type} (M : Model S) (k : Nat) (w : W) (v : Fin k → S) :=
  M.eval (fun x => if h : x<k then v ⟨x,h⟩ else M.unit) w

theorem table_valid {S : Type} (M : Model S) {k u v}
    (lu : Limited k u) (lv : Limited k v) (eq : table M k u = table M k v) : M.Valid u v := by
  intro f
  let g (i : Fin k) := f i.val
  have read (w : W) (l : Limited k w) : table M k w g=M.eval f w :=
    agree _ _ _ _ (fun x m => by simp [l x m,g])
  exact (read u lu).symm.trans ((congrFun eq g).trans (read v lv))

theorem representatives {S : Type} (M : Model S) (finite : Covered S) (k : Nat) :
    ∃ xs : List W, (∀ z∈xs, z≠[] ∧ Limited k z) ∧
      ∀ w, w≠[] → Limited k w → ∃ z∈xs, M.Valid w z := by
  classical
  have vals : Covered (Fin k → S) := pi (fin k) (fun _ => finite) (fun _ => M.unit)
  obtain ⟨ts,cover⟩ := pi vals (fun _ => finite) (fun _ => M.unit)
  let realized (t : (Fin k → S) → S) := ∃ w : W, w≠[] ∧ Limited k w ∧ table M k w=t
  let pick (t : (Fin k → S) → S) := if h : realized t then [Classical.choose h] else []
  refine ⟨ts.flatMap pick,?_,?_⟩
  · intro z m
    obtain ⟨t,_,hit⟩ := List.mem_flatMap.mp m
    by_cases h : realized t
    · obtain rfl : z=Classical.choose h := by simpa [pick,h] using hit
      exact ⟨(Classical.choose_spec h).1,(Classical.choose_spec h).2.1⟩
    · simp [pick,h] at hit
  · intro w ne lim
    let t := table M k w
    have h : realized t := ⟨w,ne,lim,rfl⟩
    obtain ⟨_,lz,ez⟩ := Classical.choose_spec h
    exact ⟨Classical.choose h,List.mem_flatMap.mpr ⟨t,cover t,by simp [pick,h]⟩,
      table_valid M lim lz ez.symm⟩

theorem use_rule {rules : List (W×W)} {u v : W} (m : (u,v)∈rules) (a : u≠[]) (b : v≠[]) :
    Step (fun p q => (p,q)∈rules) u v :=
  ⟨u,v,[],[],fun i => [i],.inl m,a,b,by simp,by simp,by simp⟩

/-- A single finite list proves every valid identity on the first k names. -/
theorem finite_fragment {S : Type} (M : Model S) (finite : Covered S) (k : Nat) :
    ∃ rules : List (W×W), (∀ u v, (u,v)∈rules → u≠[] ∧ v≠[] ∧ M.Valid u v) ∧
      ∀ u v, u≠[] → v≠[] → Limited k u → Limited k v → M.Valid u v →
        Derives (fun a b => (a,b)∈rules) u v := by
  classical
  obtain ⟨reps,formed,rep⟩ := representatives M finite k
  let left := (List.range k).flatMap (fun x => ([]::reps).map (List.cons x))
  let raw := left.flatMap (fun w => reps.map (fun z => (w,z)))
  let rules := raw.filter (fun p => decide (p.1≠[] ∧ p.2≠[] ∧ M.Valid p.1 p.2))
  have ready (x : Nat) (lt : x<k) (q z : W) (part : q∈[]::reps) (inR : z∈reps)
      (idn : M.Valid (x::q) z) : Step (fun a b => (a,b)∈rules) (x::q) z := by
    have ne := (formed _ inR).1
    apply use_rule _ (by simp) ne
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨x::q,?_,List.mem_map.mpr ⟨z,inR,rfl⟩⟩,?_⟩
    · exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr lt,List.mem_map_of_mem part⟩
    · simpa using And.intro ne idn
  have norm (w : W) (ne : w≠[]) (lim : Limited k w) : ∀ z∈reps, M.Valid w z →
      Derives (fun a b => (a,b)∈rules) w z := by
    induction w with
    | nil => contradiction
    | cons x xs ih =>
      intro z inR idn
      have lt := lim _ List.mem_cons_self
      by_cases empty : xs=[]
      · subst xs; exact .snoc (.refl _) (ready _ lt [] z List.mem_cons_self inR idn)
      have tail : Limited k xs := fun j m => lim j (List.mem_cons_of_mem x m)
      obtain ⟨q,m,valid⟩ := rep xs empty tail
      have chain := P455Prefix.context_derives [x] [] (ih empty tail q m valid)
      have last : M.Valid (x::q) z := fun f =>
        (congrArg (M.op (f x)) (valid f).symm).trans (idn f)
      exact .snoc (by simpa using chain) (ready _ lt q z (List.mem_cons_of_mem _ m) inR last)
  refine ⟨rules,fun u v m => (of_decide_eq_true (List.mem_filter.mp m).2),?_⟩
  intro u v un vn lu lv idn
  obtain ⟨z,zr,correct⟩ := rep u un lu
  have U := norm u un lu z zr correct
  have V := norm v vn lv z zr (fun f => (idn f).symm.trans (correct f))
  exact U.trans (V.symm (fun step => P455ReductionBoundary.sym_step step))

theorem map_eval {S : Type} (M : Model S) (d : Nat → Nat) (w : W) (f : Nat → S) :
    M.eval f (w.map d) = M.eval (fun a => f (d a)) w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [Model.eval,ih]

theorem finite_rank {S : Type} (M : Model S) (finite : Covered S) (k : Nat) :
    ∃ rules : List (W×W), (∀ u v, (u,v)∈rules → u≠[] ∧ v≠[] ∧ M.Valid u v) ∧
      ∀ u v, u≠[] → v≠[] → rank u v≤k → M.Valid u v →
        Derives (fun a b => (a,b)∈rules) u v := by
  obtain ⟨rules,ok,proof⟩ := finite_fragment M finite k
  refine ⟨rules,ok,?_⟩
  intro u v un vn rk idn
  let keep := names (u++v)
  have ku : ∀ x∈u, x∈keep := fun x h => by simp [keep,h]
  have kv : ∀ x∈v, x∈keep := fun x h => by simp [keep,h]
  have lim (w : W) (sur : ∀ x∈w,x∈keep) : Limited k (w.map keep.idxOf) := by
    intro z mz; obtain ⟨x,m,rfl⟩ := List.mem_map.mp mz
    exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (sur x m)) rk
  have small := proof (u.map keep.idxOf) (v.map keep.idxOf) (by simpa using un) (by simpa using vn)
    (lim u ku) (lim v kv) (fun f => (map_eval M _ _ _).trans ((idn _).trans (map_eval M _ _ _).symm))
  let sub (i : Nat) := [P455DefectRename.decode keep i]
  have restored := P455Prefix.substitute_deduction sub (by simp [sub]) small
  have flat (w : W) : w.flatMap sub = w.map (P455DefectRename.decode keep) := by
    induction w with
    | nil => rfl
    | cons x w ih => simp [List.flatMap_cons,sub] at *; exact ih
  simpa only [flat,P455DefectRename.decode_map ku,P455DefectRename.decode_map kv] using restored

/-- A uniform bound on rank in ordinary semigroup deductions yields a
    finite basis; its converse is valid for every model. -/
theorem finite_of_uniform {S : Type} (M : Model S) (finite : Covered S) (k : Nat)
    (uniform : ∀ u v, u≠[] → v≠[] → M.Valid u v →
      Derives (fun a b => M.Valid a b ∧ rank a b≤k) u v) : ∃ rules, Basis M rules := by
  obtain ⟨rules,ok,all⟩ := finite_rank M finite k
  refine ⟨rules,ok,?_⟩
  intro u v un vn idn
  have path := uniform u v un vn idn
  induction path with
  | refl => exact .refl _
  | @snoc v w prev step ih =>
    obtain ⟨a,b,l,t,h,rule,an,bn,non,rfl,rfl⟩ := step
    have rule' : M.Valid a b ∧ rank a b≤k := by
      rcases rule with fw|rev
      · exact fw
      · exact ⟨fun f => (rev.1 f).symm,(rank_swap b a).symm ▸ rev.2⟩
    have localProof := all a b an bn rule'.2 rule'.1
    have localStep := P455Prefix.context_derives l t (P455Prefix.substitute_deduction h non localProof)
    have prior := M.derives_sound (fun a b (r : M.Valid a b ∧ rank a b≤k) => r.1) prev
    have startN : l++a.flatMap h++t≠[] := by
      intro e
      have flat : a.flatMap h=[] := by simpa using (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).1).2
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ an
      exact non x ((List.flatMap_eq_nil_iff.mp flat) x hx)
    exact (ih startN prior).trans localStep

end P455FiniteBasis

end

/- Begin Problem455PrefixTriple (from finite-semigroup-identity-bases). -/
section



namespace P455Prefix
open P455FirstRewrite P455Quotient P455Witness P455BlockSeparators
open Problem455.Slots
open Problem455Swap (Link)
open P455DefectProjection (select_count select_cap)

theorem next_after_link {r a b : Nat} {w t : Word} (cap : Cap r w)
    (link : Link r w a b) (m : t ∈ rows a w) : t.tail.head? = some b := by
  rw [link_rows cap link] at m
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp m
  exact row_head mem

theorem link_project {r a b : Nat} {w : Word} (cap : Cap r w) (link : Link r w a b)
    (keep : Word) (ha : a ∈ keep) (hb : b ∈ keep) : Link r (select keep w) a b := by
  have ct := (link_counts cap link).1
  apply (all_next a b ?_).trans ((select_count keep w a ha).trans ct)
  intro t m
  rw [project_rows keep ha] at m
  obtain ⟨s,hm,et⟩ := List.mem_map.mp m
  rw [← et]
  have one := row_head hm
  have two := next_after_link cap link hm
  cases s with
  | nil => simp at one
  | cons x s =>
    obtain rfl : x = a := Option.some.inj one
    cases s with
    | nil => simp at two
    | cons y s =>
      obtain rfl : y = b := Option.some.inj two
      simp [select,ha,hb]

/-- A literal successor condition can be reconstructed from every triple
    projection by retaining the actual next name, even when it is an outsider. -/
theorem link_of_triples {r a b : Nat} {w : Word} (cap : Cap r w) (ca : w.count a = r)
    (triples : ∀ z, Link r (select [a,b,z] w) a b) : Link r w a b := by
  apply (all_next a b ?_).trans ca
  intro t m
  have first := row_head m
  have each (z : Nat) : (select [a,b,z] t).tail.head? = some b := by
    apply next_after_link (select_cap _ cap) (triples z)
    rw [project_rows _ (by simp : a ∈ [a,b,z])]
    exact List.mem_map.mpr ⟨t,m,rfl⟩
  cases t with
  | nil => simp at first
  | cons x t =>
    have eq : x = a := Option.some.inj first
    subst x
    cases t with
    | nil => simpa [select] using each a
    | cons z s => simpa [select] using each z

theorem one_witness {r a b : Nat} {u v : Word} (cu : Cap r u) (cv : Cap r v)
    (counts : u.count a = v.count a) (left : Link r u a b) (right : ¬ Link r v a b) :
    ∃ z, Link r (select [a,b,z] u) a b ∧ ¬ Link r (select [a,b,z] v) a b := by
  classical
  have miss : ∃ z, ¬ Link r (select [a,b,z] v) a b := by
    apply Classical.byContradiction; intro fail
    exact right (link_of_triples cv (counts.symm.trans (link_counts cu left).1)
      (fun z => Classical.byContradiction (fun bad => fail ⟨z,bad⟩)))
  obtain ⟨z,m⟩ := miss
  exact ⟨z,link_project cu left _ (by simp) (by simp),m⟩

/-- Any obstruction returned by contraction is already seen in opposite
    projections to at most three input names. The order and direction of
    the repeated bigram are the same in these comparisons. -/
theorem asymmetric_triple {r allow ts} {u v : Word} (cu : Cap r u) (cv : Cap r v)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) (asym : Asymmetric r u v) :
    ∃ a b z, (Link r (select [a,b,z] u) a b ∧ ¬ Link r (select [a,b,z] v) a b) ∨
      (Link r (select [a,b,z] v) a b ∧ ¬ Link r (select [a,b,z] u) a b) := by
  have rule := P455FirstTesters.tester_rule (P455FirstTesters.valid_left _ _ valid)
  have c (a) : u.count a = v.count a := by
    have := rule.unary a; have := cu a; have := cv a; omega
  obtain ⟨a,b,e⟩ := asym
  rcases e with ⟨l,j⟩|⟨l,j⟩
  · obtain ⟨z,h⟩ := one_witness cu cv (c a) l j; exact ⟨a,b,z,.inl h⟩
  · obtain ⟨z,h⟩ := one_witness cv cu (c a).symm l j; exact ⟨a,b,z,.inr h⟩

end P455Prefix

end

/- Begin Problem455ChangedEvents (from finite-semigroup-identity-bases). -/
section

/- From a genuine capped identity to the order of its indexed positions.
   Only matching of the changed *names* is needed by the final lemma. -/
namespace P455ChangedEvents
open P455Witness P455Paths P455Alignment P455ContactReflection Problem455.Slots
abbrev W := List Nat

theorem stamped_perm {u v : W} (p : u.Perm v) (n : Nat → Nat) : (stamp n u).Perm (stamp n v) := by
  induction p generalizing n with
  | nil => exact .nil
  | cons a _ ih => exact .cons _ (ih _)
  | trans _ _ ih jh => exact (ih n).trans (jh n)
  | swap a b t =>
    by_cases eq : a=b
    · subst b; exact .refl _
    have oa : advance n [b] a=n a := by simp [advance,eq,Ne.symm eq]
    have ob : advance n [a] b=n b := by simp [advance,eq,Ne.symm eq]
    have tail : advance (advance n [a]) [b]=advance (advance n [b]) [a] := by
      funext z; simp only [advance]; omega
    simp only [stamp,oa,ob,tail]
    exact .swap _ _ _

theorem earlier_idx {α : Type} [DecidableEq α] (x y : α) (w : List α) (nd : w.Nodup)
    (pat : [x,y].Sublist w) : w.idxOf x < w.idxOf y := by
  induction w with
  | nil => cases pat
  | cons b w ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    cases pat with
    | cons _ h =>
      have bx : b≠x := fun e => fresh (e ▸ h.subset (by simp))
      have by' : b≠y := fun e => fresh (e ▸ h.subset (by simp))
      simpa only [List.idxOf_cons,cond_eq_if,beq_iff_eq,if_neg bx,if_neg by',
        if_neg (Ne.symm bx),if_neg (Ne.symm by'),Nat.add_lt_add_iff_right] using ih rest h
    | cons_cons _ h =>
      have xy : x≠y := fun e => fresh (e ▸ h.subset List.mem_cons_self)
      simp [List.idxOf_cons,cond_eq_if,beq_iff_eq,xy,Ne.symm xy]

theorem impossible {w : W} {x y : Event} (h : sees w [x,y]) (g : sees w [y,x]) : False :=
  Nat.lt_asymm (earlier_idx _ _ _ (stamp_unique _ _) h) (earlier_idx _ _ _ (stamp_unique _ _) g)

theorem count_tag {a b z : Nat} (ne : a≠b) (which : z=a ∨ z=b) (tag : Tag) :
    (tag.flatMap (pair a b)).count z=tag.length := by
  induction tag with
  | nil => simp
  | cons bit t ih =>
    cases bit <;> rcases which with rfl|rfl <;>
      simp [pair,List.flatMap_cons,List.count_cons,ih,ne,Ne.symm ne,Nat.add_comm]

theorem prefix_count {a b z : Nat} (ne : a≠b) (which : z=a ∨ z=b) (tag : Tag) :
    (profilePrefix a b tag).count z=14+tag.length := by
  have tt := count_tag ne which tag
  rcases which with rfl|rfl <;>
    simp [profilePrefix,List.replicate_succ,List.count_cons,ne,Ne.symm ne,tt] <;> omega

def profileMove {a b : Nat} (ne : a≠b) (tag : Tag) : Move (14+tag.length) where
  pre := profilePrefix a b tag
  p := [a]
  q := [b]
  post := [a,b]
  dp := by simp
  dq := by simp
  disjoint := by simpa using ne
  indexP := by intro z hz; exact prefix_count ne (.inl (List.mem_singleton.mp hz)) tag
  indexQ := by intro z hz; exact prefix_count ne (.inr (List.mem_singleton.mp hz)) tag

theorem same_if_missing {a b : Nat} (ne : a≠b) (tag : Tag) (bit : Bool) (pat : List Event)
    (missing : (a,14+tag.length) ∉ pat ∨ (b,14+tag.length) ∉ pat) :
    sees (profile a b tag bit) pat ↔ sees (profile a b tag (!bit)) pat := by
  let m := profileMove ne tag
  have flat : sees (before m) pat ↔ sees (after m) pat :=
    sees_invariant m pat (by simpa [m,profileMove] using missing)
  cases bit
  · exact flat
  · exact flat.symm

theorem one_name {u : W} (a : Nat) : select [a,a] u=List.replicate (u.count a) a := by
  induction u with
  | nil => rfl
  | cons b t ih =>
    by_cases e : a=b
    · subst b; simpa [select,List.count_cons,List.replicate_succ] using congrArg (List.cons a) ih
    · simpa [select,List.count_cons,e,Ne.symm e,beq_iff_eq] using ih

def ChangedPair (u v : W) (x y : Nat) := select [x,y] u ≠ select [x,y] v

/-- Every inverted comparison in arbitrary capped endpoints is precisely a
    comparison of the two mutable indexed copies in a changed binary profile. -/
theorem inverted_indices {r allow ts u v} (cap : P455Closure.Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) (x y : Event)
    (cross : Inverted (events u) (events v) x y) :
    x.1 ≠ y.1 ∧ ChangedPair u v x.1 y.1 ∧ x.2=r-2 ∧ y.2=r-2 := by
  let ks := [x.1,y.1]
  have obs := sees_select ks u [x,y] (by simp [ks]) cross.1
  have rev := sees_select ks v [y,x] (by simp [ks]) cross.2
  have diff : select ks u ≠ select ks v := by
    intro eq; exact impossible (eq ▸ obs) rev
  have names : x.1≠y.1 := by
    intro eq
    have e : select [x.1,y.1] u = select [x.1,y.1] v := by
      rw [← eq,one_name,one_name,P455CellClassBinary.exact_counts cap valid]
    exact diff e
  obtain ⟨a,b,tag,bit,roles,len,_,U,V⟩ := P455CellClassBinary.changed cap valid names diff
  have ab : a≠b := by rcases roles with ⟨h,j⟩|⟨h,j⟩ <;> rw [h,j] <;> first | exact names | exact Ne.symm names
  change sees (select [x.1,y.1] u) [x,y] at obs
  change sees (select [x.1,y.1] v) [y,x] at rev
  rw [U] at obs; rw [V] at rev
  have necessary : (a,14+tag.length) ∈ [x,y] ∧ (b,14+tag.length) ∈ [x,y] := by
    constructor <;> apply Classical.byContradiction <;> intro missing
    · exact impossible ((same_if_missing ab tag bit _ (.inl missing)).mp obs) rev
    · exact impossible ((same_if_missing ab tag bit _ (.inr missing)).mp obs) rev
  obtain ⟨ax,bx⟩ := necessary
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ax bx
  refine ⟨names,diff,?_⟩
  rcases ax with e|e <;> rcases bx with f|f
  · exact False.elim (ab (congrArg Prod.fst (e.trans f.symm)))
  · rw [← e,← f]; simp only; omega
  · rw [← f,← e]; simp only; omega
  · exact False.elim (ab (congrArg Prod.fst (e.trans f.symm)))

def Mates (u v : W) (r : Nat) (x y : Event) := ChangedPair u v x.1 y.1 ∧ x.2=r-2 ∧ y.2=r-2

theorem blocks_of_matching {r allow ts u v} (cap : P455Closure.Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v)
    (matching : ∀ a b c, ChangedPair u v a b → ChangedPair u v a c → b=c) :
    Blocks (Mates u v r) (events u) (events v) := by
  have cnt := P455CellClassBinary.exact_counts cap valid
  refine align (Mates u v r) ?_ ?_ (events u) (events v) (stamp_unique _ _) (stamped_perm (List.perm_iff_count.mpr cnt) _) ?_
  · intro x y h
    refine ⟨?_,h.2.2,h.2.1⟩
    unfold ChangedPair at *
    simpa only [ChangedPair,select_pair_symm x.1 y.1] using h.1
  · intro x y z h k
    exact Prod.ext (matching _ _ _ h.1 k.1) (h.2.2.trans k.2.2.symm)
  · intro x y i; exact (inverted_indices cap valid x y i).2

end P455ChangedEvents

end

/- Begin Problem455CellClassFrames (from finite-semigroup-identity-bases). -/
section

/- Fixed phase tokens may occur amid unrestricted fillers. This reconstructs
   literal singleton frames and simultaneous paths to arbitrary bit assignments. -/
namespace P455CellClassFrames
open P455FirstRewrite P455RectangleRank P455Closure P455ConstantLayout P455CrossedSupport
open P455Witness P455Uncrossed P455SlotSaturation Problem455.Slots
abbrev W := List Nat

def token (x y : Nat) (b : Bool) := if b then y else x
def phase (x y : Nat) (tag : Tag) := (fixedPhases tag).map (token x y)

theorem extract_head {x : Nat} {xs w : W} (trace : (x::xs).Sublist w) :
    ∃ L K : W, w = L ++ x::K ∧ xs.Sublist K := by
  obtain ⟨a,b,rfl,inA,sub⟩ := List.cons_sublist_iff.mp trace
  obtain ⟨p,q,rfl⟩ := List.append_of_mem inA
  exact ⟨p,q++b,by simp [List.append_assoc],sub.trans (List.sublist_append_right q b)⟩

theorem flat_eq {α β : Type} {xs : List α} {f g : α → List β}
    (eq : ∀ a ∈ xs, f a = g a) : xs.flatMap f = xs.flatMap g :=
  congrArg List.flatten (List.map_congr_left eq)

def spelling (x y : Nat) (es : List (W × Bool)) : W := es.flatMap (fun e => e.1 ++ [token x y e.2])

theorem interstices (x y : Nat) (bits : List Bool) (w : W)
    (trace : (bits.map (token x y)).Sublist w) :
    ∃ es K, es.map Prod.snd = bits ∧ w = spelling x y es ++ K := by
  induction bits generalizing w with
  | nil => exact ⟨[],w,rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨l,d,rfl,sub⟩ := extract_head trace
    obtain ⟨es,k,order,rfl⟩ := ih d sub
    exact ⟨(l,b)::es,k,by simp [order],by simp [spelling,List.flatMap_cons,List.append_assoc]⟩

def displayed (l : W) (x y : Nat) (m z : W) (c : Bool) :=
  l ++ P455Structural.early x y ++ m ++ Problem455.Slots.pair x y c ++ z




theorem typed_from_phases {r allow} {x y : Nat} (ne : x ≠ y) (tag : Tag) (tl : tag.length+16=r)
    (allowed : allow tag) (l m z : W) (middle : (phase x y tag).Sublist m)
    (finalPair : [x,y].Sublist z) (cap : Cap r (displayed l x y m z false)) :
    ∃ (f : Frame Nat) (k : W), f.tag=tag ∧ f.p=[x] ∧ f.q=[y] ∧ f.Valid r allow noMark ∧
      ∀ c, displayed l x y m z c = side f l k c := by
  obtain ⟨es,rest,order,midEq⟩ := interstices x y (fixedPhases tag) m middle
  obtain ⟨p,s,hz,sub⟩ := extract_head finalPair
  obtain ⟨q,k,last,_⟩ := extract_head sub
  let f : Frame Nat := ⟨x,[],[],y,tag,es,rest,p,q⟩
  have md : f.mid = spelling x y es := by
    unfold Frame.mid spelling
    apply flat_eq
    intro e _
    cases b : e.2 <;> simp [f,Frame.p,Frame.q,token,b]
  have each (c : Bool) : displayed l x y m z c = side f l k c := by
    cases c <;> simp [displayed,side,Frame.core,md,midEq,hz,last,f,Frame.early,Frame.p,Frame.q,
      Frame.pair,P455Structural.early,Problem455.Slots.pair,List.append_assoc]
  refine ⟨f,k,rfl,rfl,rfl,?_,each⟩
  apply f.valid_of_capped_shape (by change r=16+tag.length; omega) allowed order
      (by simp [f,Frame.p]) (by simp [f,Frame.q])
      (by simp [f,Frame.p,Frame.q,ne]) (by simp [noMark]) false l k
  change Cap r (side f l k false)
  rw [← each]; exact cap

theorem from_phases {r allow} {x y : Nat} (ne : x ≠ y) (tag : Tag) (tl : tag.length+16=r)
    (allowed : allow tag) (l m z : W) (middle : (phase x y tag).Sublist m)
    (finalPair : [x,y].Sublist z) (cap : Cap r (displayed l x y m z false)) :
    ∃ (f : Frame Nat) (k : W), f.p=[x] ∧ f.q=[y] ∧ f.Valid r allow noMark ∧
      ∀ c, displayed l x y m z c = side f l k c := by
  obtain ⟨f,k,_,rest⟩ := typed_from_phases ne tag tl allowed l m z middle finalPair cap
  exact ⟨f,k,rest⟩

def revise (bits : Nat → Bool) (i : Nat) (c : Bool) (j : Nat) := if j=i then c else bits j

theorem count_word (t : Nat) (middle tail : W) (bits : Nat → Bool) (x : Nat) :
    (word t middle tail bits).count x = (word t middle tail (constant false)).count x := by
  have one (i : Nat) : (mutableCell bits i).count x = (mutableCell (constant false) i).count x := by
    cases b : bits i <;> simp [mutableCell,constant,b,List.count_cons,Nat.add_comm]
  have ls (a : List Nat) : (a.flatMap (mutableCell bits)).count x =
      (a.flatMap (mutableCell (constant false))).count x := by
    induction a with
    | nil => rfl
    | cons z zs ih => simp only [List.flatMap_cons,List.count_append,ih,one]
  simp only [word,List.count_append,ls]

theorem cap_word {r t : Nat} {middle tail : W}
    (zeroCap : Cap r (word t middle tail (constant false))) (bits : Nat → Bool) :
    Cap r (word t middle tail bits) := fun x => count_word t middle tail bits x ▸ zeroCap x

theorem same_word {t : Nat} (m z : W) {s b : Nat → Bool} (agree : ∀ i<t,s i=b i) :
    word t m z s = word t m z b := by
  have eq : (List.range t).flatMap (mutableCell s) = (List.range t).flatMap (mutableCell b) := by
    apply flat_eq; intro i hi; simp [mutableCell,agree i (List.mem_range.mp hi)]
  simp only [word,eq]

def Used (t : Nat) (x y : Nat) := ∃ i<t, x=owner i ∧ y=mate i

/-- Raw rectangle data used here: each cell's prescribed fixed-phase
    tokens occur in the middle, and its two final symbols occur in order
    in the tail. No hypothesis on a mixed-word identity or rewrite. -/
structure Phases (r : Nat) (allow : Tag → Prop) (t : Nat) (m z : W) where
  tag : Nat → Tag
  length : ∀ i<t, (tag i).length+16=r
  allowed : ∀ i<t, allow (tag i)
  tokens : ∀ i<t, (phase (owner i) (mate i) (tag i)).Sublist m
  finalPair : ∀ i<t, [owner i,mate i].Sublist z
  capped : Cap r (word t m z (constant false))

theorem typed_frame {r allow t m z} (p : Phases r allow t m z) (bits : Nat → Bool) {i} (ix : i<t) :
    ∃ (f : Frame Nat) (l k : W), f.tag=p.tag i ∧ f.p=[owner i] ∧ f.q=[mate i] ∧ f.Valid r allow noMark ∧
      ∀ c, word t m z (revise bits i c) = side f l k c := by
  let lo := List.range i
  let hi := (List.range (t-(i+1))).map (fun v => i+1+v)
  have rr : List.range t = (lo ++ [i]) ++ hi := by
    conv => lhs; arg 1; rw [show t=(i+1)+(t-(i+1)) by omega]
    rw [List.range_add,List.range_succ]
  have lower : i ∉ lo := by simp [lo]
  have higher : i ∉ hi := by
    intro h; obtain ⟨v,_,eq⟩ := List.mem_map.mp h; omega
  let L := lo.flatMap privateCell
  let M := hi.flatMap privateCell ++ m ++ lo.flatMap (mutableCell bits)
  let Z := hi.flatMap (mutableCell bits) ++ z
  have fix (s : List Nat) (away : i ∉ s) (c : Bool) :
      s.flatMap (mutableCell (revise bits i c)) = s.flatMap (mutableCell bits) := by
    apply flat_eq; intro j hj
    have d : j ≠ i := fun e => away (e ▸ hj)
    simp [mutableCell,revise,d]
  have e (c : Bool) : word t m z (revise bits i c) = displayed L (owner i) (mate i) M Z c := by
    simp only [word,rr,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      fix lo lower,fix hi higher]
    cases c <;> simp [displayed,privateCell,P455Structural.early,L,M,Z,mutableCell,revise,pair,List.append_assoc]
  have mid := (p.tokens i ix).trans ((List.sublist_append_right (hi.flatMap privateCell) m).trans
    (List.sublist_append_left _ (lo.flatMap (mutableCell bits))))
  have fin : [owner i,mate i].Sublist Z := (p.finalPair i ix).trans (List.sublist_append_right _ z)
  have cp := cap_word p.capped (revise bits i false)
  obtain ⟨f,k,tag,hp,hq,valid,both⟩ := typed_from_phases (by simp [owner,mate]) (p.tag i) (p.length i ix)
    (p.allowed i ix) L M Z mid fin (e false ▸ cp)
  exact ⟨f,L,k,tag,hp,hq,valid,fun c => (e c).trans (both c)⟩

theorem frameAt {r allow t m z} (p : Phases r allow t m z) (bits : Nat → Bool) {i} (ix : i<t) :
    ∃ (f : Frame Nat) (l k : W), f.p=[owner i] ∧ f.q=[mate i] ∧ f.Valid r allow noMark ∧
      ∀ c, word t m z (revise bits i c) = side f l k c := by
  obtain ⟨f,l,k,_,rest⟩ := typed_frame p bits ix
  exact ⟨f,l,k,rest⟩

theorem typed_cell {r allow t m z} (p : Phases r allow t m z) (bits : Nat → Bool) {i} (ix : i<t)
    (mark : Marking) : Holds r allow mark (word t m z bits) (typedNode ⟨owner i,mate i,p.tag i⟩) := by
  obtain ⟨f,l,k,tag,hp,hq,valid,both⟩ := typed_frame p bits ix
  have eq : word t m z bits = side f l k (bits i) := (same_word m z
    (fun j _ => show bits j = revise bits i (bits i) j by by_cases e : j=i <;> simp [revise,e])).trans (both _)
  have cp := cap_word p.capped bits
  rw [eq] at cp ⊢
  refine ⟨by simp [owner,mate],p.length i ix,p.allowed i ix,bits i,?_⟩
  have c := f.cross_projection valid (bits i) l k cp (owner i) (mate i) (hp ▸ List.mem_cons_self) (hq ▸ List.mem_cons_self)
  rw [P455SlotProduct.profile_eq,tag] at c
  simpa [select,side] using c

theorem chain {r allow t m z} (p : Phases r allow t m z) (bits : Nat → Bool) :
    Chain r allow (Used t) (word t m z (constant false)) (word t m z bits) := by
  let active (n j : Nat) := if j<n then bits j else false
  have step (i : Nat) (ix : i<t) : Chain r allow (Used t) (word t m z (active i))
      (word t m z (active (i+1))) := by
    obtain ⟨f,l,k,hp,hq,valid,both⟩ := frameAt p (active i) ix
    have low : word t m z (active i) = side f l k false := by
      rw [← both]; apply same_word; intro j _; by_cases same : j=i <;> simp [revise,active,same]
    have high : word t m z (active (i+1)) = side f l k (bits i) := by
      rw [← both]; apply same_word; intro j _
      by_cases same : j=i
      · simp [revise,active,same]
      · have iff : j<i+1 ↔ j<i := by omega
        simp [revise,active,same,iff]
    cases b : bits i
    · rw [b] at high; rw [low,high]; exact .refl _
    · rw [b] at high
      exact .snoc (.refl _) ⟨owner i,mate i,f,false,l,k,⟨i,ix,rfl,rfl⟩,hp,hq,valid,low,high⟩
  have upto (n : Nat) (hn : n≤t) : Chain r allow (Used t) (word t m z (constant false)) (word t m z (active n)) := by
    induction n with
    | zero =>
      have idw : word t m z (constant false) = word t m z (active 0) := same_word m z (by simp [active,constant])
      rw [idw]; exact .refl _
    | succ n ih => exact (ih (by omega)).trans (step n (by omega))
  have finish : word t m z (active t) = word t m z bits := same_word m z (fun i hi => by simp [active,hi])
  exact finish ▸ upto t (Nat.le_refl t)

end P455CellClassFrames

end

/- Begin Problem455CellClassRank (from finite-semigroup-identity-bases). -/
section



namespace P455CellClassRank
open P455FirstRewrite P455RectangleRank P455Witness P455ActualGuards P455MarkedRank
open P455CellClass Problem455.Slots
abbrev W := List Nat

theorem no_incident_descent {r allow ts t middle tail bit i} (ix : i<t) (yes : bit i=true)
    (cap : P455Quotient.Cap r (word t middle tail (constant false)))
    (tailPair : select [owner i,mate i] tail = [owner i,mate i])
    (ident : (P455FullSingleton.model r allow ts).Valid (word t middle tail (constant false))
      (word t middle tail bit)) :
    ¬ EdgeViolation r allow ts (word t middle tail bit) (owner i) (mate i) := by
  have cv : P455Quotient.Cap r (word t middle tail bit) :=
    fun a => (P455CellClassBinary.exact_counts cap ident a) ▸ cap a
  have reverse : (P455FullSingleton.model r allow ts).Valid (word t middle tail bit)
    (word t middle tail (constant false)) := fun f => (ident f).symm
  exact endpoint_feasible cv (((valid_pair ..).mp ((valid_pair ..).mp reverse).2).1)
    (bit_change ix middle tail bit yes tailPair)

/-- The witnesses are local word observations at given cell labels. No
    assumption about the semantic identity classes enters the padding
    data. The model and its entire signature are fixed before k. -/
theorem no_basis {r allow ts} (hr : 0 < r)
    (padding : ∀ k : Nat, ∃ (t : Nat) (middle tail : W), k < 2*t ∧
      (∀ x ∈ middle ++ tail, x < 2*t) ∧
      (∀ i<t, select [owner i,mate i] tail = [owner i,mate i]) ∧
      Nonempty (P455ConstantLayout.Layout r allow ts (fun b => word t middle tail (constant b))) ∧
      (∀ (bit : Nat → Bool) (i : Nat), i+1<t → bit i=true → bit (i+1)=false →
        EdgeViolation r allow ts (word t middle tail bit) (owner i) (mate i)) ∧
      (∀ (bit : Nat → Bool), 0<t → bit (t-1)=true → bit 0=false →
        EdgeViolation r allow ts (word t middle tail bit) (owner (t-1)) (mate (t-1))))
    (basis : List (W × W)) (sound : ∀ u v, (u,v) ∈ basis → (P455FullSingleton.model r allow ts).Valid u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (P455FullSingleton.model r allow ts).Valid U V ∧
      ¬ Derives (fun u v => (u,v) ∈ basis) U V := by
  apply P455ConstantProduct.rectangle_no_basis hr _ basis sound
  intro k
  obtain ⟨t,m,z,big,small,tailPair,⟨layout⟩,next,wrap⟩ := padding k
  have cap : P455Quotient.Cap r (word t m z (constant false)) := by
    intro a; by_cases mem : a ∈ word t m z (constant false)
    · exact Nat.le_of_eq (layout.uniform false a mem)
    · simp [List.count_eq_zero.mpr mem]
  refine ⟨t,m,z,big,small,⟨layout⟩,(fun w idw => represent small cap tailPair idw),?_⟩
  intro bit valid
  constructor
  · intro i lt yes
    have ix : i<t := by omega
    cases hb : bit (i+1)
    · exact False.elim (no_incident_descent ix yes cap (tailPair i ix) valid (next bit i lt yes hb))
    · rfl
  · intro positive yes
    have ix : t-1<t := by omega
    cases hb : bit 0
    · exact False.elim (no_incident_descent ix yes cap (tailPair _ ix) valid (wrap bit positive yes hb))
    · rfl

end P455CellClassRank

end


end
