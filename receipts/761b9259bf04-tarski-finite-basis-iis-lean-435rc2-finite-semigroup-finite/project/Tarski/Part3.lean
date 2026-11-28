module
public import Tarski.Part2

@[expose] public section
set_option maxErrors 1000
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false
/- Begin Problem455EnumEdges (from finite-semigroup-identity-bases). -/
section
namespace P455Enum
open P455Witness P455Paths P455PaddedTiles P455CatalogueBounds P455EdgeProduct P455EdgeProjection
def certificates (w : List Nat) (ts : List Tag) : List EdgeCertificate :=
  let nodes := pool w ts
  nodes.flatMap fun a => nodes.flatMap fun b => nodes.flatMap fun right => nodes.flatMap fun left =>
    nodes.flatMap fun down => nodes.flatMap fun up => nodes.map fun diag => ⟨a,b,right,left,down,up,diag⟩
theorem bounded_mem {w ts} (e : EdgeCertificate) (all : ∀ v∈fields e,v∈pool w ts) : e∈certificates w ts := by
  simp only [certificates,List.mem_flatMap,List.mem_map]
  exact ⟨_,all e.a (by simp [fields]),_,all e.b (by simp [fields]),_,all e.right (by simp [fields]),
    _,all e.left (by simp [fields]),_,all e.down (by simp [fields]),_,all e.up (by simp [fields]),
    _,all e.diagonal (by simp [fields]),rfl⟩
instance markD (a b c d : Nat) : DecidableRel (marks a b c d) := by
  intro x y; unfold marks; infer_instance
def sameNamesD (w v : List Nat) : Decidable (∀ x : Nat,x∈w ↔ x∈v) :=
  decidable_of_iff ((∀ x∈w,x∈v) ∧ ∀ x∈v,x∈w)
    ⟨fun ⟨f,g⟩ x=>⟨f x,g x⟩,fun h=>⟨fun x=>(h x).1,fun x=>(h x).2⟩⟩
def edgeAccept {r} (hr : 0<r) (M : MachineTable n) (w : List Nat) (cp : P455Closure.Cap r w)
    (a b c d : Nat) : Decidable (∃ e : EdgeCertificate, e.a.owner=a ∧ e.a.mate=b ∧ e.b.owner=c ∧ e.b.mate=d ∧
      (∀ x : Nat, x∈w ↔ x∈names (system n) e) ∧ Holds r (allowed M) (marks a b c d) w (e.query (system n))) :=
  let p (e : EdgeCertificate) := e.a.owner=a ∧ e.a.mate=b ∧ e.b.owner=c ∧ e.b.mate=d ∧
      (∀ x : Nat, x∈w ↔ x∈names (system n) e) ∧ Holds r (allowed M) (marks a b c d) w (e.query (system n))
  letI : DecidablePred p := fun e=>by
    letI := sameNamesD w (names (system n) e)
    letI := holdsD hr (allowed M) (marks a b c d) w _ (statEdge n e)
    unfold p; infer_instance
  decidable_of_iff (∃ e∈certificates w (tags M),p e) ⟨fun ⟨e,_,h⟩=>⟨e,h⟩,by
    rintro ⟨e,h1,h2,h3,h4,ns,h⟩
    obtain ⟨k,ka,kb,eq,read,bounds⟩ := bounded_edge cp (tags M) (fun _ h=>mem_tags.mpr h) e h
    exact ⟨k,bounded_mem k bounds,by rw [ka,h1],by rw [ka,h2],by rw [kb,h3],by rw [kb,h4],
      by simpa only [eq] using ns,read⟩⟩
abbrev EdgeKey (r : Nat) := Fin (words r).length × Fin 14 × Fin 14 × Fin 14 × Fin 14
def edge {r} (hr : 0<r) (M : MachineTable n) : Cover (Index r (allowed M) (system n)) :=
  let p (key : EdgeKey r) := let w := (words r).get key.1
    let (a,b,c,d) := key.2
    P455Closure.Cap r w ∧ ∃ e : EdgeCertificate, e.a.owner=a.val ∧ e.a.mate=b.val ∧ e.b.owner=c.val ∧ e.b.mate=d.val ∧
      (∀ x : Nat, x∈w ↔ x∈names (system n) e) ∧ Holds r (allowed M) (marks a b c d) w (e.query (system n))
  letI : DecidablePred p := fun ⟨i,a,b,c,d⟩=>by
    let w:=(words r).get i
    letI := capD r w
    by_cases cp : P455Closure.Cap r w
    · letI := edgeAccept hr M w cp a b c d
      unfold p; dsimp only; infer_instance
    · exact .isFalse (fun h=>cp h.1)
  let keys : Cover (EdgeKey r) := pairCover (fins _) (pairCover (fins _) (pairCover (fins _) (pairCover (fins _) (fins _))))
  (coverSub keys p).map (fun z=>⟨z.val.1,z.val.2.1,z.val.2.2.1,z.val.2.2.2.1,z.val.2.2.2.2,z.property.1,z.property.2⟩)
    (fun ⟨i,a,b,c,d,cp,ok⟩=>⟨⟨(i,a,b,c,d),cp,ok⟩,rfl⟩)

deriving instance DecidableEq for P455GuardProduct.Index
deriving instance DecidableEq for P455EdgeProduct.Index
deriving instance DecidableEq for P455StructuralProduct.Index
deriving instance DecidableEq for P455BinaryProduct.Index

end P455Enum

end

/- Begin Problem455PrefixRecordLinks (from finite-semigroup-identity-bases). -/
section

 
namespace P455Prefix
open P455FirstRewrite P455Quotient P455Witness P455Structural Problem455.Slots
open Problem455Swap (Link)
open P455DefectProjection (select_count select_cap)

theorem select_swap (a b : Nat) (w : Word) : select [a,b] w = select [b,a] w := by
  unfold select; apply List.filter_congr; intro x _; simp [Or.comm]

def PairProfile (r : Nat) (allow : Tag → Prop) (a b : Nat) (T : Word) :=
  ∃ tag bit, tag.length+16=r ∧ allow tag ∧
    (T=profile a b tag bit ∨ T=profile b a tag bit)

theorem edge_iff {r allow a b w} (ab : a ≠ b) :
    Edge w r allow a b ↔ PairProfile r allow a b (select [a,b] w) := by
  constructor
  · rintro (⟨t,_,len,ok,bit,h⟩|⟨t,_,len,ok,bit,h⟩)
    · exact ⟨t,bit,len,ok,.inl h⟩
    · exact ⟨t,bit,len,ok,.inr ((select_swap a b w).trans h)⟩
  · rintro ⟨t,bit,len,ok,h|h⟩
    · exact .inl ⟨t,ab,len,ok,bit,h⟩
    · exact .inr ⟨t,ab.symm,len,ok,bit,(select_swap b a w).trans h⟩

theorem changed_edges {r allow ts u v a b} (cap : Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) (ab : a ≠ b)
    (diff : select [a,b] u ≠ select [a,b] v) : Edge u r allow a b ∧ Edge v r allow a b := by
  obtain ⟨x,y,t,bit,orient,len,ok,hu,hv⟩ := P455CellClassBinary.changed cap valid ab diff
  rw [edge_iff ab,edge_iff ab]
  rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨t,bit,len,ok,.inl hu⟩,⟨t,!bit,len,ok,.inl hv⟩⟩
  · exact ⟨⟨t,bit,len,ok,.inr hu⟩,⟨t,!bit,len,ok,.inr hv⟩⟩

theorem edge_persists {r allow ts u v a b} (cap : Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) (ab : a ≠ b)
    (e : Edge u r allow a b) : Edge v r allow a b := by
  by_cases same : select [a,b] u = select [a,b] v
  · rw [edge_iff ab,← same]; exact (edge_iff ab).mp e
  · exact (changed_edges cap valid ab same).2

theorem head_not_target {r a b z t} (cap : Cap r (z::t)) (l : Link r (z::t) a b) : z ≠ b := by
  intro eq; subst z
  have h := Problem455Swap.in_bound a (a+1) b (by omega) (b::t)
  rw [Problem455BlockBridge.occ_count] at h
  have c := (link_counts cap l).2
  change Problem455Swap.bigram a b (b::t) = r at l
  simp [List.count_cons] at h c; omega

theorem double_not_link {r a b c t} (cap : Cap r (c::c::t)) (one : c=a ∨ c=b) :
    ¬ Link r (c::c::t) a b := by
  intro l
  have nb := head_not_target cap l
  rcases one with e|e
  · subst c
    have n := next_after_link cap l (t := a::a::t) (by simp [P455BlockSeparators.rows])
    exact nb (Option.some.inj n)
  · exact nb e

theorem profile_not_link {r allow a b T} (cap : Cap r T)
    (p : PairProfile r allow a b T) : ¬ Link r T a b ∧ ¬ Link r T b a := by
  obtain ⟨t,bit,_,_,e|e⟩ := p <;> subst T
  · exact ⟨double_not_link cap (.inl rfl),double_not_link cap (.inr rfl)⟩
  · exact ⟨double_not_link cap (.inr rfl),double_not_link cap (.inl rfl)⟩

theorem link_fixes_binary {r allow ts a b u v} (cap : Cap r u) (ab : a ≠ b) (l : Link r u a b)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) : select [a,b] u = select [a,b] v := by
  apply Classical.byContradiction; intro bad
  have profile := (edge_iff ab).mp (changed_edges cap valid ab bad).1
  exact (profile_not_link (select_cap _ cap) profile).1 (link_project cap l _ (by simp) (by simp))

theorem not_self {r a} {u : Word} (hr : 0 < r) (cap : Cap r u) : ¬ Link r u a a := by
  intro l
  have rows := P455BlockSeparators.link_rows cap l
  have ct := P455BlockSeparators.rows_length a u
  have pos := (link_counts cap l).1
  cases e : P455BlockSeparators.rows a u with
  | nil => simp [e] at ct; omega
  | cons z s =>
    rw [e] at rows
    have len := congrArg List.length (List.cons.inj rows).1
    simp at len

theorem no_opposite {r a b} {u : Word} (hr : 0 < r) (cap : Cap r u) (l : Link r u a b) :
    ¬ Link r u b a := by
  intro back
  let rows := P455BlockSeparators.rows
  have forward := P455BlockSeparators.link_rows cap l
  have backward := P455BlockSeparators.link_rows cap back
  rw [backward,List.map_map] at forward
  have ct := P455BlockSeparators.rows_length a u
  have pos := (link_counts cap l).1
  cases e : rows a u with
  | nil => change P455BlockSeparators.rows a u = [] at e; simp [e] at ct; omega
  | cons z s =>
    change P455BlockSeparators.rows a u = z::s at e
    rw [e] at forward
    have len := congrArg List.length (List.cons.inj forward).1
    simp at len; omega

def exchange (a b z : Nat) := if z=a then b else if z=b then a else z

theorem shadow {a b z} (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
    (t : Word) (out : b ∉ t) :
    (select [a,z] (t.flatMap (openPair a b))).map (exchange a b) =
      select [b,z] (t.flatMap (openPair a b)) := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    have cb : c ≠ b := fun e => out (e ▸ List.mem_cons_self)
    have eq := ih (fun h => out (List.mem_cons_of_mem _ h))
    simp only [List.flatMap_cons,select_append,List.map_append,eq]
    by_cases ca : c=a <;> by_cases cz : c=z <;>
      simp_all [openPair,select,exchange,Ne.symm]

theorem map_prof {r allow a b T} (d : Nat → Nat) (p : PairProfile r allow a b T) :
    PairProfile r allow (d a) (d b) (T.map d) := by
  obtain ⟨t,bit,len,ok,h|h⟩ := p <;> subst T
  · exact ⟨t,bit,len,ok,.inl (P455ContactReflection.map_profile ..)⟩
  · exact ⟨t,bit,len,ok,.inr (P455ContactReflection.map_profile ..)⟩

theorem twin_edges {r allow a b z u} (cap : Cap r u) (l : Link r u a b)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z) : Edge u r allow a z ↔ Edge u r allow b z := by
  rw [edge_iff az,edge_iff bz]
  let d := exchange a b
  have swap : (select [a,z] u).map d = select [b,z] u := by
    have sh := shadow ab az bz (dropName b u) (by simp)
    rwa [recover_link cap l] at sh
  have back : (select [b,z] u).map d = select [a,z] u := by
    rw [← swap,List.map_map]
    have dd : d ∘ d = id := by
      funext c; by_cases ca : c=a <;> by_cases cb : c=b <;> simp_all [d,exchange,Function.comp_def,Ne.symm]
    simp [dd]
  constructor
  · intro p; have q := map_prof d p
    simpa [d,exchange,ab,Ne.symm az,Ne.symm bz,← swap] using q
  · intro p; have q := map_prof d p
    simpa [d,exchange,Ne.symm ab,Ne.symm az,Ne.symm bz,← back] using q

/-- A linked pair has identical binary comparisons, up to an exchange of
    its two names, against every distinct third name. -/
theorem linked_shadow {r a b z u} (cap : Cap r u) (l : Link r u a b)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z) :
    (select [b,z] u).map (exchange a b) = select [a,z] u := by
  have sh := shadow ab az bz (dropName b u) (by simp)
  rw [recover_link cap l] at sh
  rw [← sh,List.map_map]
  have ex : exchange a b ∘ exchange a b = id := by
    funext c; by_cases ca : c=a <;> by_cases cb : c=b <;> simp_all [exchange,Function.comp_def,Ne.symm]
  simp [ex]

end P455Prefix

end

/- Begin Problem455CellClassSnake (from finite-semigroup-identity-bases). -/
section



namespace P455CellClassSnake
open P455RectangleRank P455CellClassFrames P455CellClass P455Witness P455CrossedSupport
open P455Closure P455SlotSaturation P455Uncrossed P455MarkedRank P455GridRows
open P455PortReflection P455ActualGuards P455ConstantLayout Problem455.Slots
abbrev W := List Nat

theorem closedAt {r allow t m z} (p : Phases r allow t m z) (bits : Nat → Bool) {i} (ix : i<t) :
    ClosedFlip r allow (word t m z bits) (owner i) (mate i) := by
  obtain ⟨f,l,k,hp,hq,ok,both⟩ := frameAt p bits ix
  have base : word t m z bits = word t m z (revise bits i (bits i)) :=
    same_word m z (fun j _ => by by_cases same : j=i <;> simp [revise,same])
  exact ⟨f,bits i,l,k,hp,hq,ok,base.trans (both _)⟩

theorem chain_walk {r allow used u v} (cp : Cap r u) (p : Chain r allow used u v) :
    P455Quotient.Walk (P455Closure.Move r allow noMark) u v := by
  induction p with
  | refl => exact .refl _
  | snoc _ flip ih =>
    obtain ⟨x,y,f,b,l,k,_,_,_,yes,rfl,rfl⟩ := flip
    have cv : Cap r (side f l k b) := fun a =>
      (P455Quotient.count_walk (rules r allow noMark) ih a) ▸ cp a
    exact .snoc ih ⟨f,b,l,k,yes,rfl,rfl,cv⟩

def At (r : Nat) (allow : Tag → Prop) (ts : Tiles) (w : W) (i j : Nat) :=
  ∃ e : EdgeCertificate, e.a.owner=owner i ∧ e.a.mate=mate i ∧
    e.b.owner=owner j ∧ e.b.mate=mate j ∧ Arrow r allow noMark w ts e

theorem free_local (ts : Tiles) (e : EdgeCertificate) : markFree (localCert ts e)=true := by
  have hor (a b : Node) : markFree (rightward ts a b)=true := rfl
  have vert (a b : Node) : markFree (downward ts a b)=true := rfl
  cases rr : ts.right e.a.tag <;> cases ll : ts.left e.a.tag <;>
    cases dd : ts.bottom e.a.tag <;> cases uu : ts.top e.a.tag <;>
      simp [localCert,rr,ll,dd,uu,flagQ,allQ,markFree,hor,vert]

theorem free_succ (ts : Tiles) (e : EdgeCertificate) : markFree (chosenSuccessor ts e)=true := by
  cases wrap : endOfRow ts e.a && ts.bottom e.a.tag <;> simp only [chosenSuccessor,wrap,Bool.false_eq_true,if_false,if_true] <;> rfl

/-- Changing the mutable cells preserves all bit-free arrows along the
    actual path. If a given snake edge now reads 1,0, the very same raw
    finite certificate succeeds with its two designated endpoint marks. -/
theorem descent {r allow ts t m z} (p : Phases r allow t m z) (bits : Nat → Bool)
    (finalPair : ∀ i<t, select [owner i,mate i] z=[owner i,mate i])
    {i j : Nat} (ix : i<t) (jx : j<t) (yes : bits i=true) (no : bits j=false)
    (arrow : At r allow ts (word t m z (constant false)) i j) :
    EdgeViolation r allow ts (word t m z bits) (owner i) (mate i) := by
  obtain ⟨e,ao,am,bo,bm,sa,sb,localQ,next⟩ := arrow
  let mark := P455SourceTheorem.sourceMarks id (.edge e)
  let w := word t m z bits
  have walk := chain_walk p.capped (chain p bits)
  have pass (q : Query) (h : Holds r allow noMark (word t m z (constant false)) q) :
      Holds r allow noMark w q := walk.transport h (fun mv old => (query_invariant mv _).mp old)
  have message (n : Node) (k : Nat) (lt : k<t) (o : n.owner=owner k) (a : n.mate=mate k)
      (record : Holds r allow noMark (word t m z (constant false)) (typedNode n))
      (marked : mark n.owner n.mate) : Holds r allow mark w (markedNode n (bits k)) := by
    obtain ⟨ne,len,admitted,tr⟩ := pass _ record
    refine ⟨ne,len,admitted,.inl marked,?_⟩
    rw [o,a] at tr ⊢
    exact read_bit lt m z bits (finalPair k lt) n.tag tr
  have anchor := message e.a i ix ao am sa (Or.inl ⟨rfl,rfl⟩)
  have successor := message e.b j jx bo bm sb (Or.inr ⟨rfl,rfl⟩)
  rw [yes] at anchor; rw [no] at successor
  exact ⟨e,false,.inl ⟨ao,am⟩,anchor,successor,remark (free_local ..) (pass _ localQ),
    remark (free_succ ..) (pass _ next),True.intro⟩

/-- These hypotheses are raw letter, tile and witness statements. The two
    constant endpoints are assumed geometrically clean at their cell pairs. -/
structure Geometry (r : Nat) (allow : Tag → Prop) (ts : Tiles) (t : Nat) (m z : W) where
  phases : Phases r allow t m z
  names : ∀ x ∈ m ++ z, x < 2*t
  finalPair : ∀ i<t, select [owner i,mate i] z=[owner i,mate i]
  clean : ∀ b i, i<t → ¬ P455SingletonEvaluation.Violation r allow ts (word t m z (constant b)) (owner i) (mate i)
  next : ∀ i, i+1<t → At r allow ts (word t m z (constant false)) i (i+1)
  wrap : 0<t → At r allow ts (word t m z (constant false)) (t-1) 0

def layout {r allow ts t m z} (hr : 0<r) (g : Geometry r allow ts t m z) :
    P455ConstantLayout.Layout r allow ts (fun b => word t m z (constant b)) := by
  have cap (b : Bool) := cap_word g.phases.capped (constant b)
  refine ⟨Used t,chain g.phases (constant true),?_,?_,?_,?_⟩
  · intro b a ha
    have small := word_names _ g.names a ha
    have lt : a/2<t := by omega
    obtain ⟨_,co,cm,_⟩ := flip_counts (cap b) (closedAt g.phases (constant b) lt)
    have which : a=owner (a/2) ∨ a=mate (a/2) := by unfold owner mate; omega
    rcases which with eq|eq <;> first | exact eq ▸ co | exact eq ▸ cm
  · intro b; exact no_links hr (constant b) g.names (cap b)
  · rintro b _ _ ⟨i,ix,rfl,rfl⟩; exact closedAt g.phases (constant b) ix
  · rintro b _ _ ⟨i,ix,rfl,rfl⟩; exact g.clean b i ix

theorem no_basis {r allow ts} (hr : 0<r)
    (padding : ∀ k : Nat, ∃ (t : Nat) (m z : W), k<2*t ∧ Nonempty (Geometry r allow ts t m z))
    (basis : List (W × W)) (sound : ∀ u v, (u,v) ∈ basis → (P455FullSingleton.model r allow ts).Valid u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (P455FullSingleton.model r allow ts).Valid U V ∧
      ¬ P455FirstRewrite.Derives (fun u v => (u,v) ∈ basis) U V := by
  apply P455CellClassRank.no_basis hr _ basis sound
  intro k; obtain ⟨t,m,z,big,⟨g⟩⟩ := padding k
  exact ⟨t,m,z,big,g.names,g.finalPair,⟨layout hr g⟩,
    fun bit i h yes no => descent g.phases bit g.finalPair (by omega) h yes no (g.next i h),
    fun bit h yes no => descent g.phases bit g.finalPair (by omega) h yes no (g.wrap h)⟩

end P455CellClassSnake

end

/- Begin Problem455PrefixLinkInvariance (from finite-semigroup-identity-bases). -/
section



namespace P455Prefix
open P455FirstRewrite P455Quotient P455Witness P455Structural Problem455.Slots
open Problem455Swap (Link)
open P455DefectProjection (select_cap)

theorem select_valid {A : Type} (M : Model A) (keep : Word) {u v : Word} (valid : M.Valid u v) :
    M.Valid (select keep u) (select keep v) := by
  let f (x : Nat) : Word := if x ∈ keep then [x] else []
  have eq (w : Word) : w.flatMap f = select keep w := by
    induction w with
    | nil => rfl
    | cons c t ih => by_cases k : c ∈ keep <;> simp [f,select,k,ih]
  intro val; rw [← eq,← eq,M.eval_instance,M.eval_instance]; exact valid _

theorem selected_self (k w : Word) (sup : ∀ t ∈ w, t ∈ k) : select k w = w :=
  List.filter_eq_self.mpr (fun t m => by simpa using sup t m)

theorem three_ext {a b z : Nat} {u v : Word}
    (su : ∀ t ∈ u, t ∈ [a,b,z]) (sv : ∀ t ∈ v, t ∈ [a,b,z]) (count : ∀ t, u.count t = v.count t)
    (xy : select [a,b] u = select [a,b] v) (xz : select [a,z] u = select [a,z] v)
    (yz : select [b,z] u = select [b,z] v) : u = v := by
  let g (c : Nat) : Word := if c ∈ [a,b,z] then [c] else []
  have dec (w : Word) (sup : ∀ t ∈ w, t ∈ [a,b,z]) : w.flatMap g = w := by
    induction w with
    | nil => rfl
    | cons c t ih =>
      have m := sup c List.mem_cons_self
      simpa only [List.flatMap_cons,g,if_pos m,List.singleton_append] using congrArg (List.cons c) (ih (fun d hd => sup d (List.mem_cons_of_mem _ hd)))
  rw [← dec u su,← dec v sv]
  apply trace g count
  intro i j bad
  have hi : i ∈ [a,b,z] := by
    apply Classical.byContradiction; intro h; exact bad (by simp only [g,if_neg h,List.nil_append,List.append_nil])
  have hj : j ∈ [a,b,z] := by
    apply Classical.byContradiction; intro h; exact bad (by simp only [g,if_neg h,List.nil_append,List.append_nil])
  have ne : i ≠ j := fun e => bad (by rw [e])
  have rev {c d : Nat} (eq : select [c,d] u = select [c,d] v) : select [d,c] u = select [d,c] v := by
    rw [select_swap d c u,select_swap d c v,eq]
  have cvt (x y : Nat) (w : Word) : proj x y w = select [x,y] w := by simp [proj,select]
  rw [cvt,cvt]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with ha|hb|hz <;> rcases hj with ka|kb|kz <;> subst i <;> subst j <;>
    first | contradiction | exact xy | exact xz | exact yz | exact rev xy | exact rev xz | exact rev yz

theorem edge_no_links {r allow a z} {v : Word} (cv : Cap r v) (az : a ≠ z) (e : Edge v r allow a z) :
    ¬ Link r v a z ∧ ¬ Link r v z a := by
  have p := profile_not_link (select_cap [a,z] cv) ((edge_iff az).mp e)
  exact ⟨fun l => p.1 (link_project cv l _ (by simp) (by simp)),
    fun l => p.2 (link_project cv l _ (by simp) (by simp))⟩

/-- All hypotheses here are local: validity, the cap, and a three-name support.
    The tester is constructed from the endpoint where the directed link splits. -/
theorem triple_invariant {r allow ts a b z} {u v : Word} (hr : 0 < r) (cu : Cap r u) (cv : Cap r v)
    (valid : (P455FullSingleton.model r allow ts).Valid u v)
    (su : ∀ t ∈ u, t ∈ [a,b,z]) (sv : ∀ t ∈ v, t ∈ [a,b,z]) (left : Link r u a b) : Link r v a b := by
  classical
  apply Classical.byContradiction; intro failed
  have neq : u ≠ v := fun eq => failed (eq ▸ left)
  have ab : a ≠ b := fun eq => not_self hr cu (eq ▸ left)
  have fixed := link_fixes_binary cu ab left valid
  have third : z ≠ a ∧ z ≠ b := by
    have separate (hz : z ∈ [a,b]) : False := by
      have cut (w : Word) (sw : ∀ t ∈ w, t ∈ [a,b,z]) : select [a,b] w = w := by
        apply selected_self; intro t ht
        have mem := sw t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem hz ⊢
        rcases mem with h|h|h
        · exact .inl h
        · exact .inr h
        · exact h ▸ hz
      exact neq ((cut u su).symm.trans (fixed.trans (cut v sv)))
    exact ⟨fun e => separate (by simp [e]),fun e => separate (by simp [e])⟩
  have az := third.1.symm
  have bz := third.2.symm
  have twins := twin_edges (allow := allow) cu left ab az bz
  have counts := P455CellClassBinary.exact_counts cu valid
  have eA : Edge u r allow a z := by
    by_cases eq : select [a,z] u = select [a,z] v
    · have other : select [b,z] u ≠ select [b,z] v := fun s => neq (three_ext su sv counts fixed eq s)
      exact twins.mpr (changed_edges cu valid bz other).1
    · exact (changed_edges cu valid az eq).1
  have va := edge_persists cu valid az eA
  have vb := edge_persists cu valid bz (twins.mp eA)
  have ea := edge_no_links cv az va
  have eb := edge_no_links cv bz vb
  have rev : ¬ Link r v b a := by
    intro l
    have h := link_project cv l [a,b] (by simp) (by simp)
    rw [← fixed] at h
    exact no_opposite hr (select_cap _ cu) (link_project cu left _ (by simp) (by simp)) h
  have cmp : P455SourceFamilies.Compressed r v := by
    intro i j link
    obtain ⟨ci,cj⟩ := link_counts cv link
    have mi := sv i (List.count_pos_iff.mp (ci ▸ hr))
    have mj := sv j (List.count_pos_iff.mp (cj ▸ hr))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mi mj
    rcases mi with hi|hi|hi <;> rcases mj with hj|hj|hj <;> subst i <;> subst j <;>
      first | exact not_self hr cv link | exact failed link | exact rev link |
        exact ea.1 link | exact ea.2 link | exact eb.1 link | exact eb.2 link
  have structural : Structural v r allow :=
    .inl ⟨⟨[a,b,z],by simp,sv⟩,z,a,b,third.1,third.2,ab,
      va.elim Or.inr Or.inl,vb.elim Or.inr Or.inl⟩
  have fixedV := selected_self [a,b,z] v sv
  have eq := P455StructuralReflection.literal_projection hr cv (fun f => (valid f).symm)
    [a,b,z] (by simp) (by simpa only [fixedV] using structural) (by simpa only [fixedV] using cmp)
  exact neq (by simpa only [fixedV,selected_self [a,b,z] u su] using eq.symm)

/-- The directed repeated links of the two sides of any capped valid
    identity in the full tester product agree. -/
theorem identity_link {r allow ts} (hr : 0 < r) {u v : Word} (cu : Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) (a b : Nat) :
    Link r u a b ↔ Link r v a b := by
  have counts := P455CellClassBinary.exact_counts cu valid
  have cv : Cap r v := fun i => counts i ▸ cu i
  have go {U V : Word} (cU : Cap r U) (cV : Cap r V)
      (ct : U.count a = V.count a) (idUV : (P455FullSingleton.model r allow ts).Valid U V)
      (l : Link r U a b) : Link r V a b := by
    apply link_of_triples cV (ct.symm.trans (link_counts cU l).1)
    intro z
    let k := [a,b,z]
    have cover (w : Word) (t : Nat) (h : t ∈ select k w) : t ∈ k := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp h).2
    exact triple_invariant hr (select_cap _ cU) (select_cap _ cV) (select_valid _ k idUV)
      (cover U) (cover V) (link_project cU l k (by simp [k]) (by simp [k]))
  exact ⟨go cu cv (counts a) valid,go cv cu (counts a).symm (fun f => (valid f).symm)⟩

/-- Any capped valid identity is a single shared nonempty substitution of
   a capped, compressed valid identity; no link-preservation hypothesis. -/
theorem compressed_instance {r allow ts} (hr : 0 < r) (u v : Word) (cu : Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) :
    ∃ A B : Word, ∃ h : Nat → Word, (∀ z, h z ≠ []) ∧ A.flatMap h = u ∧ B.flatMap h = v ∧
      Cap r A ∧ Cap r B ∧ (P455FullSingleton.model r allow ts).Valid A B ∧
      P455SourceFamilies.Compressed r A ∧ P455SourceFamilies.Compressed r B := by
  have cv : Cap r v := fun i => P455CellClassBinary.exact_counts cu valid i ▸ cu i
  obtain ⟨A,B,h,n,e,f,ca,cb,ok,_,outcome⟩ := contract_common hr u v cu cv valid
  refine ⟨A,B,h,n,e,f,ca,cb,ok,?_⟩
  rcases outcome with done|⟨a,b,⟨l,miss⟩|⟨l,miss⟩⟩
  · exact done
  · exact (miss ((identity_link hr ca ok a b).mp l)).elim
  · exact (miss ((identity_link hr ca ok a b).mpr l)).elim

end P455Prefix

end

/- Begin Problem455CellClassClean (from finite-semigroup-identity-bases). -/
section





namespace P455CellClassClean
open P455RectangleRank P455CellClass P455CellClassFrames P455CellClassSnake
open P455Witness P455GridRows P455PortReflection P455SlotSaturation P455SingletonEvaluation
open P455CrossedSupport P455Paths P455TerminalTransfer P455ConstantLayout Problem455.Slots
abbrev W := List Nat

def SmallSlots (U : W) := ∀ o ∈ U, ∀ k, slotStart k → ∃ S : W,
  S.length ≤ 4 ∧ ∀ x, occupies U o k x → x ∈ S

def Ports (r : Nat) (allow : Tag → Prop) (ts : Tiles) (U : W) :=
  ∀ n : Node, Holds r allow noMark U (typedNode n) → Functional r allow noMark U ts n

theorem packed_counts {r allow t m z} (p : Phases r allow t m z)
    (names : ∀ x ∈ m++z,x<2*t) (bits : Nat → Bool) (a : Nat) (mem : a ∈ word t m z bits) :
    (word t m z bits).count a=r := by
  have small := word_names _ names _ mem
  obtain ⟨_,co,cm,_⟩ := flip_counts (cap_word p.capped bits)
    (closedAt p bits (show a/2<t by omega))
  have which : a=owner (a/2) ∨ a=mate (a/2) := by unfold owner mate; omega
  rcases which with eq|eq <;> first | exact eq ▸ co | exact eq ▸ cm




theorem record_roles {r allow mark t m z} (bits : Nat → Bool)
    (names : ∀ x ∈ m++z,x<2*t) (finalPair : ∀ i<t,select [owner i,mate i] z=[owner i,mate i])
    (n : Node) (obs : Holds r allow mark (word t m z bits) (typedNode n)) :
    ∃ i<t,n.owner=owner i ∧ n.mate=mate i := by
  let w := word t m z bits
  obtain ⟨ne,len,tag,bit,pr⟩ := obs
  have mem : n.owner ∈ select [n.owner,n.mate] w := by
    dsimp only [w]; rw [pr]; simp [profile,profilePrefix]
  have lt := word_names bits names n.owner (List.mem_filter.mp mem).1
  let i := n.owner/2
  have ix : i<t := by dsimp [i]; omega
  have own : n.owner=owner i ∨ n.owner=mate i := by unfold owner mate i; omega
  have mat : n.mate=owner i ∨ n.mate=mate i := by
    apply Classical.byContradiction; intro bad
    have forb := P455Structural.no_external_record (r:=r) (allow:=allow) (private_closed ix m z bits) own
      ⟨fun e => bad (Or.inl e),fun e => bad (Or.inr e)⟩
    exact forb (.inl ⟨n.tag,ne,len,tag,bit,pr⟩)
  rcases own with one|one <;> rcases mat with two|two
  · exact False.elim (ne (one.trans two.symm))
  · exact ⟨i,ix,one,two⟩
  · rw [one,two,select_pair_symm (owner i) (mate i)] at pr
    have last := congrArg List.getLast? pr
    simp [word,select_append,finalPair i ix,profile,List.getLast?_append] at last
    unfold owner mate at last; omega
  · exact False.elim (ne (one.trans two.symm))

theorem all_bits {r allow mark t m z} (c value : Bool)
    (names : ∀ x ∈ m++z,x<2*t) (finalPair : ∀ i<t,select [owner i,mate i] z=[owner i,mate i])
    (n : Node) (obs : Holds r allow mark (word t m z (constant c)) (markedNode n value)) : value=c := by
  obtain ⟨i,ix,o,a⟩ := record_roles (mark:=mark) (constant c) names finalPair n
    ⟨obs.1,obs.2.1,obs.2.2.1,value,obs.2.2.2.2⟩
  have pr := obs.2.2.2.2
  rw [o,a] at pr
  have known := read_bit ix m z (constant c) (finalPair i ix) n.tag ⟨value,pr⟩
  have eq := pr.symm.trans known
  have ne : owner i ≠ mate i := by simp [owner,mate]
  cases value <;> cases c <;> simp_all [constant,profile,pair]

theorem slot_false {r allow mark t m z} (p : Phases r allow t m z)
    (names : ∀ x ∈ m++z,x<2*t) (size : SmallSlots (word t m z (constant false)))
    (s : SlotCertificate) (b : Bool)
    (obs : Holds r allow mark (word t m z (constant b)) (s.query r)) : False := by
  obtain ⟨_,_,term⟩ := slot_route s obs
  let w := word t m z (constant b)
  let zero := word t m z (constant false)
  let o := endpoint (if s.startAtMate then s.anchor.mate else s.anchor.owner) s.steps
  change Holds r allow mark w (terminalSlot r o s.terminalIndex s.defect) at term
  let q := terminalSlot r o s.terminalIndex s.defect
  have atW : Holds r allow noMark w q := remark (P455GuardProduct.free_term ..) term
  have walk := chain_walk p.capped (chain p (constant b))
  have back : P455Quotient.Walk (P455Closure.Move r allow noMark) w zero :=
    walk.symm (fun mv => mv.symm)
  have atZ := back.transport atW (fun mv h => (query_invariant mv _).mp h)
  change Holds r allow noMark zero (terminalSlot r o s.terminalIndex s.defect) at atZ
  cases d : s.defect with
  | deficient a =>
    rw [d] at atZ
    obtain ⟨⟨_,j,events⟩,under⟩ := atZ
    have mem := stamped_mem_label _ _ (a,j) (events.subset (by simp))
    have ct := packed_counts p names (constant false) a mem
    change zero.count a < r at under
    change zero.count a = r at ct
    omega
  | overflow xs =>
    rw [d] at atZ
    obtain ⟨count,sep,all,_⟩ := atZ
    change xs.length=5 at count
    have occupied (a : Nat) (h : a ∈ xs) :
        slotStart s.terminalIndex ∧ occupies zero o s.terminalIndex a := by
      have qh := (P455TerminalTransfer.holds_all _).mp all
        (.both (.count a r) (.slot o s.terminalIndex a)) (by simp [h])
      exact qh.2
    have someA : ∃ a, a ∈ xs := by cases xs with
                                    | nil => simp at count
                                    | cons a ys => exact ⟨a,List.mem_cons_self⟩
    obtain ⟨a,ha⟩ := someA
    obtain ⟨slot,j,ev⟩ := occupied a ha
    have ownMem := stamped_mem_label _ _ (o,s.terminalIndex) (ev.subset (by simp))
    obtain ⟨S,low,cover⟩ := size o ownMem s.terminalIndex slot
    have apart := (block_separation _).mp sep
    have nd : xs.Nodup := by
      apply (List.pairwise_cons.mp apart).2.imp_of_mem
      intro a b ha _ sep same
      subst b
      have req := (P455TerminalTransfer.holds_all _).mp all (.both (.count a r) (.slot o s.terminalIndex a))
        (List.mem_map.mpr ⟨a,ha,rfl⟩)
      have ca : Problem455Swap.occ a zero = r := (Problem455BlockBridge.occ_count ..).trans req.1
      exact sep ⟨ca,ca,.refl _⟩
    have le := P455FirstRewrite.size_le nd (fun x hx => cover _ (occupied _ hx).2)
    omega

theorem clean {r allow ts t m z} (p : Phases r allow t m z)
    (names : ∀ x ∈ m++z,x<2*t) (finalPair : ∀ i<t,select [owner i,mate i] z=[owner i,mate i])
    (small : SmallSlots (word t m z (constant false))) (ports : Ports r allow ts (word t m z (constant false)))
    (bit : Bool) (x y : Nat) : ¬ Violation r allow ts (word t m z (constant bit)) x y := by
  rintro ⟨c,_,_,read⟩
  cases c with
  | slot s => exact slot_false p names small s bit read
  | functionality f =>
    obtain ⟨marked,nb,nc,different,_⟩ := read
    have atB := neighbor_remark (dst := noMark) nb
    have atC := neighbor_remark (dst := noMark) nc
    have recProof : Holds r allow noMark (word t m z (constant bit)) (typedNode f.anchor) :=
      ⟨marked.1,marked.2.1,marked.2.2.1,f.bit,marked.2.2.2.2⟩
    have walk := (chain_walk p.capped (chain p (constant bit))).symm (fun mv => mv.symm)
    have back (q : Query) (h : Holds r allow noMark (word t m z (constant bit)) q) :
        Holds r allow noMark (word t m z (constant false)) q :=
      walk.transport h (fun mv old => (query_invariant mv _).mp old)
    have eq := ports f.anchor (back _ recProof) f.dir f.b f.c (back _ atB) (back _ atC)
    change ¬ Problem455Swap.SameBlock r _ _ _ at different
    rw [eq] at different
    obtain ⟨ca,cb⟩ := record_counts (cap_word p.capped (constant bit)) (neighbor_target_record atC)
    have occ : Problem455Swap.occ (if f.distinguishMate then f.c.mate else f.c.owner)
        (word t m z (constant bit)) = r := by
      rw [Problem455BlockBridge.occ_count]
      cases b : f.distinguishMate <;> simp only [b,Bool.false_eq_true,if_false,if_true] <;> assumption
    exact different ⟨occ,occ,.refl _⟩
  | edge e =>
    have yes := all_bits bit true names finalPair e.a read.1
    have no := all_bits bit false names finalPair e.b read.2.1
    cases bit <;> contradiction

/-- Remaining word data are only positive geometry and literal bounds
    on the zero word. No identity, negative tester assertion, mixed-word
    evidence, layout, or normal-form hypothesis is included. -/
structure Data (r : Nat) (allow : Tag → Prop) (ts : Tiles) (t : Nat) (m z : W) where
  phases : Phases r allow t m z
  names : ∀ x ∈ m++z,x<2*t
  finalPair : ∀ i<t,select [owner i,mate i] z=[owner i,mate i]
  small : SmallSlots (word t m z (constant false))
  ports : Ports r allow ts (word t m z (constant false))
  next : ∀ i, i+1<t → At r allow ts (word t m z (constant false)) i (i+1)
  wrap : 0<t → At r allow ts (word t m z (constant false)) (t-1) 0

def Data.geometry {r allow ts t m z} (d : Data r allow ts t m z) : Geometry r allow ts t m z :=
  ⟨d.phases,d.names,d.finalPair,fun bit i _ => clean d.phases d.names d.finalPair d.small d.ports bit
    (owner i) (mate i),d.next,d.wrap⟩

theorem no_basis {r allow ts} (hr : 0<r)
    (padding : ∀ k : Nat, ∃ (t : Nat) (m z : W), k<2*t ∧ Nonempty (Data r allow ts t m z))
    (basis : List (W × W)) (sound : ∀ u v, (u,v) ∈ basis → (P455FullSingleton.model r allow ts).Valid u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (P455FullSingleton.model r allow ts).Valid U V ∧
      ¬ P455FirstRewrite.Derives (fun u v => (u,v) ∈ basis) U V := by
  apply P455CellClassSnake.no_basis hr _ basis sound
  intro k; obtain ⟨t,m,z,g,⟨d⟩⟩ := padding k
  exact ⟨t,m,z,g,⟨d.geometry⟩⟩

end P455CellClassClean

end

/- Begin Problem455PrefixInsertion (from finite-semigroup-identity-bases). -/
section



namespace P455Prefix
open P455Quotient P455FirstRewrite P455Witness Problem455.Slots
open Problem455Swap (bigram Link hit)

def beforePair (a b z : Nat) : Word := if z=b then [a,b] else [z]

theorem recover_link_left {r a b} {w : Word} (hr : 0 < r) (cap : Cap r w) (l : Link r w a b) :
    (dropName a w).flatMap (beforePair a b) = w := by
  have ne : a ≠ b := fun e => not_self hr cap (e ▸ l)
  have restore (t : Word) (fresh : b ∉ t) : (dropName a (t.flatMap (openPair a b))).flatMap
      (beforePair a b) = t.flatMap (openPair a b) := by
    induction t with
    | nil => rfl
    | cons x t ih =>
      have xb : x ≠ b := fun e => fresh (e ▸ List.mem_cons_self)
      have tail := ih (fun h => fresh (List.mem_cons_of_mem _ h))
      simp only [List.flatMap_cons,dropName,List.filter_append,List.flatMap_append] at tail ⊢
      rw [tail]
      by_cases xa : x=a <;> simp [openPair,beforePair,xa,xb,ne,Ne.symm ne]
  have h := restore (dropName b w) (by simp)
  rwa [recover_link cap l] at h

/-- Every b,c boundary of the input appears between the last symbol of the
    b-image and first symbol of the c-image. Further occurrences only help. -/
theorem boundary_count (g : Nat → Word) (b c X Y : Nat) (last : (g b).getLast? = some X)
    (first : (g c).head? = some Y) (w : Word) :
    bigram b c w ≤ bigram X Y (w.flatMap g) := by
  induction w with
  | nil => simp [bigram]
  | cons j t ih =>
    rw [List.flatMap_cons,Problem455Swap.bigram_append]
    change hit b c (some j) t.head? + bigram b c t ≤ _
    by_cases h : j=b ∧ t.head?=some c
    · obtain ⟨rfl,p⟩ := h
      have head : (t.flatMap g).head? = some Y := by
        cases t with
        | nil => simp at p
        | cons x s =>
          have xc : x=c := Option.some.inj p
          subst x
          cases e : g c with
          | nil => simp [e] at first
          | cons k ks => simpa [e] using first
      simp [hit,p,last,head]; omega
    · simp [hit,h]; omega

theorem computed_link {r b c X Y} {w v : Word} (cap : Cap r v) (g : Nat → Word)
    (recover : w.flatMap g = v) (edge : Link r w b c)
    (last : (g b).getLast? = some X) (first : (g c).head? = some Y) : Link r v X Y := by
  have low := boundary_count g b c X Y last first w
  rw [recover,show bigram b c w=r from edge] at low
  have top := Problem455Swap.out_bound X Y (Y+1) (by omega) v
  rw [Problem455BlockBridge.occ_count] at top
  have := cap X
  change bigram X Y v=r; omega

/-- If deleting z repairs b→c and z itself is attached to some saturated
    name by a repeated directed link, it must occupy precisely b|c at every
    occurrence. No claim is made about any unattached outsider. -/
theorem inserted_between {r b c z} {w : Word} (hr : 0 < r) (cap : Cap r w)
    (after : Link r (dropName z w) b c) (split : ¬ Link r w b c)
    (anchored : ∃ p, Link r w p z ∨ Link r w z p) : Link r w b z ∧ Link r w z c := by
  obtain ⟨p,incoming|outgoing⟩ := anchored
  · have recover := recover_link cap incoming
    have head : ((openPair p z) c).head? = some c := by by_cases h : c=p <;> simp [openPair,h]
    have bp : b=p := by
      apply Classical.byContradiction; intro n
      exact split (computed_link cap _ recover after (by simp [openPair,n]) head)
    subst p
    exact ⟨incoming,computed_link cap _ recover after (by simp [openPair]) head⟩
  · have recover := recover_link_left hr cap outgoing
    have last : ((beforePair z p) b).getLast? = some b := by by_cases h : b=p <;> simp [beforePair,h]
    have cp : c=p := by
      apply Classical.byContradiction; intro n
      exact split (computed_link cap _ recover after last (by simp [beforePair,n]))
    subst p
    exact ⟨computed_link cap _ recover after last (by simp [beforePair]),outgoing⟩

/-- Order of the first retained copies is invariant under deleting other names. -/
theorem first_select (k w : Word) {a b : Nat} (ha : a ∈ k) (hb : b ∈ k) :
    (select k w).idxOf a < (select k w).idxOf b ↔ w.idxOf a < w.idxOf b := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases xa : x=a <;> by_cases xb : x=b <;> by_cases keep : x ∈ k <;>
      simp_all [select,List.idxOf_cons,cond_eq_if,beq_iff_eq,Ne.symm]

theorem link_first {r a b} {w : Word} (hr : 0 < r) (cap : Cap r w) (l : Link r w a b) :
    w.idxOf a < w.idxOf b := by
  let k := [a,b]
  have ab : a≠b := fun e => not_self hr cap (e ▸ l)
  obtain ⟨ca,_⟩ := link_counts cap l
  have keep : a ∈ k := by simp [k]
  have inW : a ∈ select k w := List.mem_filter.mpr ⟨List.count_pos_iff.mp (ca ▸ hr),by simpa using keep⟩
  have link := link_project cap l k keep (by simp [k])
  have cp := P455DefectProjection.select_cap k cap
  apply (first_select k w keep (by simp [k])).mp
  cases e : select k w with
  | nil => simp [e] at inW
  | cons x t =>
    have m : x ∈ k := by
      have mem : x ∈ select k w := e ▸ List.mem_cons_self
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp mem).2
    have nb : x≠b := by
      intro eq; subst x
      rw [e] at link cp
      have inc := Problem455Swap.in_bound a (a+1) b (by omega) (b::t)
      rw [Problem455BlockBridge.occ_count] at inc
      have total := (link_counts cp link).2
      change bigram a b (b::t)=r at link
      simp [List.count_cons] at inc total; omega
    have xa : x=a := by simpa [k,nb] using m
    subst x; simp [List.idxOf_cons,cond_eq_if,beq_iff_eq,ab,Ne.symm ab]

end P455Prefix

end

/- Begin Problem455PrivatePhase (from finite-semigroup-identity-bases). -/
section




namespace P455PrivatePhase
open P455Witness P455Structural P455ChangedEvents P455Prefix P455DefectProjection
open P455ContactReflection Problem455.Slots
open Problem455Swap (Link)
abbrev W := List Nat

theorem edge_project {r allow u a b} (k : W) (ka : a∈k) (kb : b∈k) :
    Edge (select k u) r allow a b ↔ Edge u r allow a b := by
  have x := select_sub k [a,b] u (by simpa using And.intro ka kb)
  have y := select_sub k [b,a] u (by simpa using And.intro kb ka)
  simp only [Edge,Rec,Holds,x,y,typed] at *

theorem no_intruder {r allow ts u v a b} (cap : P455Closure.Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v)
    (recProof : Rec u r allow a b) (changed : ChangedPair u v a b)
    (isolated : ∀ z, z≠a → z≠b → ¬ Edge u r allow a z ∧ ¬ Edge u r allow b z)
    (z j : Nat) (za : z≠a) (zb : z≠b) : ¬ sees u [(a,0),(z,j),(b,2)] := by
  intro occurs
  obtain ⟨tag,ab,len,tagOk,bit,prof⟩ := recProof
  have hr : 0<r := by omega
  let k := [a,b,z]
  let U := select k u
  have capU := select_cap k cap
  have sub : select [a,b] U = select [a,b] u := select_sub k [a,b] u (by simp [k])
  have binary : Rec U r allow a b := ⟨tag,ab,len,tagOk,bit,sub.trans prof⟩
  have record : Edge U r allow a b := .inl binary
  have nonAB := edge_no_links capU ab record
  have none := isolated z za zb
  have zaEdge : ¬Edge U r allow z a := by
    intro h
    exact none.1 ((edge_project k (by simp [k]) (by simp [k])).mp (h.elim Or.inr Or.inl))
  have zbEdge : ¬Edge U r allow z b := by
    intro h
    exact none.2 ((edge_project k (by simp [k]) (by simp [k])).mp (h.elim Or.inr Or.inl))
  have nonAZ : ¬ Link r U a z ∧ ¬ Link r U z a := by
    constructor
    · intro h; exact zbEdge ((twin_edges capU h za.symm ab zb).mp record)
    · intro h; exact zbEdge ((twin_edges capU h za zb ab).mpr record)
  have nonBZ : ¬ Link r U b z ∧ ¬ Link r U z b := by
    have ba : Edge U r allow b a := record.elim Or.inr Or.inl
    constructor
    · intro h; exact zaEdge ((twin_edges capU h zb.symm ab.symm za).mp ba)
    · intro h; exact zaEdge ((twin_edges capU h zb za ab.symm).mpr ba)
  have names (t) (m : t∈U) : t∈k := P455DefectRename.kept m
  have cmp : P455SourceFamilies.Compressed r U := by
    intro i l link
    obtain ⟨ci,cl⟩ := link_counts capU link
    have mi := names i (List.count_pos_iff.mp (ci ▸ hr))
    have ml := names l (List.count_pos_iff.mp (cl ▸ hr))
    simp only [k,List.mem_cons,List.not_mem_nil,or_false] at mi ml
    rcases mi with h|h|h <;> rcases ml with e|e|e <;> subst i <;> subst l <;>
      first | exact not_self hr capU link | exact nonAB.1 link | exact nonAB.2 link |
        exact nonAZ.1 link | exact nonAZ.2 link | exact nonBZ.1 link | exact nonBZ.2 link
  have obs := sees_select k u _ (by simp [k]) occurs
  have st : Structural U r allow := .inr ⟨⟨k,by simp [k],names⟩,a,b,z,j,ab,za,zb,binary,obs⟩
  have eq := P455StructuralReflection.literal_projection hr cap valid k (by simp [k]) st cmp
  have ext := congrArg (select [a,b]) eq
  rw [select_sub k [a,b] u (by simp [k]),select_sub k [a,b] v (by simp [k])] at ext
  exact changed ext

theorem peel (k : W) {w : W} (x : Nat) (t : W) (eq : select k w=x::t) :
    ∃ l r, w=l++x::r ∧ select k l=[] ∧ select k r=t := by
  induction w with
  | nil => cases eq
  | cons a w ih =>
    by_cases keep : a∈k
    · have ⟨e,tail⟩ := List.cons.inj (show a::select k w=x::t by simpa [select,keep] using eq)
      exact ⟨[],w,by simp [e],rfl,tail⟩
    · obtain ⟨l,r,mid,el,er⟩ := ih (by simpa [select,keep] using eq)
      exact ⟨a::l,r,by simp [mid],by simpa [select,keep] using el,er⟩

theorem cut (k : W) (p : W) (x : Nat) (t : W) (w : W)
    (eq : select k w=p++x::t) : ∃ m z, w=m++x::z ∧ select k m=p ∧ select k z=t := by
  induction p generalizing w with
  | nil => exact peel k x t eq
  | cons a p ih =>
    obtain ⟨l,r,f,el,er⟩ := peel k a (p++x::t) eq
    have keptA : a∈k := P455DefectRename.kept (keep:=k) (w:=w) (a:=a) (by rw [eq]; simp)
    obtain ⟨m,z,mz,em,ez⟩ := ih r er
    refine ⟨l++a::m,z,?_,?_,ez⟩
    · simp [f,mz,List.append_assoc]
    · rw [select_append,el]; simpa [select,keptA] using congrArg (List.cons a) em

theorem stamped_three (l p q t : W) (a z b : Nat) :
    sees (l ++ a :: (p ++ z :: (q ++ b :: t)))
      [(a,l.count a),(z,(l++a::p).count z),(b,(l++a::(p++z::q)).count b)] := by
  let n₁ := advance (fun _ => 0) l
  let n₂ := advance (advance n₁ [a]) p
  let n₃ := advance (advance n₂ [z]) q
  have one : n₁ a = l.count a := by simp [n₁,advance]
  have two : n₂ z = (l++a::p).count z := by
    simp [n₁,n₂,advance,List.count_cons,List.count_append,beq_iff_eq]; omega
  have three : n₃ b = (l++a::(p++z::q)).count b := by
    simp [n₁,n₂,n₃,advance,List.count_cons,List.count_append,beq_iff_eq]; omega
  unfold sees events
  rw [← one,← two,← three]
  simp only [stamp_append,stamp]
  have end' : [(b,n₃ b)].Sublist ((b,n₃ b)::stamp (advance n₃ [b]) t) :=
    List.singleton_sublist.mpr List.mem_cons_self
  have qq := end'.trans (List.sublist_append_right (stamp (advance n₂ [z]) q) _)
  have zz := qq.cons₂ (z,n₂ z)
  have pp := zz.trans (List.sublist_append_right (stamp (advance n₁ [a]) p) _)
  exact (pp.cons₂ (a,n₁ a)).trans (List.sublist_append_right _ _)

/-- Absence of the indexed intrusion is exactly strong enough to turn the
    first six projected positions into a literal factor of the source. -/
theorem closed_of_no_intruder {w : W} {a b : Nat} (ab : a≠b)
    (profileStart : ∃ t : W, select [a,b] w=P455Structural.early a b++t)
    (none : ∀ z j, z≠a → z≠b → ¬sees w [(a,0),(z,j),(b,2)]) :
    P455Structural.Closed w a b := by
  obtain ⟨t,eq⟩ := profileStart
  let k := [a,b]
  obtain ⟨l,r,first,l0,rest⟩ := peel k a ([a,b,a,b,b]++t) eq
  obtain ⟨m,z,last,middle,_⟩ := cut k [a,b,a,b] b t r rest
  have ca : l.count a=0 := by
    rw [← select_count k l a (by simp [k]),l0]; rfl
  have cb : l.count b=0 := by
    rw [← select_count k l b (by simp [k]),l0]; rfl
  have two : m.count b=2 := by
    rw [← select_count k m b (by simp [k]),middle]
    simp [List.count_cons,ab,Ne.symm ab]
  have sel : select k m=m := by
    apply List.filter_eq_self.mpr
    intro d mem
    by_cases da : d=a
    · simp [k,da]
    by_cases db : d=b
    · simp [k,db]
    obtain ⟨p,q,ms⟩ := List.append_of_mem mem
    have triple := stamped_three l p q z a d b
    have pos : (l++a::(p++d::q)).count b=2 := by
      rw [← ms]; simp [List.count_cons,ab,Ne.symm ab,cb,two]
    rw [ca,pos] at triple
    apply False.elim (none d ((l++a::p).count d) da db ?_)
    simpa [first,last,ms,List.append_assoc] using triple
  refine ⟨ab,l,z,?_,List.count_eq_zero.mp ca,List.count_eq_zero.mp cb⟩
  have small := sel.symm.trans middle
  simp [first,last,small,P455Structural.early,List.append_assoc]

theorem closed_changed {r allow ts u v a b} (cap : P455Closure.Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v)
    (recProof : Rec u r allow a b) (changed : ChangedPair u v a b)
    (isolated : ∀ z, z≠a → z≠b → ¬ Edge u r allow a z ∧ ¬ Edge u r allow b z) :
    P455Structural.Closed u a b := by
  have ban := no_intruder cap valid recProof changed isolated
  obtain ⟨tag,ab,_,_,bit,eq⟩ := recProof
  apply closed_of_no_intruder ab _ ban
  exact ⟨_,by simpa [profile,profilePrefix,P455Structural.early,List.append_assoc] using eq⟩

end P455PrivatePhase

end

/- Begin Problem455PrefixGlobal (from finite-semigroup-identity-bases). -/
section

 
namespace P455Prefix
open P455FirstRewrite P455Quotient

/-- Unconditional from validity in the fixed monoid. The original endpoints
    reduce by small steps to a common prefix on a common nonempty expansion
    of a capped, compressed valid identity. Every deduction between those
    compressed words yields an ordinary deduction of the original identity. -/
theorem normalized_compressed {r allow ts} (hr : 0 < r) {u v : Word}
    (valid : (P455FullSingleton.model r allow ts).Valid u v) :
    ∃ A B : Word, ∃ h : Nat → Word,
      (∀ z, h z ≠ []) ∧ Cap r A ∧ Cap r B ∧
      P455SourceFamilies.Compressed r A ∧ P455SourceFamilies.Compressed r B ∧
      (P455FullSingleton.model r allow ts).Valid A B ∧
      A.flatMap h = residual (highNames r u) u ∧ B.flatMap h = residual (highNames r u) v ∧
      Derives (Steps r allow ts) u (headPowers r (highNames r u) ++ A.flatMap h) ∧
      Derives (Steps r allow ts) v (headPowers r (highNames r u) ++ B.flatMap h) ∧
      (∀ k, Derives (fun p q => (P455FullSingleton.model r allow ts).Valid p q ∧ rank p q ≤ k) A B →
        Derives (fun p q => (P455FullSingleton.model r allow ts).Valid p q ∧
          rank p q ≤ max k (2*(r+2)+1)) u v) := by
  obtain ⟨left,right,cu,_,suffixID,_⟩ := arbitrary_prefix valid
  obtain ⟨A,B,h,non,hu,hv,ca,cb,idAB,cmpA,cmpB⟩ := compressed_instance hr _ _ cu suffixID
  refine ⟨A,B,h,non,ca,cb,cmpA,cmpB,idAB,hu,hv,?_,?_,?_⟩
  · rw [hu]; exact left
  · rw [hv]; exact right
  · intro k walk
    apply reassemble valid
    simpa only [hu,hv] using substitute_deduction h non walk

end P455Prefix

end

/- Begin Problem455CellClassPadded (from finite-semigroup-identity-bases). -/
section

/- Literal middle and final phases for the five grid matching lists, with
   independently assigned tile tags and the row-major column pass. -/
namespace P455CellClassPadded
open P455CellClassFrames P455RectangleRank P455PaddedWord P455Witness P455Closure
open Problem455.Slots
abbrev W := List Nat

theorem part {α : Type} (f : α → W) {xs : List α} {x : α} (mem : x ∈ xs) :
    (f x).Sublist (xs.flatMap f) := by
  obtain ⟨l,k,rfl⟩ := List.append_of_mem mem
  simp only [List.flatMap_append,List.flatMap_cons]
  exact (List.sublist_append_left ..).trans (List.sublist_append_right ..)

theorem parts (s : List Nat) (f g : Nat → W)
    (each : ∀ i ∈ s, (f i).Sublist (g i)) : (s.flatMap f).Sublist (s.flatMap g) := by
  induction s with
  | nil => exact .refl _
  | cons c cs ih =>
    exact (each c List.mem_cons_self).append (ih (fun j h => each j (List.mem_cons_of_mem _ h)))

theorem port_sublist {bs : List P455PaddedPorts.Block} {i : Nat}
    (hi : i∈bs.flatMap P455PaddedPorts.cells) :
    (P455PaddedPorts.roles i ++ P455PaddedPorts.roles i).Sublist (P455PaddedPorts.letters bs) := by
  obtain ⟨block,m,inBlock⟩ := List.mem_flatMap.mp hi
  have v := part P455PaddedPorts.roles inBlock
  have piece := part (fun b => (P455PaddedPorts.cells b ++ P455PaddedPorts.cells b).flatMap P455PaddedPorts.roles) m
  simp only [P455PaddedPorts.letters,P455PaddedPorts.phase,List.flatMap_assoc]
  apply List.Sublist.trans _ piece
  try dsimp only
  rw [List.flatMap_append]; exact v.append v

theorem ports {h w i : Nat} (size : 1<w*h) (ix : i<w*h) (k : Nat) :
    (List.replicate k (P455PaddedPorts.roles i ++ P455PaddedPorts.roles i)).flatten.Sublist
      (portChunks h w k) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    have split : portChunks h w (k+1) = portChunks h w k ++ P455PaddedPorts.letters (matching h w k) := by
      simp [portChunks,List.range_succ]
    rw [split,List.replicate_succ',List.flatten_append]; simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    exact ih.append (port_sublist ((matching_cells size k i).mpr ix))

theorem enumerate (bs : List Bool) :
    (List.range bs.length).map (fun k => bs[k]?.getD false) = bs := by
  apply List.ext_getElem (by simp)
  intro j _ hj; simp [List.getElem?_eq_getElem hj]

theorem tag_chunk (x y : Nat) (b : Bool) :
    (phasePair b).map (token x y) = pair x y b := by cases b <;> rfl

theorem tokens {h w k : Nat} (size : 1<w*h) (tag : Nat → Tag)
    (length : ∀ i<w*h, (tag i).length=k) {i : Nat} (ix : i<w*h) :
    (P455CellClassFrames.phase (owner i) (mate i) (tag i)).Sublist (middle h w k tag) := by
  have fromTags := parts (List.range k)
      (fun j => pair (owner i) (mate i) ((tag i)[j]?.getD false)) (tagPhase (w*h) tag)
      (by intro j _; exact part (mutableCell (fun u => (tag u)[j]?.getD false)) (List.mem_range.mpr ix))
  have proj : (tag i).flatMap (pair (owner i) (mate i)) =
      (List.range k).flatMap (fun j => pair (owner i) (mate i) ((tag i)[j]?.getD false)) := by
    conv => lhs; arg 2; rw [← enumerate (tag i)]
    rw [List.flatMap_map,length i ix]
  rw [← proj] at fromTags
  have col := part P455PaddedPorts.roles ((columns_cells h w i).mpr ix)
  have mid := (ports size ix 5).append (fromTags.append col)
  have shape : P455CellClassFrames.phase (owner i) (mate i) (tag i) =
      (List.replicate 5 (P455PaddedPorts.roles i ++ P455PaddedPorts.roles i)).flatten ++
        ((tag i).flatMap (pair (owner i) (mate i)) ++ P455PaddedPorts.roles i) := by
    unfold P455CellClassFrames.phase fixedPhases
    simp only [List.map_append,List.map_flatMap, tag_chunk,List.append_assoc]
    rfl
  rw [shape]
  simpa only [middle,suffix,List.append_assoc] using mid

theorem role_small {i t a : Nat} (ix : i<t) (hr : a=owner i ∨ a=mate i) : a<2*t := by
  unfold owner mate at hr; omega

theorem names {h w : Nat} (size : 1<w*h) (k : Nat) (tag : Nat → Tag) (a : Nat)
    (mem : a∈middle h w k tag ++ tail (w*h)) : a<2*(w*h) := by
  have roleMem (j : Nat) (ix : j<w*h) (m : a∈P455PaddedPorts.roles j) :=
    role_small ix (by simpa [P455PaddedPorts.roles] using m : a=owner j ∨ a=mate j)
  have mutMem (f : Nat → Bool) (j : Nat) (ix : j<w*h) (m : a∈mutableCell f j) : a<2*(w*h) := by
    apply role_small ix
    cases b : f j <;> simpa [mutableCell,b,or_comm] using m
  simp only [middle,suffix,tail,portChunks,tagPhase,List.mem_append,List.mem_flatMap] at mem
  rcases mem with (⟨d,_,p⟩|(⟨_,_,j,inR,m⟩|⟨j,jc,m⟩))|⟨j,jr,m⟩
  · obtain ⟨j,mj,ma⟩ := List.mem_flatMap.mp p
    obtain ⟨block,inB,hj⟩ := List.mem_flatMap.mp mj
    have cell : j∈P455PaddedPorts.cells block := by simpa using hj
    exact roleMem j ((matching_cells size d j).mp (List.mem_flatMap.mpr ⟨block,inB,cell⟩)) ma
  · exact mutMem _ j (List.mem_range.mp inR) m
  · exact roleMem j ((columns_cells h w j).mp jc) m
  · exact mutMem _ j (List.mem_range.mp jr) m

def phases {h w k : Nat} {allow : Tag → Prop} (size : 1<w*h) (tag : Nat → Tag)
    (length : ∀ i<w*h, (tag i).length=k) (allowed : ∀ i<w*h,allow (tag i))
    :
    Phases (k+16) allow (w*h) (middle h w k tag) (tail (w*h)) where
  tag := tag
  length := fun i hi => by rw [length i hi]
  allowed := allowed
  tokens := fun _ hi => tokens size tag length hi
  finalPair := fun i hi => (P455CellClass.canonical_final (w*h) i hi) ▸ List.filter_sublist
  capped := P455PaddedWord.capped size tag _

end P455CellClassPadded

end

/- Begin Problem455PrefixMatching (from finite-semigroup-identity-bases). -/
section



namespace P455Prefix
open P455Quotient P455FirstRewrite P455Witness P455Structural Problem455.Slots
open P455DefectProjection (select_cap select_sub)
open Problem455Swap (Link)

def Changed (u v : Word) (a b : Nat) := select [a,b] u ≠ select [a,b] v

theorem changed_symm {u v a b} : Changed u v a b ↔ Changed u v b a := by
  unfold Changed; rw [select_swap a b u,select_swap a b v]

theorem subpair (keep w : Word) {a b : Nat} (ha : a ∈ keep) (hb : b ∈ keep) :
    select [a,b] (select keep w) = select [a,b] w :=
  select_sub _ _ _ (by simpa using And.intro ha hb)

theorem selected_change (keep : Word) {u v a b} (ha : a ∈ keep) (hb : b ∈ keep) :
    Changed (select keep u) (select keep v) a b ↔ Changed u v a b := by
  simp only [Changed,subpair keep _ ha hb]

theorem selected_edge (keep : Word) {r allow w a b} (ab : a ≠ b) (ha : a ∈ keep) (hb : b ∈ keep) :
    Edge (select keep w) r allow a b ↔ Edge w r allow a b := by
  rw [edge_iff ab,edge_iff ab,subpair keep _ ha hb]

theorem overlapping_projection {r allow ts u v a b c} (hr : 0 < r) (cap : Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v)
    (keep : Word) (small : keep.length ≤ 4) (ha : a∈keep) (hb : b∈keep) (hc : c∈keep)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (edit : Changed u v a b) (ec : Edge u r allow a c) :
    ∃ i j, Link r (select keep u) i j := by
  classical
  have eb := (changed_edges cap valid ab edit).1
  have overlap : Structural (select keep u) r allow := .inl ⟨⟨keep,small,
    fun _ m => by simpa only [decide_eq_true_eq] using (List.mem_filter.mp m).2⟩,
    a,b,c,ab,ac,bc,(selected_edge keep ab ha hb).mpr eb,(selected_edge keep ac ha hc).mpr ec⟩
  apply Classical.byContradiction; intro empty
  have cmp : P455SourceFamilies.Compressed r (select keep u) := fun i j l => empty ⟨i,j,l⟩
  have eq := P455StructuralReflection.literal_projection hr cap valid keep small overlap cmp
  have diff := (selected_change keep ha hb).mpr edit
  exact diff (congrArg (select [a,b]) eq)

theorem link_names {r w i j} (hr : 0 < r) (cap : Cap r w) (l : Link r w i j) : i∈w ∧ j∈w := by
  obtain ⟨x,y⟩ := link_counts cap l
  exact ⟨List.count_pos_iff.mp (x ▸ hr),List.count_pos_iff.mp (y ▸ hr)⟩

theorem neighbors_link {r allow ts u v a b c} (hr : 0 < r) (cap : Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (edit : Changed u v a b) (ec : Edge u r allow a c) :
    Link r (select [a,b,c] u) b c ∨ Link r (select [a,b,c] u) c b := by
  let k := [a,b,c]
  have cp := select_cap k cap
  obtain ⟨i,j,l⟩ := overlapping_projection hr cap valid k (by simp [k]) (by simp [k]) (by simp [k])
    (by simp [k]) ab ac bc edit ec
  have m := link_names hr cp l
  have hi : i ∈ k := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp m.1).2
  have hj : j ∈ k := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp m.2).2
  have p := edge_no_links cp ab ((selected_edge k ab (by simp [k]) (by simp [k])).mpr
    (changed_edges cap valid ab edit).1)
  have q := edge_no_links cp ac ((selected_edge k ac (by simp [k]) (by simp [k])).mpr ec)
  simp only [k,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;> subst i <;> subst j <;>
    first | exact (not_self hr cp l).elim | exact (p.1 l).elim | exact (p.2 l).elim |
      exact (q.1 l).elim | exact (q.2 l).elim | exact .inl l | exact .inr l

theorem split_four {r u a b c} (cap : Cap r u) (cmp : P455SourceFamilies.Compressed r u)
    (l : Link r (select [a,b,c] u) b c) :
    ∃ z, z ∉ [a,b,c] ∧ ¬ Link r (select [a,b,c,z] u) b c := by
  classical
  have count : u.count b = r := by
    have x := (link_counts (select_cap _ cap) l).1
    rwa [P455DefectProjection.select_count _ _ _ (by simp)] at x
  have miss : ∃ z, ¬ Link r (select [a,b,c,z] u) b c := by
    apply Classical.byContradiction; intro none
    apply cmp b c (link_of_triples cap count ?_)
    intro z
    have four : Link r (select [a,b,c,z] u) b c := Classical.byContradiction (fun f => none ⟨z,f⟩)
    have tri := link_project (select_cap _ cap) four [b,c,z] (by simp) (by simp)
    rwa [select_sub _ _ _ (by simp)] at tri
  obtain ⟨z,f⟩ := miss
  refine ⟨z,?_,f⟩
  intro old
  have eq : select [a,b,c,z] u = select [a,b,c] u := by
    unfold select; apply List.filter_congr; intro t _
    by_cases e : t=z
    · subst t; simp at old; simp [old]
    · simp [e]
  exact f (eq ▸ l)

theorem drop_four {a b c z} (fresh : z ∉ [a,b,c]) (w : Word) :
    dropName z (select [a,b,c,z] w) = select [a,b,c] w := by
  simp only [dropName,select,List.filter_filter]
  apply List.filter_congr; intro t _
  by_cases e : t=z
  · subst t; simp at fresh; simp [fresh]
  · simp [e]

/-- Any two changed neighbors ordered by first occurrence contain another
    changed neighbor strictly between them. The same actual four-name link
    is used on both sides via identity_link. -/
theorem intermediate_neighbor {r allow ts u v a b c} (hr : 0 < r) (cap : Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) (cmp : P455SourceFamilies.Compressed r u)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (eb : Changed u v a b) (ec : Changed u v a c)
    (order : u.idxOf b < u.idxOf c) :
    ∃ z, a≠z ∧ b≠z ∧ c≠z ∧ Changed u v a z ∧ u.idxOf b < u.idxOf z ∧ u.idxOf z < u.idxOf c := by
  let k := [a,b,c]
  have ecR := (changed_edges cap valid ac ec).1
  have base : Link r (select k u) b c := by
    rcases neighbors_link hr cap valid ab ac bc eb ecR with l|l
    · exact l
    · have rev := (first_select k u (by simp [k] : c∈k) (by simp [k] : b∈k)).mp
        (link_first hr (select_cap k cap) l)
      omega
  obtain ⟨z,fresh,bad⟩ := split_four cap cmp base
  let four := [a,b,c,z]
  let U := select four u
  let V := select four v
  have zne : z≠a ∧ z≠b ∧ z≠c := by simpa using fresh
  have ma : a∈four := by simp [four]
  have mb : b∈four := by simp [four]
  have mc : c∈four := by simp [four]
  have mz : z∈four := by simp [four]
  have cp : Cap r U := select_cap _ cap
  have id4 := select_valid _ four valid
  have vcap : Cap r V := fun t => P455CellClassBinary.exact_counts cp id4 t ▸ cp t
  have reverse : ¬ Link r U c b := by
    intro l
    have to3 := link_project cp l k (by simp [k]) (by simp [k])
    have eq : select k U = select k u := select_sub _ _ _ (by simp [k,four])
    exact no_opposite hr (select_cap k cap) base (eq ▸ to3)
  have forb := edge_no_links cp ab ((selected_edge four ab ma mb).mpr (changed_edges cap valid ab eb).1)
  have forc := edge_no_links cp ac ((selected_edge four ac ma mc).mpr ecR)
  obtain ⟨i,j,l⟩ := overlapping_projection hr cap valid four (by simp [four]) ma mb mc ab ac bc eb ecR
  have anchor : ∃ p, Link r U p z ∨ Link r U z p := by
    obtain ⟨pi,pj⟩ := link_names hr cp l
    have hi : i∈four := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp pi).2
    have hj : j∈four := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp pj).2
    simp only [four,List.mem_cons,List.not_mem_nil,or_false] at hi hj
    rcases hi with hi|hi|hi|hi <;> rcases hj with hj|hj|hj|hj <;> subst i <;> subst j <;>
      first | exact (not_self hr cp l).elim | exact (forb.1 l).elim | exact (forb.2 l).elim |
        exact (forc.1 l).elim | exact (forc.2 l).elim | exact (bad l).elim | exact (reverse l).elim |
        exact ⟨_,.inl l⟩ | exact ⟨_,.inr l⟩
  have dropped : dropName z U = select k u := drop_four fresh u
  obtain ⟨bz,zc⟩ := inserted_between hr cp (dropped ▸ base) bad anchor
  have bv := (identity_link hr cp id4 b z).mp bz
  have du := linked_shadow cp bz zne.2.1.symm ab.symm zne.1
  have dv := linked_shadow vcap bv zne.2.1.symm ab.symm zne.1
  have ch : Changed U V a z := by
    intro equal
    have e := congrArg (List.map (exchange b z)) ((select_swap z a U).trans (equal.trans (select_swap a z V)))
    rw [du,dv] at e
    exact (selected_change four ma mb).mpr eb ((select_swap a b U).trans (e.trans (select_swap b a V)))
  exact ⟨z,zne.1.symm,zne.2.1.symm,zne.2.2.symm,(selected_change four ma mz).mp ch,
    (first_select four u mb mz).mp (link_first hr cp bz),(first_select four u mz mc).mp (link_first hr cp zc)⟩

theorem disjoint_changes {r allow ts u v a b c} (hr : 0 < r) (cap : Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) (cmp : P455SourceFamilies.Compressed r u)
    (ab : a≠b) (ac : a≠c) (eb : Changed u v a b) (ec : Changed u v a c) : b=c := by
  classical
  by_cases bc : b=c
  · exact bc
  have no (d : Nat) : ∀ i j, u.idxOf j-u.idxOf i=d → a≠i → a≠j → i≠j →
      Changed u v a i → Changed u v a j → u.idxOf i < u.idxOf j → False := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j length ai aj ij ei ej order
      obtain ⟨z,az,iz,_,ez,lower,upper⟩ := intermediate_neighbor hr cap valid cmp ai aj ij ei ej order
      exact ih (u.idxOf z-u.idxOf i) (by omega) i z rfl ai az iz ei ez lower
  rcases neighbors_link hr cap valid ab ac bc eb (changed_edges cap valid ac ec).1 with l|l
  · have lt := (first_select [a,b,c] u (by simp : b∈[a,b,c]) (by simp : c∈[a,b,c])).mp
      (link_first hr (select_cap _ cap) l)
    exact (no _ b c rfl ab ac bc eb ec lt).elim
  · have lt := (first_select [a,b,c] u (by simp : c∈[a,b,c]) (by simp : b∈[a,b,c])).mp
      (link_first hr (select_cap _ cap) l)
    exact (no _ c b rfl ac ab (Ne.symm bc) ec eb lt).elim

end P455Prefix

end

/- Begin Problem455FlipFromWord (from finite-semigroup-identity-bases). -/
section



namespace P455FlipFromWord
open P455Witness P455Closure P455ChartSchedule P455Structural P455CellClassFrames Problem455.Slots
abbrev W := List Nat

theorem profile_head (x y : Nat) (tag : Tag) :
    profilePrefix x y tag = early x y ++ phase x y tag := by
  have tags : (tag.flatMap phasePair).map (token x y)=tag.flatMap (Problem455.Slots.pair x y) := by
    induction tag with
    | nil => rfl
    | cons c cs ih => cases c <;> simp [List.flatMap_cons,ih,phasePair,token,Problem455.Slots.pair]
  simp [profilePrefix,early,phase,fixedPhases,List.replicate_succ,tags,phasePair,token]

theorem literal {r allow} (n : Node) (pre post : W) (b : Bool)
    (cap : P455Closure.Cap r (pre++Problem455.Slots.pair n.owner n.mate b++post))
    (recProof : Holds r allow (fun _ _ => False) (pre++Problem455.Slots.pair n.owner n.mate b++post) (typedNode n))
    (clean : Closed (pre++Problem455.Slots.pair n.owner n.mate b++post) n.owner n.mate)
    (cx : pre.count n.owner=r-2) (cy : pre.count n.mate=r-2) :
    Nonempty (Literal r allow (pre++Problem455.Slots.pair n.owner n.mate b++post)
      (pre++Problem455.Slots.pair n.owner n.mate (!b)++post) n) := by
  let x := n.owner
  let y := n.mate
  let k := [x,y]
  obtain ⟨ne,len,allowed,b',pr⟩ := recProof
  have neq : x≠y := ne
  have projPair (c : Bool) : select k (Problem455.Slots.pair x y c)=Problem455.Slots.pair x y c := by
    cases c <;> simp [select,Problem455.Slots.pair,k]
  change select k (pre++Problem455.Slots.pair x y b++post)=profile x y n.tag b' at pr
  rw [select_append, select_append, projPair,profile,List.append_assoc] at pr
  have length : (select k pre).length=(profilePrefix x y n.tag).length := by
    rw [length_select_pair _ _ neq,profile_prefix_length]
    change pre.count n.owner + pre.count n.mate = 2*(14+n.tag.length)
    omega
  obtain ⟨headEq,tailEq⟩ := List.append_inj pr length
  obtain ⟨_,endEq⟩ := List.append_inj tailEq (by cases b <;> cases b' <;> rfl)
  obtain ⟨_,l,t,cut,lx,ly⟩ := clean
  have prefix₁ : (l++early x y) <+: (pre++Problem455.Slots.pair x y b++post) := ⟨t,cut.symm⟩
  have prefix₂ : pre <+: (pre++Problem455.Slots.pair x y b++post) :=
    ⟨_,(List.append_assoc ..).symm⟩
  have before : (l++early x y) <+: pre := by
    rcases List.prefix_or_prefix_of_prefix prefix₁ prefix₂ with yes|reverse
    · exact yes
    · obtain ⟨u,eq⟩ := reverse
      have h := congrArg (List.count x) eq
      have nl : l.count x=0 := List.count_eq_zero.mpr lx
      have small : (early x y).count x=3 := by simp [early,List.count_cons,neq,Ne.symm neq]
      simp only [List.count_append,nl,small,Nat.zero_add] at h
      change pre.count x=r-2 at cx; omega
  obtain ⟨m,meq⟩ := before
  have erase : select k l=[] := select_nil _ _ (fun z mem h => by
    rcases (show z=x ∨ z=y by simpa [k] using h) with rfl|rfl
    · exact lx mem
    · exact ly mem)
  have fixedEarly : select k (early x y)=early x y := by simp [select,k,early]
  rw [← meq,select_append,select_append,erase,fixedEarly,List.nil_append,profile_head] at headEq
  have mid := List.append_cancel_left headEq
  have subM : (phase x y n.tag).Sublist m := mid ▸ List.filter_sublist ..
  have subZ : [x,y].Sublist post := endEq ▸ List.filter_sublist ..
  have cc : P455Closure.Cap r (displayed l x y m post false) := by
    intro a
    have h := cap a
    have eq (c : Bool) : (Problem455.Slots.pair x y c).count a =
        (Problem455.Slots.pair x y false).count a := by
      cases c <;> simp [Problem455.Slots.pair,List.count_cons,Nat.add_comm,Nat.add_left_comm]
    change (pre++Problem455.Slots.pair x y b++post).count a ≤ r at h
    simp only [← meq,displayed,List.count_append,eq b] at h ⊢
    exact h
  obtain ⟨f,h,hp,hq,hf,words⟩ := from_phases neq n.tag len allowed l m post subM subZ cc
  refine ⟨⟨f,b,l,h,hp,hq,hf,?_,?_⟩⟩ <;>
    simpa only [x,y,displayed,meq] using (words _)

end P455FlipFromWord

end

/- Begin Problem455CellClassGrid (from finite-semigroup-identity-bases). -/
section

/- Recover exact directional neighbors in the literal rectangle word.
   Coordinates and type tags are inferred for arbitrary records. -/
namespace P455CellClassGrid
open P455RectangleRank P455PaddedMatchings P455PaddedTiles P455PaddedWord P455Witness
open P455CellClassClean P455CellClassFrames P455SlotSaturation P455GridRows Problem455.Slots
noncomputable section
variable {n w h : Nat} {M : MachineTable n}

def labels (R : Rectangle M w h) := tagAt w R.tag

theorem label_at (R : Rectangle M w h) {y x : Nat} (_hy : y<h) (hx : x<w) :
    labels R (idAt w y x) = R.tag y x := tag_id R.tag hx

def zero (R : Rectangle M w h) := text h w (widthCode n) (labels R) (constant false)
def cell (R : Rectangle M w h) (y x : Nat) := node (labels R) (idAt w y x)
abbrev H (R : Rectangle M w h) := Holds (widthCode n+16) (allowed M) noMark (zero R)

theorem coordinates {R : Rectangle M w h} {y x : Nat} (hy : y<h) (hx : x<w) :
    (cell R y x).tag = R.tag y x := label_at R hy hx

def literal_phases (R : Rectangle M w h) (size : 1<w*h) :
    Phases (widthCode n+16) (allowed M) (w*h) (middle h w (widthCode n) (labels R)) (tail (w*h)) := by
  have yes (i : Nat) (ix : i<w*h) : allowed M (labels R i) := by
    obtain ⟨y,hy,x,hx,rfl⟩ := id_covers ix
    rw [label_at R hy hx]; exact R.eligible y hy x hx
  exact P455CellClassPadded.phases size (labels R) (fun i ix => by
    obtain ⟨tile,eq,_⟩ := yes i ix; rw [← eq,code_length]) yes

theorem cell_typed (R : Rectangle M w h) (size : 1<w*h) {i : Nat} (ix : i<w*h) :
    H R (typedNode (node (labels R) i)) := typed_cell (literal_phases R size) (constant false) ix noMark

theorem any_record (R : Rectangle M w h) (size : 1<w*h) (u : Node) (read : H R (typedNode u)) :
    ∃ y<h, ∃ x<w,u=cell R y x := by
  obtain ⟨i,ix,own,mate⟩ := record_roles (constant false) (P455CellClassPadded.names size _ _)
    (P455CellClass.canonical_final _) u read
  have equal := P455PortUnique.node_unique u (node (labels R) i) own mate read (cell_typed R size ix)
  obtain ⟨y,hy,x,hx,eq⟩ := id_covers ix
  exact ⟨y,hy,x,hx,by simpa [cell,eq] using equal⟩

structure Orders (R : Rectangle M w h) : Prop where
  early : ∀ i<w*h,∀ j<w*h,i≠j → H R (earlyDisjoint (P455PaddedPorts.roles i) (P455PaddedPorts.roles j))
  column : ∀ y<h,∀ x, x+1<w → H R (earlier (owner (idAt w y x)) (13+widthCode n)
      (owner (idAt w y (x+1))) (13+widthCode n))
  first : ∀ i j, i<j → j<w*h → H R (earlier (owner i) 0 (owner j) 0)

theorem orders (R : Rectangle M w h) (size : 1<w*h) : Orders R :=
  ⟨fun _ hi _ hj ne => early_groups size (labels R) (constant false) (allowed M) noMark ne hi hj,
   fun _ hy _ slope => column_order size (labels R) (constant false) (allowed M) noMark hy slope,
   fun _ _ lt hj => first_owner size (labels R) (constant false) (allowed M) noMark lt hj⟩

theorem port {R : Rectangle M w h} (size : 1<w*h) (ord : Orders R) (p : Fin 5) {i j}
    (lt : i<w*h) (jt : j<w*h) (ne : i≠j) :
    H R (orientedPort p.val (node (labels R) i) (node (labels R) j)) ↔
      P455PaddedPorts.Block.pair i j ∈ matching h w p.val := by
  have iff := port_iff (k:=widthCode n) size (labels R) (constant false) (allowed M) noMark p ne lt jt
  exact ⟨fun r => (iff.mp r).2.2.2,fun yes => iff.mpr
    ⟨cell_typed R size lt,cell_typed R size jt,ord.early i lt j jt ne,yes⟩⟩

theorem codeLen (R : Rectangle M w h) {y x : Nat} (hy : y<h) (hx : x<w) :
    (cell R y x).tag.length=widthCode n := by
  obtain ⟨tile,eq,_⟩ := R.eligible y hy x hx; rw [coordinates hy hx,← eq,code_length]

theorem right_iff (R : Rectangle M w h) (size : 1<w*h) (ord : Orders R) {y x v z : Nat}
    (hy : y<h) (hx : x<w) (hv : v<h) (hz : z<w) :
    H R (rightward (system n) (cell R y x) (cell R v z)) ↔ y=v ∧ x+1=z := by
  let i := idAt w y x
  let j := idAt w v z
  have li : i<w*h := id_bound hy hx
  have lj : j<w*h := id_bound hv hz
  have col : (system n).oddColumn (cell R y x).tag=odd x := (coordinates hy hx) ▸ (R.flags y hy x hx).2.2.2.2.2
  let p : Fin 5 := ⟨if odd x then 1 else 0,by split <;> decide⟩
  have matchId : matching h w p.val=horizontal h w (odd x) := by cases e : odd x <;> simp [p,matching,e]
  have edges : H R (orientedPort p.val (cell R y x) (cell R v z)) → i≠j →
      P455PaddedPorts.Block.pair i j ∈ horizontal h w (odd x) := by
    intro read ne; rw [← matchId]; exact (port size ord p li lj ne).mp read
  constructor
  · rintro ⟨horiz,read,_,_⟩
    have ne : i≠j := by
      intro eq; obtain ⟨rfl,rfl⟩ := id_inj hx hz eq
      obtain ⟨a,b,pa,pb,good⟩ := horiz
      have same := code_inj (pa.trans pb.symm)
      exact good.2.2.2.2.2.1 (congrArg Tile.oddColumn same)
    rw [col] at read
    obtain ⟨Y,_,X,Xp,_,e1,e2⟩ := (horizontal_edge ..).mp (edges read ne)
    obtain ⟨yy,xx⟩ := id_inj hx (show X<w by omega) e1
    obtain ⟨vv,zz⟩ := id_inj hz Xp e2
    omega
  · rintro ⟨rfl,rfl⟩
    have ne : i≠j := fun eq => by obtain ⟨_,err⟩ := id_inj hx hz eq; omega
    have has : P455PaddedPorts.Block.pair i j ∈ horizontal h w (odd x) :=
      (horizontal_edge ..).mpr ⟨y,hy,x,hz,rfl,rfl,rfl⟩
    have read := (port size ord p li lj ne).mpr (matchId ▸ has)
    refine ⟨?_,?_,?_,True.intro⟩
    · change (system n).horizontal _ _; rw [coordinates hy hx,coordinates hy hz]; exact R.right y hy x hz
    · change H R (orientedPort _ _ _); rw [col]; exact read
    · rw [codeLen R hy hx]; exact ord.column y hy x hz

theorem down_iff (R : Rectangle M w h) (size : 1<w*h) (ord : Orders R) {y x v z : Nat}
    (hy : y<h) (hx : x<w) (hv : v<h) (hz : z<w) :
    H R (downward (system n) (cell R y x) (cell R v z)) ↔ y+1=v ∧ x=z := by
  let i := idAt w y x
  let j := idAt w v z
  have li : i<w*h := id_bound hy hx
  have lj : j<w*h := id_bound hv hz
  have row : (system n).oddRow (cell R y x).tag=odd y := (coordinates hy hx) ▸ (R.flags y hy x hx).2.2.2.2.1
  let p : Fin 5 := ⟨if odd y then 3 else 2,by split <;> decide⟩
  have matchId : matching h w p.val=vertical h w (odd y) := by cases e : odd y <;> simp [p,matching,e]
  constructor
  · rintro ⟨vert,read⟩
    have ne : i≠j := by
      intro eq; obtain ⟨rfl,rfl⟩ := id_inj hx hz eq
      obtain ⟨a,b,pa,pb,good⟩ := vert
      have same := code_inj (pa.trans pb.symm)
      exact good.2.2.2.2.2.1 (congrArg Tile.oddRow same)
    rw [row] at read
    have has := (port size ord p li lj ne).mp read
    rw [matchId] at has
    obtain ⟨X,_,Y,Yp,_,e1,e2⟩ := (vertical_edge ..).mp has
    obtain ⟨yy,xx⟩ := id_inj hx (by assumption) e1
    obtain ⟨vv,zz⟩ := id_inj hz (by assumption) e2
    omega
  · rintro ⟨rfl,rfl⟩
    have ne : i≠j := fun eq => by obtain ⟨err,_⟩ := id_inj hx hz eq; omega
    have has : P455PaddedPorts.Block.pair i j ∈ vertical h w (odd y) :=
      (vertical_edge ..).mpr ⟨x,hx,y,hv,rfl,rfl,rfl⟩
    refine ⟨?_,?_⟩
    · change (system n).vertical _ _; rw [coordinates hy hx,coordinates hv hx]; exact R.down y hv x hx
    · change H R (orientedPort _ _ _); rw [row]; exact (port size ord p li lj ne).mpr (matchId ▸ has)

theorem functional {R : Rectangle M w h} (size : 1<w*h) (ord : Orders R) :
    Ports (widthCode n+16) (allowed M) (system n) (zero R) := by
  intro a recProof d b c nb nc
  obtain ⟨y,hy,x,hx,rfl⟩ := any_record R size a recProof
  obtain ⟨v,hv,z,hz,rfl⟩ := any_record R size b (P455Paths.neighbor_target_record nb)
  obtain ⟨s,hs,q,hq,rfl⟩ := any_record R size c (P455Paths.neighbor_target_record nc)
  have positions : v=s ∧ z=q := by
    cases d with
    | right =>
      have := (right_iff R size ord hy hx hv hz).mp nb
      have := (right_iff R size ord hy hx hs hq).mp nc
      omega
    | left =>
      have := (right_iff R size ord hv hz hy hx).mp nb
      have := (right_iff R size ord hs hq hy hx).mp nc
      omega
    | down =>
      have := (down_iff R size ord hy hx hv hz).mp nb
      have := (down_iff R size ord hy hx hs hq).mp nc
      omega
    | up =>
      have := (down_iff R size ord hv hz hy hx).mp nb
      have := (down_iff R size ord hs hq hy hx).mp nc
      omega
  rw [positions.1,positions.2]

end
end P455CellClassGrid

end

/- Begin Problem455PrefixIsolation (from finite-semigroup-identity-bases). -/
section



namespace P455Prefix
open P455Quotient P455FirstRewrite P455Witness P455Structural Problem455.Slots
open Problem455Swap (Link)
open P455DefectProjection (select_cap)

theorem linked_changes {r b c a} {u v : Word} (cu : Cap r u) (cv : Cap r v)
    (ul : Link r u b c) (vl : Link r v b c) (bc : b≠c) (ba : b≠a) (ca : c≠a) :
    Changed u v b a ↔ Changed u v c a := by
  have hu := linked_shadow cu ul bc ba ca
  have hv := linked_shadow cv vl bc ba ca
  let d := exchange b c
  have dd : d ∘ d = id := by
    funext y; by_cases x : y=b <;> by_cases z : y=c <;> simp_all [d,exchange,Function.comp_def,Ne.symm]
  have inj (t s : Word) (h : t.map d = s.map d) : t=s := by
    have both := congrArg (List.map d) h
    simpa only [List.map_map,dd,List.map_id_fun,id_eq] using both
  constructor
  · intro changed equal
    exact changed (hu.symm.trans ((congrArg (List.map d) equal).trans hv))
  · intro changed equal
    apply changed; apply inj; rw [show (select [c,a] u).map d=select [b,a] u from hu,
      show (select [c,a] v).map d=select [b,a] v from hv,equal]

theorem edge_ne {r allow u a c} (e : Edge u r allow a c) : a≠c := by
  rcases e with ⟨_,h,_,_,_⟩|⟨_,h,_,_,_⟩
  · exact h
  · exact Ne.symm h

theorem incident_record {r allow ts u v a b c} (hr : 0 < r) (cap : Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) (cmp : P455SourceFamilies.Compressed r u)
    (ab : a≠b) (eb : Changed u v a b) (ec : Edge u r allow a c) : b=c := by
  by_cases bc : b=c
  · exact bc
  have ac := edge_ne ec
  let k := [a,b,c]
  have ma : a∈k := by simp [k]
  have mb : b∈k := by simp [k]
  have mc : c∈k := by simp [k]
  have id3 := select_valid _ k valid
  have cu := select_cap k cap
  have cv : Cap r (select k v) := fun t => P455CellClassBinary.exact_counts cu id3 t ▸ cu t
  have left := changed_symm.mp ((selected_change k ma mb).mpr eb)
  have right : Changed (select k u) (select k v) c a := by
    rcases neighbors_link hr cap valid ab ac bc eb ec with l|l
    · exact (linked_changes cu cv l ((identity_link hr cu id3 b c).mp l) bc ab.symm ac.symm).mp left
    · exact (linked_changes cu cv l ((identity_link hr cu id3 c b).mp l) (Ne.symm bc) ac.symm ab.symm).mpr left
  exact disjoint_changes hr cap valid cmp ab ac eb ((selected_change k ma mc).mp (changed_symm.mpr right))

theorem isolated_pair {r allow ts u v a b} (hr : 0 < r) (cap : Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) (cmp : P455SourceFamilies.Compressed r u)
    (ab : a≠b) (edit : Changed u v a b) :
    (∀ c, Edge u r allow a c → b=c) ∧ (∀ c, Edge u r allow b c → a=c) :=
  ⟨fun _ recProof => incident_record hr cap valid cmp ab edit recProof,
   fun _ recProof => incident_record hr cap valid cmp ab.symm (changed_symm.mp edit) recProof⟩

end P455Prefix

end

/- Begin Problem455ImmutablePrivate (from finite-semigroup-identity-bases). -/
section

/- Protected literal factors pass to a mixed evaluation of the indexed
   adjacent-swap layout. The target is an arbitrary actual word. -/
namespace P455ImmutablePrivate
open P455Structural Problem455.Slots
abbrev W := List Nat
def initial (a b : Nat) : List Event := [(a,0),(a,1),(b,0),(a,2),(b,1),(b,2)]

theorem stamp_length (n : Nat → Nat) (w : W) : (stamp n w).length=w.length := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih => simp [stamp,ih]

theorem read_names (n : Nat → Nat) (w : W) : (stamp n w).map Prod.fst=w := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih => simp [stamp,ih]

theorem stamp_low {n : Nat → Nat} {w : W} {a i : Nat} (m : (a,i)∈stamp n w) : n a≤i := by
  induction w generalizing n with
  | nil => contradiction
  | cons b w ih =>
    rcases List.mem_cons.mp m with h|h
    · cases h; exact Nat.le_refl _
    · have lower := ih h
      simp only [advance] at lower; omega

theorem whole_core {a b : Nat} (ne : a≠b) (l : W) (ax : a∉l) (bx : b∉l) (q : W) :
    events (l++early a b++q) = events l ++ (initial a b ++ stamp (advance (fun _ => 0) (l++early a b)) q) := by
  have la := List.count_eq_zero.mpr ax
  have lb := List.count_eq_zero.mpr bx
  simp [events,stamp_append,initial,early,stamp,advance,List.count_cons,ne,Ne.symm ne,la,lb]
  simp only [advance_append,List.append_assoc,List.singleton_append,List.nil_append]
  rfl

theorem prefix_of_reads {α : Type} (xs ys : List α)
    (same : ∀ (i : Nat) (e : α), xs[i]?=some e → ys[i]?=some e) : xs <+: ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have first := same 0 a rfl
    cases ys with
    | nil => contradiction
    | cons b ys =>
      have ab : b=a := Option.some.inj first
      subst b
      obtain ⟨q,eq⟩ := ih ys (fun i e h => same (i+1) e h)
      exact ⟨q,congrArg (List.cons a) eq⟩

/-- Agreement only at the original *immutable* events suffices. This
    covers partially flipped layouts and avoids assuming the target
    remains closed or even capped. -/
theorem closed_transport {r : Nat} {u v : W} {a b : Nat} (hr : 5≤r)
    (closed : Closed u a b)
    (agree : ∀ (i : Nat) (e : Event), (events u)[i]?=some e → e.2≠r-2 → (events v)[i]?=some e) :
    Closed v a b := by
  obtain ⟨ne,l,q,eu,ax,bx⟩ := closed
  let old := initial a b
  have core := whole_core ne l ax bx q
  have atNew (j : Nat) (e : Event) (someE : old[j]?=some e) :
      (events v)[l.length+j]?=some e := by
    obtain ⟨bound,fnd⟩ := List.getElem?_eq_some_iff.mp someE
    have mem : e ∈ old := fnd ▸ List.getElem_mem bound
    have small : e.2≤2 := by
      simp only [old,initial,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h|h|h|h|h|h <;> rw [h] <;> simp
    apply agree _ _ _ (by omega)
    rw [eu,core,List.getElem?_append_right (by
      change (stamp (fun _ => 0) l).length ≤ l.length+j
      rw [stamp_length]; omega)]
    simp only [events,stamp_length,Nat.add_sub_cancel_left]
    exact (List.getElem?_append_left bound).trans someE
  have vlen : l.length<v.length := by
    have m := atNew 0 (a,0) rfl
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp m
    simpa [events,stamp_length] using lt
  let low := v.take l.length
  let hi := v.drop l.length
  have split : low++hi=v := List.take_append_drop .. 
  have ll : (stamp (fun _ => 0) low).length=l.length := by
    simp [stamp_length,low,Nat.min_eq_left (Nat.le_of_lt vlen)]
  have tail : old <+: stamp (advance (fun _ => 0) low) hi := by
    apply prefix_of_reads
    intro i e got
    have m := atNew i e got
    change (stamp (fun _ => 0) v)[l.length+i]?=some e at m
    rw [←split,stamp_append,List.getElem?_append_right (by omega),ll] at m
    simpa only [show l.length+i-l.length=i by omega] using m
  obtain ⟨z,ez⟩ := tail
  have lowFirst (c : Nat) (h : (c,0) ∈ old) : c∉low := by
    have m : (c,0)∈stamp (advance (fun _ => 0) low) hi := ez ▸ List.mem_append_left z h
    have le := stamp_low m
    change 0+low.count c≤0 at le
    exact List.count_eq_zero.mp (by omega)
  have fst := congrArg (List.map Prod.fst) ez
  simp only [List.map_append,read_names] at fst
  change early a b ++ List.map Prod.fst z = hi at fst
  exact ⟨ne,low,z.map Prod.fst,by rw [←split,←fst]; simp [List.append_assoc],
    lowFirst a (by simp [old,initial]),lowFirst b (by simp [old,initial])⟩

end P455ImmutablePrivate

end

/- Begin Problem455CellClassHalting (from finite-semigroup-identity-bases). -/
section




namespace P455CellClassHalting
open P455RectangleRank P455PaddedMatchings P455PaddedTiles P455PaddedWord P455Witness
open P455CellClassGrid P455CellClassClean P455CellClassSnake P455SlotSaturation P455GridRows
variable {n w h : Nat} {M : MachineTable n}

def cert (R : Rectangle M w h) (y x v z : Nat) : EdgeCertificate :=
  ⟨cell R y x,cell R v z,cell R y (x+1),cell R y (x-1),cell R (y+1) x,cell R (y-1) x,cell R (y+1) (x+1)⟩

theorem guard {R : Rectangle M w h} {b : Bool} {q : Query}
    (met : b=true → H R q) : H R (flagQ b q) := by
  cases b <;> first | exact True.intro | exact met rfl

theorem local_grid (R : Rectangle M w h) (size : 1<w*h) {y x : Nat} (hy : y<h) (hx : x<w)
    (v z : Nat) : H R (localCert (system n) (cert R y x v z)) := by
  have flags := R.flags y hy x hx
  rw [← coordinates (R:=R) hy hx] at flags
  let a := cell R y x
  have right (on : (!(system n).right a.tag) = true) : x+1<w := by
    by_cases e : x+1=w
    · change (!(system n).right (cell R y x).tag) = true at on; rw [flags.2.1] at on; simp [e] at on
    · omega
  have left (on : (!(system n).left a.tag) = true) : 0<x := by
    by_cases e : x=0
    · change (!(system n).left (cell R y x).tag) = true at on; rw [flags.1] at on; simp [e] at on
    · omega
  have down (on : (!(system n).bottom a.tag) = true) : y+1<h := by
    by_cases e : y+1=h
    · change (!(system n).bottom (cell R y x).tag) = true at on; rw [flags.2.2.2.1] at on; simp [e] at on
    · omega
  have up (on : (!(system n).top a.tag) = true) : 0<y := by
    by_cases e : y=0
    · change (!(system n).top (cell R y x).tag) = true at on; rw [flags.2.2.1] at on; simp [e] at on
    · omega
  let ord := orders R size
  refine ⟨guard (fun on => (right_iff R size ord hy hx hy (right on)).mpr ⟨rfl,rfl⟩),
    guard (fun on => (right_iff R size ord hy (by have := left on; omega) hy hx).mpr
      ⟨rfl,by have := left on; omega⟩),
    guard (fun on => (down_iff R size ord hy hx (down on) hx).mpr ⟨rfl,rfl⟩),
    guard (fun on => (down_iff R size ord (by have := up on; omega) hx hy hx).mpr
      ⟨by have := up on; omega,rfl⟩),guard ?_,True.intro⟩
  intro on; obtain ⟨rr,dd⟩ := Bool.and_eq_true_iff.mp on
  exact ⟨(down_iff R size ord hy (right rr) (down dd) (right rr)).mpr ⟨rfl,rfl⟩,
    (right_iff R size ord (down dd) hx (down dd) (right rr)).mpr ⟨rfl,rfl⟩⟩

theorem end_flag (R : Rectangle M w h) {y x} (hy : y<h) (hx : x<w) :
    endOfRow (system n) (cell R y x) = (if odd y then decide (x=0) else decide (x+1=w)) := by
  have f := R.flags y hy x hx
  simp [endOfRow,coordinates hy hx,f.1,f.2.1,f.2.2.2.2.1]

theorem next_grid (R : Rectangle M w h) (size : 1<w*h) {i : Nat} (lt : i+1<w*h) :
    At (widthCode n+16) (allowed M) (system n) (zero R) i (i+1) := by
  obtain ⟨y,hy,x,hx,v,hv,z,hz,si,sj,next⟩ := stepping lt
  let e := cert R y x v z
  have readA : H R (typedNode e.a) := cell_typed R size (id_bound hy hx)
  have readB : H R (typedNode e.b) := cell_typed R size (id_bound hv hz)
  have early := (orders R size).first i (i+1) (by omega) lt
  have go : H R (earlier e.a.owner 0 e.b.owner 0) := by
    simpa only [e,cert,cell,node,si,sj] using early
  have f := R.flags y hy x hx
  have finish := end_flag R hy hx
  change endOfRow (system n) e.a = _ at finish
  have row : (system n).oddRow e.a.tag=odd y := by change (system n).oddRow (cell R y x).tag=_; rw [coordinates hy hx,f.2.2.2.2.1]
  have bot : (system n).bottom e.a.tag=decide (y+1=h) := by change (system n).bottom (cell R y x).tag=_; rw [coordinates hy hx,f.2.2.2.1]
  refine ⟨e,congrArg owner si,congrArg mate si,congrArg owner sj,congrArg mate sj,readA,readB,
    local_grid R size hy hx v z,?_⟩
  rcases next with ⟨par,rows,cols⟩|⟨par,rows,prev⟩|⟨rows,cols,endRow⟩
  · subst v; subst z
    have st : endOfRow (system n) e.a=false := by rw [finish]; simp [par,show x+1≠w by omega]
    simp only [chosenSuccessor,st,Bool.false_and,Bool.false_eq_true,if_false,row,par]
    exact ⟨rfl,go⟩
  · subst v
    have st : endOfRow (system n) e.a=false := by rw [finish]; simp [par,show x≠0 by omega]
    have pred : x-1=z := by omega
    simp only [chosenSuccessor,st,Bool.false_and,Bool.false_eq_true,if_false,row,par,if_true]
    exact ⟨by change cell R y (x-1) = cell R y z; rw [pred],go⟩
  · subst v; subst z
    have st : endOfRow (system n) e.a=true := by
      cases par : odd y <;> simp [rowEnd,par] at endRow <;> rw [finish] <;> simp [par,endRow]
    have nb : (system n).bottom e.a.tag=false := by rw [bot]; simp [show y+1≠h by omega]
    simp only [chosenSuccessor,st,nb,Bool.true_and,Bool.false_eq_true,if_false,if_true]
    exact ⟨rfl,go⟩

theorem wrap_grid (R : Rectangle M w h) (size : 1<w*h) :
    At (widthCode n+16) (allowed M) (system n) (zero R) (w*h-1) 0 := by
  obtain ⟨y,hy,x,hx,bottom,endRow,si⟩ := last_cell (show 0<w*h by omega)
  let e := cert R y x 0 0
  have top := R.positiveH; have left := R.positiveW
  have f := R.flags y hy x hx
  have z := R.flags 0 top 0 left
  have first := first_id w
  have readA : H R (typedNode e.a) := cell_typed R size (id_bound hy hx)
  have readB : H R (typedNode e.b) := cell_typed R size (id_bound top left)
  have st : endOfRow (system n) e.a=true := by
    change endOfRow (system n) (cell R y x)=true; rw [end_flag R hy hx]
    cases par : odd y <;> simp [rowEnd,par] at endRow <;> simp [par,endRow]
  have bot : (system n).bottom e.a.tag=true := by
    change (system n).bottom (cell R y x).tag = true; rw [coordinates hy hx,f.2.2.2.1]; simp [bottom]
  have boundI := id_bound hy hx
  have boundJ := id_bound top left
  have ne : idAt w y x ≠ idAt w 0 0 := by rw [si,first]; omega
  have active : H R (orientedPort 4 e.a e.b) := by
    apply (port size (orders R size) (4 : Fin 5) boundI boundJ ne).mpr
    exact (wrap_edge ..).mpr ⟨si,first⟩
  have go : H R (earlier e.b.owner 0 e.a.owner 0) := by
    apply (orders R size).first _ _ _ boundI
    rw [first,si]; omega
  refine ⟨e,congrArg owner si,congrArg mate si,congrArg owner first,congrArg mate first,
    readA,readB,local_grid R size hy hx 0 0,?_⟩
  simp only [chosenSuccessor,st,bot,Bool.true_and,if_true,allQ,Holds]
  refine ⟨?_,.inl active,go,True.intro⟩
  change ((system n).top (cell R 0 0).tag && (system n).left (cell R 0 0).tag &&
    !(system n).oddRow (cell R 0 0).tag && !(system n).oddColumn (cell R 0 0).tag)=true
  rw [coordinates top left,z.1,z.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2]
  decide

noncomputable def data (R : Rectangle M w h) (size : 1<w*h) :
    Data (widthCode n+16) (allowed M) (system n) (w*h) (middle h w (widthCode n) (labels R)) (tail (w*h)) :=
  ⟨literal_phases R size,P455CellClassPadded.names size _ _,P455CellClass.canonical_final _,
    small_slots size _ _,functional size (orders R size),fun _ hi => next_grid R size hi,fun _ => wrap_grid R size⟩

/-- One fixed monoid for every padding. The only input is an accepting
    finite-table run with the stated stationary last update and proper
    initial markers. No existential word layout, query or identity is
    supplied by the caller. -/
theorem no_basis_of_run {s : Nat} (run : Run M w s) (basis : List (List Nat × List Nat))
    (sound : ∀ u v, (u,v) ∈ basis → (P455FullSingleton.model (widthCode n+16) (allowed M) (system n)).Valid u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (P455FullSingleton.model (widthCode n+16) (allowed M) (system n)).Valid U V ∧
      ¬ P455FirstRewrite.Derives (fun u v => (u,v) ∈ basis) U V := by
  apply P455CellClassClean.no_basis (by omega) _ basis sound
  intro k
  obtain ⟨height,_,big,⟨R⟩⟩ := unbounded run (k+2)
  have size : 1<w*height := by omega
  exact ⟨w*height,middle height w (widthCode n) (labels R),tail (w*height),by omega,⟨data R size⟩⟩

end P455CellClassHalting

end

/- Begin Problem455PrefixCatalogue (from finite-semigroup-identity-bases). -/
section



namespace P455ChartBuild
open P455Quotient P455Witness P455FirstRewrite P455Prefix P455WordChart P455Uncrossed
open Problem455.Slots P455SlotSaturation
abbrev W := List Nat

def book (r : Nat) (u : W) : List Node :=
  u.flatMap (fun a => u.flatMap (fun b => (Problem455Finite.wordsUpTo [false,true] r).map (fun t => ⟨a,b,t⟩)))

theorem listed {r allow u n} (typed : Holds r allow noMark u (typedNode n)) : n∈book r u := by
  obtain ⟨_,len,_,bit,eq⟩ := typed
  have mem (c : Nat) (hc : c∈profile n.owner n.mate n.tag bit) : c∈u :=
    (List.mem_filter.mp (eq ▸ hc : c∈select [n.owner,n.mate] u)).1
  obtain ⟨a,b,t⟩ := n
  refine List.mem_flatMap.mpr ⟨a,mem _ (by simp [profile,profilePrefix]),List.mem_flatMap.mpr
    ⟨b,mem _ (by simp [profile,profilePrefix]),List.mem_map.mpr ⟨t,?_,rfl⟩⟩⟩
  apply Problem455Finite.covered
  · dsimp at len; omega
  · intro x _; cases x <;> simp

theorem index_unique {α : Type} [DecidableEq α] (t : List α) {a b : α}
    (ma : a∈t) (mb : b∈t) (h : t.idxOf a=t.idxOf b) : a=b := by
  induction t with
  | nil => contradiction
  | cons c t ih =>
    by_cases ca : c=a <;> by_cases cb : c=b
    · exact ca.symm.trans cb
    · subst c; simp [List.idxOf_cons,cond_eq_if,beq_iff_eq,cb,Ne.symm cb] at h
    · subst c; simp [List.idxOf_cons,cond_eq_if,beq_iff_eq,ca,Ne.symm ca] at h
    · exact ih ((List.mem_cons.mp ma).resolve_left (Ne.symm ca))
        ((List.mem_cons.mp mb).resolve_left (Ne.symm cb))
        (by simpa [List.idxOf_cons,cond_eq_if,beq_iff_eq,ca,cb,Ne.symm] using h)

noncomputable def nodes (r : Nat) (u : W) (i : Nat) : Node := by
  classical
  exact if h : ∃ n ∈ book r u, (book r u).idxOf n=i then h.choose else ⟨0,0,[]⟩

theorem node_index {r u n} (m : n∈book r u) : nodes r u ((book r u).idxOf n) = n := by
  classical
  have h : ∃ y∈book r u, (book r u).idxOf y=(book r u).idxOf n := ⟨n,m,rfl⟩
  simp only [nodes,dif_pos h]
  exact index_unique _ h.choose_spec.1 m h.choose_spec.2

theorem index_node {r allow u v i} (ok : Holds r allow noMark v (typedNode (nodes r u i))) :
    (book r u).idxOf (nodes r u i)=i := by
  classical
  by_cases h : ∃ n∈book r u, (book r u).idxOf n=i
  · simpa only [nodes,dif_pos h] using h.choose_spec.2
  · have bad := ok.1
    simp [nodes,h] at bad

def readBit (w : W) (n : Node) : Bool :=
  decide (select [n.owner,n.mate] w=profile n.owner n.mate n.tag true)

theorem read_actual {w n bit} (ne : n.owner≠n.mate)
    (h : select [n.owner,n.mate] w = profile n.owner n.mate n.tag bit) : readBit w n=bit := by
  cases bit <;> simp_all [readBit,profile,pair]

theorem actual_read {r allow w n} (typed : Holds r allow noMark w (typedNode n)) :
    select [n.owner,n.mate] w = profile n.owner n.mate n.tag (readBit w n) := by
  obtain ⟨b,h⟩ := typed.2.2.2; rw [read_actual typed.1 h,h]

structure PairInfo (r : Nat) (allow : Tag → Prop) (u v : W) (i : Nat) (x y : Event) : Prop where
  roles : (x.1=(nodes r u i).owner ∧ y.1=(nodes r u i).mate) ∨
    (y.1=(nodes r u i).owner ∧ x.1=(nodes r u i).mate)
  typedU : Holds r allow noMark u (typedNode (nodes r u i))
  typedV : Holds r allow noMark v (typedNode (nodes r u i))
  bits : readBit v (nodes r u i) = !readBit u (nodes r u i)
  mutable : x.2=r-2 ∧ y.2=r-2

theorem label_pair {r allow ts u v} (cap : Cap r u) (valid : (P455FullSingleton.model r allow ts).Valid u v)
    (x y : Event) (hx : P455ChangedEvents.Mates u v r x y) : ∃ i, PairInfo r allow u v i x y := by
  have ne : x.1≠y.1 := by
    rintro e
    apply hx.1
    have one (a : Nat) (w : W) : select [a,a] w = List.replicate (w.count a) a := by
      induction w with
      | nil => rfl
      | cons b t ih => by_cases f : b=a <;> simp_all [select,List.count_cons,List.replicate_succ,Ne.symm]
    rw [e,one,one,P455CellClassBinary.exact_counts cap valid]
  obtain ⟨a,b,tag,bit,ord,len,ok,ua,va⟩ := P455CellClassBinary.changed cap valid ne hx.1
  let n : Node := ⟨a,b,tag⟩
  have ab : a≠b := by rcases ord with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] <;> first | exact ne | exact Ne.symm ne
  have pairs (w : W) : select [a,b] w = select [x.1,y.1] w := by
    rcases ord with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]; exact select_swap _ _ _
  have U := (pairs u).trans ua
  have V := (pairs v).trans va
  have tU : Holds r allow noMark u (typedNode n) := ⟨ab,len,ok,bit,U⟩
  have tV : Holds r allow noMark v (typedNode n) := ⟨ab,len,ok,!bit,V⟩
  let i := (book r u).idxOf n
  have idx : nodes r u i = n := node_index (listed tU)
  refine ⟨i,?_⟩
  constructor
  · rw [idx]; exact ord.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩) (fun h => .inr ⟨h.1.symm,h.2.symm⟩)
  · rwa [idx]
  · rwa [idx]
  · rw [idx,read_actual (n:=n) ab U,read_actual (n:=n) ab V]
  · exact hx.2

end P455ChartBuild

end

/- Begin Problem455MachineReduction (from finite-semigroup-identity-bases). -/
section



namespace P455MachineReduction
open P455MachineCleanup P455MachineTable P455PaddedTiles

def model (M : Ordinary g q) :=
  P455FullSingleton.model (widthCode (g*(q+2+1))+16) (allowed (compile (normalized M))) (system (g*(q+2+1)))

theorem no_basis_of_halt (M : Ordinary g q) (halt : ∃ t,stopped M t)
    (basis : List (List Nat × List Nat))
    (sound : ∀ u v,(u,v)∈basis → (model M).Valid u v) :
    ∃ U V,U ≠ [] ∧ V ≠ [] ∧ (model M).Valid U V ∧
      ¬ P455FirstRewrite.Derives (fun u v=>(u,v)∈basis) U V := by
  obtain ⟨w,s,⟨T⟩⟩ := (halts_iff_trace M).mp halt
  let R : Run (compile (normalized M)) w s :=
    ⟨T.positive,T.rows,T.start,T.marks,T.steps,T.accept,trace_stutters (normalized M) T⟩
  exact P455CellClassHalting.no_basis_of_run R basis sound

theorem no_assembly_of_nonhalt (M : Ordinary g q) (nonhalt : ¬∃ t,stopped M t) :
    ¬Nonempty (P455GridAssembly.Rectangle (allowed (compile (normalized M))) (system (g*(q+2+1)))) := by
  rintro ⟨R⟩
  exact nonhalt ((halts_iff_trace M).mpr ⟨R.width+1,R.height,⟨assembly_trace R⟩⟩)

end P455MachineReduction

end

/- Begin Problem455PrefixChunks (from finite-semigroup-identity-bases). -/
section




namespace P455ChartBuild
open P455Quotient P455Witness P455FirstRewrite P455Prefix P455WordChart P455Uncrossed P455SlotSaturation
open P455Alignment P455ChangedEvents Problem455.Slots

inductive Chunk where
  | fixed (x : Event)
  | turn (i : Nat) (x y : Event)
  deriving DecidableEq

def row (rev : Nat → Bool) : Chunk → List Event
  | .fixed x => [x]
  | .turn i x y => if rev i then [y,x] else [x,y]

def render (rev : Nat → Bool) (cs : List Chunk) := cs.flatMap (row rev)
def labels (rev : Nat → Bool) (cs : List Chunk) := (render rev cs).map Prod.fst
def active (cs : List Chunk) : List Nat := cs.flatMap (fun | .turn i _ _ => [i] | .fixed _ => [])

abbrev Orig : Nat → Bool := fun _ => false
abbrev Last : Nat → Bool := fun _ => true

def AllInfo (r : Nat) (allow : Tag → Prop) (u v : W) (cs : List Chunk) :=
  ∀ i x y, Chunk.turn i x y ∈ cs → PairInfo r allow u v i x y

theorem indexed_chunks {r allow ts u v} (hr : 0<r) (cap : Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) (cmp : P455SourceFamilies.Compressed r u) :
    ∃ cs, AllInfo r allow u v cs ∧ render Orig cs=events u ∧ render Last cs=events v := by
  have non {a b} (d : ChangedPair u v a b) : a≠b := by
    rintro rfl; apply d
    have refl (z : Nat) (w : W) : select [z,z] w=List.replicate (w.count z) z := by
      induction w with
      | nil => rfl
      | cons a w ih => by_cases e : a=z <;> simp_all [select,List.count_cons,List.replicate_succ,Ne.symm]
    rw [refl,refl,P455CellClassBinary.exact_counts cap valid]
  have bs := blocks_of_matching cap valid (fun _ _ _ e f => disjoint_changes hr cap valid cmp (non e) (non f) e f)
  suffices block_info : ∀ {p q}, Blocks (Mates u v r) p q →
      ∃ cs, AllInfo r allow u v cs ∧ render Orig cs=p ∧ render Last cs=q from block_info bs
  intro p q h
  induction h with
  | nil => exact ⟨[],fun _ _ _ h => False.elim (List.not_mem_nil h),rfl,rfl⟩
  | fixed a _ ih =>
    obtain ⟨cs,info,l,k⟩ := ih
    refine ⟨.fixed a::cs,?_,?_,?_⟩
    · intro i x y m; exact info _ _ _ (by simpa using m)
    · simp [render,row,← l]
    · simp [render,row,← k]
  | pair x y mate _ ih =>
    obtain ⟨cs,info,l,k⟩ := ih
    obtain ⟨i,recProof⟩ := label_pair cap valid x y mate
    refine ⟨.turn i x y::cs,?_,?_,?_⟩
    · intro j a b m
      rcases List.mem_cons.mp m with eql|tail
      · cases eql; exact recProof
      · exact info _ _ _ tail
    · simp [render,row,Orig,← l]
    · simp [render,row,Last,← k]

theorem mem_active {cs : List Chunk} {i : Nat} : i ∈ active cs ↔ ∃ x y, Chunk.turn i x y∈cs := by
  constructor
  · intro m
    obtain ⟨q,mem,h⟩ := List.mem_flatMap.mp m
    cases q with
    | fixed x => exact False.elim (List.not_mem_nil h)
    | turn j a b => obtain rfl : i=j := List.mem_singleton.mp h; exact ⟨a,b,mem⟩
  · rintro ⟨x,y,h⟩; exact List.mem_flatMap.mpr ⟨.turn i x y,h,List.mem_cons_self⟩

theorem renders_equal {s t : Nat → Bool} (cs : List Chunk)
    (eq : ∀ i∈active cs, s i=t i) : render s cs=render t cs := by
  unfold render List.flatMap
  apply congrArg List.flatten
  apply List.map_congr_left
  intro q mem; cases q with
  | fixed => rfl
  | turn i x y => simp only [row,eq i (mem_active.mpr ⟨x,y,mem⟩)]

theorem pos_perm (s t : Nat → Bool) (cs : List Chunk) : (render s cs).Perm (render t cs) := by
  induction cs with
  | nil => exact .refl _
  | cons q cs ih =>
    apply List.Perm.append _ ih
    cases q with
    | fixed => exact .refl _
    | turn i x y =>
      cases e : s i <;> cases f : t i <;> simp only [row,e,f,Bool.false_eq_true,if_false,if_true] <;>
        first | exact .refl _ | exact .swap _ _ _

theorem original_labels {cs u} (orig : render Orig cs=events u) : labels Orig cs=u := by
  rw [labels,orig,events,labels_of_stamp]
theorem final_labels {cs v} (last : render Last cs=events v) : labels Last cs=v := by
  rw [labels,last,events,labels_of_stamp]

theorem stamp_swap (n : Nat → Nat) (x y : Nat) (ne : x≠y) (t : W) :
    stamp n (y::x::t) = (y,n y)::(x,n x)::stamp (advance (advance n [x]) [y]) t := by
  have oa : advance n [y] x = n x := by simp [advance,ne,Ne.symm ne]
  have tail : advance (advance n [y]) [x]=advance (advance n [x]) [y] := by funext z; simp [advance]; omega
  simp only [stamp,oa,tail]

/-- Choosing arbitrary orientations preserves the occurrence numbers in every
    rendered event; the result really is the stamp of its underlying word. -/
theorem stamp_render {r allow u v} (cs : List Chunk) (info : AllInfo r allow u v cs)
    (n : Nat → Nat) (base : stamp n (labels Orig cs)=render Orig cs) (s : Nat → Bool) :
    stamp n (labels s cs) = render s cs := by
  induction cs generalizing n with
  | nil => rfl
  | cons q cs ih =>
    have tail : AllInfo r allow u v cs := fun i x y m => info _ _ _ (List.mem_cons_of_mem _ m)
    cases q with
    | fixed x =>
      change (x.1,n x.1)::stamp (advance n [x.1]) (labels Orig cs)=x::render Orig cs at base
      exact List.cons.injEq _ _ _ _ |>.mpr ⟨(List.cons.inj base).1,ih tail _ (List.cons.inj base).2⟩
    | turn i x y =>
      have recProof := info i x y List.mem_cons_self
      have ne : x.1≠y.1 := by
        rcases recProof.roles with ⟨a,b⟩|⟨a,b⟩
        · rw [a,b]; exact recProof.typedU.1
        · rw [b,a]; exact Ne.symm recProof.typedU.1
      have h := base
      change stamp n (x.1::y.1::labels Orig cs)=x::y::render Orig cs at h
      have diff : advance n [x.1] y.1=n y.1 := by simp [advance,ne,Ne.symm ne]
      simp only [stamp,diff,List.cons.injEq] at h
      have rest := ih tail _ h.2.2
      cases f : s i with
      | false =>
        simpa only [labels,render,List.flatMap_cons,row,f,Bool.false_eq_true,if_false,
          List.cons_append,List.nil_append,List.map_cons,stamp,diff,h.1,h.2.1,List.cons.injEq,true_and] using rest
      | true =>
        simp only [labels,render,List.flatMap_cons,row,f,if_true,List.cons_append,List.nil_append,List.map_cons]
        rw [stamp_swap n _ _ ne]
        exact List.cons.injEq _ _ _ _ |>.mpr ⟨h.2.1,List.cons.injEq _ _ _ _ |>.mpr ⟨h.1,rest⟩⟩

theorem immutable {r allow u v} (cs : List Chunk) (info : AllInfo r allow u v cs) (s : Nat→Bool) :
    ∀ (k : Nat) (e : Event), (render Orig cs)[k]? = some e → e.2 ≠ r-2 → (render s cs)[k]? = some e := by
  induction cs with
  | nil => simp [render]
  | cons q cs ih =>
    have tail : AllInfo r allow u v cs := fun i x y m => info _ _ _ (List.mem_cons_of_mem _ m)
    cases q with
    | fixed x =>
      intro k e atK low; cases k with
      | zero => exact atK
      | succ k => exact ih tail _ _ atK low
    | turn i x y =>
      intro k e atK low
      have ranks := (info i x y List.mem_cons_self).mutable
      cases k with
      | zero => exact False.elim (low ((Option.some.inj atK) ▸ ranks.1))
      | succ k => cases k with
        | zero => exact False.elim (low ((Option.some.inj atK) ▸ ranks.2))
        | succ k =>
          cases f : s i <;> simpa only [render,List.flatMap_cons,row,f,Bool.false_eq_true,if_false,if_true,
            List.cons_append,List.nil_append,List.getElem?_cons_succ] using ih tail _ _ atK low

end P455ChartBuild

end

/- Begin Problem455PrefixReadout (from finite-semigroup-identity-bases). -/
section



namespace P455ChartBuild
open P455Quotient P455Witness P455FirstRewrite P455Prefix P455WordChart
open P455SingletonEvaluation P455ChartSchedule P455Schedule P455SlotSaturation Problem455.Slots

def Touch (x y a b : Nat) := (x=a ∧ y=b) ∨ (y=a ∧ x=b)

theorem touch_symm {a b c d} (h : Touch a b c d) : Touch c d a b :=
  h.elim (fun p => .inl ⟨p.1.symm,p.2.symm⟩) (fun p => .inr ⟨p.2.symm,p.1.symm⟩)

theorem touch_trans {a b c d e f} (p : Touch a b c d) (q : Touch c d e f) : Touch a b e f := by
  rcases p with ⟨h,k⟩|⟨h,k⟩ <;> rcases q with ⟨l,m⟩|⟨l,m⟩ <;>
    simp_all [Touch]

theorem quiet {a b x y : Nat} (no : ¬Touch x y a b) :
    select [a,b] [x,y] = select [a,b] [y,x] := by
  by_cases xa : x=a <;> by_cases xb : x=b <;> by_cases ya : y=a <;> by_cases yb : y=b <;>
    simp_all [Touch,select]

theorem read_projection (cs : List Chunk) (s t : Nat → Bool) (a b : Nat)
    (same : ∀ i x y, Chunk.turn i x y∈cs → Touch x.1 y.1 a b → s i=t i) :
    select [a,b] (labels s cs)=select [a,b] (labels t cs) := by
  induction cs with
  | nil => rfl
  | cons q cs ih =>
    have rest := ih (fun i x y m => same i x y (List.mem_cons_of_mem _ m))
    simp only [labels,render,List.flatMap_cons,List.map_append]
    change select [a,b] (((row s q).map Prod.fst) ++ labels s cs) =
      select [a,b] (((row t q).map Prod.fst) ++ labels t cs)
    rw [select_append,select_append,rest]
    apply congrArg (fun w : W => w ++ select [a,b] (labels t cs))
    cases q with
    | fixed => rfl
    | turn i x y =>
      by_cases h : Touch x.1 y.1 a b
      · simp only [row,same i x y List.mem_cons_self h]
      · cases g : s i <;> cases f : t i <;> simp only [row,g,f,Bool.false_eq_true,if_false,if_true,List.map_cons,List.map_nil] <;>
          first | exact quiet h | exact (quiet h).symm

theorem match_roles {n m : Node} (p : Touch n.owner n.mate m.owner m.mate) : Matches n m.owner m.mate :=
  p.elim Or.inl (fun h => .inr ⟨h.2,h.1⟩)

theorem one_index {r allow u v a b i j x y f g}
    (p : PairInfo r allow u v i x y) (q : PairInfo r allow u v j f g)
    (px : Touch x.1 y.1 a b) (qy : Touch f.1 g.1 a b) : i=j := by
  have hm : Touch (nodes r u i).owner (nodes r u i).mate (nodes r u j).owner (nodes r u j).mate :=
    touch_trans (touch_symm p.roles) (touch_trans px (touch_trans (touch_symm qy) q.roles))
  have eq := P455WordChart.match_unique q.typedU p.typedU (match_roles hm)
  exact (index_node p.typedU).symm.trans ((congrArg (List.idxOf · (book r u)) eq).trans (index_node q.typedU))

noncomputable def initial (r : Nat) (u : W) : Bits := fun i => readBit u (nodes r u i)
def flags (A s : Bits) : Nat → Bool := fun i => s i != A i
noncomputable def chooseWord (r : Nat) (u : W) (cs : List Chunk) (s : Bits) := labels (flags (initial r u) s) cs

theorem initial_word {r u cs} (src : render Orig cs=events u) :
    chooseWord r u cs (initial r u)=u := by
  have base : flags (initial r u) (initial r u)=Orig := funext (fun _ => by simp [flags,Orig])
  rw [chooseWord,base,original_labels src]

def ending (A : Bits) (C : List Nat) : Bits := fun j => if j∈C then !A j else A j

theorem final_word {r u v cs} (dst : render Last cs=events v) :
    chooseWord r u cs (ending (initial r u) (active cs))=v := by
  have eq := renders_equal (t := Last) cs (s := flags (initial r u) (ending (initial r u) (active cs)))
    (fun i m => by cases h : initial r u i <;> simp [flags,ending,m,h,Last])
  exact (congrArg (List.map Prod.fst) eq).trans (final_labels dst)

theorem transfer_typed {r allow n w t}
    (equal : select [n.owner,n.mate] w = select [n.owner,n.mate] t)
    (ok : Holds r allow noMark w (typedNode n)) : Holds r allow noMark t (typedNode n) := by
  obtain ⟨d,h⟩ := ok.2.2.2; exact ⟨ok.1,ok.2.1,ok.2.2.1,d,equal.symm.trans h⟩

theorem choice_projection {r allow u v cs i x y} (info : AllInfo r allow u v cs)
    (src : render Orig cs=events u) (dst : render Last cs=events v)
    (use : Chunk.turn i x y∈cs) (a b : Nat) (touch : Touch x.1 y.1 a b) (s : Bits) :
    let w := chooseWord r u cs s
    if flags (initial r u) s i then select [a,b] w=select [a,b] v else select [a,b] w=select [a,b] u := by
  let f := flags (initial r u) s
  have fixed (j x' y') (m : Chunk.turn j x' y'∈cs) (h : Touch x'.1 y'.1 a b) : i=j :=
    one_index (info i x y use) (info j x' y' m) touch h
  cases bit : flags (initial r u) s i with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    exact (read_projection cs f Orig a b (fun j _ _ m h => (fixed j _ _ m h) ▸ bit)).trans (congrArg _ (original_labels src))
  | true =>
    simp only [if_true]
    exact (read_projection cs f Last a b (fun j _ _ m h => (fixed j _ _ m h) ▸ bit)).trans (congrArg _ (final_labels dst))

theorem mixed_typed {r allow u v cs} (info : AllInfo r allow u v cs)
    (src : render Orig cs=events u) (dst : render Last cs=events v)
    (s : Bits) (i : Nat) (m : i∈active cs) :
    Holds r allow noMark (chooseWord r u cs s) (typedNode (nodes r u i)) := by
  obtain ⟨x,y,part⟩ := mem_active.mp m
  have h := info i x y part
  have p := choice_projection info src dst part _ _ h.roles s
  split at p
  · exact transfer_typed p.symm h.typedV
  · exact transfer_typed p.symm h.typedU

theorem mixed_read {r allow u v cs} (info : AllInfo r allow u v cs)
    (src : render Orig cs=events u) (dst : render Last cs=events v) (s : Bits)
    (off : Off (active cs) (initial r u) s) :
    Read s (nodes r u) r allow (chooseWord r u cs s) := by
  classical
  intro j typed
  let n := nodes r u j
  let w := chooseWord r u cs s
  change select [n.owner,n.mate] w = profile n.owner n.mate n.tag (s j)
  by_cases existsPart : ∃ i x y, Chunk.turn i x y∈cs ∧ Touch x.1 y.1 n.owner n.mate
  · obtain ⟨i,x,y,m,t⟩ := existsPart
    have h := info i x y m
    have matched : Matches (nodes r u i) n.owner n.mate := match_roles (touch_trans (touch_symm h.roles) t)
    have eq := choice_projection info src dst m n.owner n.mate t s
    have index {z : W} (source : Holds r allow noMark z (typedNode (nodes r u i)))
        (nOK : Holds r allow noMark z (typedNode n)) : i=j := by
      have identical := P455WordChart.match_unique nOK source matched
      exact (index_node source).symm.trans ((congrArg (List.idxOf · (book r u)) identical).trans (index_node typed))
    cases flag : flags (initial r u) s i with
    | false =>
      simp only [flag,Bool.false_eq_true,if_false] at eq
      have nOK := transfer_typed eq typed
      have ij := index h.typedU nOK
      subst i
      have bit : s j=initial r u j := by simpa [flags] using flag
      exact eq.trans (by rw [bit]; exact actual_read nOK)
    | true =>
      simp only [flag,if_true] at eq
      have nOK := transfer_typed eq typed
      have ij := index h.typedV nOK
      subst i
      have bit : s j= !initial r u j := by
        cases x : s j <;> cases y : initial r u j <;> simp_all [flags]
      have bitV : readBit v n=s j := h.bits.trans bit.symm
      exact eq.trans (by rw [← bitV]; exact actual_read nOK)
  · have no : j∉active cs := by
      intro jmem; obtain ⟨x,y,m⟩ := mem_active.mp jmem
      exact existsPart ⟨j,x,y,m,(info j x y m).roles⟩
    have eq : select [n.owner,n.mate] w=select [n.owner,n.mate] u := by
      exact (read_projection cs (flags (initial r u) s) Orig n.owner n.mate (fun i x y m t => (existsPart ⟨i,x,y,m,t⟩).elim)).trans (congrArg _ (original_labels src))
    have nOK := transfer_typed eq typed
    exact eq.trans (by rw [off j no]; exact actual_read nOK)

end P455ChartBuild

end

/- Begin Problem455PrefixPlaces (from finite-semigroup-identity-bases). -/
section



namespace P455ChartBuild
open P455Quotient P455Witness P455FirstRewrite P455Prefix P455WordChart P455Uncrossed
open P455ChartSchedule P455Schedule P455SlotSaturation Problem455.Slots

theorem marker {r allow u v cs i} (info : AllInfo r allow u v cs) (activeI : i∈active cs) :
    ((nodes r u i).owner,r-2) ∈ render Orig cs := by
  obtain ⟨x,y,m⟩ := mem_active.mp activeI
  have p := info _ _ _ m
  apply List.mem_flatMap.mpr
  refine ⟨.turn i x y,m,?_⟩
  rcases p.roles with ⟨h,_⟩|⟨h,_⟩
  · exact List.mem_cons.mpr (.inl (Prod.ext h p.mutable.1).symm)
  · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (Prod.ext h p.mutable.2).symm))

theorem active_distinct {r allow u v} (cs : List Chunk) (info : AllInfo r allow u v cs)
    (nd : (render Orig cs).Nodup) : (active cs).Nodup := by
  induction cs with
  | nil => simp [active]
  | cons q cs ih =>
    have tail : AllInfo r allow u v cs := fun i x y m => info _ _ _ (List.mem_cons_of_mem _ m)
    cases q with
    | fixed => exact ih tail (List.nodup_cons.mp nd).2
    | turn i x y =>
      change (x::y::render Orig cs).Nodup at nd
      have mx := (List.nodup_cons.mp nd).1
      obtain ⟨my,nt⟩ := List.nodup_cons.mp (List.nodup_cons.mp nd).2
      change (i::active cs).Nodup
      refine List.nodup_cons.mpr ⟨?_,ih tail nt⟩
      intro mem
      have m := marker tail mem
      have p := info i x y List.mem_cons_self
      rcases p.roles with ⟨h,_⟩|⟨h,_⟩
      · exact mx (List.mem_cons_of_mem _ ((show x=((nodes r u i).owner,r-2) from Prod.ext h p.mutable.1).symm ▸ m))
      · exact my ((show y=((nodes r u i).owner,r-2) from Prod.ext h p.mutable.2).symm ▸ m)

theorem count_before (n : Nat → Nat) (l t : List Event) (x y : Event) (ne : x.1≠y.1)
    (h : stamp n ((l++x::y::t).map Prod.fst)=l++x::y::t) :
    n x.1 + (l.map Prod.fst).count x.1 = x.2 ∧ n y.1 + (l.map Prod.fst).count y.1=y.2 := by
  simp only [List.map_append,List.map_cons,stamp_append] at h
  have e := List.append_inj_right h (by rw [P455ImmutablePrivate.stamp_length,List.length_map])
  obtain ⟨hx,sub⟩ := List.cons.inj e
  obtain ⟨hy,_⟩ := List.cons.inj sub
  exact ⟨congrArg Prod.snd hx,by simpa [advance,ne,Ne.symm ne] using congrArg Prod.snd hy⟩

theorem flags_switch (A s : Bits) (i : Nat) :
    flags A (switch s i) i = !flags A s i ∧ ∀ j, j≠i → flags A (switch s i) j=flags A s j := by
  constructor
  · cases e : s i <;> cases f : A i <;> simp [flags,P455ChartSchedule.switch,e,f]
  · intro j ne; simp [flags,P455ChartSchedule.switch,ne]

theorem mixed_stamp {r allow u v cs} (info : AllInfo r allow u v cs) (src : render Orig cs=events u)
    (s : Bits) : events (chooseWord r u cs s) = render (flags (initial r u) s) cs := by
  exact stamp_render cs info _ (by rw [original_labels src,src]; rfl) _

/-- Actual factorization with identical surrounding words before and after
    a bit switch, at precisely the r-2 numbered copies of its two names. -/
theorem switched_place {r allow u v cs} (info : AllInfo r allow u v cs)
    (src : render Orig cs=events u) (s : Bits) (i : Nat) (use : i∈active cs) :
    let n := nodes r u i
    ∃ pre post : W, ∃ d : Bool,
      chooseWord r u cs s = pre ++ pair n.owner n.mate d ++ post ∧
      chooseWord r u cs (switch s i) = pre ++ pair n.owner n.mate (!d) ++ post ∧
      pre.count n.owner = r-2 ∧ pre.count n.mate = r-2 := by
  obtain ⟨x,y,m⟩ := mem_active.mp use
  obtain ⟨p,q,e⟩ := List.append_of_mem m
  subst cs
  let f := flags (initial r u) s
  let g := flags (initial r u) (switch s i)
  have turn := info i x y m
  have nd := active_distinct _ info (src ▸ P455Paths.stamp_unique _ _)
  change (active (p++Chunk.turn i x y::q)).Nodup at nd
  have ins : active (p++Chunk.turn i x y::q)=active p ++ i::active q := by
    simp [active,List.flatMap_append]
  rw [ins] at nd
  obtain ⟨_,nq,dis⟩ := List.pairwise_append.mp nd
  have ip : i ∉ active p := fun m => dis i m i List.mem_cons_self rfl
  have iq := (List.nodup_cons.mp nq).1
  have relation := flags_switch (initial r u) s i
  have eq (cs : List Chunk) (absent : i∉active cs) : render g cs=render f cs :=
    renders_equal cs (fun j m => relation.2 j (fun e => absent (e ▸ m)))
  have first := eq p ip; have last := eq q iq
  let pre := labels f p
  let post := labels f q
  have orig : stamp (fun _ => 0) ((render Orig p++x::y::render Orig q).map Prod.fst) =
      render Orig p++x::y::render Orig q := by
    have stamp0 : stamp (fun _ => 0) (labels Orig (p++Chunk.turn i x y::q))=render Orig (p++Chunk.turn i x y::q) := by
      rw [original_labels src,src]; rfl
    simpa [labels,render,List.flatMap_append,Orig,row] using stamp0
  have ne : x.1≠y.1 := by rcases turn.roles with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;>
                             first | exact turn.typedU.1 | exact Ne.symm turn.typedU.1
  have cnt := count_before _ _ _ x y ne orig
  have perm : pre.Perm ((render Orig p).map Prod.fst) := (pos_perm f Orig p).map _
  have cx : pre.count x.1 = r-2 := (perm.count_eq x.1).trans ((by simpa using cnt.1 : ((render Orig p).map Prod.fst).count x.1 = x.2).trans turn.mutable.1)
  have cy : pre.count y.1 = r-2 := (perm.count_eq y.1).trans ((by simpa using cnt.2 : ((render Orig p).map Prod.fst).count y.1 = y.2).trans turn.mutable.2)
  have view (h : Nat → Bool) : labels h (p++Chunk.turn i x y::q)=
      labels h p ++ (row h (.turn i x y)).map Prod.fst ++ labels h q := by
    simp [labels,render,List.flatMap_append,List.append_assoc]
  have L : chooseWord r u (p++Chunk.turn i x y::q) s =
      pre ++ (row f (.turn i x y)).map Prod.fst ++ post := view f
  have R : chooseWord r u (p++Chunk.turn i x y::q) (switch s i)=
      pre ++ (row g (.turn i x y)).map Prod.fst ++ post := by
    simpa only [chooseWord,labels,first,last,f,g,pre,post] using view g
  have flip : g i = !f i := relation.1
  dsimp only
  rcases turn.roles with ⟨xo,ym⟩|⟨yo,xm⟩
  · refine ⟨pre,post,f i,?_,?_,xo ▸ cx,ym ▸ cy⟩
    · cases d : f i <;> simpa only [row,d,pair,Bool.false_eq_true,if_false,if_true,List.map_cons,List.map_nil,xo,ym] using L
    · cases d : f i <;> simpa only [row,flip,d,pair,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,List.map_cons,List.map_nil,xo,ym] using R
  · refine ⟨pre,post,!f i,?_,?_,yo ▸ cy,xm ▸ cx⟩
    · cases d : f i <;> simpa only [row,d,pair,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,List.map_cons,List.map_nil,yo,xm] using L
    · cases d : f i <;> simpa only [row,flip,d,pair,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,List.map_cons,List.map_nil,yo,xm] using R

end P455ChartBuild

end

/- Begin Problem455PrefixChart (from finite-semigroup-identity-bases). -/
section



namespace P455ChartBuild
open P455Quotient P455Witness P455FirstRewrite P455Prefix P455WordChart P455Uncrossed
open P455ChartSchedule P455Schedule P455SlotSaturation P455Structural Problem455.Slots

theorem geometry_from_chunks {r allow ts u v cs} (hr : 0<r) (cap : Cap r u)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) (cmp : P455SourceFamilies.Compressed r u)
    (info : AllInfo r allow u v cs) (src : render Orig cs=events u) (dst : render Last cs=events v) :
    Geometry r allow (active cs) (initial r u) (chooseWord r u cs) (nodes r u) := by
  constructor
  · rw [initial_word src]
    intro n ok; exact ⟨(book r u).idxOf n,node_index (listed ok)⟩
  · rw [initial_word src]
    intro i m; obtain ⟨x,y,p⟩ := mem_active.mp m; exact (info i x y p).typedU
  · exact mixed_read info src dst
  · intro s _ i m
    obtain ⟨x,y,p⟩ := mem_active.mp m
    have data := info i x y p
    let n := nodes r u i
    let w := chooseWord r u cs s
    have typed := data.typedU
    have edit : Changed u v n.owner n.mate := by
      intro eq
      have bits : readBit u n=readBit v n := by simp only [readBit,eq]
      have unequal (b : Bool) : b≠ !b := by cases b <;> decide
      exact unequal (readBit u n) (bits.trans data.bits)
    have both := isolated_pair hr cap valid cmp typed.1 edit
    have only (z : Nat) (za : z≠n.owner) (zb : z≠n.mate) :
        ¬ Edge u r allow n.owner z ∧ ¬ Edge u r allow n.mate z :=
      ⟨fun e => zb (both.1 z e).symm,fun e => za (both.2 z e).symm⟩
    have closed := P455PrivatePhase.closed_changed cap valid (show Rec u r allow n.owner n.mate from
      ⟨n.tag,typed⟩) edit only
    have large : 5≤r := by have := typed.2.1; omega
    have stamped := mixed_stamp info src s
    have clean : Closed w n.owner n.mate := P455ImmutablePrivate.closed_transport large closed (by
      intro k e base immutableI
      rw [show events w=render (flags (initial r u) s) cs from stamped]
      exact immutable cs info _ k e (src.symm ▸ base) immutableI)
    have live := mixed_typed info src dst s i m
    have perm : w.Perm u := (show w.Perm (labels Orig cs) from (pos_perm _ Orig cs).map _).trans
      ((original_labels src) ▸ List.Perm.refl _)
    have cp : Cap r w := fun a => Nat.le_trans (Nat.le_of_eq (perm.count_eq a)) (cap a)
    obtain ⟨pre,post,bit,start,endWord,ca,cb⟩ := switched_place info src s i m
    rw [start,endWord]
    apply P455FlipFromWord.literal n pre post bit
    · simpa only [w,start,n,Cap,P455Closure.Cap] using cp
    · simpa only [start] using live
    · simpa only [w,start] using clean
    · exact ca
    · exact cb

theorem capped_schedule_or_rectangle {r allow ts u v} (hr : 0<r) (law : P455GridRows.Laws ts)
    (cap : Cap r u) (valid : (P455FullSingleton.model r allow ts).Valid u v)
    (cmp : P455SourceFamilies.Compressed r u) :
    Derives (fun a b => (P455FullSingleton.model r allow ts).Valid a b ∧ rank a b≤P455MarkedRank.bound r) u v ∨
      Nonempty (P455GridAssembly.Rectangle allow ts) := by
  obtain ⟨cs,info,src,dst⟩ := indexed_chunks hr cap valid cmp
  have g := geometry_from_chunks hr cap valid cmp info src dst
  let A := initial r u
  let C := active cs
  have off : Off C A (ending A C) := by intro i out; simp [ending,out]
  have diff (i : Nat) (m : i∈C) : A i≠ending A C i := by cases h : A i <;> simp [ending,m,h]
  have left := initial_word (r:=r) src
  have right := final_word (r:=r) dst (u:=u)
  simpa only [A,C,left,right] using normalize_layout law g off diff (left.symm ▸ cap)
    (left.symm ▸ cmp) (show (P455FullSingleton.model r allow ts).Valid
      (chooseWord r u cs A) (chooseWord r u cs (ending A C)) by simpa only [A,C,left,right] using valid)

/-- Entire arbitrary-word implication. No chart, changed-pair matching,
    normalization, graph acyclicity or accepting rectangle is supplied. -/
theorem arbitrary_schedule_or_rectangle {r allow ts u v} (hr : 0<r) (law : P455GridRows.Laws ts)
    (valid : (P455FullSingleton.model r allow ts).Valid u v) :
    Derives (fun a b => (P455FullSingleton.model r allow ts).Valid a b ∧
      rank a b ≤ max (P455MarkedRank.bound r) (2*(r+2)+1)) u v ∨
      Nonempty (P455GridAssembly.Rectangle allow ts) := by
  obtain ⟨A,B,h,_,ca,_,cmp,_,ok,_,_,_,_,lift⟩ := normalized_compressed hr valid
  exact (capped_schedule_or_rectangle hr law ca ok cmp).imp_left (lift _)

end P455ChartBuild

end

/- Begin Problem455Global (from finite-semigroup-identity-bases). -/
section




namespace P455Global
open P455PaddedTiles P455FiniteBasis P455FirstRewrite

abbrev monoid {n} (M : MachineTable n) := P455FullSingleton.model (widthCode n+16) (allowed M) (system n)
def Accepts {n} (M : MachineTable n) := ∃ w s, Nonempty (AcceptingTrace M w s)
def HasBasis {S : Type} (M : Model S) := ∃ rules, Basis M rules
def Stationary {n} (M : MachineTable n) := ∀ {w s}, (T : AcceptingTrace M w s) → ∀ x, x<w →
    M.next (leftAt (T.rows s) x) (T.rows s x) (rightAt (T.rows s) w x)=some (T.rows s x)

theorem finite_of_no_trace {n} (M : MachineTable n) (negative : ¬Accepts M) :
    HasBasis (monoid M) := by
  apply finite_of_uniform _ (P455FiniteModel.fixed_product ..)
    (max (P455MarkedRank.bound (widthCode n+16)) (2*(widthCode n+16+2)+1))
  intro u v _ _ valid
  have alt := P455ChartBuild.arbitrary_schedule_or_rectangle (by omega : 0<widthCode n+16) (system_laws n) valid
  apply alt.resolve_right
  rintro ⟨R⟩
  exact negative ⟨R.width+1,R.height,⟨assembly_trace R⟩⟩

theorem no_basis_of_trace {n} (M : MachineTable n) (stationary : Stationary M)
    (pos : Accepts M) : ¬HasBasis (monoid M) := by
  obtain ⟨w,s,⟨t⟩⟩ := pos
  let run : Run M w s := ⟨t.positive,t.rows,t.start,t.marks,t.steps,t.accept,stationary t⟩
  rintro ⟨rules,ok,complete⟩
  obtain ⟨u,v,un,vn,idn,fail⟩ := P455CellClassHalting.no_basis_of_run run rules
    (fun a b m => (ok a b m).2.2)
  exact fail (complete u v un vn idn)

/-- The complete basis equivalence for a finite local transition table.
    The only machine normal-form property is stuttering of a reachable
    accepting configuration. The two rank implications are proved above. -/
theorem table_equivalence {n} (M : MachineTable n) (stationary : Stationary M) :
    HasBasis (monoid M) ↔ ¬Accepts M :=
  ⟨fun base accept => no_basis_of_trace M stationary accept base,finite_of_no_trace M⟩

end P455Global

end

/- Begin Problem455Decision (from finite-semigroup-identity-bases). -/
section




namespace P455Decision
open P455MachineCleanup P455MachineTable

theorem ordinary_equivalence {g q} (M : Ordinary g q) :
    P455Global.HasBasis (P455MachineReduction.model M) ↔ ¬ ∃ t, stopped M t := by
  have table := P455Global.table_equivalence (compile (normalized M))
    (fun T => trace_stutters (normalized M) T)
  exact table.trans (not_congr (halts_iff_trace M).symm)

end P455Decision

end

/- Begin Problem455Table (from finite-semigroup-identity-bases). -/
section



namespace P455Table
open P455FirstRewrite

structure FiniteOps where
  size : Nat
  one : Fin size
  mul : Fin size → Fin size → Fin size

structure Presents {A : Type} (X : FiniteOps) (M : Model A) where
  decode : Fin X.size → A
  inj : ∀ i j, decode i=decode j → i=j
  surj : ∀ a, ∃ i, decode i=a
  one_eq : decode X.one=M.unit
  mul_eq : ∀ i j, decode (X.mul i j)=M.op (decode i) (decode j)

/-- An executable list cover and equality test. Neither is obtained by choice. -/
structure Listing (A : Type) where
  eq : DecidableEq A
  items : List A
  all : ∀ x, x∈items

def distinct [DecidableEq A] : List A → List A
  | [] => []
  | x::xs => if x∈xs then distinct xs else x::distinct xs

theorem mem_distinct [DecidableEq A] (a : A) (xs : List A) : a∈distinct xs ↔ a∈xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x∈xs
    · simp only [distinct,if_pos h,ih,List.mem_cons]
      exact ⟨Or.inr,fun v => v.elim (fun e => e ▸ h) id⟩
    · simp [distinct,h,ih]

theorem nodup_distinct [DecidableEq A] (xs : List A) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x∈xs
    · simpa [distinct,h] using ih
    · simpa [distinct,h,List.nodup_cons,mem_distinct] using ih

def number [DecidableEq A] (a : A) : (xs : List A) → a∈xs → Fin xs.length
  | [], h => nomatch h
  | x::xs, h => if e : a=x then ⟨0,by simp⟩ else
      (number a xs ((List.mem_cons.mp h).resolve_left e)).succ

theorem number_get [DecidableEq A] (a : A) (xs : List A) (h : a∈xs) :
    xs.get (number a xs h) = a := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    by_cases e : a=x
    · subst a; simp [number]
    · simp only [number,dif_neg e]
      exact ih _

def finiteOps {A : Type} (L : Listing A) (M : Model A) : FiniteOps := by
  letI := L.eq
  let xs := distinct L.items
  have all (a : A) : a∈xs := (mem_distinct a L.items).mpr (L.all a)
  exact ⟨xs.length,number _ xs (all M.unit),fun i j => number _ xs (all (M.op (xs.get i) (xs.get j)))⟩

def presentation {A : Type} (L : Listing A) (M : Model A) : Presents (finiteOps L M) M := by
  letI := L.eq
  let xs := distinct L.items
  have all (a : A) : a∈xs := (mem_distinct a L.items).mpr (L.all a)
  refine ⟨xs.get,?_,fun a => ⟨number a xs (all a),number_get ..⟩,number_get ..,fun i j => number_get ..⟩
  intro i j e
  apply Fin.ext
  apply (List.getElem?_inj (l := xs) i.isLt (nodup_distinct _)).mp
  have left : xs[i.val]?=some (xs.get i) := List.getElem?_eq_getElem (by exact i.isLt)
  have right : xs[j.val]?=some (xs.get j) := List.getElem?_eq_getElem (by exact j.isLt)
  exact left.trans ((congrArg some e).trans right.symm)

abbrev Matrix := List (List Nat)

/-- The output contains only multiplication. Numeric names range from zero
    to the number of rows minus one. -/
def matrix (X : FiniteOps) : Matrix :=
  (List.finRange X.size).map fun i => (List.finRange X.size).map fun j => (X.mul i j).val

def entry (T : Matrix) (i j : Nat) := (T[i]?.getD [])[j]?.getD 0

@[simp] theorem matrix_length (X : FiniteOps) : (matrix X).length=X.size := by simp [matrix]

theorem matrix_entry (X : FiniteOps) (i j : Fin X.size) : entry (matrix X) i j=(X.mul i j).val := by
  simp [entry,matrix,List.getElem?_eq_getElem,i.isLt,j.isLt]

theorem square (X : FiniteOps) : ∀ row∈matrix X, row.length=X.size ∧ ∀ a∈row, a<X.size := by
  intro row mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  refine ⟨by simp,?_⟩
  intro a m; obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  exact (X.mul i j).isLt

end P455Table

end

/- Begin Problem455EffectiveMachineWriter (from finite-semigroup-identity-bases). -/
section

/- The finite input script, its tape contents, and the blank-input reduction
from the unconditional diagonal problem on ordinary binary-input machines. -/
namespace P455EffectiveWriter
open P455EffectiveMachine P455EffectivePrefix P455MachineLocal P455MachineCleanup P455MachineTable

def dataEnv (M : Ordinary g q) (A : Alphabet M) (word : List Bool) (p : Nat) : Env g :=
  ⟨inputTape M A word,p⟩

theorem input_fresh (M : Ordinary g q) (A : Alphabet M) (w : List Bool) :
    inputTape M A w (w.length+1)=M.blank := by simp [inputTape,List.getElem?_eq_none (Nat.le_refl w.length)]

theorem input_away (M : Ordinary g q) (A : Alphabet M) (w : List Bool) (k : Nat) :
    inputTape M A w (k+1)≠M.marker := by
  change (w[k]?).elim M.blank A.bit ≠ M.marker
  cases w[k]? with
  | none => exact M.blank_ne
  | some b => exact A.away b

theorem tape_snoc (M : Ordinary g q) (A : Alphabet M) (w : List Bool) (b : Bool) :
    writeAt (inputTape M A w) (w.length+1) (A.bit b)=inputTape M A (w++[b]) := by
  funext i
  cases i with
  | zero => simp [writeAt,inputTape]
  | succ j =>
    by_cases lt : j<w.length
    · have ne : j≠w.length := by omega
      simp [writeAt,ne,inputTape,List.getElem?_append_left lt]
    · have le : w.length≤j := by omega
      by_cases eq : j=w.length
      · subst j
        simp [writeAt,inputTape,List.getElem?_append_right]
      · have lt' : w.length<j := by omega
        have dead : w.length+1≤j := by omega
        have all : (w++[b]).length≤j := by simpa using dead
        simp [writeAt,eq,inputTape,List.getElem?_eq_none le,List.getElem?_eq_none all]

theorem push_bit (M : Ordinary g q) (A : Alphabet M) (p) (b) :
    effect M.marker (.putRight (A.bit b)) (dataEnv M A p (p.length+1))=
      dataEnv M A (p++[b]) ((p++[b]).length+1) := by
  simp [effect,dataEnv,write,motion,dest,input_fresh,M.blank_ne,A.away,tape_snoc]

theorem put_many (M : Ordinary g q) (A : Alphabet M) (w p : List Bool) :
    perform M.marker (w.map (fun b => Cmd.putRight (A.bit b))) (dataEnv M A p (p.length+1))=
    dataEnv M A (p++w) ((p++w).length+1) := by
  induction w generalizing p with
  | nil => simp [perform]
  | cons b ws ih =>
    change perform M.marker (ws.map (fun b => Cmd.putRight (A.bit b)))
      (effect M.marker (.putRight (A.bit b)) (dataEnv M A p (p.length+1))) = _
    rw [push_bit,ih]
    simp

theorem rewind (M : Ordinary g q) (A : Alphabet M) (w : List Bool) (k n : Nat) :
    perform M.marker (List.replicate n (.left : Cmd g)) (dataEnv M A w (k+n))=dataEnv M A w k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change perform M.marker (List.replicate n .left)
      (effect M.marker .left (dataEnv M A w (k+n+1))) = _
    have one : effect M.marker .left (dataEnv M A w (k+n+1))=dataEnv M A w (k+n) := by
      simp [effect,dataEnv,write,motion,dest,input_away,write_same]
    rw [one,ih]

def writer (M : Ordinary g q) (A : Alphabet M) (w : List Bool) : List (Cmd g) :=
  Cmd.right :: ((w.map (fun b => Cmd.putRight (A.bit b))) ++ List.replicate (w.length+1) .left)

theorem written (M : Ordinary g q) (A : Alphabet M) (w : List Bool) :
    perform M.marker (writer M A w) (dataEnv M A [] 0)=dataEnv M A w 0 := by
  have start : effect M.marker .right (dataEnv M A [] 0)=dataEnv M A [] 1 := by
    simp [effect,dataEnv,motion,write,dest,write_same]
  simp only [writer,perform,List.foldl_cons,List.foldl_append,start]
  change perform M.marker (List.replicate (w.length+1) .left)
    (perform M.marker (w.map (fun b => Cmd.putRight (A.bit b))) (dataEnv M A [] (([] : List Bool).length+1)))=_
  rw [put_many]
  simp only [List.nil_append]
  simpa using rewind M A w 0 (w.length+1)

def blankize (M : Ordinary g q) (A : Alphabet M) (w : List Bool) := install M (writer M A w)

theorem blankize_iff (M : Ordinary g q) (A : Alphabet M) (w : List Bool) :
    (∃ t, stopped (blankize M A w).2 t) ↔ HALT M (inputConfig M A w) := by
  let e := dataEnv M A [] 0
  let cs := writer M A w
  let N := (install M cs).2
  have initial : config₀ N = e.start N := by
    have m : N.marker=M.marker := installed_marker M cs
    have b : N.blank=M.blank := installed_blank M cs
    have f : (fun j => if j=0 then N.marker else N.blank) = inputTape M A [] := by
      funext j; cases j <;> simp [inputTape,m,b]
    simp [config₀,e,Env.start,dataEnv,f]
  exact (blank_halts N).symm.trans (initial ▸ (install_iff M cs e).trans (by
    change HALT M ((perform M.marker (writer M A w) (dataEnv M A [] 0)).start M) ↔ _
    rw [written]; rfl))

def diagonalInput (P : Ordinary g q) (B : Alphabet P) := blankize P B (selfBits P B)

theorem diagonal_input_iff (P : Ordinary g q) (B : Alphabet P) :
    (∃ t, stopped (diagonalInput P B).2 t) ↔ SelfHalt P B := blankize_iff P B _

theorem diagonal_basis (P : Ordinary g q) (B : Alphabet P) :
    P455Global.HasBasis (P455MachineReduction.model (diagonalInput P B).2) ↔ ¬SelfHalt P B :=
  (P455Decision.ordinary_equivalence _).trans (not_congr (diagonal_input_iff P B))

end P455EffectiveWriter

end

/- Begin Problem455TableSemantics (from finite-semigroup-identity-bases). -/
section



namespace P455TableSemantics
open P455Table P455FirstRewrite

def SemigroupTable (T : Matrix) : Prop :=
  0<T.length ∧ (∀ row∈T, row.length=T.length ∧ ∀ a∈row, a<T.length) ∧
  ∀ a b c, a<T.length → b<T.length → c<T.length →
    entry T (entry T a b) c=entry T a (entry T b c)

def HasUnit (T : Matrix) := ∃ u<T.length, ∀ i<T.length, entry T u i=i ∧ entry T i u=i

theorem output_laws {A : Type} {X : FiniteOps} {M : Model A} (p : Presents X M) :
    SemigroupTable (matrix X) ∧ HasUnit (matrix X) := by
  have assoc (a b c : Fin X.size) : X.mul (X.mul a b) c=X.mul a (X.mul b c) := by
    apply p.inj
    simp only [p.mul_eq,M.assoc]
  refine ⟨⟨by simpa using Nat.lt_of_le_of_lt (Nat.zero_le _) X.one.isLt,
    by simpa only [matrix_length] using square X,?_⟩,?_⟩
  · intro a b c ha hb hc
    let i : Fin X.size := ⟨a,by simpa using ha⟩
    let j : Fin X.size := ⟨b,by simpa using hb⟩
    let k : Fin X.size := ⟨c,by simpa using hc⟩
    change entry _ (entry _ i j) k=entry _ i (entry _ j k)
    simp only [matrix_entry]
    exact congrArg Fin.val (assoc i j k)
  · refine ⟨X.one.val,by simp,?_⟩
    intro i hi
    let j : Fin X.size := ⟨i,by simpa using hi⟩
    change entry _ X.one j=j.val ∧ entry _ j X.one=j.val
    simp only [matrix_entry]
    constructor
    · exact congrArg Fin.val (p.inj _ _ (by rw [p.mul_eq,p.one_eq,M.oneL]))
    · exact congrArg Fin.val (p.inj _ _ (by rw [p.mul_eq,p.one_eq,M.oneR]))

def value (T : Matrix) (f : Nat → Nat) : Nat → List Nat → Nat
  | a, [] => f a
  | a, b::w => entry T (f a) (value T f b w)

def wordValue (T : Matrix) (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a::w => value T f a w

def Valid (T : Matrix) (u v : List Nat) := ∀ f : Nat → Nat, (∀ x, f x<T.length) →
    wordValue T f u=wordValue T f v

def HasBasis (T : Matrix) := ∃ rules : List (List Nat × List Nat),
    (∀ u v, (u,v)∈rules → u≠[] ∧ v≠[] ∧ Valid T u v) ∧
    ∀ u v, u≠[] → v≠[] → Valid T u v → Derives (fun a b => (a,b)∈rules) u v

def code (X : FiniteOps) (f : Nat → Fin X.size) : Nat → List Nat → Fin X.size
  | x, [] => f x
  | x, y::ys => X.mul (f x) (code X f y ys)

theorem read_code (X : FiniteOps) (f : Nat → Fin X.size) (x : Nat) (w : List Nat) :
    value (matrix X) (fun a => (f a).val) x w=(code X f x w).val := by
  induction w generalizing x with
  | nil => rfl
  | cons y ys ih => exact (congrArg (entry _ (f x).val) (ih y)).trans (matrix_entry X _ _)

theorem decode_code {X : FiniteOps} {M : Model A} (p : Presents X M) (f : Nat → Fin X.size)
    (x : Nat) (w : List Nat) : p.decode (code X f x w)=M.eval (fun a => p.decode (f a)) (x::w) := by
  induction w generalizing x with
  | nil => simp [code,Model.eval,M.oneR]
  | cons y ys ih =>
    change p.decode (X.mul _ _)=M.op _ _
    rw [p.mul_eq,ih]

theorem valid_iff {X : FiniteOps} {M : Model A} (p : Presents X M) (u v : List Nat)
    (un : u≠[]) (vn : v≠[]) : Valid (matrix X) u v ↔ M.Valid u v := by
  obtain ⟨a,U,rfl⟩ := List.exists_cons_of_ne_nil un
  obtain ⟨b,V,rfl⟩ := List.exists_cons_of_ne_nil vn
  constructor
  · intro h g
    let f (i : Nat) := Classical.choose (p.surj (g i))
    have counts := h (fun x => (f x).val) (fun i => by simp)
    change value _ _ _ _=value _ _ _ _ at counts
    rw [read_code,read_code] at counts
    have E := congrArg p.decode (Fin.ext counts)
    rw [decode_code,decode_code] at E
    have fg : (fun i => p.decode (f i))=g := funext fun i => Classical.choose_spec (p.surj (g i))
    simpa only [fg] using E
  · intro h g bounded
    let f (i : Nat) : Fin X.size := ⟨g i,by simpa using bounded i⟩
    change value _ (fun i => (f i).val) _ _=value _ (fun i => (f i).val) _ _
    rw [read_code,read_code]
    exact congrArg Fin.val (p.inj _ _ ((decode_code p f a U).trans
      ((h (fun i => p.decode (f i))).trans (decode_code p f b V).symm)))

theorem basis_iff {X : FiniteOps} {M : Model A} (p : Presents X M) :
    HasBasis (matrix X) ↔ P455Global.HasBasis M := by
  constructor <;> rintro ⟨rules,sound,complete⟩ <;> refine ⟨rules,?_,?_⟩
  · intro u v m; obtain ⟨a,b,s⟩ := sound u v m
    exact ⟨a,b,(valid_iff p u v a b).mp s⟩
  · intro u v a b s; exact complete u v a b ((valid_iff p u v a b).mpr s)
  · intro u v m; obtain ⟨a,b,s⟩ := sound u v m
    exact ⟨a,b,(valid_iff p u v a b).mpr s⟩
  · intro u v a b s; exact complete u v a b ((valid_iff p u v a b).mp s)

end P455TableSemantics

end

/- Begin Problem455TableProduct (from finite-semigroup-identity-bases). -/
section



namespace P455TableProduct
open P455Table P455FirstRewrite

def pair (L : Listing A) (K : Listing B) : Listing (A × B) := by
  letI := L.eq
  letI := K.eq
  exact ⟨inferInstance,L.items.flatMap (fun x => K.items.map (Prod.mk x)),
    fun (x,y) => List.mem_flatMap.mpr ⟨x,L.all x,List.mem_map.mpr ⟨y,K.all y,rfl⟩⟩⟩

def update {I : Type} [DecidableEq I] {F : I → Type} (f : (i : I) → F i) (i : I) (v : F i) :
    (j : I) → F j := fun j => if h : i=j then h ▸ v else f j

def tuples {I : Type} [DecidableEq I] {F : I → Type} (default : (i : I) → F i)
    (L : (i : I) → Listing (F i)) : List I → List ((i : I) → F i)
  | [] => [default]
  | i::xs => (tuples default L xs).flatMap fun f => (L i).items.map (update f i)

theorem tuples_cover {I : Type} [DecidableEq I] {F : I → Type} (default : (i : I) → F i)
    (L : (i : I) → Listing (F i)) (xs : List I) (f : (i : I) → F i) :
    ∃ g∈tuples default L xs, ∀ i∈xs, g i=f i := by
  induction xs with
  | nil => exact ⟨default,by simp [tuples],by simp⟩
  | cons j xs ih =>
    obtain ⟨g,hg,ag⟩ := ih
    refine ⟨update g j (f j),List.mem_flatMap.mpr ⟨g,hg,List.mem_map_of_mem ((L j).all _)⟩,?_⟩
    intro i mem
    by_cases eq : j=i
    · subst i; simp [update]
    · exact (dif_neg eq).trans (ag i ((List.mem_cons.mp mem).resolve_left (Ne.symm eq)))

def family {I : Type} {F : I → Type} (indices : Listing I) (L : (i : I) → Listing (F i))
    (default : (i : I) → F i) : Listing ((i : I) → F i) := by
  letI := indices.eq
  letI (i : I) : DecidableEq (F i) := (L i).eq
  let eq : DecidableEq ((i : I) → F i) := fun f g =>
    if h : ∀ i∈indices.items, f i=g i then
      isTrue (funext fun i => h i (indices.all i))
    else isFalse (fun e => h fun i _ => congrFun e i)
  refine ⟨eq,tuples default L indices.items,?_⟩
  intro f
  obtain ⟨g,mem,all⟩ := tuples_cover default L indices.items f
  exact (funext (fun i => all i (indices.all i))) ▸ mem

def quotientModel (R : P455Quotient.Rules Nat) (T : List Nat) (cap : P455Quotient.Cap R.r T) :
    Model (P455Quotient.Q R T) where
  op := P455Quotient.mul R cap
  unit := P455Quotient.ofWord R T []
  assoc := P455Quotient.mul_assoc R cap
  oneL x := (P455Quotient.unit_laws R cap x).1
  oneR x := (P455Quotient.unit_laws R cap x).2

def quotientListing (R : P455Quotient.Rules Nat) (T : List Nat) (eq : DecidableEq (P455Quotient.Q R T)) :
    Listing (P455Quotient.Q R T) :=
  ⟨eq,Problem455Finite.carrier R T,Problem455Finite.carrier_complete R T⟩

end P455TableProduct

end

/- Begin Problem455PrimitivePrim (from finite-semigroup-identity-bases). -/
section

/- The primitive tester coordinates, in the enumeration order of the actual
   product. The computations below are certified in mathlib's Primrec. -/
namespace P455CataloguePrim
variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
theorem filter' {f : A → List B} {p : A → B → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun x => (f x).filter (p x)) := P455GraphPrim.filter hf hp

theorem count' [DecidableEq B] : Primrec₂ (fun (xs : List B) (a : B) => xs.count a) := by
  have f : Primrec (fun p : List B × B => (p.1.filter (fun a => a == p.2)).length) :=
    Primrec.list_length.comp (filter' Primrec.fst ((Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂))
  exact f.of_eq (fun _ => by simp [List.count,List.countP_eq_length_filter])
theorem all' {f : A→List B} {p : A→B→Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have h : Primrec (fun a => (f a).foldr (fun b t => p a b && t) true) :=
    Primrec.list_foldr hf (Primrec.const true) ((Primrec.and.comp
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂)
  apply h.of_eq
  intro x
  generalize f x = l
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem mem' [DecidableEq B] : PrimrecRel (fun (a : B) (xs : List B) => a∈xs) := by
  have h := Primrec.nat_lt.comp (Primrec.const 0) (count'.comp (Primrec.snd (α:=B) (β:=List B)) Primrec.fst)
  exact h.of_eq (fun _ => by simp [List.count_pos_iff])
theorem distinct' [DecidableEq B] : Primrec (@P455Table.distinct B _) := by
  have h : Primrec (fun xs : List B => List.recOn (motive := fun _ => List B) xs ([] : List B) (fun a tail result =>
      if a∈tail then result else a::result)) :=
    Primrec.list_rec Primrec.id (Primrec.const [])
      ((Primrec.ite (mem'.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂)
  apply h.of_eq
  intro xs
  induction xs with
  | nil => rfl
  | cons a l ih => exact congrArg (fun acc => if a∈l then acc else a::acc) ih

theorem words' : Primrec₂ (@Problem455Finite.wordsUpTo B) := P455GraphPrim.wordsUpTo

abbrev W := List Nat
abbrev Spec := W × Option (List (Nat×Nat))
def accept (r : Nat) (w : W) : Bool :=
  decide (w=List.replicate r 0) ||
    ((w.all (fun a => decide (a=0 ∨ a=1))) &&
     (w.all (fun a => decide (w.count a≤r))) && decide (0<w.count 0) &&
     decide (0<w.count 1) && decide (w.count 0 < r ∨ w.count 1 < r))

theorem accepted (r : Nat) (w : W) : accept r w=true ↔ w=P455FirstTesters.power r ∨ P455FirstTesters.Binary r w := by
  have cap : (∀ a∈w,w.count a≤r) ↔ P455Quotient.Cap r w := by
    constructor
    · intro h a
      by_cases m : a∈w
      · exact h a m
      · simp [List.count_eq_zero.mpr m]
    · exact fun h a _ => h a
  simp [accept,P455FirstTesters.power,P455FirstTesters.Binary,List.all_eq_true,cap,and_assoc]

theorem accept' : Primrec₂ accept := by
  let F := Nat×W
  have p0 : Primrec (fun z : F => List.replicate z.1 0) :=
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst) (Primrec₂.const (0:Nat))).of_eq (fun z=>by simp [List.map_const'])
  have names : Primrec (fun z : F => z.2.all (fun a => decide (a=0 ∨ a=1))) :=
    all' Primrec.snd ((PrimrecPred.or (Primrec.eq.comp (Primrec.snd (α:=F) (β:=Nat)) (Primrec.const 0))
      (Primrec.eq.comp Primrec.snd (Primrec.const 1))).decide.to₂)
  have cap : Primrec (fun z : F => z.2.all (fun a => decide (z.2.count a ≤ z.1))) :=
    all' Primrec.snd ((Primrec.nat_le.comp (count'.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).decide.to₂)
  have c0 : Primrec (fun z : F => z.2.count 0) := count'.comp Primrec.snd (Primrec.const 0)
  have c1 : Primrec (fun z : F => z.2.count 1) := count'.comp Primrec.snd (Primrec.const 1)
  have lo := Primrec.or.comp (Primrec.nat_lt.comp c0 Primrec.fst).decide (Primrec.nat_lt.comp c1 Primrec.fst).decide
  exact Primrec.or.comp (Primrec.eq.comp Primrec.snd p0).decide (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp names cap) (Primrec.nat_lt.comp (Primrec.const 0) c0).decide)
      (Primrec.nat_lt.comp (Primrec.const 0) c1).decide) (lo.of_eq (fun _=>by simp)))

def plain (r : Nat) := (Problem455Finite.wordsUpTo [0,1] (2*r)).filter (accept r)
theorem plain' : Primrec plain :=
  filter' (words'.comp (Primrec.const [0,1]) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)) accept'

theorem actual (r : Nat) : (P455Enum.primitive r).list.map Subtype.val = plain r := by
  unfold P455Enum.primitive P455Enum.selectSub plain
  simp only [List.map_map,Function.comp_def,List.attach_map_val,List.attach_map_subtype_val]
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp [accepted]

theorem map_distinct {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X → Y) (inj : Function.Injective f)
    (s : List X) : (P455Table.distinct s).map f = P455Table.distinct (s.map f) := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have mem : f x∈xs.map f ↔ x∈xs := by simp [inj.eq_iff]
    by_cases m : x∈xs <;> simp [P455Table.distinct,m,mem,ih]

def primitive (r : Nat) : List Spec :=
  (P455Table.distinct (P455Enum.primitive r).list).map (fun i => (i.val,none))
theorem primitive' : Primrec primitive := by
  have hs : Primrec (fun r => (P455Table.distinct (plain r)).map (fun w => (w,(none : Option (List (Nat×Nat)))))) :=
    Primrec.list_map (distinct'.comp plain') ((Primrec.snd.pair (Primrec.const none)).to₂)
  apply hs.of_eq
  intro r
  rw [←actual,←map_distinct Subtype.val Subtype.val_injective,List.map_map]
  rfl
end P455CataloguePrim

end

/- Begin Problem455TableBits (from finite-semigroup-identity-bases). -/
section

/- A self-delimiting bit encoding for the table problem. The order,
   followed by the n^2 entries in row-major order, are unary numerals. -/
namespace P455TableBits
open P455Table P455TableSemantics

def unary (n : Nat) := List.replicate n true ++ [false]

def readNat : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::xs => some (0,xs)
  | true::xs => (readNat xs).map fun (n,rest) => (n+1,rest)

theorem read_unary (n : Nat) (s : List Bool) : readNat (unary n++s)=some (n,s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (readNat (unary n++s)).map _ = _
    rw [ih]; rfl

def readMany (read : List Bool → Option (A × List Bool)) :
    Nat → List Bool → Option (List A × List Bool)
  | 0, s => some ([],s)
  | n+1, s => do
      let (a,rest) ← read s
      let (tail,last) ← readMany read n rest
      return (a::tail,last)

theorem read_many {read : List Bool → Option (A × List Bool)} (emit : A → List Bool)
    (xs : List A) (ok : ∀ x∈xs, ∀ s, read (emit x ++ s)=some (x,s)) (rest : List Bool) :
    readMany read xs.length (xs.flatMap emit ++ rest)=some (xs,rest) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,readMany,ok a List.mem_cons_self]
    simp [ih (fun x m => ok x (List.mem_cons_of_mem a m))]

def row (xs : List Nat) := xs.flatMap unary
def encode (T : Matrix) := unary T.length ++ T.flatMap row

def parse (s : List Bool) : Option Matrix := do
  let (n,rest) ← readNat s
  let (rows,last) ← readMany (readMany readNat n) n rest
  if last.isEmpty then some rows else none

theorem roundtrip {T : Matrix} (square : ∀ xs∈T, xs.length=T.length) : parse (encode T)=some T := by
  have row_ok (xs : List Nat) (mem : xs∈T) (s : List Bool) :
      readMany readNat T.length (row xs ++ s)=some (xs,s) := by
    rw [←square xs mem]
    exact read_many unary xs (fun x _ => read_unary x) s
  have result := read_many row T row_ok []
  simp only [List.append_nil] at result
  simp [parse,encode,read_unary,result]

theorem matrix_roundtrip (X : FiniteOps) : parse (encode (matrix X))=some (matrix X) :=
  roundtrip (fun xs m => (P455Table.square X xs m).1.trans (matrix_length X).symm)

def Separates (answer : List Bool → Bool → Prop) := ∀ T : Matrix, SemigroupTable T →
  ∃ b, answer (encode T) b ∧ (b=true ↔ HasBasis T)

end P455TableBits

end

/- Begin Problem455NumericProduct (from finite-semigroup-identity-bases). -/
section

/- A first-order direct-product serializer. Runtime values are solely
natural numbers, lists of numbers and matrices. -/
namespace P455NumericProduct
open P455Table P455FirstRewrite P455FirstTesters

def grid (n : Nat) (f : Nat → Nat → Nat) : Matrix :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

def tensor (T U : Matrix) : Matrix :=
  let d := U.length
  grid (T.length*d) (fun i j => entry U (i%d) (j%d) + entry T (i/d) (j/d)*d)

def singleton : Matrix := [[0]]

def assemble (factors : List Matrix) : Matrix := factors.foldr tensor singleton

def pack (i : Fin n) (j : Fin m) : Fin (n*m) := ⟨j.val+i.val*m,by
  have h := Nat.mul_le_mul_right m i.isLt
  rw [Nat.succ_mul] at h
  have v := j.isLt; omega⟩

def major (hm : 0<m) (k : Fin (n*m)) : Fin n := ⟨k.val/m,(Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩
def minor (hm : 0<m) (k : Fin (n*m)) : Fin m := ⟨k.val%m,Nat.mod_lt _ hm⟩

theorem major_pack (hm : 0<m) (i : Fin n) (j : Fin m) : major hm (pack i j)=i := by
  apply Fin.ext
  simp [major,pack,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt j.isLt]

theorem minor_pack (hm : 0<m) (i : Fin n) (j : Fin m) : minor hm (pack i j)=j := by
  apply Fin.ext; simp [minor,pack,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]

theorem pack_parts (hm : 0<m) (k : Fin (n*m)) : pack (major hm k) (minor hm k)=k := by
  apply Fin.ext
  change k.val%m+k.val/m*m=k.val
  rw [Nat.mul_comm (k.val/m) m,Nat.mod_add_div]

def positive (Y : FiniteOps) : 0<Y.size := Nat.lt_of_le_of_lt (Nat.zero_le _) Y.one.isLt

def prodOps (X Y : FiniteOps) : FiniteOps :=
  ⟨X.size*Y.size,pack X.one Y.one,fun i j =>
    pack (X.mul (major (positive Y) i) (major (positive Y) j))
      (Y.mul (minor (positive Y) i) (minor (positive Y) j))⟩

def prodPresents {M : Model A} {N : Model B} {X Y} (p : Presents X M) (q : Presents Y N) :
    Presents (prodOps X Y) (combine M N) where
  decode k := (p.decode (major (positive Y) k),q.decode (minor (positive Y) k))
  inj i j eq := by
    have u := p.inj _ _ (congrArg Prod.fst eq)
    have v := q.inj _ _ (congrArg Prod.snd eq)
    have same : pack (major (positive Y) i) (minor (positive Y) i) =
        pack (major (positive Y) j) (minor (positive Y) j) := by rw [u,v]
    exact (pack_parts (positive Y) i).symm.trans
      (same.trans (pack_parts (positive Y) j))
  surj := by
    rintro ⟨a,b⟩
    obtain ⟨i,hi⟩ := p.surj a; obtain ⟨j,hj⟩ := q.surj b
    exact ⟨pack i j,by simp [major_pack,minor_pack,hi,hj]⟩
  one_eq := by simp [prodOps,major_pack,minor_pack,combine,p.one_eq,q.one_eq]
  mul_eq := by intro i j; simp [prodOps,major_pack,minor_pack,combine,p.mul_eq,q.mul_eq]

theorem tensor_matrix (X Y : FiniteOps) :
    tensor (matrix X) (matrix Y)=matrix (prodOps X Y) := by
  apply List.ext_getElem (by simp [tensor,grid,prodOps])
  intro i hi _
  have ib : i<X.size*Y.size := by simpa [tensor,grid] using hi
  let a : Fin (X.size*Y.size) := ⟨i,ib⟩
  apply List.ext_getElem (by simp [tensor,grid,matrix,prodOps])
  intro j hj _
  have jb : j<X.size*Y.size := by simpa [tensor,grid,matrix] using hj
  let b : Fin (X.size*Y.size) := ⟨j,jb⟩
  have l := matrix_entry X (major (positive Y) a) (major (positive Y) b)
  have r := matrix_entry Y (minor (positive Y) a) (minor (positive Y) b)
  simp only [major,minor,a,b] at l r
  simp only [tensor,grid,matrix_length,List.getElem_map,List.getElem_range]
  rw [l,r]
  simp only [matrix,List.getElem_map,List.getElem_finRange]
  rfl

def unitOps : FiniteOps := ⟨1,0,fun _ _ => 0⟩
def unitModel : Model Unit where
  op _ _ := ()
  unit := ()
  assoc _ _ _ := rfl
  oneL _ := rfl
  oneR _ := rfl

def unitPresents : Presents unitOps unitModel where
  decode _ := ()
  inj i j _ := Fin.ext (by have a := i.isLt; have b := j.isLt; change i.val<1 at a; change j.val<1 at b; omega)
  surj _ := ⟨⟨0,Nat.zero_lt_one⟩,rfl⟩
  one_eq := rfl
  mul_eq _ _ := rfl

/-- This specification is used only in the proof, not in the serializer. -/
def Represents (T : Matrix) (M : Model A) := ∃ X, T=matrix X ∧ Nonempty (Presents X M)

theorem represents_tensor {M : Model A} {N : Model B} {T U} (a : Represents T M) (b : Represents U N) :
    Represents (tensor T U) (combine M N) := by
  obtain ⟨X,rfl,⟨p⟩⟩ := a; obtain ⟨Y,rfl,⟨q⟩⟩ := b
  exact ⟨prodOps X Y,tensor_matrix _ _,⟨prodPresents p q⟩⟩

structure Coordinate where
  carrier : Type
  model : Model carrier
  raw : Matrix

def carrier : List Coordinate → Type
  | [] => Unit
  | c::cs => c.carrier × carrier cs

def family : (cs : List Coordinate) → Model (carrier cs)
  | [] => unitModel
  | c::cs => combine c.model (family cs)

/-- This holds for the full list with multiplicities, including empty and
singleton families. The raw fold depends only on the lists of numbers. -/
theorem assemble_represents (cs : List Coordinate)
    (ok : ∀ c∈cs,Represents c.raw c.model) : Represents (assemble (cs.map Coordinate.raw)) (family cs) := by
  induction cs with
  | nil => exact ⟨unitOps,rfl,⟨unitPresents⟩⟩
  | cons c cs ih =>
    exact represents_tensor (ok c List.mem_cons_self) (ih (fun z hz => ok z (List.mem_cons_of_mem _ hz)))

end P455NumericProduct

end

/- Begin Problem455BinaryTerms (from finite-semigroup-identity-bases). -/
section

/- A free-semigroup word and a binary multiplication term describe the
   same identity modulo associativity. There is no constant constructor. -/
namespace P455BinaryTerms
open P455FirstRewrite P455Table P455TableSemantics

inductive Term where
  | var (i : Nat)
  | mul (s t : Term)
  deriving DecidableEq

def flat : Term → W
  | .var i => [i]
  | .mul s t => flat s ++ flat t

theorem nonempty (t : Term) : flat t≠[] := by induction t <;> simp_all [flat]

def fromHead (x : Nat) : W → Term
  | [] => .var x
  | y::w => .mul (.var x) (fromHead y w)

def fromWord : W → Term
  | [] => .var 0
  | x::xs => fromHead x xs

@[simp] theorem flat_head (x : Nat) (w : W) : flat (fromHead x w)=x::w := by
  induction w generalizing x with
  | nil => rfl
  | cons y ys ih => simp [fromHead,flat,ih]

theorem flat_from {w : W} (ne : w≠[]) : flat (fromWord w)=w := by
  cases w with | nil => contradiction | cons x xs => exact flat_head _ _

def inst (f : Nat → Term) : Term → Term
  | .var i => f i
  | .mul s t => .mul (inst f s) (inst f t)

theorem flat_inst (f : Nat → Term) (t : Term) :
    flat (inst f t)=(flat t).flatMap (fun i => flat (f i)) := by
  induction t <;> simp_all [inst,flat,List.flatMap_append]

/-- Ordinary equational deduction in semigroups. The associativity
    constructor is the instance of one three-variable binary identity. -/
inductive Proof (G : Term → Term → Prop) : Term → Term → Prop
  | refl (x) : Proof G x x
  | symm : Proof G x y → Proof G y x
  | trans : Proof G x y → Proof G y z → Proof G x z
  | gen : G x y → Proof G x y
  | mul : Proof G x y → Proof G z t → Proof G (.mul x z) (.mul y t)
  | subst (f) : Proof G x y → Proof G (inst f x) (inst f y)
  | assoc (x y z) : Proof G (.mul (.mul x y) z) (.mul x (.mul y z))

theorem join (G) (a : Nat) (A : W) (b : Nat) (B : W) :
    Proof G (.mul (fromHead a A) (fromHead b B)) (fromHead a (A++b::B)) := by
  induction A generalizing a with
  | nil => exact .refl _
  | cons x xs ih => exact .trans (.assoc _ _ _) (.mul (.refl _) (ih x))

theorem norm (G) (x : Term) : Proof G x (fromWord (flat x)) := by
  induction x with
  | var x => exact .refl _
  | mul s t hs ht =>
    apply Proof.trans (.mul hs ht)
    obtain ⟨a,A,ea⟩ := List.exists_cons_of_ne_nil (nonempty s)
    obtain ⟨b,B,eb⟩ := List.exists_cons_of_ne_nil (nonempty t)
    simp only [flat,ea,eb,fromWord,List.cons_append]
    exact join G a A b B

theorem assoc_eq (G) {s t : Term} (e : flat s=flat t) : Proof G s t :=
  (norm G s).trans (e.symm ▸ (norm G t).symm)

def frame (l r : W) (t : Term) : Term :=
  let left := if l=[] then t else .mul (fromWord l) t
  if r=[] then left else .mul left (fromWord r)

theorem flat_frame (l r : W) (t : Term) : flat (frame l r t)=l++flat t++r := by
  by_cases a : l=[] <;> by_cases b : r=[] <;> simp [frame,a,b,flat,flat_from]

theorem proof_frame {G} (l r : W) {x y} (e : Proof G x y) :
    Proof G (frame l r x) (frame l r y) := by
  by_cases a : l=[] <;> by_cases b : r=[] <;> simp [frame,a,b] <;>
    first | exact e | exact .mul (.refl _) e | exact .mul e (.refl _)
          | exact .mul (.mul (.refl _) e) (.refl _)

theorem step_in_terms {G : W → W → Prop} {H} (rules : ∀ u v, G u v → Proof H (fromWord u) (fromWord v))
    {a b : W} (step : Step G a b) : Proof H (fromWord a) (fromWord b) := by
  obtain ⟨u,v,l,r,h,rule,un,vn,ne,rfl,rfl⟩ := step
  let f (i : Nat) := fromWord (h i)
  have fold (w : W) (wn : w≠[]) : flat (frame l r (inst f (fromWord w)))=l++w.flatMap h++r := by
    have ef : (fun i => flat (f i))=h := funext fun i => flat_from (ne i)
    rw [flat_frame,flat_inst,flat_from wn,ef]
  have align (w : W) (wn : w≠[]) :
      Proof H (fromWord (l++w.flatMap h++r)) (frame l r (inst f (fromWord w))) := by
    have pos : l++w.flatMap h++r≠[] := by rw [←fold w wn]; exact nonempty _
    exact assoc_eq H ((flat_from pos).trans (fold w wn).symm)
  have middle : Proof H (fromWord u) (fromWord v) :=
    rule.elim (fun m => rules _ _ m) (fun m => (rules _ _ m).symm)
  exact (align u un).trans ((proof_frame l r (.subst f middle)).trans (align v vn).symm)

theorem words_to_terms {G : W → W → Prop} {H} (rules : ∀ u v, G u v → Proof H (fromWord u) (fromWord v))
    {a b : W} (path : Derives G a b) : Proof H (fromWord a) (fromWord b) := by
  induction path with
  | refl => exact .refl _
  | snoc _ e ih => exact ih.trans (step_in_terms rules e)

theorem terms_to_words {G : W → W → Prop} {H} (rules : ∀ u v, H u v → Derives G (flat u) (flat v))
    {a b} (path : Proof H a b) : Derives G (flat a) (flat b) := by
  induction path with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm (fun e => P455ReductionBoundary.sym_step e)
  | trans _ _ ih ik => exact ih.trans ik
  | gen e => exact rules _ _ e
  | @mul x y z t _ _ ih ik =>
    exact (by simpa using P455Prefix.context_derives [] (flat z) ih :
      Derives G (flat x++flat z) (flat y++flat z)).trans
      (by simpa [flat] using P455Prefix.context_derives (flat y) [] ik)
  | subst f _ ih =>
    simp only [flat_inst]
    exact P455Prefix.substitute_deduction _ (fun i => nonempty (f i)) ih
  | assoc x y z => simp [flat,List.append_assoc,P455Quotient.Walk.refl]

end P455BinaryTerms

end

/- Begin Problem455TableFactors (from finite-semigroup-identity-bases). -/
section

/- These finite catalogues and quotient equalities are plugged into the
   concrete compiler by the output module. Functions here assemble exactly
   the dependent products used in the rank theorem. -/
namespace P455TableFactors
open P455Table P455TableProduct P455FirstRewrite P455Witness P455Paths


abbrev Whole (r : Nat) (allow : Tag → Prop) (ts : Tiles) :=
    P455FirstTesters.Carrier r ×
      ((P455GuardProduct.Carrier r allow ts × P455EdgeProduct.Carrier r allow ts) ×
       (P455BinaryProduct.Carrier r allow × P455StructuralProduct.Carrier r allow))

def components {I : Type} (C : Listing I) (rs : I → P455Quotient.Rules Nat) (ts : I → List Nat)
    (eq : ∀ i, DecidableEq (P455Quotient.Q (rs i) (ts i))) :
    Listing ((i : I) → P455Quotient.Q (rs i) (ts i)) :=
  family C (fun i => quotientListing _ _ (eq i)) (fun i => P455Quotient.zero (rs i) (ts i))

structure Catalogues (r : Nat) (allow : Tag → Prop) (ts : Tiles) where
  primitive : Listing (P455FirstTesters.Index r)
  binary : Listing (P455BinaryProduct.Index r allow)
  structural : Listing (P455StructuralProduct.Index r allow)
  guard : Listing (P455GuardProduct.Index r allow ts)
  edge : Listing (P455EdgeProduct.Index r allow ts)

structure EqualityTests (r : Nat) (allow : Tag → Prop) (ts : Tiles) where
  plain : ∀ T : List Nat, DecidableEq (P455Quotient.Q (P455FirstTesters.plain r) T)
  binary : ∀ i : P455BinaryProduct.Index r allow, DecidableEq (P455Quotient.Q i.R i.T)
  guard : ∀ i : P455GuardProduct.Index r allow ts, DecidableEq (P455Quotient.Q i.R i.T)
  edge : ∀ i : P455EdgeProduct.Index r allow ts, DecidableEq (P455Quotient.Q i.R i.T)

def listing {r allow ts} (C : Catalogues r allow ts) (E : EqualityTests r allow ts) :
    Listing (Whole r allow ts) :=
  pair (components C.primitive (fun _ => P455FirstTesters.plain r) Subtype.val (fun i => E.plain i.val))
    (pair (pair (components C.guard _ _ E.guard) (components C.edge _ _ E.edge))
      (pair (components C.binary _ _ E.binary)
        (components C.structural (fun _ => P455FirstTesters.plain r) _ (fun i => E.plain i.T))))

end P455TableFactors

end

/- Begin Problem455EffectiveQTable (from finite-semigroup-identity-bases). -/
section



namespace P455EffectiveQTable
open P455Quotient P455Table P455TableProduct
abbrev W := List Nat

def plainEq (r : Nat) (T : W) : DecidableEq (Q (P455FirstTesters.plain r) T) :=
  P455EffectiveQ.decEq _ (fun _ _ => false) (fun _ _ => by simp [P455FirstTesters.plain]) T

def plainListing (r : Nat) (T : W) := quotientListing (P455FirstTesters.plain r) T (plainEq r T)

def plainOps (r : Nat) (T : W) (cap : Cap r T) :=
  finiteOps (plainListing r T) (quotientModel _ T cap)

def plainPresents (r : Nat) (T : W) (cap : Cap r T) :
    Presents (plainOps r T cap) (quotientModel (P455FirstTesters.plain r) T cap) :=
  presentation .. 

section
variable {tags : List (List Bool)} {marks : Nat → Nat → Bool}
  {allow : List Bool → Prop} {mark : Nat → Nat → Prop}
  (tag_ok : ∀ t,t∈tags ↔ allow t) (mark_ok : ∀ a b,marks a b=true ↔ mark a b)

def markedListing (r : Nat) (T : W) := quotientListing (Problem455Finite.rules r allow mark) T
  (P455EffectiveQMove.markedEq tag_ok mark_ok r T)

def markedOps (r : Nat) (T : W) (cap : Cap r T) :=
  finiteOps (markedListing tag_ok mark_ok r T) (quotientModel _ T cap)

def markedPresents (r : Nat) (T : W) (cap : Cap r T) :
    Presents (markedOps tag_ok mark_ok r T cap) (quotientModel (Problem455Finite.rules r allow mark) T cap) :=
  presentation ..
end
end P455EffectiveQTable

end

/- Begin Problem455MachineParse (from finite-semigroup-identity-bases). -/
section

/- Constructive bit-level decoding for the ordinary program and the two
   input-alphabet names in the diagonal construction. -/
namespace P455MachineParse
open P455EffectiveMachine P455MachineLocal P455MachineCleanup
open P455TableBits (readNat readMany read_unary read_many)
abbrev Bits := List Bool
abbrev Parser (α : Type) := Bits → Option (α × Bits)
abbrev Programs := (g : Nat) × (q : Nat) × Code g q

def asFin (n k : Nat) : Option (Fin n) := if h : k<n then some ⟨k,h⟩ else none
@[simp] theorem asFin_val (x : Fin n) : asFin n x.val = some x := by simp [asFin,x.isLt]

def decodeEntry (g q : Nat) : Nat → Option (Option (Ins (Fin g) (Fin q)))
  | 0 => some none
  | k+1 => do
     let z ← asFin q ((k/3)/g)
     let a ← asFin g ((k/3)%g)
     let d := if k%3=0 then Direction.left else if k%3=1 then Direction.stay else Direction.right
     return some ⟨z,a,d⟩

theorem entry_roundtrip (x : Option (Ins (Fin g) (Fin q))) : decodeEntry g q (entryCode g x)=some x := by
  cases x with
  | none => rfl
  | some ins =>
    obtain ⟨z,a,d⟩ := ins
    have gp : 0<g := Nat.zero_lt_of_lt a.isLt
    have split₁ : (g*z.val+a.val)/g=z.val := by rw [Nat.mul_add_div gp,Nat.div_eq_of_lt a.isLt,Nat.add_zero]
    have split₂ : (g*z.val+a.val)%g=a.val := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt a.isLt]
    have code' : 1+3*(g*z.val+a.val)+dirCode d = (3*(g*z.val+a.val)+dirCode d)+1 := by omega
    change decodeEntry g q (1+3*(g*z.val+a.val)+dirCode d)=_
    rw [code']
    have small : dirCode d < 3 := by cases d <;> decide
    simp only [decodeEntry,Nat.mul_add_div (by decide : 0<3),Nat.div_eq_of_lt small,
      Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt small,split₁,split₂,asFin_val,Option.bind_some]
    cases d <;> rfl

def fromN (f : Nat → Option α) : Parser α := fun s=>do
  let (k,tail) ← readNat s
  let a ← f k
  return (a,tail)
def readVec (n : Nat) (parse : Parser α) : Parser (Vector α n) := fun s=>do
  let (xs,tail) ← readMany parse n s
  if h : xs.length=n then return (⟨xs.toArray,by simpa using h⟩,tail) else none

theorem vec_read (parse : Parser α) (emit : α → Bits) (ok : ∀ x s,parse (emit x++s)=some (x,s))
    (v : Vector α n) (s : Bits) : readVec n parse (v.toList.flatMap emit++s)=some (v,s) := by
  have h := read_many emit v.toList (fun x _ => ok x) s
  rw [Vector.length_toList] at h
  simp [readVec,h,Vector.length_toList]
  cases v <;> simp [Vector.toList]

def rowBits (g : Nat) (v : Vector (Option (Ins (Fin g) (Fin q))) g) :=
  v.toList.flatMap (fun x => unary (entryCode g x))

def parsePayload : Parser Programs := fun s=>do
  let (g,t) ← readNat s
  let (q,t) ← readNat t
  let (mark,t) ← fromN (asFin g) t
  let (blank,t) ← fromN (asFin g) t
  let (start,t) ← fromN (asFin q) t
  let (rows,t) ← readVec q (readVec g (fromN (decodeEntry g q))) t
  return (⟨g,q,mark,blank,start,rows⟩,t)

theorem payload_roundtrip (C : Code g q) (s : Bits) : parsePayload (C.bits++s)=some (⟨g,q,C⟩,s) := by
  have one (x : Option (Ins (Fin g) (Fin q))) (t : Bits) :
      fromN (decodeEntry g q) (unary (entryCode g x)++t)=some (x,t) := by
    simp [fromN,show P455EffectiveMachine.unary=P455TableBits.unary from rfl,read_unary,entry_roundtrip]
  have row_read (v : Vector (Option (Ins (Fin g) (Fin q))) g) (t : Bits) :
      readVec g (fromN (decodeEntry g q)) (rowBits g v++t)=some (v,t) := vec_read _ _ one v t
  have rows := vec_read _ _ row_read C.rows s
  have eq : C.bits = unary g ++ unary q ++ unary C.marker.val ++ unary C.blank.val ++ unary C.start.val ++
      C.rows.toList.flatMap (rowBits g) := by
    simp only [Code.bits,Code.numerals,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    congr 1
    generalize C.rows.toList = xs
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.append_cancel_left_eq] at ih; simp [List.flatMap_append,rowBits,List.flatMap_map,Function.comp_def,ih]
  have readN (k : Nat) (t : Bits) : readNat (unary k++t)=some (k,t) := read_unary k t
  have readF {m} (a : Fin m) (t : Bits) : fromN (asFin m) (unary a.val++t)=some (a,t) := by simp [fromN,readN]
  rw [eq]
  simp [parsePayload,List.append_assoc,readN,readF,rows]


def exactParse (p : Parser α) (s : Bits) : Option α := do
  let (v,t) ← p s
  if t.isEmpty then some v else none
def parseCode := exactParse parsePayload
@[simp] theorem code_roundtrip (C : Code g q) : parseCode C.bits=some ⟨g,q,C⟩ := by
  have ok := payload_roundtrip C []
  simp [parseCode,exactParse,List.append_nil] at ok ⊢
  rw [ok]; rfl
end P455MachineParse

end

/- Begin Problem455IndexedProduct (from finite-semigroup-identity-bases). -/
section

/- First-order assembly of all raw coordinate tables. The mathematical
   product retains one coordinate per original index. -/
namespace P455IndexedProduct
open P455Table P455NumericProduct P455FirstRewrite P455FirstTesters

theorem transport {A B : Type} {M : Model A} {N : Model B} {T : Matrix}
    (present : Represents T M) (f : A → B)
    (inj : ∀ x y, f x=f y → x=y) (surj : ∀ y, ∃ x, f x=y)
    (unit : f M.unit=N.unit) (mul : ∀ x y, f (M.op x y)=N.op (f x) (f y)) : Represents T N := by
  obtain ⟨X,rfl,⟨p⟩⟩ := present
  exact ⟨X,rfl,⟨⟨fun i => f (p.decode i),fun i j eq => p.inj i j (inj _ _ eq),by
    intro y; obtain ⟨x,rfl⟩ := surj y; obtain ⟨i,e⟩ := p.surj x; exact ⟨i,congrArg f e⟩,
    (congrArg f p.one_eq).trans unit,fun i j => (congrArg f (p.mul_eq i j)).trans (mul _ _)⟩⟩⟩

abbrev Sections {I : Type} (F : I → Type) (s : List I) := (i : I) → i∈s → F i

def restricted {I : Type} {F : I → Type} (models : (i:I) → Model (F i)) (s : List I) : Model (Sections F s) where
  op a b i h := (models i).op (a i h) (b i h)
  unit i _ := (models i).unit
  assoc _ _ _ := funext (fun i => funext fun _ => (models i).assoc ..)
  oneL _ := funext fun i => funext fun _ => (models i).oneL _
  oneR _ := funext fun i => funext fun _ => (models i).oneR _

def full {I : Type} {F : I → Type} (models : (i : I) → Model (F i)) : Model ((i : I) → F i) where
  op f g i := (models i).op (f i) (g i)
  unit i := (models i).unit
  assoc _ _ _ := funext fun i => (models i).assoc ..
  oneL _ := funext fun i => (models i).oneL _
  oneR _ := funext fun i => (models i).oneR _

def glue {I : Type} [DecidableEq I] {F : I → Type} (j : I) (s : List I) (v : F j × Sections F s) :
    Sections F (j::s) := fun i h =>
  if eq : j=i then eq ▸ v.1 else v.2 i ((List.mem_cons.mp h).resolve_left (Ne.symm eq))

theorem glue_inj {I : Type} [DecidableEq I] {F : I → Type} (j : I) (s : List I) (fresh : j∉s)
    (u v : F j × Sections F s) (e : glue j s u=glue j s v) : u=v := by
  apply Prod.ext
  · simpa [glue] using congrArg (fun f : Sections F (j::s) => f j List.mem_cons_self) e
  · funext i h
    have diff : j≠i := fun eq => fresh (eq ▸ h)
    simpa [glue,diff] using congrArg (fun f : Sections F (j::s) => f i (List.mem_cons_of_mem _ h)) e

theorem glue_surj {I : Type} [DecidableEq I] {F : I → Type} (j : I) (s : List I)
    (v : Sections F (j::s)) : ∃ u, glue j s u=v := by
  refine ⟨(v j List.mem_cons_self,fun i h => v i (List.mem_cons_of_mem _ h)),?_⟩
  funext i h
  by_cases eq : j=i
  · subst i; simp [glue]
  · simp [glue,eq]

theorem partial_product {I : Type} [DecidableEq I] {F : I → Type} (models : (i : I) → Model (F i))
    (raw : I → Matrix) (ok : ∀ i, Represents (raw i) (models i))
    (s : List I) (nd : s.Nodup) : Represents (assemble (s.map raw)) (restricted models s) := by
  induction s with
  | nil =>
    let send (_ : Unit) : Sections F [] := fun _ h => nomatch h
    apply transport (M:=unitModel) (f:=send) ⟨unitOps,rfl,⟨unitPresents⟩⟩
    · intro _ _ _; rfl
    · intro y; exact ⟨(),funext fun _ => funext fun h => nomatch h⟩
    · exact funext fun _ => funext fun h => nomatch h
    · intro _ _; exact funext fun _ => funext fun h => nomatch h
  | cons j s ih =>
    have info := List.nodup_cons.mp nd
    apply transport (represents_tensor (ok j) (ih info.2)) (glue j s)
      (glue_inj j s info.1) (glue_surj j s)
    · funext i h
      by_cases eq : j=i
      · subst i; simp [glue,combine,restricted]
      · simp [glue,eq,combine,restricted]
    · intro u v; funext i h
      by_cases eq : j=i
      · subst i; simp [glue,combine,restricted]
      · simp [glue,eq,combine,restricted]

theorem complete_product {I : Type} [DecidableEq I] {F : I → Type} (models : (i : I) → Model (F i))
    (raw : I → Matrix) (ok : ∀ i, Represents (raw i) (models i)) (s : List I)
    (nd : s.Nodup) (all : ∀ i, i∈s) :
    Represents (assemble (s.map raw)) (full models) := by
  apply transport (partial_product models raw ok s nd) (fun f i => f i (all i))
  · intro f g eq; exact funext fun i => funext fun _ => congrFun eq i
  · intro g; exact ⟨fun i _ => g i,rfl⟩
  · rfl
  · intro _ _; rfl

end P455IndexedProduct

end

/- Begin Problem455NumericProductPrim (from finite-semigroup-identity-bases). -/
section

/- Primitive-recursive numeric product on the standard mathlib encodings
of matrices. The theorem refers to the actual first-order core function. -/
namespace P455NumericProductPrim
open P455Table P455NumericProduct
variable {A : Type} [Primcodable A]

theorem entry' {T : A→Matrix} {i j : A→Nat} (t : Primrec T) (a : Primrec i) (b : Primrec j) :
    Primrec (fun x => entry (T x) (i x) (j x)) := by
  have row := Primrec.option_getD.comp (Primrec.list_getElem?.comp t a) (Primrec.const [])
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp row b) (Primrec.const 0)

theorem grid' {n : A→Nat} {f : A→Nat→Nat→Nat} (dim : Primrec n)
    (elem : Primrec (fun p : (A×Nat)×Nat => f p.1.1 p.1.2 p.2)) :
    Primrec fun x => grid (n x) (f x) := by
  exact Primrec.list_map (Primrec.list_range.comp dim)
    (Primrec₂.mk (Primrec.list_map (Primrec.list_range.comp (dim.comp Primrec.fst)) elem.to₂))

theorem tensor' : Primrec₂ tensor := by
  apply Primrec₂.mk
  apply grid' (Primrec.nat_mul.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))
  let Src := ((Matrix×Matrix)×Nat)×Nat
  have l : Primrec (fun a : Src => a.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have r : Primrec (fun a : Src => a.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have d := Primrec.list_length.comp r
  have i : Primrec (fun a : Src => a.1.2) := Primrec.snd.comp Primrec.fst
  have j : Primrec (fun a : Src => a.2) := Primrec.snd
  exact Primrec.nat_add.comp (entry' r (Primrec.nat_mod.comp i d) (Primrec.nat_mod.comp j d))
    (Primrec.nat_mul.comp (entry' l (Primrec.nat_div.comp i d) (Primrec.nat_div.comp j d)) d)

theorem assemble' : Primrec assemble := by
  exact Primrec.list_foldr (h:=fun (_ : List Matrix) (p : Matrix × Matrix) => tensor p.1 p.2) (Primrec.id (α:=List Matrix)) (Primrec.const P455NumericProduct.singleton)
    (Primrec₂.mk (tensor'.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem unary : Primrec P455TableBits.unary := by
  have bits : Primrec (fun n : Nat => (List.range n).map (fun _ => true)) :=
    Primrec.list_map Primrec.list_range (Primrec₂.const true)
  exact (Primrec.list_append.comp bits (Primrec.const [false])).of_eq (fun _ => by
    simp [P455TableBits.unary,List.map_const'])

theorem row : Primrec P455TableBits.row :=
  Primrec.list_flatMap Primrec.id (unary.comp Primrec.snd).to₂

theorem encode : Primrec P455TableBits.encode :=
  Primrec.list_append.comp (unary.comp Primrec.list_length)
    (Primrec.list_flatMap Primrec.id (row.comp Primrec.snd).to₂)

theorem bits_of_product : Primrec (fun cs => P455TableBits.encode (assemble cs)) :=
  encode.comp assemble'

end P455NumericProductPrim

end

/- Begin Problem455BinaryBasis (from finite-semigroup-identity-bases). -/
section

/- Binary multiplication terms on every valid tabulated semigroup.
   The two definitions of finite basability have equivalent truth values. -/
namespace P455BinaryBasis
open P455BinaryTerms P455FirstRewrite P455Table P455TableSemantics

def eval (T : Matrix) (f : Nat → Nat) : Term → Nat
  | .var x => f x
  | .mul s t => entry T (eval T f s) (eval T f t)

def ValidTerm (T : Matrix) (s t : Term) :=
  ∀ f : Nat → Nat, (∀ x, f x<T.length) → eval T f s=eval T f t

def HasTermBasis (T : Matrix) := ∃ rules : List (Term × Term),
    (∀ s t, (s,t)∈rules → ValidTerm T s t) ∧
    ∀ s t, ValidTerm T s t → Proof (fun x y => (x,y)∈rules) s t

theorem entry_lt {T : Matrix} (good : SemigroupTable T) {i j : Nat}
    (hi : i<T.length) (hj : j<T.length) : entry T i j<T.length := by
  have row := good.2.1 T[i] (List.getElem_mem hi)
  have bound : j<T[i].length := row.1.symm ▸ hj
  have inr := row.2 T[i][j] (List.getElem_mem bound)
  simpa [entry,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem bound] using inr

theorem value_lt {T : Matrix} (good : SemigroupTable T) {f : Nat → Nat}
    (bounded : ∀ i, f i<T.length) (a : Nat) (w : W) : value T f a w<T.length := by
  induction w generalizing a with
  | nil => exact bounded a
  | cons b xs ih => exact entry_lt good (bounded a) (ih b)

theorem concatenate {T : Matrix} (good : SemigroupTable T) {f : Nat → Nat}
    (bounded : ∀ i, f i<T.length) (a : Nat) (A : W) (b : Nat) (B : W) :
    value T f a (A++b::B)=entry T (value T f a A) (value T f b B) := by
  induction A generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,value,ih]
    exact (good.2.2 _ _ _ (bounded a) (value_lt good bounded x xs) (value_lt good bounded b B)).symm

theorem eval_flat {T : Matrix} (good : SemigroupTable T) {f : Nat → Nat}
    (bounded : ∀ i, f i<T.length) (s : Term) : eval T f s=wordValue T f (flat s) := by
  induction s with
  | var x => rfl
  | mul s t ih ik =>
    simp only [eval,flat,ih,ik]
    obtain ⟨a,A,e⟩ := List.exists_cons_of_ne_nil (nonempty s)
    obtain ⟨b,B,h⟩ := List.exists_cons_of_ne_nil (nonempty t)
    rw [e,h]
    exact (concatenate good bounded a A b B).symm

theorem valid_flat {T : Matrix} (good : SemigroupTable T) (s t : Term) :
    ValidTerm T s t ↔ Valid T (flat s) (flat t) := by
  constructor <;> intro h f bounded
  · exact (eval_flat good bounded s).symm.trans ((h f bounded).trans (eval_flat good bounded t))
  · exact (eval_flat good bounded s).trans ((h f bounded).trans (eval_flat good bounded t).symm)

theorem word_rule {rules : List (W×W)} {u v : W} (m : (u,v)∈rules) (un : u≠[]) (vn : v≠[]) :
    Derives (fun a b => (a,b)∈rules) u v :=
  .snoc (.refl u) ⟨u,v,[],[],fun i => [i],.inl m,un,vn,by simp,by simp,by simp⟩

theorem basis_iff_words {T : Matrix} (good : SemigroupTable T) :
    HasTermBasis T ↔ HasBasis T := by
  constructor
  · rintro ⟨terms,sound,complete⟩
    let words := terms.map (fun p => (flat p.1,flat p.2))
    refine ⟨words,?_,?_⟩
    · intro u v m
      obtain ⟨⟨s,t⟩,mem,e⟩ := List.mem_map.mp m
      cases e
      exact ⟨nonempty _,nonempty _,(valid_flat good _ _).mp (sound _ _ mem)⟩
    · intro u v un vn ok
      have valid : ValidTerm T (fromWord u) (fromWord v) :=
        (valid_flat good _ _).mpr (by simpa only [flat_from un,flat_from vn] using ok)
      have derive := terms_to_words (G:=fun x y => (x,y)∈words)
        (fun s t m => word_rule (List.mem_map_of_mem m) (nonempty s) (nonempty t))
        (complete _ _ valid)
      simpa only [flat_from un,flat_from vn] using derive
  · rintro ⟨words,sound,complete⟩
    let terms := words.map (fun p => (fromWord p.1,fromWord p.2))
    refine ⟨terms,?_,?_⟩
    · intro s t m
      obtain ⟨⟨u,v⟩,mem,e⟩ := List.mem_map.mp m
      cases e
      obtain ⟨un,vn,ok⟩ := sound _ _ mem
      apply (valid_flat good _ _).mpr
      simpa only [flat_from un,flat_from vn] using ok
    · intro s t ok
      have derive := complete _ _ (nonempty s) (nonempty t) ((valid_flat good _ _).mp ok)
      have path := words_to_terms (H:=fun x y => (x,y)∈terms)
        (fun _ _ m => Proof.gen (List.mem_map_of_mem m)) derive
      exact (norm _ s).trans (path.trans (norm _ t).symm)

end P455BinaryBasis

end

/- Begin Problem455Encoded (from finite-semigroup-identity-bases). -/
section



namespace P455Encoded
open P455Table P455TableFactors P455PaddedTiles P455FirstRewrite
open P455MachineCleanup P455MachineTable P455EffectiveMachine

def useCover {I : Type} [DecidableEq I] (c : P455Enum.Cover I) : Listing I :=
    ⟨inferInstance,c.list,c.mem⟩

def indices {n} (M : MachineTable n) : Catalogues (widthCode n+16) (allowed M) (system n) where
  primitive := useCover (P455Enum.primitive _)
  binary := useCover (P455Enum.binary _ M)
  structural := useCover (P455Enum.structural (by omega) M)
  guard := useCover (P455Enum.guard (by omega) M)
  edge := useCover (P455Enum.edge (by omega) M)

def markEq {n} (M : MachineTable n) {mark : Nat → Nat → Prop}
    (d : DecidableRel mark) (r : Nat) (T : List Nat) :
    DecidableEq (P455Quotient.Q (Problem455Finite.rules r (allowed M) mark) T) :=
  P455EffectiveQMove.markedEq (fun _ => P455Enum.mem_tags (M := M))
    (marks := fun a b => @decide (mark a b) (d a b)) (fun a b => Iff.of_eq (@decide_eq_true_eq _ (d a b))) r T

def equalities {n} (M : MachineTable n) : EqualityTests (widthCode n+16) (allowed M) (system n) where
  plain := P455EffectiveQTable.plainEq _
  binary := fun i => by
    unfold P455BinaryProduct.Index.R
    split
    · exact markEq M (fun _ _ => .isFalse id) _ _
    · exact P455EffectiveQTable.plainEq _ _
  guard := fun _ => markEq M (fun _ _ => inferInstanceAs (Decidable (_=_ ∧ _=_))) _ _
  edge := fun i => markEq M (P455Enum.markD i.a i.b i.c i.d) _ _

def localOps {n} (M : MachineTable n) := finiteOps (listing (indices M) (equalities M)) (P455Global.monoid M)
def localPresents {n} (M : MachineTable n) : Presents (localOps M) (P455Global.monoid M) :=
  presentation ..

def ops (M : Ordinary g q) := localOps (compile (normalized M))

def presents (M : Ordinary g q) : Presents (ops M) (P455MachineReduction.model M) :=
  localPresents (compile (normalized M))

def output (M : Ordinary g q) := matrix (ops M)

theorem output_monoid (M : Ordinary g q) :
    P455TableSemantics.SemigroupTable (output M) ∧ P455TableSemantics.HasUnit (output M) :=
  P455TableSemantics.output_laws (presents M)

theorem finite_basis_iff (M : Ordinary g q) :
    P455TableSemantics.HasBasis (output M) ↔ ¬ ∃ t, stopped M t :=
  (P455TableSemantics.basis_iff (presents M)).trans (P455Decision.ordinary_equivalence M)

/-- The finite array input is validated. A rejected code returns none. -/
def fromCode (c : Code g q) : Option Matrix := c.decode.map output

theorem quoted_output (M : Ordinary g q) : fromCode (quote M)=some (output M) := by
  simp [fromCode,quote_decode]

theorem quoted_encoded (M : Ordinary g q) :
    P455TableBits.parse (P455TableBits.encode (output M))=some (output M) :=
  P455TableBits.matrix_roundtrip _

end P455Encoded

end

/- Begin Problem455EffectiveQRaw (from finite-semigroup-identity-bases). -/
section
/- Raw first-order quotient tables. Each row is labeled by one canonical
   raw representative. The dense table itself contains only naturals. -/
namespace P455EffectiveQRaw
open P455Quotient P455EffectiveQ P455Table P455TableProduct
abbrev Raw := Option W

def distinctRaw (rel : Raw → Raw → Bool) : List Raw → List Raw
  | [] => []
  | a::xs => if xs.any (rel a) then distinctRaw rel xs else a::distinctRaw rel xs

def labels (e : W → W → Bool) (T : W) :=
  distinctRaw (relB e T) (none :: (words T).map some)

def index (e : W → W → Bool) (T : W) (x : Raw) :=
  (labels e T).findIdx fun y => relB e T x y

def rows (e : W → W → Bool) (T : W) :=
  (labels e T).map fun a => (labels e T).map fun b => index e T (mulRaw a b)



theorem same (R : Rules Nat) (e : W → W → Bool) (correct : ∀ u v,e u v=true ↔ R.step u v) (T : W) (a b : Raw) : relB e T a b=true ↔ cls R T a=cls R T b :=
  (rel_iff R e correct T a b).trans ⟨fun h => Quotient.sound (s := setoid R T) h,fun h => Quotient.exact h⟩

theorem map_distinct (R : Rules Nat) (e : W → W → Bool) (correct : ∀ u v,e u v=true ↔ R.step u v) (T : W) (xs : List Raw) :
    (distinctRaw (relB e T) xs).map (cls R T) =
    @distinct (Q R T) (P455EffectiveQ.decEq R e correct T) (xs.map (cls R T)) := by
  letI := P455EffectiveQ.decEq R e correct T
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have test : xs.any (relB e T a)=true ↔ cls R T a ∈ xs.map (cls R T) := by
      simp only [List.any_eq_true,List.mem_map,same R e correct]
      exact exists_congr fun x => and_congr_right fun _ => eq_comm
    by_cases hx : cls R T a∈xs.map (cls R T)
    · simp [List.map_cons,distinctRaw,distinct,hx,test.mpr hx,ih]
    · have neg : xs.any (relB e T a)=false := Bool.eq_false_iff.mpr (fun h => hx (test.mp h))
      simp [List.map_cons,distinctRaw,distinct,hx,neg,ih]

theorem map_labels (R : Rules Nat) (e : W → W → Bool) (correct : ∀ u v,e u v=true ↔ R.step u v) (T : W) : (labels e T).map (cls R T) =
    @distinct _ (P455EffectiveQ.decEq R e correct T) (Problem455Finite.carrier R T) := by
  have same : (none :: (words T).map some).map (cls R T) = Problem455Finite.carrier R T := by
    simp only [List.map_cons, List.map_map]
    rfl
  rw [←same]
  exact map_distinct R e correct T (none :: (words T).map some)

theorem all_labels (R : Rules Nat) (e : W → W → Bool) (correct : ∀ u v,e u v=true ↔ R.step u v) (T : W) (q : Q R T) : q ∈ (labels e T).map (cls R T) := by
  letI := P455EffectiveQ.decEq R e correct T
  rw [map_labels R e correct]
  exact (mem_distinct _ _).mpr (Problem455Finite.carrier_complete R T q)

theorem labels_nodup (R : Rules Nat) (e : W → W → Bool) (correct : ∀ u v,e u v=true ↔ R.step u v) (T : W) : ((labels e T).map (cls R T)).Nodup := by
  letI := P455EffectiveQ.decEq R e correct T
  rw [map_labels R e correct]
  exact nodup_distinct _

def number (R : Rules Nat) (e : W → W → Bool) (correct : ∀ u v,e u v=true ↔ R.step u v) (T : W) (x : Raw) : Fin (labels e T).length :=
  ⟨index e T x,by
    apply List.findIdx_lt_length_of_exists
    obtain ⟨y,ym,eq⟩ := List.mem_map.mp (all_labels R e correct T (cls R T x))
    exact ⟨y,ym,(same R e correct T ..).mpr eq.symm⟩⟩

theorem decode_number (R : Rules Nat) (e : W → W → Bool) (correct : ∀ u v,e u v=true ↔ R.step u v) (T : W) (x : Raw) : cls R T ((labels e T).get (number R e correct T x))=cls R T x := by
  apply ((same R e correct T ..).mp _).symm
  exact List.findIdx_getElem (w := (number R e correct T x).isLt)

def ops (R : Rules Nat) (e : W → W → Bool) (correct : ∀ u v,e u v=true ↔ R.step u v) (T : W) : FiniteOps where
  size := (labels e T).length
  one := number R e correct T (some [])
  mul i j := number R e correct T (mulRaw ((labels e T).get i) ((labels e T).get j))

set_option backward.isDefEq.respectTransparency false in
def presentation (R : Rules Nat) (e : W → W → Bool) (correct : ∀ u v,e u v=true ↔ R.step u v) (T : W) (cap : Cap R.r T) : Presents (ops R e correct T) (quotientModel R T cap) where
  decode i := cls R T ((labels e T).get i)
  one_eq := decode_number R e correct T (some [])
  mul_eq i j := decode_number R e correct T _
  inj i j eq := by
    apply Fin.ext
    let xs := (labels e T).map (cls R T)
    have il : i.val < xs.length := by simpa only [xs,List.length_map] using (show i.val < (labels e T).length from i.isLt)
    have jl : j.val < xs.length := by simpa only [xs,List.length_map] using (show j.val < (labels e T).length from j.isLt)
    apply (List.getElem?_inj (l := xs) il (labels_nodup R e correct T)).mp
    change xs[i.val]? = xs[j.val]?
    rw [List.getElem?_eq_getElem il,List.getElem?_eq_getElem jl]
    exact congrArg some (by simpa [xs] using eq)
  surj a := by
    obtain ⟨v,vm,h⟩ := List.mem_map.mp (all_labels R e correct T a)
    obtain ⟨i,hi,atI⟩ := List.getElem_of_mem vm
    exact ⟨⟨i,hi⟩,(congrArg (cls R T) atI).trans h⟩

theorem tabulate (xs : List α) (f : α → β) :
    (List.finRange xs.length).map (fun i => f (xs.get i))=xs.map f := by
  apply List.ext_getElem
  · simp
  · intro i lt rt; simp

theorem matrix_eq (R : Rules Nat) (e : W → W → Bool) (correct : ∀ u v,e u v=true ↔ R.step u v) (T : W) : matrix (ops R e correct T)=rows e T := by
  unfold matrix rows ops
  change (List.finRange (labels e T).length).map (fun i => (List.finRange (labels e T).length).map
    (fun j => index e T (mulRaw ((labels e T).get i) ((labels e T).get j)))) = _
  let n := labels e T
  let row (a : Raw) := n.map fun b => index e T (mulRaw a b)
  have inner (i : Fin n.length) : (List.finRange n.length).map
      (fun j => index e T (mulRaw (n.get i) (n.get j))) = row (n.get i) :=
    tabulate n (fun b => index e T (mulRaw (n.get i) b))
  exact (List.map_congr_left (fun i _ => inner i)).trans (tabulate n row)

end P455EffectiveQRaw

end

/- Begin Problem455MachineParseSelf (from finite-semigroup-identity-bases). -/
section

namespace P455MachineParse
open P455EffectiveMachine P455MachineCleanup P455EffectiveWriter
abbrev Source := (g : Nat) × (q : Nat) × (M : Ordinary g q) × Alphabet M
abbrev RawOrdinary := (g : Nat) × (q : Nat) × Ordinary g q

def digits (a b : Fin g) : Bool → Fin g | false => a | true => b
def mkSource (M : Ordinary g q) (a b : Fin g) : Option Source :=
  if ok : a≠M.marker ∧ b≠M.marker ∧ a≠M.blank ∧ b≠M.blank ∧ a≠b then
    some ⟨g,q,M,⟨digits a b,fun v=>by cases v <;> first | exact ok.1 | exact ok.2.1,
      fun v=>by cases v <;> first | exact ok.2.2.1 | exact ok.2.2.2.1,ok.2.2.2.2⟩⟩
  else none

theorem mkSource_ok (M : Ordinary g q) (A : Alphabet M) :
    mkSource M (A.bit false) (A.bit true)=some ⟨g,q,M,A⟩ := by
  have h := And.intro (A.away false) (And.intro (A.away true)
    (And.intro (A.ink false) (And.intro (A.ink true) A.distinct)))
  rw [mkSource,dif_pos h]
  have e : digits (A.bit false) (A.bit true)=A.bit := funext (fun v=>by cases v <;> rfl)
  cases A
  simp_all

def parseSelf (s : Bits) : Option Source := do
  let (a,t) ← P455TableBits.readNat s
  let (b,t) ← P455TableBits.readNat t
  let ⟨g,_q,c⟩ ← parseCode t
  let M ← c.decode
  let a' ← asFin g a
  let b' ← asFin g b
  mkSource M a' b'

theorem self_roundtrip (M : Ordinary g q) (A : Alphabet M) :
    parseSelf (selfBits M A)=some ⟨g,q,M,A⟩ := by
  have readN (k : Nat) (t : Bits) : P455TableBits.readNat (unary k++t)=some (k,t) := P455TableBits.read_unary k t
  simp [parseSelf,selfBits,List.append_assoc,readN,code_roundtrip,quote_decode,mkSource_ok]

def blankSource (s : Bits) : Option RawOrdinary := do
  let ⟨g,_,M,A⟩ ← parseSelf s
  let ⟨q,Q⟩ := diagonalInput M A
  return ⟨g,q,Q⟩
theorem blankSource_self (M : Ordinary g q) (A : Alphabet M) :
    blankSource (selfBits M A)=some ⟨g,(diagonalInput M A).1,(diagonalInput M A).2⟩ := by
  simp [blankSource,self_roundtrip]
end P455MachineParse

end

/- Begin Problem455Packed (from finite-semigroup-identity-bases). -/
section



namespace P455Packed
open P455Table P455TableProduct P455TableFactors P455NumericProduct P455IndexedProduct
open P455PaddedTiles P455FirstRewrite P455Quotient

abbrev Spec := List Nat × Option (List (Nat × Nat))

structure Payload where
  r : Nat
  tags : List (List Bool)
  primitive : List Spec
  guard : List Spec
  edge : List Spec
  binary : List Spec
  structural : List Spec

def moves (r : Nat) (tags : List (List Bool)) (marks : Option (List (Nat×Nat))) :
    List Nat → List Nat → Bool := match marks with
  | none => fun _ _ => false
  | some pairs => P455EffectiveQMove.moveB r tags (fun a b => decide ((a,b)∈pairs))

def factorRows (r : Nat) (tags : List (List Bool)) (s : Spec) :=
  P455EffectiveQRaw.rows (moves r tags s.2) s.1

def serialize (p : Payload) : Matrix :=
  let group := fun (xs : List Spec) => assemble (xs.map (factorRows p.r p.tags))
  tensor (group p.primitive)
    (tensor (tensor (group p.guard) (group p.edge)) (tensor (group p.binary) (group p.structural)))

def names {I : Type} (c : Listing I) (record : I → Spec) :=
  letI := c.eq
  (distinct c.items).map record

def primSpec (i : P455FirstTesters.Index r) : Spec := (i.val,none)
def structSpec (i : P455StructuralProduct.Index r allow) : Spec := (i.T,none)
def binSpec (i : P455BinaryProduct.Index r allow) : Spec := (i.T,if i.prof then some [] else none)
def oneSpec (i : P455GuardProduct.Index r allow ts) : Spec := (i.T,some [(i.a.val,i.b.val)])
def twoSpec (i : P455EdgeProduct.Index r allow ts) : Spec :=
  (i.T,some [(i.a.val,i.b.val),(i.c.val,i.d.val)])

def prepared {n} (M : MachineTable n) : Payload :=
  let C := P455Encoded.indices M
  ⟨widthCode n+16,P455Enum.tags M,names C.primitive primSpec,names C.guard oneSpec,
    names C.edge twoSpec,names C.binary binSpec,names C.structural structSpec⟩

theorem raw_correct (R : Rules Nat) (e : List Nat → List Nat → Bool)
    (correct : ∀ a b, e a b=true ↔ R.step a b) (T : List Nat) (cap : Cap R.r T) :
    Represents (P455EffectiveQRaw.rows e T) (quotientModel R T cap) :=
  ⟨P455EffectiveQRaw.ops R e correct T,(P455EffectiveQRaw.matrix_eq R e correct T).symm,
    ⟨P455EffectiveQRaw.presentation R e correct T cap⟩⟩

theorem plain (r tags) (T : List Nat) (cap : Cap r T) :
    Represents (factorRows r tags (T,none)) (quotientModel (P455FirstTesters.plain r) T cap) :=
  raw_correct _ _ (fun _ _ => by simp [P455FirstTesters.plain,moves]) T cap

theorem marked {n} (M : MachineTable n) (r : Nat) (T : List Nat) (pairs : List (Nat×Nat))
    (mark : Nat→Nat→Prop) (same : ∀ x y, (x,y)∈pairs ↔ mark x y) (cap : Cap r T) :
    Represents (factorRows r (P455Enum.tags M) (T,some pairs))
      (quotientModel (Problem455Finite.rules r (allowed M) mark) T cap) := by
  apply raw_correct
  exact P455EffectiveQMove.move_iff (fun _ => P455Enum.mem_tags (M:=M))
    (fun x y => (Iff.of_eq (decide_eq_true_eq)).trans (same x y)) r

theorem group {I : Type} {F : I → Type} (M : (i : I) → Model (F i))
    (C : Listing I) (record : I → Spec) (r tags)
    (yes : ∀ i, Represents (factorRows r tags (record i)) (M i)) :
    Represents (assemble ((names C record).map (factorRows r tags))) (full M) := by
  letI := C.eq
  simpa only [names,List.map_map,Function.comp_def] using
    complete_product M (fun i => factorRows r tags (record i)) yes (distinct C.items)
      (nodup_distinct _) (fun i => (mem_distinct ..).mpr (C.all i))

theorem binary_factor {n} (M : MachineTable n) (r : Nat)
    (i : P455BinaryProduct.Index r (allowed M)) :
    Represents (factorRows r (P455Enum.tags M) (binSpec i)) (quotientModel i.R i.T i.bound) := by
  rcases i with ⟨num,prof,cap,accepted⟩
  cases prof with
  | false => exact plain r (P455Enum.tags M) _ cap
  | true => exact marked M r _ [] P455SlotSaturation.noMark (by simp [P455SlotSaturation.noMark]) cap

set_option maxHeartbeats 1200000 in
theorem serialize_represents {n} (M : MachineTable n) :
    Represents (serialize (prepared M)) (P455Global.monoid M) := by
  let r := widthCode n+16
  let L := P455Enum.tags M
  let C := P455Encoded.indices M
  have prim : Represents (assemble ((names C.primitive primSpec).map (factorRows r L)))
      (P455FirstTesters.product r) :=
    group (fun i : P455FirstTesters.Index r => quotientModel _ _ i.cap) C.primitive primSpec _ _
      (fun i => plain r L i.val i.cap)
  have structural : Represents (assemble ((names C.structural structSpec).map (factorRows r L)))
      (P455StructuralProduct.product r (allowed M)) :=
    group (fun i : P455StructuralProduct.Index r (allowed M) => quotientModel (P455FirstTesters.plain r) i.T i.cap)
      C.structural structSpec _ _ (fun i => plain r L i.T i.cap)
  have guards : Represents (assemble ((names C.guard oneSpec).map (factorRows r L)))
      (P455GuardProduct.product r (allowed M) (system n)) :=
    group (fun i : P455GuardProduct.Index r (allowed M) (system n) => quotientModel i.R i.T i.cap)
      C.guard oneSpec _ _ (fun i => marked M r i.T _ _ (by intros; simp [P455SlotProduct.pairMark]) i.cap)
  have edges : Represents (assemble ((names C.edge twoSpec).map (factorRows r L)))
      (P455EdgeProduct.product r (allowed M) (system n)) :=
    group (fun i : P455EdgeProduct.Index r (allowed M) (system n) => quotientModel i.R i.T i.cap)
      C.edge twoSpec _ _ (fun i => marked M r i.T _ _ (by intros; simp [P455EdgeProduct.marks]) i.cap)
  have binary : Represents (assemble ((names C.binary binSpec).map (factorRows r L)))
      (P455BinaryProduct.model r (allowed M)) :=
    group (fun i : P455BinaryProduct.Index r (allowed M) => quotientModel i.R i.T i.bound)
      C.binary binSpec r L (binary_factor M r)
  have combined := represents_tensor prim (represents_tensor (represents_tensor guards edges)
    (represents_tensor binary structural))
  dsimp only [serialize,prepared,P455Global.monoid,P455FullSingleton.model,P455MarkedRank.model]
  exact combined

end P455Packed

end

/- Begin Problem455RowsPrim (from finite-semigroup-identity-bases). -/
section
namespace P455RowsPrim
open P455EffectiveQ P455GraphPrim P455ClassPrim
open P455EffectiveQRaw (distinctRaw labels index rows)
variable {A B : Type} [Primcodable A] [Primcodable B]
theorem distinct {r : A → Raw → Raw → Bool}
    (hr : Primrec fun p : A×(Raw×Raw) => r p.1 p.2.1 p.2.2) {l : A → List Raw} (hl : Primrec l) :
    Primrec fun a => distinctRaw (r a) (l a) := by
  let h (a : A) (s : Raw × List Raw × List Raw) :=
    if s.2.1.any (r a s.1) then s.2.2 else s.1::s.2.2
  have hh : Primrec₂ h := by
    apply Primrec₂.mk
    apply Primrec.ite
    · change PrimrecPred (fun p : A×(Raw×List Raw×List Raw) => (p.2.2.1.any (r p.1 p.2.1))=true)
      have any := anyB (A := A × (Raw × List Raw × List Raw)) (B := Raw) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        ((hr.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))).to₂)
      exact Primrec.eq.comp any (.const true)
    · exact Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    · exact Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_rec hl (Primrec.const []) hh).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons x xs ih =>
    change h a (x,xs,_) = _
    exact congrArg (fun acc => h a (x,xs,acc)) ih

theorem labelRec {e : A → W → W → Bool} (he : Primrec (fun x : A×(W×W) => e x.1 x.2.1 x.2.2))
    {t : A → W} (ht : Primrec t) : Primrec fun a => labels (e a) (t a) := by
  apply distinct (r := fun a => relB (e a) (t a))
  · exact relation (A := A×(Raw×Raw)) (e := fun p => e p.1)
      (he.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (ht.comp Primrec.fst) (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  · exact Primrec.list_cons.comp (.const none)
      (Primrec.list_map (wordPool.comp ht) (Primrec.option_some.comp₂ Primrec₂.right))

theorem indexRec {e : A → W → W → Bool} (he : Primrec (fun x : A×(W×W) => e x.1 x.2.1 x.2.2))
    {t : A → W} {v : A → Raw} (ht : Primrec t) (hv : Primrec v) :
    Primrec fun a => index (e a) (t a) (v a) := by
  apply Primrec.list_findIdx (labelRec he ht)
  exact (relation (A := A×Raw) (e := fun p => e p.1)
      (he.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (ht.comp Primrec.fst) (hv.comp Primrec.fst) Primrec.snd).to₂

theorem rawMul : Primrec₂ (fun x y : Raw => (show Raw from @P455Quotient.mulRaw Nat x y)) := by
  let f (p : Raw × Raw) (u : W) := p.2.map (fun v => u++v)
  have recProof : Primrec₂ f := Primrec₂.mk <|
    Primrec.option_map (Primrec.snd.comp Primrec.fst)
      ((Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
  apply (Primrec.option_bind (Primrec.fst (α := Raw) (β := Raw)) recProof).of_eq
  rintro ⟨x,y⟩
  cases x <;> cases y <;> rfl

theorem rowsRec {e : A → W → W → Bool} (he : Primrec (fun x : A×(W×W) => e x.1 x.2.1 x.2.2))
    {t : A → W} (ht : Primrec t) : Primrec fun a => rows (e a) (t a) := by
  apply Primrec.list_map (labelRec he ht)
  apply Primrec₂.mk
  apply Primrec.list_map ((labelRec he ht).comp Primrec.fst)
  apply Primrec₂.mk
  exact indexRec (A := (A×Raw)×Raw) (e := fun p => e p.1.1)
    (he.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    (ht.comp (Primrec.fst.comp Primrec.fst))
    (rawMul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
end P455RowsPrim

end

/- Begin Problem455WriterProgram (from finite-semigroup-identity-bases). -/
section





namespace P455WriterProgram
open P455EffectiveMachine P455MachineLocal P455MachineCleanup P455EffectivePrefix P455EffectiveWriter

abbrev Raw := Nat × Nat × Nat × Nat × Nat × List Nat
abbrev g (m : Raw) := m.1
abbrev q (m : Raw) := m.2.1
abbrev marker (m : Raw) := m.2.2.1
abbrev blank (m : Raw) := m.2.2.2.1
abbrev start (m : Raw) := m.2.2.2.2.1
abbrev entries (m : Raw) := m.2.2.2.2.2

def incHead (l : List Nat) := (l.getD 0 0 + 1)::l.tail
def readBits (bits : List Bool) : List Nat :=
  bits.foldr (fun b l => bif b then incHead l else 0::l) []

theorem read_one (n : Nat) (b : List Bool) : readBits (unary n ++ b)=n::readBits b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change incHead (readBits (unary n ++ b)) = _
    rw [ih]; rfl

theorem read_many (nums : List Nat) (b : List Bool) :
    readBits (nums.flatMap unary ++ b)=nums++readBits b := by
  induction nums with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.append_assoc,read_one,ih,List.cons_append]

def rowData (M : Ordinary g0 q0) := (quote M).rows.toList.flatMap (fun row => row.toList.map (entryCode g0))
def data (M : Ordinary g0 q0) : Raw := (g0,q0,M.marker.val,M.blank.val,M.start.val,rowData M)

theorem read_self (M : Ordinary g0 q0) (A : Alphabet M) :
    readBits (selfBits M A) =
      (A.bit false).val::(A.bit true).val::g0::q0::M.marker.val::M.blank.val::M.start.val::rowData M := by
  have hn : readBits []=[] := rfl
  have h := read_many (quote M).numerals []
  simpa [selfBits,List.append_assoc,read_one,Code.bits,Code.numerals,quote,rowData,hn] using
    congrArg (fun l => (A.bit false).val::(A.bit true).val::l) h

def raw (w : List Nat) : Raw := (w.getD 2 0,w.getD 3 0,w.getD 4 0,w.getD 5 0,w.getD 6 0,w.drop 7)

theorem raw_self (M : Ordinary g0 q0) (A : Alphabet M) :
    raw (readBits (selfBits M A))=data M := by rw [read_self]; rfl

/-- 0 means right, 1 means left, and 2+a writes a then moves right. -/
def script (a b : Nat) (w : List Bool) :=
  0 :: (w.map (fun x => (bif x then b else a)+2) ++ List.replicate (w.length+1) 1)

def cmdCode : Cmd g0 → Nat
  | .right => 0
  | .left => 1
  | .putRight v => v.val+2

theorem script_spec (M : Ordinary g0 q0) (A : Alphabet M) (w : List Bool) :
    script (A.bit false).val (A.bit true).val w = (writer M A w).map cmdCode := by
  simp only [script,writer,List.map_cons,List.map_append,List.map_replicate,List.map_map,cmdCode]
  congr 2
  apply List.map_congr_left
  intro b _; cases b <;> rfl

def writtenSymbol (c m a : Nat) := if c<2 ∨ a=m ∨ c-2=m then a else c-2
def dir (c m a : Nat) := if c=1 then (if a=m then 1 else 0) else 2
def instr (g z a d : Nat) := 1+3*(g*z+a)+d

def pushRaw (c : Nat) (m : Raw) : Raw :=
  (g m,q m+1,marker m,blank m,q m,
   entries m ++ (List.range (g m)).map fun a =>
     instr (g m) (start m) (writtenSymbol c (marker m) a) (dir c (marker m) a))

def blankRaw (bits : List Bool) :=
  let l := readBits bits
  (script (l.getD 0 0) (l.getD 1 0) bits).foldr pushRaw (raw l)

end P455WriterProgram

end

/- Begin Problem455RawReduction (from finite-semigroup-identity-bases). -/
section




namespace P455RawReduction
open P455FirstRewrite P455Table P455TableSemantics P455TableBits P455Encoded
open P455EffectiveMachine P455MachineCleanup P455MachineParse P455EffectiveWriter

def singleton : FiniteOps := ⟨1,0,fun _ _ => 0⟩
def trivialModel : Model Unit := ⟨fun _ _ => (),(),by intros; rfl,fun _ => rfl,fun _ => rfl⟩
def singletonPresents : Presents singleton trivialModel := by
  unfold singleton
  exact ⟨fun _ => (),fun i j _ => Subsingleton.elim i j,fun _ => ⟨0,rfl⟩,rfl,fun _ _ => rfl⟩

theorem singleton_based : HasBasis (matrix singleton) := by
  apply (basis_iff singletonPresents).mpr
  let rules : List (W×W) := [([0],[1])]
  refine ⟨rules,?_,?_⟩
  · intro u v mem
    have same : (u,v)=([0],[1]) := List.mem_singleton.mp mem
    cases same
    exact ⟨by decide,by decide,fun _ => rfl⟩
  · intro u v un vn _
    let h : Nat → W := fun x => if x=0 then u else v
    refine .snoc (.refl u) ⟨[0],[1],[],[],h,.inl (by simp [rules]),by decide,by decide,?_,?_,?_⟩
    · intro x; by_cases e : x=0 <;> simp [h,e,un,vn]
    · simp [h]
    · simp [h]

def parseBlank (bits : List Bool) : Option RawOrdinary := do
  let ⟨g,q,c⟩ ← parseCode bits
  let M ← c.decode
  return ⟨g,q,M⟩

theorem parseBlank_quote (M : Ordinary g q) :
    parseBlank (quote M).bits=some ⟨g,q,M⟩ := by
  simp [parseBlank,code_roundtrip,quote_decode]

def realizesHalt : Option RawOrdinary → Prop
  | none => False
  | some ⟨_,_,M⟩ => ∃ t, stopped M t

def makeTable : Option RawOrdinary → Matrix
  | none => matrix singleton
  | some ⟨_,_,M⟩ => output M

theorem makeTable_laws (source : Option RawOrdinary) :
    SemigroupTable (makeTable source) ∧ HasUnit (makeTable source) := by
  rcases source with _|⟨_,_,M⟩
  · exact output_laws singletonPresents
  · exact output_monoid M

theorem makeTable_basis (source : Option RawOrdinary) :
    HasBasis (makeTable source) ↔ ¬ realizesHalt source := by
  rcases source with _|⟨_,_,M⟩
  · exact ⟨fun _ => id,fun _ => singleton_based⟩
  · exact finite_basis_iff M

def blankTable (bits : List Bool) := makeTable (parseBlank bits)
def blankBits (bits : List Bool) := encode (blankTable bits)
def diagonalTable (bits : List Bool) := makeTable (blankSource bits)
def diagonalBits (bits : List Bool) := encode (diagonalTable bits)

theorem bit_roundtrip (source : Option RawOrdinary) :
    parse (encode (makeTable source))=some (makeTable source) := by
  rcases source with _|⟨_,_,M⟩
  · exact matrix_roundtrip _
  · exact quoted_encoded M

/-- For every raw input, the output bytes parse as an associative monoid
    table and give the claimed answer on the ordinary semigroup signature. -/
theorem exact_blank (bits : List Bool) :
    parse (blankBits bits)=some (blankTable bits) ∧
    SemigroupTable (blankTable bits) ∧ HasUnit (blankTable bits) ∧
    (HasBasis (blankTable bits) ↔ ¬ realizesHalt (parseBlank bits)) :=
  ⟨bit_roundtrip _,(makeTable_laws _).1,(makeTable_laws _).2,makeTable_basis _⟩

theorem blank_matrix_iso (M : Ordinary g q) :
    blankTable (quote M).bits = matrix (ops M) ∧
      Nonempty (Presents (ops M) (P455MachineReduction.model M)) :=
  ⟨by simp [blankTable,parseBlank_quote,makeTable,output],⟨presents M⟩⟩

theorem exact_self (M : Ordinary g q) (A : Alphabet M) :
    HasBasis (diagonalTable (selfBits M A)) ↔ ¬SelfHalt M A := by
  rw [diagonalTable,blankSource_self,makeTable,finite_basis_iff,diagonal_input_iff]

end P455RawReduction

end

/- Begin Problem455WriterTileData (from finite-semigroup-identity-bases). -/
section

/- Numerical data consumed by the tile catalogue. The local transition list is
   row-major in (left neighbour, centre symbol, right neighbour) order. -/
namespace P455WriterTiles
open P455PaddedTiles

abbrev MachineData := Nat × List Bool × Nat × Nat × Nat × List (Option Nat)

def size (D : MachineData) := D.1
def marker (D : MachineData) (c : Nat) := D.2.1[c]?.getD false
def initial (D : MachineData) (left : Bool) := if left then D.2.2.2.1 else D.2.2.1
def accept (D : MachineData) := D.2.2.2.2.1
def address (n l c r : Nat) := (l*n+c)*(n+1)+r
def update (D : MachineData) (l c r : Nat) : Option Nat :=
  D.2.2.2.2.2[address D.1 l c r]?.getD none

structure Models (D : MachineData) {n} (M : MachineTable n) : Prop where
  dim : size D = n
  marks : ∀ c, marker D c.val = M.marker c
  start : ∀ b, initial D b = (M.initial b).val
  final : accept D = M.accept.val
  step : ∀ l c r, update D (letter l) c.val (letter r) = (M.next l c r).map Fin.val

end P455WriterTiles

end

/- Begin Problem455SerializePrim (from finite-semigroup-identity-bases). -/
section

/- Certify the actual table serializer on arbitrary first-order records.
   This theorem takes the catalogue as input. -/
namespace P455SerializePrim
open P455Packed

abbrev Tags := List (List Bool)
abbrev Marks := List (Nat × Nat)
abbrev W := List Nat
abbrev Data := Nat × Tags × List Spec × List Spec × List Spec × List Spec × List Spec

def asPayload (x : Data) : Payload :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩

def ofPayload (p : Payload) : Data :=
  (p.r, p.tags, p.primitive, p.guard, p.edge, p.binary, p.structural)

theorem as_of (p : Payload) : asPayload (ofPayload p) = p := rfl

variable {A : Type} [Primcodable A]

theorem move {r : A → Nat} {tags : A → Tags} {mark : A → Option Marks} {u v : A → W}
    (hr : Primrec r) (ht : Primrec tags) (hm : Primrec mark) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a => moves (r a) (tags a) (mark a) (u a) (v a) := by
  let h (a : A) (ps : Marks) :=
    P455EffectiveQMove.moveB (r a) (tags a) (fun x y => decide ((x,y) ∈ ps)) (u a) (v a)
  have m : Primrec₂ h := Primrec₂.mk (P455FrameProof.literalMove (hr.comp Primrec.fst)
    (ht.comp Primrec.fst) Primrec.snd (hu.comp Primrec.fst) (hv.comp Primrec.fst))
  exact (Primrec.option_casesOn hm (Primrec.const false) m).of_eq (fun a => by
    cases e : mark a <;> simp [moves,e,h])

theorem factor {r : A → Nat} {tags : A → Tags} {s : A → Spec}
    (hr : Primrec r) (ht : Primrec tags) (hs : Primrec s) :
    Primrec fun a => factorRows (r a) (tags a) (s a) := by
  apply P455RowsPrim.rowsRec (e := fun a => moves (r a) (tags a) (s a).2)
  · exact move (hr.comp Primrec.fst) (ht.comp Primrec.fst) ((Primrec.snd.comp hs).comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  · exact Primrec.fst.comp hs

theorem group {r : A → Nat} {tags : A → Tags} {s : A → List Spec}
    (hr : Primrec r) (ht : Primrec tags) (hs : Primrec s) :
    Primrec fun a => P455NumericProduct.assemble ((s a).map (factorRows (r a) (tags a))) :=
  P455NumericProductPrim.assemble'.comp (Primrec.list_map hs
    (Primrec₂.mk (factor (hr.comp Primrec.fst) (ht.comp Primrec.fst) Primrec.snd)))

theorem serialize : Primrec fun x : Data => P455Packed.serialize (asPayload x) := by
  have r : Primrec fun x : Data => x.1 := Primrec.fst
  have s := Primrec.snd (α := Nat) (β := Tags × List Spec × List Spec × List Spec × List Spec × List Spec)
  have tags := Primrec.fst.comp s
  have ss := Primrec.snd.comp s
  have gs := Primrec.snd.comp ss
  have es := Primrec.snd.comp gs
  have bs := Primrec.snd.comp es
  exact P455NumericProductPrim.tensor'.comp (group r tags (Primrec.fst.comp ss))
    (P455NumericProductPrim.tensor'.comp
      (P455NumericProductPrim.tensor'.comp (group r tags (Primrec.fst.comp gs)) (group r tags (Primrec.fst.comp es)))
      (P455NumericProductPrim.tensor'.comp (group r tags (Primrec.fst.comp bs)) (group r tags (Primrec.snd.comp bs))))

theorem bits : Primrec fun x : Data => P455TableBits.encode (P455Packed.serialize (asPayload x)) :=
  P455NumericProductPrim.encode.comp serialize

theorem bits_after_catalogue {p : A → Payload} (h : Computable (fun a => ofPayload (p a))) :
    Computable (fun a => P455TableBits.encode (P455Packed.serialize (p a))) :=
  by simpa only [Function.comp_def,as_of] using bits.to_comp.comp h

end P455SerializePrim

end

/- Begin Problem455WriterBlank (from finite-semigroup-identity-bases). -/
section

namespace P455WriterProgram
open P455EffectiveMachine P455MachineLocal P455MachineCleanup P455EffectivePrefix P455EffectiveWriter

theorem indices_ofFn {α : Type} (f : Fin n → α) :
    (Vector.ofFn f).toList = (List.finRange n).map f := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [Vector.toList_ofFn]

def row (M : Ordinary g0 q0) (z : Fin q0) :=
  (List.finRange g0).map (fun a => entryCode g0 (M.delta z a))

theorem rows_spec (M : Ordinary g0 q0) : rowData M = (List.finRange q0).flatMap (row M) := by
  simp only [rowData,quote,indices_ofFn,List.flatMap_map,Function.comp_def,List.map_map]
  rfl

theorem cols (n : Nat) : List.range n=(List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp); intros; simp

theorem code_write (cmd : Cmd g0) (m a : Fin g0) :
    writtenSymbol (cmdCode cmd) m.val a.val = (write m cmd a).val := by
  cases cmd with
  | right => simp [writtenSymbol,cmdCode,write]
  | left => simp [writtenSymbol,cmdCode,write]
  | putRight v =>
    simp only [writtenSymbol,cmdCode,Nat.add_sub_cancel,write]
    by_cases ea : a=m <;> by_cases ev : v=m <;> simp_all [Fin.ext_iff] <;> omega

theorem code_motion (cmd : Cmd g0) (m a : Fin g0) :
    dir (cmdCode cmd) m.val a.val=dirCode (motion m cmd a) := by
  cases cmd with
  | right => rfl
  | left => by_cases ea : a=m <;> simp_all [dir,cmdCode,motion,dirCode,Fin.ext_iff]
  | putRight v => simp [dir,cmdCode,motion,dirCode]

theorem entry_lift (i : Option (Ins (Fin g0) (Fin q0))) :
    entryCode g0 (i.map liftIns) = entryCode g0 i := by cases i <;> rfl

theorem push_data (M : Ordinary g0 q0) (c : Cmd g0) :
    pushRaw (cmdCode c) (data M)=data (push M c) := by
  have low (s : Fin q0) : row (push M c) s.castSucc=row M s := by
    unfold row; apply List.map_congr_left
    intro a _
    change entryCode _ ((push M c).delta (P455EffectivePrefix.old s) a)=_
    rw [old_ins,entry_lift]
  have top : row (push M c) (Fin.last q0)=
      (List.range g0).map (fun a => instr g0 M.start.val (writtenSymbol (cmdCode c) M.marker.val a)
        (dir (cmdCode c) M.marker.val a)) := by
    unfold row
    rw [cols]; simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left; intro a _
    change entryCode _ ((push M c).delta (head q0) a)=_
    rw [head_ins,code_write,code_motion]; rfl
  have content : rowData (push M c)=rowData M++
      (List.range g0).map (fun a => instr g0 M.start.val (writtenSymbol (cmdCode c) M.marker.val a)
        (dir (cmdCode c) M.marker.val a)) := by
    rw [rows_spec,rows_spec,List.finRange_succ_last]
    simp [List.flatMap_append,List.flatMap_map,Function.comp_def,low,top]
  exact congrArg (fun xs => (g0,q0+1,M.marker.val,M.blank.val,q0,xs)) content.symm

theorem install_data (M : Ordinary g0 q0) (cs : List (Cmd g0)) :
    (cs.map cmdCode).foldr pushRaw (data M)=data (install M cs).2 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,List.foldr_cons,ih,push_data,install]

theorem blank_self (M : Ordinary g0 q0) (A : Alphabet M) :
    blankRaw (selfBits M A)=data (diagonalInput M A).2 := by
  dsimp only [blankRaw]
  rw [raw_self]
  have eq := read_self M A
  rw [eq]
  change (script (A.bit false).val (A.bit true).val (selfBits M A)).foldr pushRaw (data M)=_
  rw [script_spec,install_data]
  rfl

end P455WriterProgram

end

/- Begin Problem455Operational (from finite-semigroup-identity-bases). -/
section




namespace P455Operational
open P455EffectiveMachine P455MachineCleanup P455EffectiveChain P455RelabeledChain
open P455RawReduction P455TableBits P455TableSemantics

def DecidesTable (D : Ordinary g r) (B : Alphabet D) (ans : Fin r → Bool) :=
  Separates (Answers D B ans)

/-- A single transducer, independent of all readers, including their
    alphabet sizes and state names. Only its behavior on self codes is needed. -/
def WritesSelf (W : Ordinary g q) (A O : Alphabet W) :=
  ∀ {h r} (P : Ordinary h r) (B : Alphabet P),
    Delivers W A (selfBits P B) W O (diagonalBits (selfBits P B))

theorem negate_answer {b : Bool} {H : Prop} (spec : b=true ↔ ¬H) :
    (!b)=true ↔ H := by
  classical
  cases b <;> simp_all

/-- No ordinary binary-input machine decides the coded inverse image.
    This statement by itself concerns machine strings, not the table
    language on arbitrary multiplication arrays. -/
theorem no_diagonal_reader (D : Ordinary g r) (B : Alphabet D) (ans : Fin r → Bool) :
    ¬ (∀ x : List Bool, ∃ b, Answers D B ans x b ∧ (b=true ↔ HasBasis (diagonalTable x))) := by
  intro all
  apply no_self_decider D B (fun z => !(ans z))
  intro h s P A
  obtain ⟨b,⟨t,stop,outcome⟩,spec⟩ := all (selfBits P A)
  refine ⟨t,stop,?_⟩
  change (!(ans (follow D (inputConfig D B (selfBits P A)) t).state))=true ↔ SelfHalt P A
  rw [outcome]
  exact negate_answer (spec.trans (exact_self P A))

theorem no_table_decider_of_writer (W : Ordinary g q) (A O : Alphabet W) (writes : WritesSelf W A O)
    (D : Ordinary h r) (B : Alphabet D) (ans : Fin r → Bool) : ¬ DecidesTable D B ans := by
  intro reads
  let C := combined W O D B
  let I := inputs W A O D B
  apply no_self_decider C I (fun z => !(P455EffectiveChain.out q ans z))
  intro h' r' P X
  let x := selfBits P X
  obtain ⟨b,reading,spec⟩ := reads (diagonalTable x) (makeTable_laws _).1
  have run := answers_combined W A O D B ans (writes P X) reading
  obtain ⟨t,stop,outcome⟩ := run
  refine ⟨t,stop,?_⟩
  change (!(P455EffectiveChain.out q ans (follow (combined W O D B)
    (inputConfig (combined W O D B) (inputs W A O D B) (selfBits P X)) t).state))=true ↔ SelfHalt P X
  rw [outcome]
  exact negate_answer (spec.trans (exact_self P X))

/-- All that remains for the operational undecidability conclusion is
    existence of one finite writer for the indicated fixed transformation. -/
def WriterExists := ∃ (g q : Nat) (W : Ordinary g q) (A O : Alphabet W), WritesSelf W A O

def TableDeciderExists := ∃ (g q : Nat) (D : Ordinary g q) (B : Alphabet D) (ans : Fin q → Bool),
    DecidesTable D B ans

theorem operational_implication : WriterExists → ¬TableDeciderExists := by
  rintro ⟨_,_,W,A,O,writes⟩ ⟨_,_,D,B,ans,reads⟩
  exact no_table_decider_of_writer W A O writes D B ans reads

end P455Operational

end

/- Begin Problem455PureSemigroup (from finite-semigroup-identity-bases). -/
section

/- No background axiom is built into Equational. Associativity is added
   to the finite rule list by its single multiplication-only identity. -/
namespace P455PureSemigroup
open P455Table P455TableSemantics P455BinaryTerms P455BinaryBasis

inductive Equational (G : Term → Term → Prop) : Term → Term → Prop
  | refl (x) : Equational G x x
  | symm : Equational G x y → Equational G y x
  | trans : Equational G x y → Equational G y z → Equational G x z
  | gen : G x y → Equational G x y
  | mul : Equational G x y → Equational G z t → Equational G (.mul x z) (.mul y t)
  | subst (f) : Equational G x y → Equational G (inst f x) (inst f y)

def assocPair : Term × Term :=
  (.mul (.mul (.var 0) (.var 1)) (.var 2),.mul (.var 0) (.mul (.var 1) (.var 2)))

def Basis (T : Matrix) := ∃ rules : List (Term × Term),
  (∀ u v, (u,v)∈rules → ValidTerm T u v) ∧
  ∀ u v, ValidTerm T u v → Equational (fun x y => (x,y)∈rules) u v

theorem forget {G} {u v} (p : Equational G u v) : Proof G u v := by
  induction p with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ik => exact .trans ih ik
  | gen m => exact .gen m
  | mul _ _ ih ik => exact .mul ih ik
  | subst f _ ih => exact .subst f ih

theorem explicit_assoc (rs : List (Term × Term)) {u v}
    (p : Proof (fun x y => (x,y)∈rs) u v) :
    Equational (fun x y => (x,y)∈assocPair::rs) u v := by
  induction p with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ik => exact .trans ih ik
  | gen m => exact .gen (List.mem_cons_of_mem _ m)
  | mul _ _ ih ik => exact .mul ih ik
  | subst f _ ih => exact .subst f ih
  | assoc x y z =>
    let f (i : Nat) := if i=0 then x else if i=1 then y else z
    have law : Equational (fun s t => (s,t)∈assocPair::rs) assocPair.1 assocPair.2 := .gen List.mem_cons_self
    exact .subst f law

theorem basis_iff {T : Matrix} (good : SemigroupTable T) :
    Basis T ↔ P455TableSemantics.HasBasis T := by
  rw [←basis_iff_words good]
  constructor
  · rintro ⟨rs,s,all⟩; exact ⟨rs,s,fun u v h => forget (all u v h)⟩
  · rintro ⟨rs,s,all⟩
    refine ⟨assocPair::rs,?_,fun u v h => explicit_assoc rs (all u v h)⟩
    intro u v mem
    rcases List.mem_cons.mp mem with first|old
    · cases first
      intro f bounded
      exact good.2.2 (f 0) (f 1) (f 2) (bounded 0) (bounded 1) (bounded 2)
    · exact s _ _ old

theorem raw_basis (s : List Bool) :
    Basis (P455RawReduction.blankTable s) ↔
      ¬ P455RawReduction.realizesHalt (P455RawReduction.parseBlank s) :=
  (basis_iff (P455RawReduction.exact_blank s).2.1).trans (P455RawReduction.exact_blank s).2.2.2

end P455PureSemigroup

end

/- Begin Problem455WriterTiles (from finite-semigroup-identity-bases). -/
section

/- Primitive-recursive tag enumeration for the literal numerical local rule. -/
namespace P455WriterTiles
open P455PaddedTiles

abbrev TileData := Bool × Bool × Bool × Bool × Bool × Bool × Nat × Nat × Nat × Nat

def raw (p : Tile n) : TileData :=
  (p.left,p.right,p.top,p.bottom,p.oddRow,p.oddColumn,letter p.l,p.c.val,letter p.r,p.b.val)

def choices (xs : List X) (ys : List Y) : List (X × Y) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

theorem map_choices (xs : List X) (ys : List Y) (f : X×Y → Z) :
    (choices xs ys).map f = xs.flatMap fun x => ys.map fun y => f (x,y) := by
  simp only [choices,List.map_flatMap,List.map_map,Function.comp_def]

theorem choicesRec {A X Y : Type} [Primcodable A] [Primcodable X] [Primcodable Y]
    {xs : A → List X} {ys : A → List Y} (hx : Primrec xs) (hy : Primrec ys) :
    Primrec fun a => choices (xs a) (ys a) := by
  apply Primrec.list_flatMap hx
  apply Primrec₂.mk
  apply Primrec.list_map (hy.comp Primrec.fst)
  exact (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

def options (n : Nat) := 0 :: (List.range n).map Nat.succ
def pool (n : Nat) : List TileData :=
  let b := [false,true]
  let s := List.range n
  let o := options n
  choices b (choices b (choices b (choices b (choices b (choices b (choices o (choices s (choices o s))))))))

theorem optionsRec : Primrec options :=
  Primrec.list_cons.comp (.const 0) (Primrec.list_map Primrec.list_range (Primrec.succ.comp Primrec.snd).to₂)

theorem poolRec : Primrec pool := by
  have b : Primrec (fun _ : Nat => [false,true]) := Primrec.const _
  have o := optionsRec
  have s := Primrec.list_range
  exact choicesRec b (choicesRec b (choicesRec b (choicesRec b (choicesRec b (choicesRec b
    (choicesRec o (choicesRec s (choicesRec o s))))))))

theorem map_raw (n : Nat) : ((P455Enum.tiles n).list.map raw) = pool n := by
  have op : options n = (P455Enum.options (P455Enum.fins n)).list.map letter := by
    simp only [options,P455Enum.options,P455Enum.fins,List.map_cons,List.map_map,letter]
    rw [←p455MapFinRange,List.map_map]
    rfl
  unfold pool
  rw [op,←p455MapFinRange]
  simp only [P455Enum.tiles,P455Enum.bools,P455Enum.fins,choices,List.map_flatMap,List.map_map,
    List.flatMap_map,List.flatMap_assoc,Function.comp_def,raw]

def tokenN (n k : Nat) := digit (n+1) k

def rawCode (n : Nat) (p : TileData) :=
  p.1 :: p.2.1 :: p.2.2.1 :: p.2.2.2.1 :: p.2.2.2.2.1 :: p.2.2.2.2.2.1 ::
    (tokenN n p.2.2.2.2.2.2.1 ++ (tokenN n (p.2.2.2.2.2.2.2.1+1) ++
      (tokenN n p.2.2.2.2.2.2.2.2.1 ++ tokenN n (p.2.2.2.2.2.2.2.2.2+1))))

theorem code_raw (p : Tile n) : rawCode n (raw p) = code p := rfl

def eligible (D : MachineData) (p : TileData) : Prop :=
  let (left,right,top,bottom,oddRow,oddColumn,l,c,r,b) := p
  update D l c r = some b ∧ left=decide (l=0) ∧ right=decide (r=0) ∧ marker D c=left ∧
  (left=true → oddColumn=false) ∧ (top=true → oddRow=false ∧ c=initial D left) ∧
  (bottom=true → left=true → c=accept D)

instance eligibleDec (D : MachineData) (p : TileData) : Decidable (eligible D p) := by
  unfold eligible; infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem eligible_raw {D : MachineData} {M : MachineTable n} (h : Models D M) (p : Tile n) :
    eligible D (raw p) ↔ Admitted M p := by
  have none (s : Option (Fin n)) : decide (letter s=0) = s.isNone := by
    cases s <;> simp [letter]
  have step : (M.next p.l p.c p.r).map Fin.val = some p.b.val ↔ M.next p.l p.c p.r = some p.b := by
    cases e : M.next p.l p.c p.r <;> simp [Fin.ext_iff]
  simp only [eligible,raw,Admitted,h.step,h.marks,h.start,h.final,step,Fin.ext_iff]
  rw [none p.l, none p.r]

def tags (D : MachineData) := ((pool (size D)).filter (eligible D)).map (rawCode (size D))

theorem tags_correct {D : MachineData} {M : MachineTable n} (h : Models D M) :
    tags D = P455Enum.tags M := by
  unfold tags P455Enum.tags
  rw [h.dim,←map_raw,List.filter_map,List.map_map]
  have same : ((P455Enum.tiles n).list.filter (fun p => decide (eligible D (raw p)))) =
      ((P455Enum.tiles n).list.filter (Admitted M)) := by
    apply List.filter_congr
    intro p _
    exact Bool.eq_iff_iff.mpr (by simpa using eligible_raw h p)
  simpa only [Function.comp_def,code_raw] using congrArg (List.map code) same

end P455WriterTiles

end

/- Begin Problem455WriterNorm (from finite-semigroup-identity-bases). -/
section

namespace P455WriterProgram
open P455EffectiveMachine P455MachineLocal P455MachineCleanup

theorem flat_lookup {A B : Type} (f : A → List B) (k : Nat) (len : ∀ x, (f x).length = k)
    (xs : List A) (i j : Nat) (hi : i < xs.length) (hj : j < k) :
    (xs.flatMap f)[i*k+j]? = (f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.flatMap_cons,Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
              exact List.getElem?_append_left (by simpa [len] using hj)
    | succ i =>
      have hi' : i<xs.length := by simpa using hi
      simp only [List.flatMap_cons,Nat.succ_mul,List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [len]; omega),len]
      rw [show i*k+k+j-k=i*k+j by omega]; exact ih i hi'

theorem stored (M : Ordinary ng nq) (z : Fin nq) (a : Fin ng) :
    (entries (data M)).getD (z.val*ng+a.val) 0=entryCode ng (M.delta z a) := by
  change (rowData M).getD _ 0=_
  rw [List.getD_eq_getElem?_getD,rows_spec,flat_lookup (row M) ng (by intro; simp [row])
       _ _ _ (by simp) a.isLt]
  simp only [row,List.getElem_finRange,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp)]
  simp

abbrev Triple := Nat × Nat × Nat
def numIns (i : Ins (Fin ng) (Fin nq)) : Triple := (i.state.val,i.symbol.val,dirCode i.dir)
def unpack (ng k : Nat) : Triple := (((k-1)/3)/ng, ((k-1)/3)%ng, (k-1)%3)

theorem unpack_some (i : Ins (Fin ng) (Fin nq)) : unpack ng (entryCode ng (some i))=numIns i := by
  have hp : 0<ng := by have := i.symbol.isLt; omega
  have hd : dirCode i.dir<3 := by cases i.dir <;> decide
  have hp₁ : (1+3*(ng*i.state.val+i.symbol.val)+dirCode i.dir)-1=3*(ng*i.state.val+i.symbol.val)+dirCode i.dir := by omega
  simp [unpack,entryCode,hp₁,Nat.mul_add_div (by decide : 0<3),Nat.div_eq_of_lt hd,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hd,Nat.mul_add_div hp,Nat.div_eq_of_lt i.symbol.isLt,Nat.mod_eq_of_lt i.symbol.isLt,numIns]

def normalizedIns (m : Raw) (z a : Nat) : Triple :=
  if z<q m then
    let k := (entries m).getD (z*g m+a) 0
    if k=0 then (q m,a,1) else unpack (g m) k
  else if z=q m ∧ a≠marker m then (q m,a,0) else (q m+1,a,1)

theorem normalizedIns_spec (M : Ordinary ng nq) (z : Fin (nq+2)) (a : Fin ng) :
    normalizedIns (data M) z.val a.val=numIns (trans M z a) := by
  by_cases h : z.val<nq
  · let s : Fin nq := ⟨z.val,h⟩
    have E := stored M s a
    change (entries (data M)).getD (z.val*ng+a.val) 0=_ at E
    simp only [normalizedIns,P455MachineCleanup.trans,q,data,g,if_pos h,dif_pos h] at *
    rw [E]
    cases e : M.delta s a with
    | none => simp [s] at e; simp [e,entryCode,numIns,cleanState,dirCode]
    | some i =>
      have N : entryCode ng (some i)≠0 := by simp [entryCode] <;> omega
      rw [if_neg N,unpack_some]; simp [s] at e; simp [e,numIns,extend,old]
  · by_cases k : z.val=nq <;> by_cases e : a=M.marker <;>
      simp [normalizedIns,data,P455MachineCleanup.trans,q,g,marker,entries,h,k,e,Fin.ext_iff.mp, numIns,cleanState,acceptState,dirCode,← Fin.ext_iff]

end P455WriterProgram

end

/- Begin Problem455WriterProgramPrim (from finite-semigroup-identity-bases). -/
section

namespace P455WriterProgram
namespace Cert
open Primrec
variable {X : Type} [Primcodable X]
theorem g' : Primrec g := Primrec.fst
theorem q' : Primrec q := Primrec.fst.comp Primrec.snd
theorem marker' : Primrec marker := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
theorem blank' : Primrec blank := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
theorem start' : Primrec start := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
theorem entries' : Primrec entries := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

theorem get (l : X → List Nat) (hl : Primrec l) (n : Nat) : Primrec fun x => (l x).getD n 0 :=
  (Primrec.list_getD 0).comp hl (Primrec.const n)
theorem incHead' : Primrec incHead :=
  Primrec.list_cons.comp (Primrec.nat_add.comp (get _ Primrec.id 0) (Primrec.const 1)) Primrec.list_tail

theorem readBits' : Primrec readBits := by
  apply Primrec.list_foldr (h:=fun (_ : List Bool) (p : Bool × List Nat) => bif p.1 then incHead p.2 else 0::p.2)
    (Primrec.id (α:=List Bool)) (Primrec.const ([] : List Nat))
  exact (Primrec.cond (Primrec.fst.comp Primrec.snd) (incHead'.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.list_cons.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd))).to₂

theorem drop' (n : Nat) : Primrec fun l : List Nat => l.drop n := by
  induction n with
  | zero => exact Primrec.id
  | succ n ih => exact (Primrec.list_tail.comp ih).of_eq fun l => List.tail_drop

theorem raw' : Primrec raw :=
  (get _ Primrec.id 2).pair ((get _ Primrec.id 3).pair ((get _ Primrec.id 4).pair
    ((get _ Primrec.id 5).pair ((get _ Primrec.id 6).pair (drop' 7)))))

theorem ones : Primrec fun n : Nat => List.replicate n (1 : Nat) :=
  (Primrec.list_map Primrec.list_range (Primrec₂.const 1)).of_eq (fun _ => by simp [List.map_const'])

theorem script' {w : X → List Bool} {a b : X → Nat} (ha : Primrec a) (hb : Primrec b) (hw : Primrec w) :
    Primrec fun x => script (a x) (b x) (w x) :=
  Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_append.comp
    (Primrec.list_map hw (Primrec.nat_add.comp (Primrec.cond Primrec.snd (hb.comp Primrec.fst)
      (ha.comp Primrec.fst)) (Primrec.const 2)).to₂)
    (ones.comp (Primrec.nat_add.comp (Primrec.list_length.comp hw) (Primrec.const 1))))

theorem written' {c m a : X → Nat} (hc : Primrec c) (hm : Primrec m) (ha : Primrec a) :
    Primrec fun x => writtenSymbol (c x) (m x) (a x) :=
  Primrec.ite ((Primrec.nat_lt.comp hc (Primrec.const 2)).or
    ((Primrec.eq.comp ha hm).or (Primrec.eq.comp (Primrec.nat_sub.comp hc (Primrec.const 2)) hm))) ha
    (Primrec.nat_sub.comp hc (Primrec.const 2))

theorem dir' {c m a : X → Nat} (hc : Primrec c) (hm : Primrec m) (ha : Primrec a) :
    Primrec fun x => dir (c x) (m x) (a x) :=
  Primrec.ite (Primrec.eq.comp hc (Primrec.const 1))
    (Primrec.ite (Primrec.eq.comp ha hm) (Primrec.const 1) (Primrec.const 0)) (Primrec.const 2)

theorem instr' {ng z a d : X → Nat} (hg : Primrec ng) (hz : Primrec z) (ha : Primrec a) (hd : Primrec d) :
    Primrec fun x => instr (ng x) (z x) (a x) (d x) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp (Primrec.nat_mul.comp hg hz) ha))) hd

theorem push' : Primrec₂ pushRaw := by
  apply Primrec₂.mk
  have m : Primrec fun p : Nat × Raw => p.2 := Primrec.snd
  have aux : Primrec fun p : (Nat × Raw) × Nat => p.1.2 := m.comp Primrec.fst
  have c : Primrec fun p : (Nat × Raw) × Nat => p.1.1 := Primrec.fst.comp Primrec.fst
  exact (g'.comp m).pair ((Primrec.nat_add.comp (q'.comp m) (Primrec.const 1)).pair
    ((marker'.comp m).pair ((blank'.comp m).pair ((q'.comp m).pair
      (Primrec.list_append.comp (entries'.comp m) (Primrec.list_map (Primrec.list_range.comp (g'.comp m))
        (instr' (g'.comp aux) (start'.comp aux) (written' c (marker'.comp aux) Primrec.snd)
          (dir' c (marker'.comp aux) Primrec.snd)).to₂))))))

theorem blankRaw' : Primrec blankRaw := by
  apply Primrec.list_foldr (h:=fun (_ : List Bool) (p : Nat × Raw) => pushRaw p.1 p.2)
    (script' (get _ readBits' 0) (get _ readBits' 1) Primrec.id) (raw'.comp readBits')
  exact (push'.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

end Cert
end P455WriterProgram

end

/- Begin Problem455AnyPresentation (from finite-semigroup-identity-bases). -/
section




namespace P455AnyPresentation
open P455MachineCleanup P455MachineTable P455EffectiveMachine P455EffectiveChain
open P455RelabeledChain P455EffectiveWriter P455Table P455TableBits P455TableSemantics
open P455Operational

/-- The one finite writer may use any presentation of the model on each
    well-formed self input. No agreement with the ordering in `ops` is required. -/
def WritesPresentation (W : Ordinary g q) (A O : Alphabet W) :=
  ∀ {k s} (P : Ordinary k s) (B : Alphabet P),
    ∃ X : FiniteOps, Nonempty (Presents X (P455MachineReduction.model (diagonalInput P B).2)) ∧
      Delivers W A (selfBits P B) W O (encode (matrix X))

theorem exact_writer_suffices (W : Ordinary g q) (A O : Alphabet W)
    (writes : WritesSelf W A O) : WritesPresentation W A O := by
  intro k s P B
  refine ⟨P455Encoded.ops (diagonalInput P B).2,⟨P455Encoded.presents _⟩,?_⟩
  have output_eq : P455RawReduction.diagonalBits (selfBits P B)=
      encode (matrix (P455Encoded.ops (diagonalInput P B).2)) := by
    unfold P455RawReduction.diagonalBits P455RawReduction.diagonalTable
    rw [P455MachineParse.blankSource_self]
    rfl
  rw [←output_eq]
  exact writes P B

/-- Direct complement diagonal. The trap runs forever on a negative verdict.
    Its own halting is consequently equivalent to the positive verdict. -/
theorem no_table_decider (W : Ordinary g q) (A O : Alphabet W)
    (writes : WritesPresentation W A O) (D : Ordinary h r) (B : Alphabet D)
    (ans : Fin r → Bool) : ¬ DecidesTable D B ans := by
  intro reads
  let C := combined W O D B
  let I := inputs W A O D B
  let negate : Fin (q+r) → Bool := fun z => !(P455EffectiveChain.out q ans z)
  let P := trap C negate
  let J := P455EffectiveMachine.liftAlphabet C I negate
  let x := selfBits P J
  let c := inputConfig C I x
  obtain ⟨X,⟨pres⟩,delivers⟩ := writes P J
  obtain ⟨b,reading,spec⟩ := reads (matrix X) (output_laws pres).1
  obtain ⟨t,stop,outcome⟩ := answers_combined W A O D B ans delivers reading
  change instruction C (follow C c t)=none at stop
  change P455EffectiveChain.out q ans (follow C c t).state=b at outcome
  have self : SelfHalt P J ↔ b=true := by
    change HALT (trap C negate) c ↔ b=true
    rw [halt_trap_iff C negate c stop]
    change (!(P455EffectiveChain.out q ans (follow C c t).state))=false ↔ b=true
    rw [outcome]
    cases b <;> decide
  have flip : b=true ↔ ¬ SelfHalt P J :=
    spec.trans ((basis_iff pres).trans (diagonal_basis P J))
  have no : ¬ SelfHalt P J := fun v => flip.mp (self.mp v) v
  exact no (self.mpr (flip.mpr no))

end P455AnyPresentation

end

/- Begin Problem455WriterEdgeTypes (from finite-semigroup-identity-bases). -/
section

namespace P455WriterEdge
open P455Witness
variable {X : Type} [Primcodable X]

def nodeCode : Node ≃ Nat × Nat × List Bool where
  toFun x := (x.owner,x.mate,x.tag)
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by rintro ⟨owner,mate,tag⟩; rfl
instance : Primcodable Node := Primcodable.ofEquiv _ nodeCode
theorem nodeCodeRec : Primrec nodeCode := Primrec.of_equiv
theorem ownerRec : Primrec Node.owner := (Primrec.fst.comp nodeCodeRec)
theorem mateRec : Primrec Node.mate := (Primrec.fst.comp (Primrec.snd.comp nodeCodeRec))
theorem tagRec : Primrec Node.tag := (Primrec.snd.comp (Primrec.snd.comp nodeCodeRec))
theorem mkNodeRec {x0 : X → Nat} {x1 : X → Nat} {x2 : X → List Bool}
    (h0 : Primrec x0) (h1 : Primrec x1) (h2 : Primrec x2) :
    Primrec (fun u => Node.mk (x0 u) (x1 u) (x2 u)) :=
  (Primrec.of_equiv_symm (e:=nodeCode)).comp (h0.pair (h1.pair h2))

def dirCode : Dir ≃ Bool × Bool where
  toFun | .right => (false,false) | .left => (false,true) | .down => (true,false) | .up => (true,true)
  invFun | (false,false) => .right | (false,true) => .left | (true,false) => .down | (true,true) => .up
  left_inv := by intro d; cases d <;> rfl
  right_inv := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
instance : Primcodable Dir := Primcodable.ofEquiv _ dirCode
theorem dirCodeRec : Primrec dirCode := Primrec.of_equiv

def funcCode : FunctionalityCertificate ≃ Node × Bool × Node × Node × Dir × Bool where
  toFun x := (x.anchor,x.bit,x.b,x.c,x.dir,x.distinguishMate)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by rintro ⟨anchor,bit,b,c,dir,distinguishMate⟩; rfl
instance : Primcodable FunctionalityCertificate := Primcodable.ofEquiv _ funcCode
theorem funcCodeRec : Primrec funcCode := Primrec.of_equiv
theorem funcAnchorRec : Primrec FunctionalityCertificate.anchor := (Primrec.fst.comp funcCodeRec)
theorem funcBitRec : Primrec FunctionalityCertificate.bit := (Primrec.fst.comp (Primrec.snd.comp funcCodeRec))
theorem funcBRec : Primrec FunctionalityCertificate.b := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp funcCodeRec)))
theorem funcCRec : Primrec FunctionalityCertificate.c := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp funcCodeRec))))
theorem funcDirRec : Primrec FunctionalityCertificate.dir := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp funcCodeRec)))))
theorem funcDistinguishMateRec : Primrec FunctionalityCertificate.distinguishMate := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp funcCodeRec)))))
theorem mkFuncRec {x0 : X → Node} {x1 : X → Bool} {x2 : X → Node} {x3 : X → Node} {x4 : X → Dir} {x5 : X → Bool}
    (h0 : Primrec x0) (h1 : Primrec x1) (h2 : Primrec x2) (h3 : Primrec x3) (h4 : Primrec x4) (h5 : Primrec x5) :
    Primrec (fun u => FunctionalityCertificate.mk (x0 u) (x1 u) (x2 u) (x3 u) (x4 u) (x5 u)) :=
  (Primrec.of_equiv_symm (e:=funcCode)).comp (h0.pair (h1.pair (h2.pair (h3.pair (h4.pair h5)))))

def edgeCode : EdgeCertificate ≃ Node × Node × Node × Node × Node × Node × Node where
  toFun x := (x.a,x.b,x.right,x.left,x.down,x.up,x.diagonal)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by rintro ⟨a,b,right,left,down,up,diagonal⟩; rfl
instance : Primcodable EdgeCertificate := Primcodable.ofEquiv _ edgeCode
theorem edgeCodeRec : Primrec edgeCode := Primrec.of_equiv
theorem edgeARec : Primrec EdgeCertificate.a := (Primrec.fst.comp edgeCodeRec)
theorem edgeBRec : Primrec EdgeCertificate.b := (Primrec.fst.comp (Primrec.snd.comp edgeCodeRec))
theorem edgeRightRec : Primrec EdgeCertificate.right := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp edgeCodeRec)))
theorem edgeLeftRec : Primrec EdgeCertificate.left := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp edgeCodeRec))))
theorem edgeDownRec : Primrec EdgeCertificate.down := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp edgeCodeRec)))))
theorem edgeUpRec : Primrec EdgeCertificate.up := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp edgeCodeRec))))))
theorem edgeDiagonalRec : Primrec EdgeCertificate.diagonal := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp edgeCodeRec))))))
theorem mkEdgeRec {x0 : X → Node} {x1 : X → Node} {x2 : X → Node} {x3 : X → Node} {x4 : X → Node} {x5 : X → Node} {x6 : X → Node}
    (h0 : Primrec x0) (h1 : Primrec x1) (h2 : Primrec x2) (h3 : Primrec x3) (h4 : Primrec x4) (h5 : Primrec x5) (h6 : Primrec x6) :
    Primrec (fun u => EdgeCertificate.mk (x0 u) (x1 u) (x2 u) (x3 u) (x4 u) (x5 u) (x6 u)) :=
  (Primrec.of_equiv_symm (e:=edgeCode)).comp (h0.pair (h1.pair (h2.pair (h3.pair (h4.pair (h5.pair h6))))))

theorem poolRec {w : X → List Nat} {ts : X → List (List Bool)} (hw : Primrec w) (ht : Primrec ts) :
    Primrec (fun x => P455CatalogueBounds.pool (w x) (ts x)) := by
  apply Primrec.list_flatMap hw
  apply Primrec₂.mk
  apply Primrec.list_flatMap (hw.comp Primrec.fst)
  apply Primrec₂.mk
  apply Primrec.list_map (ht.comp (Primrec.fst.comp Primrec.fst))
  exact (mkNodeRec (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

end P455WriterEdge

end

/- Begin Problem455WriterTileRec (from finite-semigroup-identity-bases). -/
section

namespace P455WriterTiles
open P455PaddedTiles
variable {A : Type} [Primcodable A]

theorem replicateRec {B : Type} [Primcodable B] {n : A → Nat} {v : A → B}
    (hn : Primrec n) (hv : Primrec v) : Primrec fun a => List.replicate (n a) (v a) :=
  (Primrec.list_map (Primrec.list_range.comp hn) (hv.comp Primrec.fst).to₂).of_eq
    (fun a => by simp [List.map_const'])

theorem tokenRec {n k : A → Nat} (hn : Primrec n) (hk : Primrec k) :
    Primrec fun a => tokenN (n a) (k a) :=
  Primrec.list_append.comp (replicateRec hk (.const true))
    (replicateRec (Primrec.nat_sub.comp (Primrec.succ.comp hn) hk) (.const false))

theorem rawCodeRec : Primrec₂ rawCode := by
  let A := Nat × TileData
  have n : Primrec fun a : A => a.1 := Primrec.fst
  have t := Primrec.snd (α := Nat) (β := TileData)
  have t1 := Primrec.snd.comp t
  have t2 := Primrec.snd.comp t1
  have t3 := Primrec.snd.comp t2
  have t4 := Primrec.snd.comp t3
  have t5 := Primrec.snd.comp t4
  have t6 := Primrec.snd.comp t5
  have t7 := Primrec.snd.comp t6
  have t8 := Primrec.snd.comp t7
  apply Primrec₂.mk
  apply Primrec.list_cons.comp (Primrec.fst.comp t)
  apply Primrec.list_cons.comp (Primrec.fst.comp t1)
  apply Primrec.list_cons.comp (Primrec.fst.comp t2)
  apply Primrec.list_cons.comp (Primrec.fst.comp t3)
  apply Primrec.list_cons.comp (Primrec.fst.comp t4)
  apply Primrec.list_cons.comp (Primrec.fst.comp t5)
  exact Primrec.list_append.comp (tokenRec n (Primrec.fst.comp t6))
    (Primrec.list_append.comp (tokenRec n (Primrec.succ.comp (Primrec.fst.comp t7)))
      (Primrec.list_append.comp (tokenRec n (Primrec.fst.comp t8)) (tokenRec n (Primrec.succ.comp (Primrec.snd.comp t8)))))

theorem impliesRec {p q : A → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a => p a → q a := by
  apply (PrimrecPred.or (PrimrecPred.not hp) hq).of_eq
  intro a
  simp [imp_iff_not_or]

theorem eligibleRec : Primrec₂ (fun d t => decide (eligible d t)) := by
  let A := MachineData × TileData
  have d := Primrec.fst (α := MachineData) (β := TileData)
  have v := Primrec.snd.comp d
  have v2 := Primrec.snd.comp v
  have v3 := Primrec.snd.comp v2
  have v4 := Primrec.snd.comp v3
  have n := Primrec.fst.comp d
  have t := Primrec.snd (α := MachineData) (β := TileData)
  have t1 := Primrec.snd.comp t
  have t2 := Primrec.snd.comp t1
  have t3 := Primrec.snd.comp t2
  have t4 := Primrec.snd.comp t3
  have t5 := Primrec.snd.comp t4
  have t6 := Primrec.snd.comp t5
  have t7 := Primrec.snd.comp t6
  have t8 := Primrec.snd.comp t7
  have leftFlag := Primrec.fst.comp t
  have rightFlag := Primrec.fst.comp t1
  have top := Primrec.fst.comp t2
  have bottom := Primrec.fst.comp t3
  have row := Primrec.fst.comp t4
  have col := Primrec.fst.comp t5
  have l := Primrec.fst.comp t6
  have c := Primrec.fst.comp t7
  have r := Primrec.fst.comp t8
  have b := Primrec.snd.comp t8
  let L (x : A) := x.2.1 = true
  have hl : PrimrecPred L := Primrec.eq.comp leftFlag (.const true)
  have init := Primrec.ite hl (Primrec.fst.comp v3) (Primrec.fst.comp v2)
  have ix := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp l n) c)
    (Primrec.succ.comp n)) r
  have next := Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.snd.comp v4) ix) (.const none)
  have mark := Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.fst.comp v) c) (.const false)
  apply Primrec₂.mk
  unfold eligible
  exact (PrimrecPred.and (Primrec.eq.comp next (Primrec.option_some.comp b)) <|
    PrimrecPred.and (Primrec.eq.comp leftFlag (Primrec.eq.comp l (.const 0)).decide) <|
    PrimrecPred.and (Primrec.eq.comp rightFlag (Primrec.eq.comp r (.const 0)).decide) <|
    PrimrecPred.and (Primrec.eq.comp mark leftFlag) <|
    PrimrecPred.and (impliesRec hl (Primrec.eq.comp col (.const false))) <|
    PrimrecPred.and (impliesRec (Primrec.eq.comp top (.const true))
      (PrimrecPred.and (Primrec.eq.comp row (.const false)) (Primrec.eq.comp c init)))
      (impliesRec (Primrec.eq.comp bottom (.const true)) (impliesRec hl (Primrec.eq.comp c (Primrec.fst.comp v4))))).decide

theorem tagsRec : Primrec tags :=
  Primrec.list_map (P455GraphPrim.filter (poolRec.comp Primrec.fst) eligibleRec)
    (rawCodeRec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

end P455WriterTiles

end

/- Begin Problem455WriterLocal (from finite-semigroup-identity-bases). -/
section

namespace P455WriterProgram
open P455EffectiveMachine P455MachineLocal P455MachineCleanup P455MachineTable P455PaddedTiles

def act (m : Raw) (v : Nat) : Option Triple :=
  if 0<v/(g m) then some (normalizedIns m (v/(g m)-1) (v%(g m))) else none

def send (ng sym d : Nat) (i : Triple) := ng*(if i.2.2=d then i.1+1 else 0)+sym

def output (ng sym : Nat) (left right : Bool) : Option Triple → Option Triple → Option Triple → Option Nat
  | none,none,none => some sym
  | some i,none,none => some (send ng sym 2 i)
  | none,none,some i => some (send ng sym 0 i)
  | none,some i,none => if (i.2.2=0 ∧ left=true) ∨ (i.2.2=2 ∧ right=true) then none
                        else some (send ng i.2.1 1 i)
  | _,_,_ => none

def localValue (m : Raw) (l : Option Nat) (c : Nat) (r : Option Nat) :=
  output (g m) (c%(g m)) l.isNone r.isNone (l.bind (act m)) (act m c) (r.bind (act m))

theorem act_spec (M : Ordinary ng nq) (v : Fin (ng*((nq+2)+1))) :
    act (data M) v.val=(action (normalized M).delta (dec (normalized M) v)).map numIns := by
  unfold act action dec
  by_cases h : 0<v.val/ng
  · simp only [data,g,h,if_pos,dif_pos,Option.map_some]
    apply congrArg some
    have pos : 0<ng := by have := M.marker.isLt; omega
    have bound : v.val/ng<(nq+2)+1 := (Nat.div_lt_iff_lt_mul pos).mpr (Nat.mul_comm ng _ ▸ v.isLt)
    exact normalizedIns_spec M ⟨v.val/ng-1,by omega⟩ ⟨v.val%ng,Nat.mod_lt _ pos⟩
  · simp [data,g,h]

theorem opt_act (M : Ordinary ng nq) (v : Option (Fin (ng*((nq+2)+1)))) :
    (v.map Fin.val).bind (act (data M)) = ((v.map (dec (normalized M))).bind (action (normalized M).delta)).map numIns := by
  cases v with
  | none => rfl
  | some c => exact act_spec M c

theorem send_spec (a : Fin ng) (i : Ins (Fin ng) (Fin ns)) (d : Direction) :
    send ng a.val (dirCode d) (numIns i)=(enc ⟨a,sends i d⟩).val := by
  obtain ⟨z,b,e⟩:=i
  cases e <;> cases d <;> simp [send,numIns,sends,enc,headIndex,dirCode]

theorem output_spec (delta : Fin ns → Fin ng → Ins (Fin ng) (Fin ns))
    (l : Option (C ng ns)) (c : C ng ns) (r : Option (C ng ns)) :
    output ng c.sym.val l.isNone r.isNone ((l.bind (action delta)).map numIns)
      ((action delta c).map numIns) ((r.bind (action delta)).map numIns) =
      ((update delta l c r).map enc).map Fin.val := by
  unfold update
  cases e₁ : l.bind (action delta) with
  | none =>
    cases e₂ : action delta c with
    | none =>
      cases e₃ : r.bind (action delta) with
      | none => simp [output,enc,headIndex]
      | some i => exact congrArg some (send_spec c.sym i .left)
    | some i =>
      cases e₃ : r.bind (action delta) with
      | some j => rfl
      | none =>
        have dl : (numIns i).2.2=0 ↔ i.dir=.left := by cases h : i.dir <;> simp [numIns,h,dirCode]
        have dr : (numIns i).2.2=2 ↔ i.dir=.right := by cases h : i.dir <;> simp [numIns,h,dirCode]
        change (if ((numIns i).2.2=0 ∧ l.isNone=true) ∨ ((numIns i).2.2=2 ∧ r.isNone=true) then none else some (send ng i.symbol.val 1 (numIns i))) = _
        by_cases e : (i.dir=.left ∧ l.isNone=true) ∨ (i.dir=.right ∧ r.isNone=true)
        · simp only [dl,dr,e,if_true]; rfl
        · simp only [dl,dr,e,if_false]
          exact congrArg some (send_spec i.symbol i .stay)
  | some i =>
    cases e₂ : action delta c with
    | some j => cases r.bind (action delta) <;> rfl
    | none =>
      cases e₃ : r.bind (action delta) with
      | none => exact congrArg some (send_spec c.sym i .right)
      | some j => rfl

theorem localValue_spec (M : Ordinary ng nq) (l : Option (Fin (ng*((nq+2)+1)))) (c : Fin (ng*((nq+2)+1)))
    (r : Option (Fin (ng*((nq+2)+1)))) :
    localValue (data M) (l.map Fin.val) c.val (r.map Fin.val) = ((compile (normalized M)).next l c r).map Fin.val := by
  unfold localValue
  rw [opt_act,opt_act,act_spec]
  have em {A B : Type} (f : A → B) (o : Option A) : (o.map f).isNone=o.isNone := by cases o <;> rfl
  simpa only [em, data, g, dec, compile] using (output_spec (normalized M).delta
    (l.map (dec (normalized M))) (dec (normalized M) c) (r.map (dec (normalized M))))

end P455WriterProgram

end

/- Begin Problem455PackedOutput (from finite-semigroup-identity-bases). -/
section

/- Connect the numeric product and raw class tables to the relaxed writer
   premise: this output may have an entirely different element numbering. -/
namespace P455PackedOutput
open P455Table P455TableBits P455NumericProduct P455TableSemantics P455EffectiveMachine
open P455MachineCleanup P455MachineTable P455EffectiveWriter P455MachineParse
open P455EffectiveChain P455AnyPresentation

def alternative (M : Ordinary g q) := P455Packed.serialize (P455Packed.prepared (compile (normalized M)))

theorem alternative_represents (M : Ordinary g q) :
    Represents (alternative M) (P455MachineReduction.model M) :=
  P455Packed.serialize_represents (compile (normalized M))

def selfTable (input : List Bool) : Matrix :=
  match blankSource input with
  | none => [[0]]
  | some ⟨_,_,M⟩ => alternative M

def selfOutput (input : List Bool) := encode (selfTable input)

theorem on_self (M : Ordinary g q) (B : Alphabet M) :
    selfTable (selfBits M B)=alternative (diagonalInput M B).2 := by
  simp [selfTable,blankSource_self]

theorem pure_basis_on_self (M : Ordinary g q) (B : Alphabet M) :
    P455PureSemigroup.Basis (selfTable (selfBits M B)) ↔ ¬SelfHalt M B := by
  rw [on_self]
  obtain ⟨X,table,⟨p⟩⟩ := alternative_represents (diagonalInput M B).2
  rw [table]
  exact (P455PureSemigroup.basis_iff (output_laws p).1).trans
    ((P455TableSemantics.basis_iff p).trans (diagonal_basis M B))

theorem delivers_presentation (W : Ordinary g q) (A O : Alphabet W)
    (realizes : ∀ x, Delivers W A x W O (selfOutput x)) : WritesPresentation W A O := by
  intro k s P B
  obtain ⟨X,table,yes⟩ := alternative_represents (diagonalInput P B).2
  refine ⟨X,yes,?_⟩
  simpa only [selfOutput,on_self,table] using realizes (selfBits P B)

theorem no_decider_if_realized (W : Ordinary g q) (A O : Alphabet W)
    (realizes : ∀ x, Delivers W A x W O (selfOutput x)) :
    ¬ P455Operational.TableDeciderExists := by
  rintro ⟨_,_,D,B,ans,reads⟩
  exact no_table_decider W A O (delivers_presentation W A O realizes) D B ans reads

end P455PackedOutput

end

/- Begin Problem455WriterEdgeSearch (from finite-semigroup-identity-bases). -/
section

namespace P455WriterEdge
open P455Witness
variable {X : Type} [Primcodable X]

theorem certificatesRec {w : X → List Nat} {ts : X → List (List Bool)} (hw : Primrec w) (ht : Primrec ts) :
    Primrec (fun x => P455Enum.certificates (w x) (ts x)) := by
  have ns := poolRec hw ht
  apply Primrec.list_flatMap ns
  apply Primrec₂.mk
  apply Primrec.list_flatMap (ns.comp Primrec.fst)
  apply Primrec₂.mk
  apply Primrec.list_flatMap ((ns.comp Primrec.fst).comp Primrec.fst)
  apply Primrec₂.mk
  apply Primrec.list_flatMap (((ns.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst)
  apply Primrec₂.mk
  apply Primrec.list_flatMap ((((ns.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst)
  apply Primrec₂.mk
  apply Primrec.list_flatMap (((((ns.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst)
  apply Primrec₂.mk
  apply Primrec.list_map ((((((ns.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst)
  apply Primrec₂.mk
  exact mkEdgeRec ((((((Primrec.snd.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst) (((((Primrec.snd.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst) ((((Primrec.snd.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst) (((Primrec.snd.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst) ((Primrec.snd.comp Primrec.fst).comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem functionalitiesRec {w : X → List Nat} {ts : X → List (List Bool)} (hw : Primrec w) (ht : Primrec ts) :
    Primrec (fun x => P455Enum.functionalities (w x) (ts x)) := by
  have ns := poolRec hw ht
  apply Primrec.list_flatMap ns
  apply Primrec₂.mk
  apply Primrec.list_flatMap (Primrec.const [false,true])
  apply Primrec₂.mk
  apply Primrec.list_flatMap ((ns.comp Primrec.fst).comp Primrec.fst)
  apply Primrec₂.mk
  apply Primrec.list_flatMap (((ns.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst)
  apply Primrec₂.mk
  apply Primrec.list_flatMap (Primrec.const P455Enum.directions.list)
  apply Primrec₂.mk
  apply Primrec.list_map (Primrec.const [false,true])
  apply Primrec₂.mk
  exact mkFuncRec (((((Primrec.snd.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst) ((((Primrec.snd.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst) (((Primrec.snd.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst) ((Primrec.snd.comp Primrec.fst).comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd

end P455WriterEdge

end

/- Begin Problem455WriterProfiles (from finite-semigroup-identity-bases). -/
section

namespace P455WriterProfiles
open Problem455.Slots P455WriterTiles P455BinaryEquality
abbrev W := List Nat
abbrev Tags := List (List Bool)
abbrev Candidate := Nat × Nat × List Bool × Bool

variable {A : Type} [Primcodable A]

theorem pairRec {a b : A → Nat} {v : A → Bool} (ha : Primrec a) (hb : Primrec b) (hv : Primrec v) :
    Primrec fun x => pair (a x) (b x) (v x) := by
  let cons := @Primrec.list_cons Nat _
  exact Primrec.ite (Primrec.eq.comp hv (.const true))
    (cons.comp hb (cons.comp ha (.const []))) (cons.comp ha (cons.comp hb (.const [])))

theorem profileRec {a b : A → Nat} {t : A → List Bool} {v : A → Bool}
    (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) (hv : Primrec v) :
    Primrec fun x => profile (a x) (b x) (t x) (v x) := by
  let cons := @Primrec.list_cons Nat _
  have ab := cons.comp ha (cons.comp hb (.const []))
  have fixed := cons.comp ha (cons.comp ha (cons.comp hb (cons.comp ha (cons.comp hb (cons.comp hb (.const []))))))
  have reps := Primrec.list_flatten.comp (replicateRec (.const 5) (cons.comp ha (cons.comp hb ab)))
  have mid : Primrec (fun x => (t x).flatMap (pair (a x) (b x))) := Primrec.list_flatMap ht (Primrec₂.mk (pairRec (A := A × Bool) (ha.comp Primrec.fst) (hb.comp Primrec.fst) Primrec.snd))
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp fixed reps) mid) ab)
    (Primrec.list_append.comp (pairRec ha hb hv) ab)

def candidates (w : W) (ts : Tags) : List Candidate :=
  choices w (choices w (choices ts [false,true]))

def test (r : Nat) (w : W) (c : Candidate) :=
  decide (c.1 ≠ c.2.1 ∧ c.2.2.1.length+16=r ∧ w=profile c.1 c.2.1 c.2.2.1 c.2.2.2)

def isProfile (r : Nat) (ts : Tags) (w : W) := (candidates w ts).any (test r w)

theorem correct {n} (M : P455PaddedTiles.MachineTable n) (r w) :
    isProfile r (P455Enum.tags M) w=true ↔ IsProfile r (P455PaddedTiles.allowed M) w := by
  simp only [isProfile,candidates,choices,List.any_eq_true,List.mem_flatMap,List.mem_map,test,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨a,_,_,⟨b,_,_,⟨t,ht,bit,_,rfl⟩,rfl⟩,rfl⟩,hne,hlen,hw⟩
    exact ⟨a,b,t,bit,hne,hlen,P455Enum.mem_tags.mp ht,hw⟩
  · rintro ⟨a,b,t,bit,hne,hlen,ht,hw⟩
    have names : a∈w ∧ b∈w := by rw [hw]; exact P455Enum.profile_names
    refine ⟨(a,b,t,bit),⟨a,names.1,_,⟨b,names.2,_,⟨t,P455Enum.mem_tags.mpr ht,bit,?_,rfl⟩,rfl⟩,rfl⟩,hne,hlen,hw⟩
    cases bit <;> simp

theorem isProfileRec {r : A → Nat} {ts : A → Tags} {w : A → W} (hr : Primrec r) (ht : Primrec ts)
    (hw : Primrec w) : Primrec fun a => isProfile (r a) (ts a) (w a) := by
  apply P455GraphPrim.anyB (choicesRec hw (choicesRec hw (choicesRec ht (.const [false,true]))))
  apply Primrec₂.mk
  have p := Primrec.snd (α := A) (β := Candidate)
  have x := Primrec.fst.comp p
  have y := Primrec.fst.comp (Primrec.snd.comp p)
  have suffix := Primrec.snd.comp (Primrec.snd.comp p)
  have t := Primrec.fst.comp suffix
  have b := Primrec.snd.comp suffix
  exact (PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp x y)) <|
    PrimrecPred.and (Primrec.eq.comp (Primrec.nat_add.comp (Primrec.list_length.comp t) (.const 16)) (hr.comp Primrec.fst))
      (Primrec.eq.comp (hw.comp Primrec.fst) (profileRec x y t b))).decide

end P455WriterProfiles

end

/- Begin Problem455WriterAdjacency (from finite-semigroup-identity-bases). -/
section

namespace P455WriterTiles
open P455PaddedTiles

namespace RawTile
def left (p : TileData) := p.1
def right (p : TileData) := p.2.1
def top (p : TileData) := p.2.2.1
def bottom (p : TileData) := p.2.2.2.1
def oddRow (p : TileData) := p.2.2.2.2.1
def oddColumn (p : TileData) := p.2.2.2.2.2.1
def l (p : TileData) := p.2.2.2.2.2.2.1
def c (p : TileData) := p.2.2.2.2.2.2.2.1
def r (p : TileData) := p.2.2.2.2.2.2.2.2.1
def b (p : TileData) := p.2.2.2.2.2.2.2.2.2
theorem leftRec : Primrec left := Primrec.fst
theorem rightRec : Primrec right := (Primrec.fst).comp Primrec.snd
theorem topRec : Primrec top := ((Primrec.fst).comp Primrec.snd).comp Primrec.snd
theorem bottomRec : Primrec bottom := (((Primrec.fst).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd
theorem oddRowRec : Primrec oddRow := ((((Primrec.fst).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd
theorem oddColumnRec : Primrec oddColumn := (((((Primrec.fst).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd
theorem lRec : Primrec l := ((((((Primrec.fst).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd
theorem cRec : Primrec c := (((((((Primrec.fst).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd
theorem rRec : Primrec r := ((((((((Primrec.fst).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd
theorem bRec : Primrec b := ((((((((Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd).comp Primrec.snd
end RawTile

def across (p q : TileData) : Prop :=
  RawTile.right p=false ∧ RawTile.left q=false ∧ RawTile.top p=RawTile.top q ∧ RawTile.bottom p=RawTile.bottom q ∧
  RawTile.oddRow p=RawTile.oddRow q ∧ RawTile.oddColumn p≠RawTile.oddColumn q ∧
  RawTile.l q=RawTile.c p+1 ∧ RawTile.r p=RawTile.c q+1

def down (p q : TileData) : Prop :=
  RawTile.bottom p=false ∧ RawTile.top q=false ∧ RawTile.left p=RawTile.left q ∧ RawTile.right p=RawTile.right q ∧
  RawTile.oddColumn p=RawTile.oddColumn q ∧ RawTile.oddRow p≠RawTile.oddRow q ∧ RawTile.b p=RawTile.c q

instance acrossDec (p q : TileData) : Decidable (across p q) := by unfold across; infer_instance
instance downDec (p q : TileData) : Decidable (down p q) := by unfold down; infer_instance

theorem asSome (u : Option (Fin n)) (v : Fin n) : letter u = v.val+1 ↔ u=some v := by
  cases u <;> simp [letter,Fin.ext_iff]

theorem across_correct (p q : Tile n) : across (raw p) (raw q) ↔ Horizontal p q := by
  simp only [across,Horizontal,raw,RawTile.right,RawTile.left,RawTile.top,RawTile.bottom,RawTile.oddRow,
    RawTile.oddColumn,RawTile.l,RawTile.c,RawTile.r,asSome]

theorem down_correct (p q : Tile n) : down (raw p) (raw q) ↔ Vertical p q := by
  simp only [down,Vertical,raw,RawTile.left,RawTile.right,RawTile.top,RawTile.bottom,RawTile.oddRow,
    RawTile.oddColumn,RawTile.b,RawTile.c,Fin.ext_iff]

def pairTest (R : TileData → TileData → Bool) (n : Nat) (s t : List Bool) :=
  (pool n).any fun p => (pool n).any fun q => decide (rawCode n p=s) && decide (rawCode n q=t) && R p q

theorem pairTest_correct (R : TileData → TileData → Bool) (X : Tile n → Tile n → Prop)
    (correct : ∀ p q, R (raw p) (raw q)=true ↔ X p q) (s t) :
    pairTest R n s t = true ↔ ∃ p q, code p=s ∧ code q=t ∧ X p q := by
  simp only [pairTest,←map_raw,List.any_eq_true,List.mem_map,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨p,_,rfl⟩,_,⟨q,_,rfl⟩,⟨ps,qt⟩,h⟩
    exact ⟨p,q,ps,qt,(correct p q).mp h⟩
  · rintro ⟨p,q,ps,qt,h⟩
    exact ⟨_,⟨p,(P455Enum.tiles n).mem p,rfl⟩,_,⟨q,(P455Enum.tiles n).mem q,rfl⟩,⟨ps,qt⟩,(correct p q).mpr h⟩

def horizontal (n : Nat) (s t : List Bool) := pairTest (fun p q => decide (across p q)) n s t
def vertical (n : Nat) (s t : List Bool) := pairTest (fun p q => decide (down p q)) n s t

theorem horizontal_correct (n s t) : horizontal n s t=true ↔ (system n).horizontal s t :=
  pairTest_correct _ _ (fun p q=>by simpa using across_correct p q) s t
theorem vertical_correct (n s t) : vertical n s t=true ↔ (system n).vertical s t :=
  pairTest_correct _ _ (fun p q=>by simpa using down_correct p q) s t


open RawTile in
theorem acrossRec : Primrec₂ (fun p q => decide (across p q)) := by
  exact (PrimrecPred.and (Primrec.eq.comp (rightRec.comp Primrec.fst) (.const false)) <|
      PrimrecPred.and (Primrec.eq.comp (leftRec.comp Primrec.snd) (.const false)) <|
      PrimrecPred.and (Primrec.eq.comp (topRec.comp Primrec.fst) (topRec.comp Primrec.snd)) <|
      PrimrecPred.and (Primrec.eq.comp (bottomRec.comp Primrec.fst) (bottomRec.comp Primrec.snd)) <|
      PrimrecPred.and (Primrec.eq.comp (oddRowRec.comp Primrec.fst) (oddRowRec.comp Primrec.snd)) <|
      PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp (oddColumnRec.comp Primrec.fst) (oddColumnRec.comp Primrec.snd))) <|
      PrimrecPred.and (Primrec.eq.comp (lRec.comp Primrec.snd) (Primrec.succ.comp (cRec.comp Primrec.fst)))
        (Primrec.eq.comp (rRec.comp Primrec.fst) (Primrec.succ.comp (cRec.comp Primrec.snd)))).decide.to₂

open RawTile in
theorem downRec : Primrec₂ (fun p q => decide (down p q)) := by
  exact (PrimrecPred.and (Primrec.eq.comp (bottomRec.comp Primrec.fst) (.const false)) <|
      PrimrecPred.and (Primrec.eq.comp (topRec.comp Primrec.snd) (.const false)) <|
      PrimrecPred.and (Primrec.eq.comp (leftRec.comp Primrec.fst) (leftRec.comp Primrec.snd)) <|
      PrimrecPred.and (Primrec.eq.comp (rightRec.comp Primrec.fst) (rightRec.comp Primrec.snd)) <|
      PrimrecPred.and (Primrec.eq.comp (oddColumnRec.comp Primrec.fst) (oddColumnRec.comp Primrec.snd)) <|
      PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp (oddRowRec.comp Primrec.fst) (oddRowRec.comp Primrec.snd))) <|
      Primrec.eq.comp (bRec.comp Primrec.fst) (cRec.comp Primrec.snd)).decide.to₂

theorem pairTestRec {A : Type} [Primcodable A] {R : TileData → TileData → Bool} (rel : Primrec₂ R)
    {n : A → Nat} {s t : A → List Bool} (hn : Primrec n) (hs : Primrec s) (ht : Primrec t) :
    Primrec fun a => pairTest R (n a) (s a) (t a) := by
  apply P455GraphPrim.anyB (poolRec.comp hn)
  apply Primrec₂.mk
  apply P455GraphPrim.anyB (poolRec.comp (hn.comp Primrec.fst))
  apply Primrec₂.mk
  have g := Primrec.fst (α := A) (β := TileData) |>.comp (Primrec.fst (β := TileData))
  have p : Primrec fun a : (A×TileData)×TileData => a.1.2 := Primrec.snd.comp Primrec.fst
  have q : Primrec fun a : (A×TileData)×TileData => a.2 := Primrec.snd
  exact Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.comp (rawCodeRec.comp (hn.comp g) p) (hs.comp g)).decide
    (Primrec.eq.comp (rawCodeRec.comp (hn.comp g) q) (ht.comp g)).decide) (rel.comp p q)

theorem horizontalRec {A : Type} [Primcodable A] {n : A → Nat} {s t : A → List Bool}
    (hn : Primrec n) (hs : Primrec s) (ht : Primrec t) :
    Primrec fun a => horizontal (n a) (s a) (t a) := pairTestRec acrossRec hn hs ht

theorem verticalRec {A : Type} [Primcodable A] {n : A → Nat} {s t : A → List Bool}
    (hn : Primrec n) (hs : Primrec s) (ht : Primrec t) :
    Primrec fun a => vertical (n a) (s a) (t a) := pairTestRec downRec hn hs ht

end P455WriterTiles

end

/- Begin Problem455WriterMachineData (from finite-semigroup-identity-bases). -/
section

namespace P455WriterProgram
open P455EffectiveMachine P455MachineLocal P455MachineCleanup P455MachineTable P455PaddedTiles P455EffectiveWriter

def dimension (m : Raw) := g m*((q m+2)+1)
def neighbour (i : Nat) : Option Nat := if i=0 then none else some (i-1)
def line (m : Raw) (n l c : Nat) := (List.range (n+1)).map fun r => localValue m (neighbour l) c (neighbour r)
def slab (m : Raw) (n l : Nat) := (List.range n).flatMap (line m n l)
def grid (m : Raw) (n : Nat) := (List.range (n+1)).flatMap (slab m n)

def machineData (m : Raw) : P455WriterTiles.MachineData :=
  let n := dimension m
  (n,(List.range n).map (fun c => decide (c%(g m)=marker m)),blank m,g m*(start m+1)+marker m,
    g m*((q m+1)+1)+marker m,grid m n)

theorem get_slab (m : Raw) (n : Nat) (l : Nat) : (slab m n l).length=n*(n+1) := by
  simp [slab,line,List.length_flatMap,Function.comp_def,List.map_const']

theorem get_grid (m : Raw) (l c r : Nat) (hl : l < dimension m + 1) (hc : c < dimension m)
    (hr : r < dimension m+1) :
    (grid m (dimension m))[P455WriterTiles.address (dimension m) l c r]? = some (localValue m (neighbour l) c (neighbour r)) := by
  let n := dimension m
  change (grid m n)[(l*n+c)*(n+1)+r]?=_
  rw [show (l*n+c)*(n+1)+r=l*(n*(n+1))+(c*(n+1)+r) by rw [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]]
  have D : c*(n+1)+r<n*(n+1) := calc
    _ < c*(n+1)+(n+1) := Nat.add_lt_add_left hr _
    _ = (c+1)*(n+1) := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hc
  have hl' : l < (List.range (n+1)).length := by simpa only [List.length_range] using hl
  have hc' : c < (List.range n).length := by simpa only [List.length_range] using hc
  have hr' : r < (List.range (n+1)).length := by simpa only [List.length_range] using hr
  rw [grid,flat_lookup _ _ (get_slab m n) _ _ _ hl' D,List.getElem_range,slab,
      flat_lookup _ (n+1) (by intro; simp [line]) _ _ _ hc' hr,List.getElem_range,line,
      List.getElem?_map,List.getElem?_eq_getElem hr',List.getElem_range]; rfl

theorem letter_lt (x : Option (Fin n)) : letter x<n+1 := by
  cases x with
  | none => simp [letter]
  | some a => simp [letter]

theorem neighbour_letter (x : Option (Fin n)) : neighbour (letter x)=x.map Fin.val := by
  cases x <;> simp [letter,neighbour]

theorem machineData_models (M : Ordinary ng nq) :
    P455WriterTiles.Models (machineData (data M)) (compile (normalized M)) := by
  constructor
  · rfl
  · intro c
    simp only [P455WriterTiles.marker,machineData,List.getElem?_map]
    rw [List.getElem?_eq_getElem (by simpa only [List.length_range] using (show c.val < dimension (data M) from c.isLt)),List.getElem_range]
    change decide (c.val%ng=M.marker.val)=decide ((dec (normalized M) c).sym=M.marker)
    simp only [Fin.ext_iff]; rfl
  · intro b; cases b <;> simp [machineData,P455WriterTiles.initial,data,g,start,marker,blank,compile,enc,headIndex,normalized,old]
  · rfl
  · intro l c r
    change (grid (data M) (dimension (data M)))[P455WriterTiles.address (dimension (data M)) (letter l) c.val (letter r)]?.getD none=_
    rw [get_grid _ _ _ _ (letter_lt l) c.isLt (letter_lt r),neighbour_letter,neighbour_letter]
    exact localValue_spec M l c r

def fromBits (w : List Bool) := machineData (blankRaw w)

theorem fromBits_self (M : Ordinary ng nq) (A : Alphabet M) :
    P455WriterTiles.Models (fromBits (selfBits M A)) (compile (normalized (diagonalInput M A).2)) := by
  unfold fromBits; rw [blank_self]; exact machineData_models _

end P455WriterProgram

end

/- Begin Problem455TableDecision (from finite-semigroup-identity-bases). -/
section





namespace P455TableDecision
open P455Table P455TableBits P455TableSemantics P455MachineCleanup P455EffectiveMachine
open P455EffectiveChain P455AnyPresentation P455Operational

def PureDecides (D : Ordinary g q) (B : Alphabet D) (ans : Fin q → Bool) :=
  ∀ T : Matrix, SemigroupTable T → ∃ b, Answers D B ans (encode T) b ∧
    (b=true ↔ P455PureSemigroup.Basis T)

def PureDeciderExists := ∃ (g q : Nat) (D : Ordinary g q) (B : Alphabet D) (ans : Fin q → Bool),
    PureDecides D B ans

def PresentationWriterExists := ∃ (g q : Nat) (W : Ordinary g q) (A O : Alphabet W),
    WritesPresentation W A O

theorem decider_iff (D : Ordinary g q) (B : Alphabet D) (ans : Fin q → Bool) :
    PureDecides D B ans ↔ DecidesTable D B ans := by
  constructor <;> intro h T valid <;> obtain ⟨b,read,ok⟩ := h T valid
  · exact ⟨b,read,ok.trans (P455PureSemigroup.basis_iff valid)⟩
  · exact ⟨b,read,ok.trans (P455PureSemigroup.basis_iff valid).symm⟩

/-- Conditional only on the existence of one finite physical writer, with
    any correct numbering of its output monoid. -/
theorem no_table_algorithm_of_presentation_writer : PresentationWriterExists → ¬PureDeciderExists := by
  rintro ⟨_,_,W,A,O,writes⟩ ⟨_,_,D,B,ans,pure⟩
  exact no_table_decider W A O writes D B ans ((decider_iff D B ans).mp pure)

/-- The unconditional bit-string reduction including validity of the finite
    output and its ordinary binary basis predicate, for every raw input. -/
theorem encoded_reduction (s : List Bool) :
    parse (P455RawReduction.blankBits s)=some (P455RawReduction.blankTable s) ∧
    SemigroupTable (P455RawReduction.blankTable s) ∧ HasUnit (P455RawReduction.blankTable s) ∧
    (P455PureSemigroup.Basis (P455RawReduction.blankTable s) ↔
      ¬P455RawReduction.realizesHalt (P455RawReduction.parseBlank s)) := by
  obtain ⟨parse,sem,unit,_⟩ := P455RawReduction.exact_blank s
  exact ⟨parse,sem,unit,P455PureSemigroup.raw_basis s⟩

end P455TableDecision

end

/- Begin Problem455PayloadBridge (from finite-semigroup-identity-bases). -/
section

/- The first-order catalogue input to the actual bit writer. -/
namespace P455PayloadBridge
open P455PaddedTiles P455MachineCleanup P455MachineTable P455MachineParse

def selfPayload (s : List Bool) : Option P455SerializePrim.Data :=
  match blankSource s with
  | none => none
  | some ⟨_, _, M⟩ => some (P455SerializePrim.ofPayload (P455Packed.prepared (compile (normalized M))))

theorem primitive_field {n : Nat} (M : MachineTable n) :
    (P455Packed.prepared M).primitive = P455CataloguePrim.primitive (widthCode n + 16) := by
  simp only [P455Packed.prepared, P455Packed.names, P455Encoded.indices, P455Encoded.useCover,
    P455CataloguePrim.primitive]
  apply List.map_congr_left
  intro i _
  rfl

theorem selfOutput_computable (h : Computable selfPayload) :
    Computable P455PackedOutput.selfOutput := by
  let fallback := P455TableBits.encode [[0]]
  let serialize := fun d : P455SerializePrim.Data =>
    P455TableBits.encode (P455Packed.serialize (P455SerializePrim.asPayload d))
  have certified : Computable₂ (fun (_ : List Bool) d => serialize d) :=
    (P455SerializePrim.bits.to_comp.comp Computable.snd).to₂
  apply (Computable.option_casesOn h (Computable.const fallback) certified).of_eq
  intro s
  unfold selfPayload P455PackedOutput.selfOutput P455PackedOutput.selfTable
  cases blankSource s with
  | none => rfl
  | some source =>
    rcases source with ⟨g, q, M⟩
    simp only [serialize, P455SerializePrim.as_of, P455PackedOutput.alternative]

end P455PayloadBridge

end

/- Begin Problem455WriterSlotTypes (from finite-semigroup-identity-bases). -/
section
namespace P455WriterSlots
open P455Witness
open P455WriterTiles (choicesRec map_choices choices)
variable {A : Type} [Primcodable A]

abbrev ContactData := (Tag × Bool) ⊕ (Fin 5 × Bool)
def contactCode : ContactChoice ≃ ContactData where
  toFun | .record t b => .inl (t,b) | .port p b => .inr (p,b)
  invFun | .inl (t,b) => .record t b | .inr (p,b) => .port p b
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with ⟨_,_⟩|⟨_,_⟩ <;> rfl
instance : Primcodable ContactChoice := Primcodable.ofEquiv _ contactCode
theorem contactCodeRec : Primrec contactCode := Primrec.of_equiv

def defectCode : SlotDefect ≃ Nat ⊕ W where
  toFun | .deficient a => .inl a | .overflow xs => .inr xs
  invFun | .inl a => .deficient a | .inr xs => .overflow xs
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl
instance : Primcodable SlotDefect := Primcodable.ofEquiv _ defectCode
theorem defectCodeRec : Primrec defectCode := Primrec.of_equiv

abbrev SlotData := Node × Bool × Bool × List (Nat × ContactChoice) × Nat × SlotDefect
def slotCode : SlotCertificate ≃ SlotData where
  toFun s := (s.anchor,s.bit,s.startAtMate,s.steps,s.terminalIndex,s.defect)
  invFun | (a,b,m,p,i,d) => ⟨a,b,m,p,i,d⟩
  left_inv a := by cases a; rfl
  right_inv _ := rfl
instance : Primcodable SlotCertificate := Primcodable.ofEquiv _ slotCode
theorem slotCodeRec : Primrec slotCode := Primrec.of_equiv

theorem choicesRec' {ts : A → List Tag} (ht : Primrec ts) :
    Primrec fun a => P455Enum.choices (ts a) := by
  let b := [false,true]
  let f := fun s : Tag × Bool => contactCode.symm (Sum.inl s)
  let g := fun s : Fin 5 × Bool => contactCode.symm (Sum.inr s)
  have hf : Primrec f := (Primrec.of_equiv_symm (e:=contactCode)).comp Primrec.sumInl
  have hg : Primrec g := (Primrec.of_equiv_symm (e:=contactCode)).comp Primrec.sumInr
  have h1 := Primrec.list_map (choicesRec ht (.const b)) (hf.comp Primrec.snd).to₂
  have h2 : Primrec (fun _ : A => (choices (P455Enum.fins 5).list b).map g) := Primrec.const _
  apply (Primrec.list_append.comp h1 h2).of_eq
  intro a
  simp only [map_choices,P455Enum.choices,b,P455Enum.bools,f,g,contactCode,Equiv.coe_fn_symm_mk]

theorem stepsRec {w : A → W} {ts : A → List Tag} (hw : Primrec w) (ht : Primrec ts) :
    Primrec fun a => P455Enum.steps (w a) (ts a) := choicesRec hw (choicesRec' ht)

theorem defectsRec {w : A → W} (hw : Primrec w) :
    Primrec fun a => P455Enum.defects (w a) := by
  have f : Primrec SlotDefect.deficient := (Primrec.of_equiv_symm (e:=defectCode)).comp Primrec.sumInl
  have g : Primrec SlotDefect.overflow := (Primrec.of_equiv_symm (e:=defectCode)).comp Primrec.sumInr
  exact Primrec.list_append.comp (Primrec.list_map hw (f.comp Primrec.snd).to₂)
    (Primrec.list_map (P455GraphPrim.wordsUpTo.comp hw (.const 5)) (g.comp Primrec.snd).to₂)

theorem slotsRec {w : A → W} {ts : A → List Tag} (hw : Primrec w) (ht : Primrec ts) :
    Primrec fun a => P455Enum.slots (w a) (ts a) := by
  let bs := P455Enum.bools.list
  have h := choicesRec (P455WriterEdge.poolRec hw ht) (choicesRec (.const bs)
    (choicesRec (.const bs) (choicesRec (P455GraphPrim.wordsUpTo.comp (stepsRec hw ht) (.const 6))
    (choicesRec (.const (List.range 12)) (defectsRec hw)))))
  apply (Primrec.list_map h ((Primrec.of_equiv_symm (e:=slotCode)).comp Primrec.snd).to₂).of_eq
  intro a
  simp only [map_choices,P455Enum.slots,bs,choices,List.map_flatMap,List.map_map,Function.comp_def,
    slotCode,Equiv.coe_fn_symm_mk]

end P455WriterSlots

end

/- Begin Problem455WriterObservations (from finite-semigroup-identity-bases). -/
section

namespace P455WriterObservations
open Problem455.Slots P455WriterProfiles

variable {A X : Type} [Primcodable A] [Primcodable X]

theorem selectRec {k w : A → List Nat} (hk : Primrec k) (hw : Primrec w) :
    Primrec fun a => select (k a) (w a) :=
  P455GraphPrim.filter hw ((P455CataloguePrim.mem'.comp Primrec.snd (hk.comp Primrec.fst)).decide.to₂)

def bump (a : Nat) (p : Event) : Event := (p.1, p.2 + if p.1=a then 1 else 0)

theorem stamp_add (n f : Nat → Nat) (w : W) :
    stamp (fun i => n i + f i) w = (stamp n w).map (fun p => (p.1,p.2+f p.1)) := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih =>
    simp only [stamp,List.map_cons,List.cons.injEq,true_and]
    have eq : advance (fun i => n i+f i) [a] = fun i => advance n [a] i+f i := by
      funext i
      change (n i+f i)+[a].count i=(n i+[a].count i)+f i
      omega
    rw [eq,ih]

theorem events_cons (a : Nat) (w : W) : events (a::w) = (a,0)::(events w).map (bump a) := by
  unfold events
  simp only [stamp,List.cons.injEq,true_and]
  have eq : advance (fun _ => 0) [a] = fun i : Nat => 0+(if i=a then 1 else 0) := by
    funext i
    by_cases h : i=a <;> simp [advance,h,Ne.symm,BEq.comm]
  rw [eq,stamp_add]
  rfl

theorem eventsRec : Primrec events := by
  let h (_ : W) (p : Nat × List Event) := (p.1,0)::p.2.map (bump p.1)
  have hh : Primrec₂ h := by
    apply Primrec₂.mk
    apply Primrec.list_cons.comp (Primrec.pair (Primrec.fst.comp Primrec.snd) (.const 0))
    apply Primrec.list_map (Primrec.snd.comp Primrec.snd)
    apply Primrec₂.mk
    have letter := Primrec.fst.comp (Primrec.snd (α := (W×(Nat×List Event))) (β := Event))
    exact Primrec.pair letter (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp letter (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) (.const 1) (.const 0)))
  apply (Primrec.list_foldr (h:=h) (Primrec.id (α:=W)) (Primrec.const ([] : List Event)) hh).of_eq
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [events_cons]
    exact congrArg (fun tail => (a,0)::tail.map (bump a)) ih

def subsequences (l : List X) :=
  l.foldr (fun x s => s ++ s.map (List.cons x)) [[]]

theorem mem_subsequences {α : Type} (s t : List α) : s∈subsequences t ↔ s.Sublist t := by
  induction t generalizing s with
  | nil => simp [subsequences]
  | cons a l ih =>
    change s∈subsequences l ++ (subsequences l).map (List.cons a) ↔ _
    simp only [List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
    tauto

theorem subsequencesRec : Primrec (@subsequences X) := by
  let h (_ : List X) (p : X×List (List X)) := p.2 ++ p.2.map (List.cons p.1)
  apply Primrec.list_foldr (h:=h) (Primrec.id (α:=List X)) (Primrec.const [[]])
  apply Primrec₂.mk
  exact Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
    (Primrec.list_map (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂)

theorem seesRec {w : A → W} {t : A → List Event} (hw : Primrec w) (ht : Primrec t) :
    Primrec fun x => decide (sees (w x) (t x)) := by
  have v := P455GraphPrim.anyB (subsequencesRec.comp (eventsRec.comp hw))
    ((Primrec.eq.comp (ht.comp (Primrec.fst (β := List Event))) Primrec.snd).decide.to₂)
  apply Primrec.of_eq v
  intro a
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,sees,mem_subsequences]


theorem bigramRec {w : A → W} {x y : A → Nat} (hw : Primrec w) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => Problem455Swap.bigram (x a) (y a) (w a) := by
  let h (a : A) (p : Nat×W×Nat) :=
    Problem455Swap.hit (x a) (y a) (some p.1) p.2.1.head? + p.2.2
  have hh : Primrec₂ h := by
    apply Primrec₂.mk
    apply Primrec.nat_add.comp _ (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    apply Primrec.ite _ (.const 1) (.const 0)
    exact PrimrecPred.and
      (Primrec.eq.comp (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.option_some.comp (hx.comp Primrec.fst)))
      (Primrec.eq.comp (Primrec.list_head?.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (Primrec.option_some.comp (hy.comp Primrec.fst)))
  apply (Primrec.list_rec hw (.const 0) hh).of_eq
  intro a
  induction w a with
  | nil => rfl
  | cons b t ih => exact congrArg (fun acc => h a (b,t,acc)) ih

end P455WriterObservations

end

/- Begin Problem455WriterBinary (from finite-semigroup-identity-bases). -/
section

namespace P455WriterBinary
open P455PaddedTiles P455WriterTiles P455WriterProfiles
abbrev Key := Nat × Bool

def words (r : Nat) : List (List Nat) := Problem455Finite.wordsUpTo [0,1] (2*r)
def atKey (r i : Nat) := (words r)[i]?.getD []
def key (i : P455BinaryProduct.Index r allow) : Key := (i.num.val,i.prof)

theorem key_inj : Function.Injective (@key r allow) := by
  rintro ⟨a,b,_,_⟩ ⟨c,d,_,_⟩ e
  change (a.val,b)=(c.val,d) at e
  obtain ⟨h,rfl⟩ := Prod.mk.inj e
  cases Fin.ext h
  rfl

def tests (r : Nat) (ts : Tags) (w : W) (prof : Bool) :=
  P455EffectiveQMove.capB r w &&
    decide (w=P455FirstTesters.power r ∨ 0<w.count 0 ∧ 0<w.count 1) &&
    decide (prof = isProfile r ts w)

def filtered (r : Nat) (ts : Tags) : List Key :=
  (choices (List.range (words r).length) [false,true]).filter (fun k => tests r ts (atKey r k.1) k.2)

def spec (r : Nat) (k : Key) : P455Packed.Spec :=
  (atKey r k.1, if k.2 then some [] else none)

def bin (r : Nat) (ts : Tags) := (P455Table.distinct (filtered r ts)).map (spec r)

theorem getAt (r : Nat) (i : Fin (words r).length) : atKey r i.val = (words r).get i := by
  simp [atKey,i.isLt]

theorem valid (M : MachineTable n) (r ts) (tEq : ts = P455Enum.tags M) (w : W) (b : Bool) :
    tests r ts w b=true ↔ P455Closure.Cap r w ∧
      (w=P455FirstTesters.power r ∨ 0<w.count 0 ∧ 0<w.count 1) ∧
      (b=true ↔ P455BinaryEquality.IsProfile r (allowed M) w) := by
  subst ts
  simp only [tests,Bool.and_eq_true,decide_eq_true_eq,P455EffectiveQMove.cap_iff,
    ←P455WriterProfiles.correct M r w,and_assoc]
  cases b <;> cases isProfile r (P455Enum.tags M) w <;> simp

theorem attachKeys {n : Nat} (xs : List (Fin n × Bool)) :
    xs.attach.map (fun x => (x.val.1.val,x.val.2)) = xs.map (fun x => (x.1.val,x.2)) :=
  @List.attach_map_val (Fin n × Bool) Key xs (fun x => (x.1.val,x.2))

theorem raw_keys {n} (M : MachineTable n) (r : Nat) :
    (P455Enum.binary r M).list.map key = filtered r (P455Enum.tags M) := by
  let X := Fin (words r).length × Bool
  let K : X → Key := fun x => (x.1.val,x.2)
  let xs := choices (P455Enum.fins (words r).length).list P455Enum.bools.list
  have order : xs.map K = choices (List.range (words r).length) [false,true] := by
    unfold xs K
    rw [←p455MapFinRange]
    simp only [choices,P455Enum.fins,P455Enum.bools,List.map_flatMap,List.map_map,List.flatMap_map,Function.comp_def]
  unfold filtered
  rw [←order,List.filter_map]
  unfold P455Enum.binary
  simp only [P455Enum.Cover.map,P455Enum.coverSub,P455Enum.selectSub,List.map_map,Function.comp_def,key]
  rw [attachKeys]
  apply congrArg (List.map K)
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [valid M r _ rfl]
  simp only [K,getAt,words]

theorem bin_correct (M : MachineTable n) (r : Nat) :
    bin r (P455Enum.tags M) = P455Packed.names (P455Encoded.useCover (P455Enum.binary r M)) P455Packed.binSpec := by
  unfold bin
  rw [←raw_keys,←P455CataloguePrim.map_distinct key key_inj,List.map_map]
  unfold P455Packed.names P455Encoded.useCover
  apply List.map_congr_left
  intro i _
  change (atKey r i.num.val,_) = _
  rw [getAt]
  rfl

variable {A : Type} [Primcodable A]

theorem wordsRec : Primrec words :=
  P455GraphPrim.wordsUpTo.comp (.const [0,1]) (Primrec.nat_mul.comp (.const 2) Primrec.id)

theorem atKeyRec : Primrec₂ atKey :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (wordsRec.comp Primrec.fst) Primrec.snd) (.const [])

theorem testsRec {r : A → Nat} {ts : A → Tags} {w : A → W} {b : A → Bool}
    (hr : Primrec r) (ht : Primrec ts) (hw : Primrec w) (hb : Primrec b) :
    Primrec fun a => tests (r a) (ts a) (w a) (b a) := by
  exact Primrec.and.comp (Primrec.and.comp (P455FrameProof.capCheck hr hw)
    (PrimrecPred.or (Primrec.eq.comp hw (replicateRec hr (.const 0)))
      (PrimrecPred.and (Primrec.nat_lt.comp (.const 0) (P455CataloguePrim.count'.comp hw (.const 0)))
        (Primrec.nat_lt.comp (.const 0) (P455CataloguePrim.count'.comp hw (.const 1))))).decide)
    (Primrec.eq.comp hb (isProfileRec hr ht hw)).decide

theorem binRec {r : A → Nat} {ts : A → Tags} (hr : Primrec r) (ht : Primrec ts) :
    Primrec fun a => bin (r a) (ts a) := by
  have hg := choicesRec (Primrec.list_range.comp (Primrec.list_length.comp (wordsRec.comp hr))) (.const [false,true])
  have k := Primrec.snd (α := A) (β := Key)
  have ha := Primrec.fst (α := A) (β := Key)
  have w := atKeyRec.comp (hr.comp ha) (Primrec.fst.comp k)
  have b := Primrec.snd.comp k
  have ft : Primrec₂ (fun a (k : Key) => tests (r a) (ts a) (atKey (r a) k.1) k.2) :=
    testsRec (hr.comp ha) (ht.comp ha) w b
  have f : Primrec (fun a => filtered (r a) (ts a)) := P455GraphPrim.filter hg ft
  exact Primrec.list_map (P455CataloguePrim.distinct'.comp f)
    (Primrec.pair w (Primrec.ite (Primrec.eq.comp b (.const true)) (.const (some [])) (.const none))).to₂

end P455WriterBinary

end

/- Begin Problem455WriterCode (from finite-semigroup-identity-bases). -/
section

namespace P455WriterProgram
open P455EffectiveMachine P455MachineLocal P455MachineCleanup P455MachineTable

def fromCodeBits (bits : List Bool) := machineData (raw (0::0::readBits bits))

theorem nums_code (C : Code ng nq) : readBits C.bits=C.numerals := by
  have h := read_many C.numerals []
  have he : readBits []=[] := rfl
  simpa [Code.bits,he] using h

theorem quote_machine (C : Code ng nq) (safe : C.Safe) : quote (C.machine safe)=C := by
  cases C with
  | mk m b s r =>
    unfold quote
    apply congrArg (fun rows => Code.mk m b s rows)
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp [quote,Code.machine,Code.read,Vector.get]

theorem fromCodeBits_spec (C : Code ng nq) (safe : C.Safe) :
    P455WriterTiles.Models (fromCodeBits C.bits) (compile (normalized (C.machine safe))) := by
  have e : raw (0::0::readBits C.bits)=data (C.machine safe) := by
    rw [nums_code]; unfold data rowData; rw [quote_machine]; rfl
  unfold fromCodeBits; rw [e]; exact machineData_models _

end P455WriterProgram

end

/- Begin Problem455WriterMachinePrim (from finite-semigroup-identity-bases). -/
section

namespace P455WriterProgram.Cert
open Primrec
variable {X : Type} [Primcodable X]

theorem unpack' {ng k : X → Nat} (hg : Primrec ng) (hk : Primrec k) : Primrec fun x => unpack (ng x) (k x) := by
  have s := Primrec.nat_sub.comp hk (Primrec.const 1)
  have u := Primrec.nat_div.comp s (Primrec.const 3)
  exact (Primrec.nat_div.comp u hg).pair ((Primrec.nat_mod.comp u hg).pair (Primrec.nat_mod.comp s (Primrec.const 3)))

theorem normalized' {m : X → Raw} {z a : X → Nat} (hm : Primrec m) (hz : Primrec z) (ha : Primrec a) :
    Primrec (fun x => normalizedIns (m x) (z x) (a x)) := by
  have ng := g'.comp hm
  have nq := q'.comp hm
  have k := (Primrec.list_getD 0).comp (entries'.comp hm) (Primrec.nat_add.comp (Primrec.nat_mul.comp hz ng) ha)
  exact Primrec.ite (Primrec.nat_lt.comp hz nq)
    (Primrec.ite (Primrec.eq.comp k (Primrec.const 0)) (nq.pair (ha.pair (Primrec.const 1))) (unpack' ng k))
    (Primrec.ite ((Primrec.eq.comp hz nq).and ((Primrec.eq.comp ha (marker'.comp hm)).not))
      (nq.pair (ha.pair (Primrec.const 0))) ((Primrec.nat_add.comp nq (Primrec.const 1)).pair (ha.pair (Primrec.const 1))))

theorem act' {m : X → Raw} {v : X → Nat} (hm : Primrec m) (hv : Primrec v) :
    Primrec (fun x => act (m x) (v x)) := by
  have ng := g'.comp hm
  have h := Primrec.nat_div.comp hv ng
  exact Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) h)
    (Primrec.option_some.comp (normalized' hm (Primrec.nat_sub.comp h (Primrec.const 1)) (Primrec.nat_mod.comp hv ng)))
    (Primrec.const none)

theorem send' {ng a d : X → Nat} {i : X → Triple} (hg : Primrec ng) (ha : Primrec a) (hd : Primrec d) (hi : Primrec i) :
    Primrec (fun x => send (ng x) (a x) (d x) (i x)) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp hg (Primrec.ite
    (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp hi)) hd)
    (Primrec.nat_add.comp (Primrec.fst.comp hi) (Primrec.const 1)) (Primrec.const 0))) ha

def route (ng sym : Nat) (left right : Bool) (l c r : Option Triple) : Option Nat :=
  if l=none ∧ c=none ∧ r=none then some sym
  else if l≠none ∧ c=none ∧ r=none then some (send ng sym 2 (l.getD (0,0,0)))
  else if l=none ∧ c=none ∧ r≠none then some (send ng sym 0 (r.getD (0,0,0)))
  else if l=none ∧ c≠none ∧ r=none then
    let i := c.getD (0,0,0)
    if (i.2.2=0 ∧ left=true) ∨ (i.2.2=2 ∧ right=true) then none else some (send ng i.2.1 1 i)
  else none

theorem route_eq (n a : Nat) (b f : Bool) (l c r : Option Triple) :
    route n a b f l c r=output n a b f l c r := by cases l <;> cases c <;> cases r <;> rfl

theorem output' {ng a : X → Nat} {bl br : X → Bool} {l c r : X → Option Triple}
    (hg : Primrec ng) (ha : Primrec a) (hb : Primrec bl) (hf : Primrec br) (hl : Primrec l) (hc : Primrec c) (hr : Primrec r) :
    Primrec fun x => output (ng x) (a x) (bl x) (br x) (l x) (c x) (r x) := by
  have L := Primrec.eq.comp hl (Primrec.const none)
  have C := Primrec.eq.comp hc (Primrec.const none)
  have R := Primrec.eq.comp hr (Primrec.const none)
  have i := Primrec.option_getD.comp hc (Primrec.const (0,0,0))
  have D := Primrec.snd.comp (Primrec.snd.comp i)
  have rule : Primrec (fun x => route (ng x) (a x) (bl x) (br x) (l x) (c x) (r x)) :=
    Primrec.ite (L.and (C.and R)) (Primrec.option_some.comp ha) (Primrec.ite (L.not.and (C.and R))
    (Primrec.option_some.comp (send' hg ha (Primrec.const 2) (Primrec.option_getD.comp hl (Primrec.const (0,0,0)))))
    (Primrec.ite (L.and (C.and R.not))
    (Primrec.option_some.comp (send' hg ha (Primrec.const 0) (Primrec.option_getD.comp hr (Primrec.const (0,0,0)))))
    (Primrec.ite (L.and (C.not.and R)) (Primrec.ite
    (((Primrec.eq.comp D (Primrec.const 0)).and (Primrec.eq.comp hb (Primrec.const true))).or
    ((Primrec.eq.comp D (Primrec.const 2)).and (Primrec.eq.comp hf (Primrec.const true)))) (Primrec.const none)
    (Primrec.option_some.comp (send' hg (Primrec.fst.comp (Primrec.snd.comp i)) (Primrec.const 1) i))) (Primrec.const none))))
  exact rule.of_eq (fun _ => route_eq ..)

theorem isNone' {A : Type} [Primcodable A] : Primrec (@Option.isNone A) :=
  (Primrec.not.comp Primrec.option_isSome).of_eq fun o => by cases o <;> rfl

theorem localValue' {m : X → Raw} {l r : X → Option Nat} {c : X → Nat} (hm : Primrec m) (hl : Primrec l)
    (hc : Primrec c) (hr : Primrec r) : Primrec fun x => localValue (m x) (l x) (c x) (r x) :=
  output' (g'.comp hm) (Primrec.nat_mod.comp hc (g'.comp hm)) (isNone'.comp hl) (isNone'.comp hr)
    (Primrec.option_bind hl (act' (hm.comp Primrec.fst) Primrec.snd).to₂) (act' hm hc)
    (Primrec.option_bind hr (act' (hm.comp Primrec.fst) Primrec.snd).to₂)

theorem dimension' : Primrec dimension := Primrec.nat_mul.comp g'
  (Primrec.nat_add.comp (Primrec.nat_add.comp q' (Primrec.const 2)) (Primrec.const 1))
theorem neighbour' : Primrec neighbour := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
  (Primrec.const none) (Primrec.option_some.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))

theorem line' {m : X → Raw} {n l c : X → Nat} (hm : Primrec m) (hn : Primrec n) (hl : Primrec l) (hc : Primrec c) :
    Primrec fun x => line (m x) (n x) (l x) (c x) :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp hn (Primrec.const 1)))
  (localValue' (hm.comp Primrec.fst) (neighbour'.comp (hl.comp Primrec.fst)) (hc.comp Primrec.fst) (neighbour'.comp Primrec.snd)).to₂

theorem slab' {m : X → Raw} {n l : X → Nat} (hm : Primrec m) (hn : Primrec n) (hl : Primrec l) :
    Primrec fun x => slab (m x) (n x) (l x) :=
  Primrec.list_flatMap (Primrec.list_range.comp hn) (line' (hm.comp Primrec.fst) (hn.comp Primrec.fst) (hl.comp Primrec.fst) Primrec.snd).to₂

theorem grid' {m : X → Raw} {n : X → Nat} (hm : Primrec m) (hn : Primrec n) : Primrec fun x => grid (m x) (n x) :=
  Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_add.comp hn (Primrec.const 1)))
  (slab' (hm.comp Primrec.fst) (hn.comp Primrec.fst) Primrec.snd).to₂

theorem machineData' : Primrec machineData := by
  have mark := Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd (α:=Raw) (β:=Nat)) (g'.comp Primrec.fst)) (marker'.comp Primrec.fst)
  exact dimension'.pair ((Primrec.list_map (Primrec.list_range.comp dimension') mark.decide.to₂).pair (blank'.pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp g' (Primrec.nat_add.comp start' (Primrec.const 1))) marker').pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp g' (Primrec.nat_add.comp (Primrec.nat_add.comp q' (Primrec.const 1)) (Primrec.const 1))) marker').pair
    (grid' Primrec.id dimension')))))

theorem fromBits' : Primrec fromBits := machineData'.comp blankRaw'

end P455WriterProgram.Cert

end

/- Begin Problem455WriterPhysical (from finite-semigroup-identity-bases). -/
section

namespace P455WriterPhysical
open P455MachineLocal P455MachineTable P455MachineCleanup P455EffectiveMachine
open P455EffectiveChain P455WriterFrontier P455WriterSweep

/-- A finite-control producer may halt anywhere and leave arbitrary work on every track.
    Projecting cell j+1 has to recover the optional j-th output bit. -/
def Projects (M : Ordinary g q) (A : Alphabet M) (read : Fin g → Option Bool)
    (x y : List Bool) : Prop :=
  ∃ t, let c := follow M (inputConfig M A x) t
       instruction M c=none ∧ ∀ j, read (c.tape (j+1)) = y[j]?

def writer (M : Ordinary g q) (O : Alphabet M) (read : Fin g → Option Bool) :=
  chain (monitor M) (sweep M O read) rfl

def bits (M : Ordinary g q) (O : Alphabet M) (read : Fin g → Option Bool) (A : Alphabet M) :
    Alphabet (writer M O read) := liftAlphabet (monitor M) (sweep M O read) rfl (alphabet M A)

theorem cleanup (M : Ordinary g q) (A O : Alphabet M) (read : Fin g → Option Bool)
    (empty : read M.blank=none) {x y} (hx : Projects M A read x y) :
    Delivers (writer M O read) (bits M O read A) x (writer M O read) (bits M O read O) y := by
  obtain ⟨t,halt,raw⟩ := hx
  let c := follow M (inputConfig M A x) t
  change instruction M c=none at halt
  change ∀ j, read (c.tape (j+1))=y[j]? at raw
  obtain ⟨n,ok,run⟩ := simulates M A x t
  change Good M c n at ok
  let src := tape n c.tape
  have proper : ∀ j, src j=ink M.marker ↔ j=0 := by
    intro j; by_cases le : j≤n
    · simp [src,tape,le,ink_inj,ok.2.2]
    · have ne : j≠0 := by omega
      simp [src,tape,le,ne,Ne.symm (ink_ne_fresh M.marker)]
  have used : ∀ i, i≤n → src i≠fresh g := by
    intro i le; simp [src,tape,le,ink_ne_fresh]
  have virgin : ∀ i, n<i → src i=fresh g := by
    intro i lt; simp [src,tape,Nat.not_le_of_lt lt]
  let dst := fun j => cleanSym M O read (src j)
  let W := writer M O read
  let B := bits M O read O
  have output : dst=inputTape W B y := by
    funext j; cases j with
    | zero =>
      change cleanSym M O read (src 0)=ink M.marker
      simp [cleanSym,(proper 0).mpr rfl]
    | succ j =>
      change cleanSym M O read (src (j+1))=(y[j]?).elim (fresh g) (fun b => ink (O.bit b))
      have ne := fun h => Nat.succ_ne_zero j ((proper _).mp h)
      by_cases le : j+1≤n
      · have e : src (j+1)=ink (c.tape (j+1)) := by simp [src,tape,le]
        simp [cleanSym,ne,e,ink_ne_fresh,raw,show ink (c.tape (j+1))≠ink M.marker from e ▸ ne]
      · have b := ok.2.1 (j+1) (Nat.lt_of_not_ge le)
        have v := virgin _ (Nat.lt_of_not_ge le)
        have nodata : y[j]?=none := (raw j).symm.trans (b ▸ empty)
        simp [cleanSym,v,nodata,Ne.symm (ink_ne_fresh M.marker)]
  let L := monitor M
  let R := sweep M O read
  let ci := inputConfig L (alphabet M A) x
  change follow L ci t=liftCfg n c at run
  have ended : instruction L (follow L ci t)=none := by rw [run,ins_eq M ok,halt]; rfl
  obtain ⟨j,stop,before⟩ := earliest (fun j => instruction L (follow L ci j)=none) t ended
  have same := (unique_halt L ci stop ended).trans run
  have ci_eq : inputConfig W (bits M O read A) x=rename (left 3) ci := rfl
  have switch : follow W (inputConfig W (bits M O read A) x) (j+1)=
      rename (right q) (⟨src,c.pos,0⟩ : Config (g+1) 3) := by
    rw [ci_eq,follow]
    change once (chain L R rfl) (follow (chain L R rfl) (rename (left 3) ci) j)=_
    rw [follows_left L R rfl ci j before,shift_control L R rfl _ stop,same]
    rfl
  obtain ⟨⟨k,ex⟩,endR⟩ := finish M O read src c.pos n proper used virgin
  change follow R ⟨src,c.pos,0⟩ k=⟨dst,0,2⟩ at ex
  have final : follow W (inputConfig W (bits M O read A) x) (j+1+k)=
      rename (right q) (⟨dst,0,2⟩ : Config (g+1) 3) := by
    rw [follow_add,switch]
    exact (follows_right L R rfl _ k).trans (congrArg (rename (right q)) ex)
  refine ⟨j+1+k,?_⟩
  dsimp only
  rw [final]
  refine ⟨?_,rfl,output⟩
  change (chain L R rfl).delta (right q 2) (dst 0)=none
  change R.delta 2 (dst 0)=none at endR
  simp [chain,right_delta,endR]

/-- Construction on a single producer, uniform in every input. -/
theorem writer_exists (M : Ordinary g q) (A O : Alphabet M) (read : Fin g → Option Bool)
    (empty : read M.blank=none)
    (allCodes : ∀ {k s} (P : Ordinary k s) (B : Alphabet P),
      ∃ X : P455Table.FiniteOps,
        Nonempty (P455Table.Presents X (P455MachineReduction.model (P455EffectiveWriter.diagonalInput P B).2))
        ∧ Projects M A read (selfBits P B) (P455TableBits.encode (P455Table.matrix X))) :
    P455TableDecision.PresentationWriterExists := by
  refine ⟨_,_,writer M O read,bits M O read A,bits M O read O,?_⟩
  intro k s P B
  obtain ⟨X,iso,h⟩ := allCodes P B
  exact ⟨X,iso,cleanup M A O read empty h⟩

end P455WriterPhysical

end

/- Begin Problem455TableValidate (from finite-semigroup-identity-bases). -/
section

/- Validate a numeric output on all strings, including malformed machine codes.
   The test looks only at the finite square array and has primitive recursive bounds. -/
namespace P455TableValidate
open P455Table P455TableSemantics

def rows (T : Matrix) := T.all fun row => decide (row.length=T.length) && row.all fun x => decide (x<T.length)
def assocB (T : Matrix) := (List.range T.length).all fun i => (List.range T.length).all fun j =>
  (List.range T.length).all fun k => decide (entry T (entry T i j) k=entry T i (entry T j k))
def unitB (T : Matrix) := (List.range T.length).any fun i => (List.range T.length).all fun j =>
  decide (entry T i j=j) && decide (entry T j i=j)
def valid (T : Matrix) := decide (0<T.length) && rows T && assocB T && unitB T
def safe (T : Matrix) : Matrix := if valid T then T else [[0]]

theorem correct (T : Matrix) : valid T=true ↔ SemigroupTable T ∧ HasUnit T := by
  simp only [valid,SemigroupTable,HasUnit,rows,assocB,unitB,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨⟨⟨ne,r⟩,assoc⟩,u⟩; exact ⟨⟨ne,r,fun i j k hi hj hk => assoc i hi j hj k hk⟩,u⟩
  · rintro ⟨⟨ne,r,assoc⟩,u⟩; exact ⟨⟨⟨ne,r⟩,fun i hi j hj k hk => assoc i j k hi hj hk⟩,u⟩

theorem identity {T} (good : SemigroupTable T ∧ HasUnit T) : safe T=T := by simp [safe,(correct _).mpr good]

theorem monoid (T) : SemigroupTable (safe T) ∧ HasUnit (safe T) := by
  unfold safe; split
  next h => exact (correct _).mp h
  next => exact (correct _).mp (by decide)

theorem rowsRec : Primrec rows := by
  unfold rows
  apply P455FramePrim.allB Primrec.id
  apply Primrec₂.mk
  apply Primrec.and.comp (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
    (Primrec.list_length.comp Primrec.fst)).decide
  apply P455FramePrim.allB Primrec.snd
  apply Primrec₂.mk
  exact (Primrec.nat_lt.comp Primrec.snd (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))).decide

theorem assocRec : Primrec assocB := by
  unfold assocB
  have n : Primrec fun T : Matrix => List.range T.length := Primrec.list_range.comp Primrec.list_length
  apply P455FramePrim.allB n
  apply Primrec₂.mk
  apply P455FramePrim.allB (n.comp Primrec.fst)
  apply Primrec₂.mk
  apply P455FramePrim.allB (n.comp (Primrec.fst.comp Primrec.fst))
  apply Primrec₂.mk
  refine (Primrec.eq.comp ?_ ?_).decide
  · apply P455NumericProductPrim.entry' ((Primrec.fst.comp Primrec.fst).comp Primrec.fst) _ Primrec.snd
    exact P455NumericProductPrim.entry' ((Primrec.fst.comp Primrec.fst).comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  · apply P455NumericProductPrim.entry' ((Primrec.fst.comp Primrec.fst).comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).comp Primrec.fst)
    exact P455NumericProductPrim.entry' ((Primrec.fst.comp Primrec.fst).comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem unitRec : Primrec unitB := by
  unfold unitB
  have n : Primrec fun T : Matrix => List.range T.length := Primrec.list_range.comp Primrec.list_length
  apply P455GraphPrim.anyB n
  apply Primrec₂.mk
  apply P455FramePrim.allB (n.comp Primrec.fst)
  apply Primrec₂.mk
  exact Primrec.and.comp (Primrec.eq.comp (P455NumericProductPrim.entry' (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst) Primrec.snd) Primrec.snd).decide (Primrec.eq.comp
    (P455NumericProductPrim.entry' (Primrec.fst.comp Primrec.fst) Primrec.snd (Primrec.snd.comp Primrec.fst)) Primrec.snd).decide

theorem validRec : Primrec valid :=
  Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.list_length).decide rowsRec) assocRec) unitRec

theorem safeRec : Primrec safe :=
  Primrec.ite (Primrec.eq.comp validRec (Primrec.const true)) Primrec.id (Primrec.const [[0]])

end P455TableValidate

end

/- Begin Problem455BooleanReader (from finite-semigroup-identity-bases). -/
section

namespace P455BooleanReader
open P455MachineLocal P455MachineTable P455MachineCleanup P455EffectiveMachine
open P455EffectiveChain P455RelabeledChain P455Table P455TableBits P455TableSemantics

def delta (q a : Fin 4) : Option (Ins (Fin 4) (Fin 4)) :=
  if q=0 then some ⟨1,a,.right⟩
  else if q=1 then some ⟨if a=3 then 3 else 2,a,.stay⟩ else none

def reader : Ordinary 4 4 where
  marker := 0
  blank := 1
  blank_ne := by decide
  start := 0
  delta := delta
  keeps := by
    intro s a i h
    unfold delta at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · contradiction
  leftSafe := by
    intro s i h
    unfold delta at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · contradiction

def bits : Alphabet reader where
  bit b := if b then 3 else 2
  ink b := by cases b <;> decide
  away b := by cases b <;> decide
  distinct := by decide

def ans (q : Fin 4) := decide (q=3)

theorem reads_bit (b : Bool) : Answers reader bits ans [b] b := by
  cases b <;> exact ⟨2,rfl,rfl⟩

/-- This bit-string decider is total, but only its answers on serialized
    finite semigroups are constrained. -/
def StandardDecider := ∃ f : List Bool → Bool, Computable f ∧
  ∀ T : Matrix, SemigroupTable T → (f (encode T)=true ↔ P455PureSemigroup.Basis T)

/-- A partial algorithm may be undefined or wrong off the promise. -/
def PromiseDecider := ∃ f : List Bool →. Bool, Partrec f ∧
  ∀ T : Matrix, SemigroupTable T → ∃ b ∈ f (encode T), (b=true ↔ P455PureSemigroup.Basis T)

end P455BooleanReader

end

/- Begin Problem455StatementAudit (from finite-semigroup-identity-bases). -/
section



namespace P455StatementAudit
open P455Table P455TableSemantics P455BinaryTerms P455BinaryBasis P455PureSemigroup

def product (T : Matrix) (valid : SemigroupTable T) (a b : Fin T.length) : Fin T.length :=
  ⟨entry T a b,entry_lt valid a.isLt b.isLt⟩

def val {T : Matrix} (ok : SemigroupTable T) (f : Nat → Fin T.length) : Term → Fin T.length
  | .var x => f x
  | .mul s t => product T ok (val ok f s) (val ok f t)

theorem eval_fin {T : Matrix} (ok : SemigroupTable T) (f : Nat → Fin T.length) (s : Term) :
    (val ok f s).val=eval T (fun x => (f x).val) s := by
  induction s <;> simp_all [val,eval,product]

theorem assignments {T : Matrix} (ok : SemigroupTable T) (s t : Term) :
    ValidTerm T s t ↔ ∀ f : Nat → Fin T.length, val ok f s=val ok f t := by
  constructor
  · intro all f
    apply Fin.ext
    rw [eval_fin,eval_fin]
    exact all _ (fun x => (f x).isLt)
  · intro h f bounded
    let g (i : Nat) : Fin T.length := ⟨f i,bounded i⟩
    simpa only [eval_fin,g] using congrArg Fin.val (h g)

theorem substitution {T : Matrix} (ok : SemigroupTable T) (g : Nat → Term)
    (f : Nat → Fin T.length) (s : Term) :
    val ok f (inst g s) = val ok (fun x => val ok f (g x)) s := by
  induction s <;> simp_all [inst,val]

theorem soundness {T : Matrix} (ok : SemigroupTable T) {G : Term → Term → Prop}
    (laws : ∀ {a b}, G a b → ValidTerm T a b) {s t} (p : Equational G s t) :
    ValidTerm T s t := by
  apply (assignments ok _ _).mpr
  induction p with
  | refl => exact fun _ => rfl
  | gen h => exact (assignments ok _ _).mp (laws h)
  | symm _ ih => exact fun f => (ih f).symm
  | trans _ _ ih ik => exact fun f => (ih f).trans (ik f)
  | mul _ _ ih ik => intro f; simp only [val,ih f,ik f]
  | subst g _ ih => intro f; rw [substitution,substitution]; exact ih _

/-- Exact equality between the identities holding in a semigroup and the
    ordinary consequences of one finite list of two-sided equations. -/
theorem exact_basis {T : Matrix} (ok : SemigroupTable T) :
    Basis T ↔ ∃ R : List (Term × Term), ∀ s t,
      (∀ f : Nat → Fin T.length, val ok f s=val ok f t) ↔
      Equational (fun u v => (u,v) ∈ R) s t := by
  constructor
  · rintro ⟨R,truth,complete⟩
    exact ⟨R,fun s t => ⟨fun h => complete s t ((assignments ok s t).mpr h),
      fun pf => (assignments ok s t).mp (soundness ok (fun h => truth _ _ h) pf)⟩⟩
  · rintro ⟨R,exactness⟩
    exact ⟨R,fun s t h => (assignments ok _ _).mpr ((exactness _ _).mpr (.gen h)),
      fun s t h => (exactness _ _).mp ((assignments ok s t).mp h)⟩

theorem encoding_inj {S T : Matrix} (s : SemigroupTable S) (t : SemigroupTable T)
    (h : P455TableBits.encode S=P455TableBits.encode T) : S=T := by
  have x := P455TableBits.roundtrip (fun r hr => (s.2.1 r hr).1)
  have y := P455TableBits.roundtrip (fun r hr => (t.2.1 r hr).1)
  exact Option.some.inj (x.symm.trans ((congrArg P455TableBits.parse h).trans y))

end P455StatementAudit

end

/- Begin Problem455WriterBlockTest (from finite-semigroup-identity-bases). -/
section
namespace P455WriterBlocks
open Problem455Swap P455WriterTiles P455WriterProfiles P455WriterObservations

def stable (r : Nat) (w s : W) :=
  (choices s w).all fun p => decide ((bigram p.1 p.2 w=r ∨ bigram p.2 p.1 w=r) → p.2∈s)

theorem stable_ok (r : Nat) (w s : W) : stable r w s=true ↔ P455Enum.stable r w s := by
  simp only [stable,P455Enum.stable,choices,List.all_eq_true,List.mem_flatMap,List.mem_map,decide_eq_true_eq,Link]
  constructor
  · intro h a i b j
    exact h (a,b) ⟨a,i,b,j,rfl⟩
  · rintro h _ ⟨a,i,b,j,rfl⟩
    exact h a i b j

def joined (r : Nat) (w : W) (x y : Nat) :=
  let v := x::w
  (Problem455Finite.wordsUpTo v v.length).all fun s => decide (x∈s → stable r w s=true → y∈s)

theorem joined_ok {r : Nat} (hr : 0<r) (w : W) (x y : Nat) :
    joined r w x y=true ↔ Joined (Link r w) x y := by
  simp only [joined,List.all_eq_true,decide_eq_true_eq,stable_ok]
  constructor
  · intro closed
    classical
    let v := x::w
    let s := v.filter (fun a => decide (Joined (Link r w) x a))
    have mem {a} : a∈s ↔ a∈v ∧ Joined (Link r w) x a := by simp [s]
    have ins : s∈Problem455Finite.wordsUpTo v v.length :=
      Problem455Finite.covered _ _ _ (List.length_filter_le ..) (fun _ m => (mem.mp m).1)
    have st : P455Enum.stable r w s := fun _ ma _ mb ed =>
      mem.mpr ⟨List.mem_cons_of_mem _ mb,.extend (mem.mp ma).2 ed⟩
    exact (mem.mp (closed s ins (mem.mpr ⟨List.mem_cons_self,.refl _⟩) st)).2
  · intro path s _ start st
    induction path with
    | refl => exact start
    | extend p ed ih =>
      exact st _ ih _ (ed.elim (fun h => (P455Enum.linkNames hr h).2) (fun h => (P455Enum.linkNames hr h).1)) ed

def same (r : Nat) (w : W) (x y : Nat) := decide (w.count x=r ∧ w.count y=r) && joined r w x y

theorem same_ok {r : Nat} (hr : 0<r) (w : W) (x y : Nat) : same r w x y=true ↔ SameBlock r w x y := by
  simp only [same,SameBlock,Problem455BlockBridge.occ_count,Bool.and_eq_true,decide_eq_true_eq,joined_ok hr,and_assoc]

variable {A : Type} [Primcodable A]

theorem stableRec {r : A → Nat} {w s : A → W} (hr : Primrec r) (hw : Primrec w) (hs : Primrec s) :
    Primrec fun a => stable (r a) (w a) (s a) := by
  apply P455FramePrim.allB (choicesRec hs hw)
  apply Primrec₂.mk
  have p := Primrec.snd (α := A) (β := Nat × Nat)
  have a := Primrec.fst.comp p
  have b := Primrec.snd.comp p
  have xy := Primrec.eq.comp (bigramRec (hw.comp Primrec.fst) a b) (hr.comp Primrec.fst)
  have yx := Primrec.eq.comp (bigramRec (hw.comp Primrec.fst) b a) (hr.comp Primrec.fst)
  exact (impliesRec (PrimrecPred.or xy yx) (P455CataloguePrim.mem'.comp b (hs.comp Primrec.fst))).decide

theorem joinedRec {r x y : A → Nat} {w : A → W} (hr : Primrec r) (hw : Primrec w) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => joined (r a) (w a) (x a) (y a) := by
  have v := Primrec.list_cons.comp hx hw
  unfold joined
  apply P455FramePrim.allB (p := fun a s => decide (x a∈s → stable (r a) (w a) s=true → y a∈s)) (P455GraphPrim.wordsUpTo.comp v (Primrec.list_length.comp v))
  apply Primrec₂.mk
  have s := Primrec.snd (α := A) (β := W)
  exact (impliesRec (P455CataloguePrim.mem'.comp (hx.comp Primrec.fst) s)
    (impliesRec (Primrec.eq.comp (stableRec (hr.comp Primrec.fst) (hw.comp Primrec.fst) s) (.const true))
      (P455CataloguePrim.mem'.comp (hy.comp Primrec.fst) s))).decide

theorem sameRec {r x y : A → Nat} {w : A → W} (hr : Primrec r) (hw : Primrec w) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => same (r a) (w a) (x a) (y a) :=
  Primrec.and.comp (PrimrecPred.and (Primrec.eq.comp (P455CataloguePrim.count'.comp hw hx) hr)
    (Primrec.eq.comp (P455CataloguePrim.count'.comp hw hy) hr)).decide (joinedRec hr hw hx hy)

end P455WriterBlocks

end

/- Begin Problem455WriterStructuralTests (from finite-semigroup-identity-bases). -/
section
namespace P455WriterStructural
open P455WriterTiles P455WriterProfiles P455WriterObservations P455PaddedTiles
open P455Structural (Rec Edge Intrusion Width Overlap)
open Problem455.Slots
local instance (w : W) (p : List Event) : Decidable (sees w p) := P455Enum.seesD w p

def recordB (r : Nat) (ts : Tags) (w : W) (a b : Nat) :=
  decide (a≠b) && (choices ts [false,true]).any (fun tb =>
    decide (tb.1.length+16=r ∧ select [a,b] w=profile a b tb.1 tb.2))

def edgeB (r : Nat) (ts : Tags) (w : W) (a b : Nat) :=
  recordB r ts w a b || recordB r ts w b a

theorem record_correct (M : MachineTable n) (r w a b) :
    recordB r (P455Enum.tags M) w a b=true ↔ Rec w r (allowed M) a b := by
  simp only [recordB,choices,List.any_eq_true,List.mem_flatMap,List.mem_map,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hne,_,⟨t,mt,bit,_,rfl⟩,le,eq⟩
    exact ⟨t,hne,le,P455Enum.mem_tags.mp mt,bit,eq⟩
  · rintro ⟨t,hne,le,mt,bit,eq⟩
    refine ⟨hne,(t,bit),⟨t,P455Enum.mem_tags.mpr mt,bit,?_,rfl⟩,le,eq⟩
    cases bit <;> simp

theorem edge_correct (M : MachineTable n) (r w a b) :
    edgeB r (P455Enum.tags M) w a b=true ↔ Edge w r (allowed M) a b := by
  simp only [edgeB,Bool.or_eq_true,record_correct,Edge]

def widthB (k : Nat) (w : W) := (Problem455Finite.wordsUpTo w k).any fun c => w.all fun x => decide (x∈c)

theorem width_correct (k : Nat) (w : W) : widthB k w=true ↔ Width k w := by
  simp only [widthB,List.any_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨c,m,h⟩
    exact ⟨c,P455Enum.words_bound _ _ m,h⟩
  · rintro ⟨c,lim,h⟩
    let t := c.filter fun x => x∈w
    have cover (x) (m : x∈w) : x∈t := by simp [t,h x m,m]
    exact ⟨t,Problem455Finite.covered _ _ t ((List.length_filter_le ..).trans lim)
      (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2),cover⟩

def overlapB (r : Nat) (ts : Tags) (w : W) :=
  (choices w (choices w w)).any fun k =>
    decide (k.1≠k.2.1 ∧ k.1≠k.2.2 ∧ k.2.1≠k.2.2) &&
    edgeB r ts w k.1 k.2.1 && edgeB r ts w k.1 k.2.2

theorem overlap_correct (M : MachineTable n) (r w) :
    overlapB r (P455Enum.tags M) w=true ↔ Overlap w r (allowed M) := by
  simp only [overlapB,choices,List.any_eq_true,List.mem_flatMap,List.mem_map,Bool.and_eq_true,
    decide_eq_true_eq,edge_correct]
  constructor
  · rintro ⟨_,⟨o,_,_,⟨p,_,q,_,rfl⟩,rfl⟩,⟨⟨op,oq,pq⟩,ep⟩,eq⟩
    exact ⟨o,p,q,op,oq,pq,ep,eq⟩
  · rintro ⟨o,p,q,op,oq,pq,ep,eq⟩
    exact ⟨_,⟨o,(P455Enum.edge_names ep).1,_,⟨p,(P455Enum.edge_names ep).2,q,(P455Enum.edge_names eq).2,rfl⟩,rfl⟩,
      ⟨⟨op,oq,pq⟩,ep⟩,eq⟩

def intrusionB (r : Nat) (ts : Tags) (w : W) :=
  (choices w (choices w (events w))).any fun k =>
    decide (k.1≠k.2.1 ∧ k.2.2.1≠k.1 ∧ k.2.2.1≠k.2.1) &&
    recordB r ts w k.1 k.2.1 && decide (sees w [(k.1,0),k.2.2,(k.2.1,2)])

theorem intrusion_correct (M : MachineTable n) (r w) :
    intrusionB r (P455Enum.tags M) w=true ↔ Intrusion w r (allowed M) := by
  simp only [intrusionB,choices,List.any_eq_true,List.mem_flatMap,List.mem_map,Bool.and_eq_true,
    decide_eq_true_eq,record_correct]
  constructor
  · rintro ⟨_,⟨o,_,_,⟨p,_,e,_,rfl⟩,rfl⟩,⟨⟨op,zo,zp⟩,recProof⟩,s⟩
    exact ⟨o,p,e.1,e.2,op,zo,zp,recProof,s⟩
  · rintro ⟨o,p,z,j,op,zo,zp,recProof,s⟩
    exact ⟨_,⟨o,(P455Enum.rec_names recProof).1,_,⟨p,(P455Enum.rec_names recProof).2,(z,j),s.subset (by simp),rfl⟩,rfl⟩,
      ⟨⟨op,zo,zp⟩,recProof⟩,s⟩

def compressedB (r : Nat) (w : W) :=
  (choices w w).all fun p => decide (Problem455Swap.bigram p.1 p.2 w ≠ r)

theorem compressed_correct {r : Nat} (pos : 0<r) (w : W) :
    compressedB r w=true ↔ P455SourceFamilies.Compressed r w := by
  simp only [compressedB,choices,List.all_eq_true,List.mem_flatMap,List.mem_map,decide_eq_true_eq]
  constructor
  · intro h a b link
    exact h (a,b) ⟨a,(P455Enum.linkNames pos link).1,b,(P455Enum.linkNames pos link).2,rfl⟩ link
  · rintro h _ ⟨a,_,b,_,rfl⟩
    exact h a b

end P455WriterStructural

end

/- Begin Problem455WriterEdgeCatalogue (from finite-semigroup-identity-bases). -/
section

namespace P455WriterEdge
open P455Witness P455PaddedTiles P455WriterTiles

abbrev Quad := Nat × Nat × Nat × Nat
abbrev Key := Nat × Quad
abbrev Predicate := List Nat → Quad → Bool

def quads := choices (List.range 14) (choices (List.range 14) (choices (List.range 14) (List.range 14)))
def atKey (r i : Nat) := (P455EdgeProduct.words r)[i]?.getD []
def key (i : P455EdgeProduct.Index r allow ts) : Key := (i.num.val,i.a.val,i.b.val,i.c.val,i.d.val)

theorem key_inj : Function.Injective (@key r allow ts) := by
  rintro ⟨j,a,b,c,d,_,_⟩ ⟨k,p,q,s,t,_,_⟩ he
  change (j.val,a.val,b.val,c.val,d.val)=(k.val,p.val,q.val,s.val,t.val) at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨jEq,aEq,bEq,cEq,dEq⟩:=he
  cases Fin.ext jEq; cases Fin.ext aEq; cases Fin.ext bEq; cases Fin.ext cEq; cases Fin.ext dEq; rfl

def filtered (r : Nat) (ok : Predicate) :=
  (choices (List.range (P455EdgeProduct.words r).length) quads).filter fun k => ok (atKey r k.1) k.2

def asSpec (r : Nat) (k : Key) : P455Packed.Spec :=
  (atKey r k.1,some [(k.2.1,k.2.2.1),(k.2.2.2.1,k.2.2.2.2)])

def family (r : Nat) (ok : Predicate) := (P455Table.distinct (filtered r ok)).map (asSpec r)

def ValidKey (M : MachineTable n) (r : Nat) (w : List Nat) (k : Quad) : Prop :=
  P455Closure.Cap r w ∧ ∃ e : EdgeCertificate, e.a.owner=k.1 ∧ e.a.mate=k.2.1 ∧ e.b.owner=k.2.2.1 ∧ e.b.mate=k.2.2.2 ∧
    (∀ x, x∈w ↔ x∈P455EdgeProjection.names (system n) e) ∧
    Holds r (allowed M) (P455EdgeProduct.marks k.1 k.2.1 k.2.2.1 k.2.2.2) w (e.query (system n))

theorem getAt (r : Nat) (i : Fin (P455EdgeProduct.words r).length) : atKey r i.val=(P455EdgeProduct.words r).get i := by
  simp [atKey,i.isLt]

def vals (x : P455Enum.EdgeKey r) : Key := (x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.1.val,x.2.2.2.2.val)
theorem attachKeys (xs : List (P455Enum.EdgeKey r)) :
    xs.attach.map (fun x => vals x.val) = xs.map vals := List.attach_map_val ..

theorem filtered_correct (M : MachineTable n) (hr : 0<r) (ok : Predicate)
    (correct : ∀ w k, ok w k=true ↔ ValidKey M r w k) :
    (P455Enum.edge hr M).list.map key=filtered r ok := by
  let nums := (P455Enum.fins 14).list
  let xs := choices (P455Enum.fins (P455EdgeProduct.words r).length).list (choices nums (choices nums (choices nums nums)))
  have ord : xs.map vals=choices (List.range (P455EdgeProduct.words r).length) quads := by
    unfold xs nums quads vals
    rw [←p455MapFinRange,←p455MapFinRange (n:=14)]
    simp only [choices,P455Enum.fins,List.map_flatMap,List.map_map,List.flatMap_map,Function.comp_def]
  unfold filtered
  rw [←ord,List.filter_map]
  unfold P455Enum.edge
  simp only [P455Enum.Cover.map,P455Enum.coverSub,P455Enum.selectSub,List.map_map,Function.comp_def,key]
  change (List.map (fun x => @vals r x.val) (List.attach (_ : List (P455Enum.EdgeKey r))))=_
  rw [@attachKeys r]
  apply congrArg (List.map vals); apply List.filter_congr
  intro x _; apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,correct,vals,getAt,ValidKey]

theorem family_correct (M : MachineTable n) (hr : 0<r) (ok : Predicate)
    (correct : ∀ w k, ok w k=true ↔ ValidKey M r w k) :
    family r ok=P455Packed.names (P455Encoded.useCover (P455Enum.edge hr M)) P455Packed.twoSpec := by
  unfold family; rw [←filtered_correct M hr ok correct,←P455CataloguePrim.map_distinct key key_inj,List.map_map]
  unfold P455Packed.names P455Encoded.useCover
  apply List.map_congr_left; intro i _
  change (atKey r i.num.val,_) = _
  rw [getAt]; rfl

variable {A : Type} [Primcodable A]
theorem wordsRec : Primrec P455EdgeProduct.words :=
  P455GraphPrim.wordsUpTo.comp (.const (List.range 14)) (Primrec.nat_mul.comp (.const 14) Primrec.id)
theorem atKeyRec : Primrec₂ atKey :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (wordsRec.comp Primrec.fst) Primrec.snd) (.const [])

theorem familyRec {r : A→Nat} {ok : A→Predicate} (hr : Primrec r)
    (h : Primrec (fun p : (A × List Nat) × Quad => ok p.1.1 p.1.2 p.2)) :
    Primrec fun x => family (r x) (ok x) := by
  have ks := choicesRec (Primrec.list_range.comp (Primrec.list_length.comp (wordsRec.comp hr))) (.const quads)
  have src := Primrec.fst (α:=A) (β:=Key)
  have k := Primrec.snd (α:=A) (β:=Key)
  have w := atKeyRec.comp (hr.comp src) (Primrec.fst.comp k)
  have z := Primrec.snd.comp k
  have f : Primrec (fun x => filtered (r x) (ok x)) := P455GraphPrim.filter ks (h.comp ((src.pair w).pair z)).to₂
  have t := Primrec.snd.comp z
  have u := Primrec.snd.comp t
  have ab := (Primrec.fst.comp z).pair (Primrec.fst.comp t)
  exact Primrec.list_map (P455CataloguePrim.distinct'.comp f) (w.pair (Primrec.option_some.comp
    (Primrec.list_cons.comp ab (Primrec.list_cons.comp u (.const []))))).to₂

end P455WriterEdge

end

/- Begin Problem455WriterCodePrim (from finite-semigroup-identity-bases). -/
section

namespace P455WriterProgram.Cert

theorem fromCodeBits' : Primrec fromCodeBits := machineData'.comp
  (raw'.comp (Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_cons.comp (Primrec.const 0) readBits')))

end P455WriterProgram.Cert

end

/- Begin Problem455FoldWorld (from finite-semigroup-identity-bases). -/
section

/- The left physical marker stores no data. The two virtual cells above
   it stay in finite control. At position p>0 the left and right tracks
   carry virtual positions -p and p+1, respectively. -/
namespace P455FoldWorld
open Turing P455MachineLocal P455MachineTable

def coord : Bool → Nat → Int
  | false,p => -(p : Int)
  | true,p => (p : Int)+1

def motion (s : Bool) (atMark : Bool) (dir : Turing.Dir) : Bool × Direction :=
  match s,dir with
  | false,.left => (false,.right)
  | false,.right => if atMark then (true,.stay) else (false,.left)
  | true,.right => (true,.right)
  | true,.left => if atMark then (false,.stay) else (true,.left)

theorem moves (s p d) :
    let m := motion s (decide (p=0)) d
    coord m.1 (dest m.2 p)=coord s p + (if d=.right then 1 else -1) := by
  cases s <;> cases d <;> cases p <;> simp [coord,motion,dest]
  omega

structure World (Γ Q : Type) where
  store : Int→Γ
  side : Bool
  radius : Nat
  state : Q

def pos (w : World Γ Q) := coord w.side w.radius

def act (w : World Γ Q) (z : Q) (i : TM0.Stmt Γ) : World Γ Q :=
  match i with
  | .move d =>
    let m := motion w.side (decide (w.radius=0)) d
    ⟨w.store,m.1,dest m.2 w.radius,z⟩
  | .write b => ⟨Function.update w.store (pos w) b,w.side,w.radius,z⟩

def packed (f : Int→Γ) (p : Nat) := (f (coord false p),f (coord true p))
def choose (side : Bool) (pair : Γ×Γ) := if side then pair.2 else pair.1
def put (side : Bool) (pair : Γ×Γ) (a : Γ) := if side then (pair.1,a) else (a,pair.2)

theorem choose_packed (s : Bool) (f : Int→Γ) (p) : choose s (packed f p)=f (coord s p) := by
  cases s <;> rfl

theorem put_packed (s : Bool) (f : Int→Γ) (p : Nat) (a) (j : Nat) :
    packed (Function.update f (coord s p) a) j=
      if j=p then put s (packed f p) a else packed f j := by
  by_cases e : j=p
  · subst j; cases s <;> simp [coord,put,packed,Function.update_apply] <;> intro h <;> omega
  · have same1 : - (j : Int) ≠ -(p : Int) := by omega
    have same2 : (j : Int)+1 ≠ (p : Int)+1 := by omega
    have cross1 : -(j : Int) ≠ (p : Int)+1 := by omega
    have cross2 : (j : Int)+1 ≠ -(p : Int) := by omega
    cases s <;> simp [coord,put,packed,e,Function.update_apply,same1,same2,cross1,cross2]

/-- The absolute tape retains the origin, which a bare bilateral configuration forgets. -/
def Describes [Inhabited Γ] (w : World Γ Q) (c : TM0.Cfg Γ Q) :=
  w.state=c.q ∧ ∀ i : Int, c.Tape.nth i=w.store (pos w+i)

theorem act_describes [Inhabited Γ] {w : World Γ Q} {c : TM0.Cfg Γ Q} (h : Describes w c) (z : Q) (i : TM0.Stmt Γ) :
    Describes (act w z i) ⟨z,match i with | .move d => c.Tape.move d | .write b => c.Tape.write b⟩ := by
  cases i with
  | write b =>
    refine ⟨rfl,fun j => ?_⟩
    simp only [Tape.write_nth,act,pos,Function.update_apply]
    by_cases e : j=0
    · simp [e]
    · have ne : coord w.side w.radius+j≠coord w.side w.radius := by omega
      simpa only [if_neg e,if_neg ne,pos] using h.2 j
  | move d =>
    refine ⟨rfl,fun j => ?_⟩
    have mv := moves w.side w.radius d
    cases d <;> simp only [Tape.move_left_nth,Tape.move_right_nth,act,pos] at *
    · rw [h.2]; congr 1; dsimp [pos] at *; omega
    · rw [h.2]; congr 1; dsimp [pos] at *; omega

end P455FoldWorld

end

/- Begin Problem455SemanticConsequence (from finite-semigroup-identity-bases). -/
section




namespace P455SemanticConsequence
open P455BinaryTerms P455PureSemigroup

def ev (mul : A → A → A) (f : Nat → A) : Term → A
  | .var i => f i
  | .mul s t => mul (ev mul f s) (ev mul f t)

def satisfies (mul : A → A → A) (s t : Term) :=
  ∀ f : Nat → A, ev mul f s=ev mul f t

def entails (R : Term → Term → Prop) (s t : Term) :=
  ∀ (A : Type) (mul : A → A → A), (∀ u v, R u v → satisfies mul u v) → satisfies mul s t

theorem ev_sub (mul : A → A → A) (f : Nat → A) (g : Nat → Term) (s : Term) :
    ev mul f (inst g s)=ev mul (fun i => ev mul f (g i)) s := by
  induction s <;> simp_all [inst,ev]

theorem sound {R s t} (h : Equational R s t) : entails R s t := by
  intro A mul models
  induction h with
  | refl => exact fun _ => rfl
  | gen g => exact models _ _ g
  | symm _ ih => exact fun f => (ih f).symm
  | trans _ _ ih ik => exact fun f => (ih f).trans (ik f)
  | mul _ _ ih ik => intro f; simp only [ev,ih f,ik f]
  | subst g _ ih => intro f; rw [ev_sub,ev_sub]; exact ih _

def relation (R : Term → Term → Prop) : Setoid Term where
  r := Equational R
  iseqv := ⟨fun t => .refl t, fun h => .symm h,fun h k => .trans h k⟩

abbrev Free (R) := Quotient (relation R)

def cls (R) (t : Term) : Free R := Quotient.mk _ t

def product (R) (a b : Free R) : Free R :=
  Quotient.liftOn₂ a b (fun u v => cls R (.mul u v))
    (fun _ _ _ _ h k => Quotient.sound (Equational.mul h k))

theorem ev_class (R) (g : Nat → Term) (t) :
    ev (product R) (fun i => cls R (g i)) t=cls R (inst g t) := by
  induction t <;> simp_all [ev,inst]; rfl

theorem free_model (R) (s t) (h : R s t) : satisfies (product R) s t := by
  intro f
  let g i := Classical.choose (Quotient.exists_rep (f i))
  have eq : f=fun i => cls R (g i) := funext fun i => (Classical.choose_spec (Quotient.exists_rep (f i))).symm
  rw [eq, ev_class, ev_class]
  exact Quotient.sound (Equational.subst g (.gen h))

theorem id_inst (t : Term) : inst Term.var t=t := by induction t <;> simp_all [inst]

theorem complete {R s t} (h : entails R s t) : Equational R s t := by
  have e := h (Free R) (product R) (free_model R) (fun i => cls R (.var i))
  have eq : cls R s=cls R t := by simpa only [ev_class,id_inst] using e
  exact Quotient.exact eq

theorem iff_semantic (R) (s t) : Equational R s t ↔ entails R s t := ⟨sound,complete⟩

theorem public_basis {T : P455Table.Matrix} (ok : P455TableSemantics.SemigroupTable T) :
    Basis T ↔ ∃ R : List (Term × Term), ∀ s t,
      (∀ f : Nat → Fin T.length, P455StatementAudit.val ok f s=P455StatementAudit.val ok f t) ↔
      entails (fun u v => (u,v) ∈ R) s t := by
  rw [P455StatementAudit.exact_basis ok]
  simp only [iff_semantic]

end P455SemanticConsequence

end

/- Begin Problem455WriterQueryLeaves (from finite-semigroup-identity-bases). -/
section

namespace P455WriterQueryLeaves
open P455WriterTiles P455WriterProfiles P455WriterObservations Problem455.Slots
open P455Witness (Query Holds Tag Marking)
abbrev Env := Nat × Tags × List (Nat×Nat) × W

structure ModelsEnv (e : Env) (r : Nat) (allow : Tag → Prop) (mark : Marking) (w : W) : Prop where
  lim : e.1=r
  tags : ∀ t, t∈e.2.1 ↔ allow t
  marks : ∀ a b, (a,b)∈e.2.2.1 ↔ mark a b
  word : e.2.2.2=w
  pos : 0<r

def matched (e : Env) (a b : Nat) (t : Tag) (bit : Bool) :=
  decide (select [a,b] e.2.2.2=profile a b t bit)
def good (e : Env) (a b : Nat) (t : Tag) := decide (a≠b ∧ t.length+16=e.1 ∧ t∈e.2.1)
def record (e : Env) (a b : Nat) (t : Tag) := good e a b t && (matched e a b t false || matched e a b t true)
def marked (e : Env) (a b : Nat) (t : Tag) (bit : Bool) :=
  good e a b t && decide ((a,b)∈e.2.2.1 ∨ (b,a)∈e.2.2.1) && matched e a b t bit
def order (e : Env) (pat : List Event) :=
  pat.all (fun p => decide (p.2 ≠ e.1-2)) && decide (sees e.2.2.2 pat)
def separate (e : Env) (a b : Nat) := !(P455WriterBlocks.same e.1 e.2.2.2 a b)
def earlyBefore (e : Env) (xs ys : W) :=
  (choices xs ys).all fun p => order e [(p.1,2),(p.2,0)]
def earlyDisjoint (e : Env) (xs ys : W) := earlyBefore e xs ys || earlyBefore e ys xs

variable {e : Env} {r : Nat} {allow : Tag → Prop} {mark : Marking} {w : W}

theorem record_ok (h : ModelsEnv e r allow mark w) (a b t) :
    record e a b t=true ↔ Holds r allow mark w (.record a b t) := by
  simp only [record,good,matched,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,h.lim,h.word,h.tags,Holds,typed]
  constructor
  · rintro ⟨⟨ne,len,ok⟩,u|v⟩
    · exact ⟨ne,len,ok,false,u⟩
    · exact ⟨ne,len,ok,true,v⟩
  · rintro ⟨ne,len,ok,bit,z⟩
    exact ⟨⟨ne,len,ok⟩,by cases bit <;> simp_all⟩

theorem marked_ok (h : ModelsEnv e r allow mark w) (a b t bit) :
    marked e a b t bit=true ↔ Holds r allow mark w (.markedBit a b t bit) := by
  simp only [marked,good,matched,Bool.and_eq_true,decide_eq_true_eq,h.lim,h.word,h.tags,h.marks,Holds,and_assoc]

theorem order_ok (h : ModelsEnv e r allow mark w) (pat) :
    order e pat=true ↔ Holds r allow mark w (.order pat) := by
  simp only [order,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,h.lim,h.word,Holds]

theorem separate_ok (h : ModelsEnv e r allow mark w) (a b) :
    separate e a b=true ↔ Holds r allow mark w (.separate a b) := by
  simp only [separate,Bool.not_eq_true',Holds,h.lim,h.word,←P455WriterBlocks.same_ok h.pos]
  cases P455WriterBlocks.same r w a b <;> simp

theorem earlyBefore_ok (h : ModelsEnv e r allow mark w) (xs ys) :
    earlyBefore e xs ys=true ↔ Holds r allow mark w (P455Witness.earlyBefore xs ys) := by
  rw [P455PortReflection.earlyBefore_iff]
  simp only [earlyBefore,choices,List.all_eq_true,List.mem_flatMap,List.mem_map]
  constructor
  · intro t a ha b hb
    exact (order_ok h _).mp (t (a,b) ⟨a,ha,b,hb,rfl⟩)
  · rintro t _ ⟨a,ha,b,hb,rfl⟩
    exact (order_ok h _).mpr (t a ha b hb)

theorem earlyDisjoint_ok (h : ModelsEnv e r allow mark w) (xs ys) :
    earlyDisjoint e xs ys=true ↔ Holds r allow mark w (P455Witness.earlyDisjoint xs ys) := by
  simp only [earlyDisjoint,Bool.or_eq_true,earlyBefore_ok h,P455Witness.earlyDisjoint,Holds]

variable {A X : Type} [Primcodable A] [Primcodable X]
theorem memRec [DecidableEq X] {x : A → X} {l : A → List X} [inst : ∀ a, Decidable (x a∈l a)]
    (hx : Primrec x) (hl : Primrec l) : Primrec fun a => @decide _ (inst a) := by
  have v := P455GraphPrim.anyB hl
    ((Primrec.eq.comp (hx.comp (Primrec.fst (β := X))) Primrec.snd).decide.to₂)
  apply Primrec.of_eq v
  intro a
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

theorem limRec {f : A → Env} (hf : Primrec f) : Primrec fun x => (f x).1 := Primrec.fst.comp hf
theorem tagsRec {f : A → Env} (hf : Primrec f) : Primrec fun x => (f x).2.1 := Primrec.fst.comp (Primrec.snd.comp hf)
theorem marksRec {f : A → Env} (hf : Primrec f) : Primrec fun x => (f x).2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hf))
theorem wordRec {f : A → Env} (hf : Primrec f) : Primrec fun x => (f x).2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hf))

theorem matchedRec {f : A → Env} {a b : A → Nat} {t : A → Tag} {v : A → Bool}
    (hf : Primrec f) (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) (hv : Primrec v) :
    Primrec fun x => matched (f x) (a x) (b x) (t x) (v x) :=
  (Primrec.eq.comp (selectRec (Primrec.list_cons.comp ha (Primrec.list_cons.comp hb (.const []))) (wordRec hf))
    (profileRec ha hb ht hv)).decide

theorem goodRec {f : A → Env} {a b : A → Nat} {t : A → Tag}
    (hf : Primrec f) (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) :
    Primrec fun x => good (f x) (a x) (b x) (t x) :=
  (PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp ha hb))
    (PrimrecPred.and (Primrec.eq.comp (Primrec.nat_add.comp (Primrec.list_length.comp ht) (.const 16)) (limRec hf))
      (memRec ht (tagsRec hf)).primrecPred)).decide

theorem recordRec {f : A → Env} {a b : A → Nat} {t : A → Tag}
    (hf : Primrec f) (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) :
    Primrec fun x => record (f x) (a x) (b x) (t x) :=
  Primrec.and.comp (goodRec hf ha hb ht)
    (Primrec.or.comp (matchedRec hf ha hb ht (.const false)) (matchedRec hf ha hb ht (.const true)))

theorem markedRec {f : A → Env} {a b : A → Nat} {t : A → Tag} {v : A → Bool}
    (hf : Primrec f) (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) (hv : Primrec v) :
    Primrec fun x => marked (f x) (a x) (b x) (t x) (v x) :=
  Primrec.and.comp (Primrec.and.comp (goodRec hf ha hb ht)
    (PrimrecPred.or (memRec (Primrec.pair ha hb) (marksRec hf)).primrecPred (memRec (Primrec.pair hb ha) (marksRec hf)).primrecPred).decide)
    (matchedRec hf ha hb ht hv)

theorem orderRec {f : A → Env} {p : A → List Event} (hf : Primrec f) (hp : Primrec p) :
    Primrec fun a => order (f a) (p a) := by
  apply Primrec.and.comp _ (seesRec (wordRec hf) hp)
  apply P455FramePrim.allB hp
  exact (PrimrecPred.not (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
    (Primrec.nat_sub.comp ((limRec hf).comp Primrec.fst) (.const 2)))).decide.to₂

theorem separateRec {f : A → Env} {a b : A → Nat} (hf : Primrec f) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => separate (f x) (a x) (b x) :=
  Primrec.not.comp (P455WriterBlocks.sameRec (limRec hf) (wordRec hf) ha hb)

theorem earlyBeforeRec {f : A → Env} {xs ys : A → W} (hf : Primrec f) (hx : Primrec xs) (hy : Primrec ys) :
    Primrec fun a => earlyBefore (f a) (xs a) (ys a) := by
  apply P455FramePrim.allB (choicesRec hx hy)
  apply Primrec₂.mk
  exact orderRec (hf.comp Primrec.fst) (Primrec.list_cons.comp
    (Primrec.pair (Primrec.fst.comp Primrec.snd) (.const 2))
    (Primrec.list_cons.comp (Primrec.pair (Primrec.snd.comp Primrec.snd) (.const 0)) (.const [])))

theorem earlyDisjointRec {f : A → Env} {xs ys : A → W} (hf : Primrec f) (hx : Primrec xs) (hy : Primrec ys) :
    Primrec fun a => earlyDisjoint (f a) (xs a) (ys a) :=
  Primrec.or.comp (earlyBeforeRec hf hx hy) (earlyBeforeRec hf hy hx)

end P455WriterQueryLeaves

end

/- Begin Problem455WriterStructuralRec (from finite-semigroup-identity-bases). -/
section
namespace P455WriterStructural
open P455WriterTiles P455WriterProfiles P455WriterObservations
open Problem455.Slots
variable {A : Type} [Primcodable A]

theorem recordRec {r : A → Nat} {ts : A → Tags} {w : A → W} {a b : A → Nat}
    (hr : Primrec r) (ht : Primrec ts) (hw : Primrec w) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => recordB (r x) (ts x) (w x) (a x) (b x) := by
  apply Primrec.and.comp (PrimrecPred.not (Primrec.eq.comp ha hb)).decide
  apply P455GraphPrim.anyB (choicesRec ht (.const [false,true]))
  apply Primrec₂.mk
  have t := Primrec.fst.comp (Primrec.snd (α := A) (β := List Bool × Bool))
  have v := Primrec.snd.comp (Primrec.snd (α := A) (β := List Bool × Bool))
  have k := Primrec.list_cons.comp ha (Primrec.list_cons.comp hb (.const []))
  exact (PrimrecPred.and (Primrec.eq.comp (Primrec.nat_add.comp (Primrec.list_length.comp t) (.const 16)) (hr.comp Primrec.fst))
    (Primrec.eq.comp ((selectRec k hw).comp Primrec.fst) (profileRec (ha.comp Primrec.fst) (hb.comp Primrec.fst) t v))).decide

theorem edgeRec {r : A → Nat} {ts : A → Tags} {w : A → W} {a b : A → Nat}
    (hr : Primrec r) (ht : Primrec ts) (hw : Primrec w) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => edgeB (r x) (ts x) (w x) (a x) (b x) :=
  Primrec.or.comp (recordRec hr ht hw ha hb) (recordRec hr ht hw hb ha)

theorem widthRec {k : A → Nat} {w : A → W} (hk : Primrec k) (hw : Primrec w) :
    Primrec fun x => widthB (k x) (w x) := by
  apply P455GraphPrim.anyB (P455GraphPrim.wordsUpTo.comp hw hk)
  apply Primrec₂.mk
  apply P455FramePrim.allB (hw.comp Primrec.fst)
  exact (P455CataloguePrim.mem'.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide.to₂

theorem overlapRec {r : A → Nat} {ts : A → Tags} {w : A → W}
    (hr : Primrec r) (ht : Primrec ts) (hw : Primrec w) :
    Primrec fun x => overlapB (r x) (ts x) (w x) := by
  apply P455GraphPrim.anyB (choicesRec hw (choicesRec hw hw))
  apply Primrec₂.mk
  have base := Primrec.fst (α := A) (β := Nat × Nat × Nat)
  have args := Primrec.snd (α := A) (β := Nat × Nat × Nat)
  have a := Primrec.fst.comp args
  have b := Primrec.fst.comp (Primrec.snd.comp args)
  have c := Primrec.snd.comp (Primrec.snd.comp args)
  have ab := PrimrecPred.not (Primrec.eq.comp a b)
  have ac := PrimrecPred.not (Primrec.eq.comp a c)
  have bc := PrimrecPred.not (Primrec.eq.comp b c)
  exact Primrec.and.comp (Primrec.and.comp (PrimrecPred.and ab (PrimrecPred.and ac bc)).decide
    (edgeRec (hr.comp base) (ht.comp base) (hw.comp base) a b))
    (edgeRec (hr.comp base) (ht.comp base) (hw.comp base) a c)

theorem intrusionRec {r : A → Nat} {ts : A → Tags} {w : A → W}
    (hr : Primrec r) (ht : Primrec ts) (hw : Primrec w) :
    Primrec fun x => intrusionB (r x) (ts x) (w x) := by
  apply P455GraphPrim.anyB (choicesRec hw (choicesRec hw (eventsRec.comp hw)))
  apply Primrec₂.mk
  have base := Primrec.fst (α := A) (β := Nat × Nat × Event)
  have args := Primrec.snd (α := A) (β := Nat × Nat × Event)
  have a := Primrec.fst.comp args
  have b := Primrec.fst.comp (Primrec.snd.comp args)
  have e := Primrec.snd.comp (Primrec.snd.comp args)
  have z := Primrec.fst.comp e
  have ab := PrimrecPred.not (Primrec.eq.comp a b)
  have za := PrimrecPred.not (Primrec.eq.comp z a)
  have zb := PrimrecPred.not (Primrec.eq.comp z b)
  have pattern := Primrec.list_cons.comp (Primrec.pair a (.const 0))
    (Primrec.list_cons.comp e (Primrec.list_cons.comp (Primrec.pair b (.const 2)) (.const [])))
  exact Primrec.and.comp (Primrec.and.comp (PrimrecPred.and ab (PrimrecPred.and za zb)).decide
    (recordRec (hr.comp base) (ht.comp base) (hw.comp base) a b)) (seesRec (hw.comp base) pattern)

theorem compressedRec {r : A → Nat} {w : A → W} (hr : Primrec r) (hw : Primrec w) :
    Primrec fun x => compressedB (r x) (w x) := by
  apply P455FramePrim.allB (choicesRec hw hw)
  apply Primrec₂.mk
  exact (PrimrecPred.not (Primrec.eq.comp
    (bigramRec (hw.comp Primrec.fst) (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (hr.comp Primrec.fst))).decide

end P455WriterStructural

end

/- Begin Problem455FoldMachine (from finite-semigroup-identity-bases). -/
section

namespace P455FoldMachine
open Turing P455MachineLocal P455MachineTable P455MachineCleanup P455FoldWorld

abbrev Sym (Γ : Type) := Option (Γ×Γ)
abbrev Ctrl (Γ Q : Type) := Q×Bool×(Γ×Γ)
abbrev Table (Γ Q : Type) := Q → Γ → Option (Q×TM0.Stmt Γ)

def emit (s : Ctrl Γ Q) (a : Sym Γ) (z : Q) (i : TM0.Stmt Γ) : Ins (Sym Γ) (Ctrl Γ Q) :=
  match i with
  | .move d =>
    let m := motion s.2.1 a.isNone d
    ⟨(z,m.1,s.2.2),a,m.2⟩
  | .write b =>
    let h := if a.isNone then put s.2.1 s.2.2 b else s.2.2
    ⟨(z,s.2.1,h),a.map (fun v => put s.2.1 v b),.stay⟩

def table (M : Table Γ Q) (s : Ctrl Γ Q) (a : Sym Γ) :=
  (M s.1 (choose s.2.1 (a.getD s.2.2))).map (fun (z,i) => emit s a z i)

theorem mark (s : Ctrl Γ Q) (a : Sym Γ) (z i) :
    (emit s a z i).symbol=none ↔ a=none := by
  cases i <;> cases a <;> simp [emit]

theorem safe (s : Ctrl Γ Q) (z i) : (emit s none z i).dir≠.left := by
  cases s with | mk q p =>
    obtain ⟨b,h⟩ := p
    cases i with
    | write => exact Direction.noConfusion
    | move d => cases d <;> cases b <;> exact Direction.noConfusion

variable [Inhabited Γ]
variable (aCode : Sym Γ ≃ Fin g) (sCode : Ctrl Γ Q ≃ Fin r)

def number (i : Ins (Sym Γ) (Ctrl Γ Q)) : Ins (Fin g) (Fin r) :=
  ⟨sCode i.state,aCode i.symbol,i.dir⟩

def machine (M : Table Γ Q) (start : Q) (header : Γ×Γ) : Ordinary g r where
  marker := aCode none
  blank := aCode (some (default,default))
  blank_ne := by
    intro h
    have hh : (some (default,default) : Sym Γ) = none := aCode.injective h
    cases hh
  start := sCode (start,false,header)
  delta z a := (table M (sCode.symm z) (aCode.symm a)).map (number aCode sCode)
  keeps := by
    intro z a i e
    rcases Option.map_eq_some_iff.mp e with ⟨j,h,rfl⟩
    rcases Option.map_eq_some_iff.mp h with ⟨⟨u,cmd⟩,_,rfl⟩
    change aCode _=aCode none ↔ a=aCode none
    rw [aCode.injective.eq_iff,mark,Equiv.symm_apply_eq]
  leftSafe := by
    intro z i e
    simp only [Equiv.symm_apply_apply] at e
    rcases Option.map_eq_some_iff.mp e with ⟨j,h,rfl⟩
    rcases Option.map_eq_some_iff.mp h with ⟨⟨u,cmd⟩,_,rfl⟩
    exact safe (sCode.symm z) u cmd

def cell (f : Int→Γ) (p : Nat) : Sym Γ := if p=0 then none else some (packed f p)
def control (w : World Γ Q) : Ctrl Γ Q := (w.state,w.side,packed w.store 0)
def physical (w : World Γ Q) : Config g r :=
  ⟨fun j => aCode (cell w.store j),w.radius,sCode (control w)⟩

omit [Inhabited Γ] in
theorem scanned (w : World Γ Q) :
    choose w.side ((cell w.store w.radius).getD (packed w.store 0))=w.store (pos w) := by
  cases h : w.radius with
  | zero => simp [cell,choose_packed,pos,h]
  | succ p => simp [cell,choose_packed,pos,h]

theorem translated (M : Table Γ Q) (start : Q) (hdr : Γ×Γ) (w : World Γ Q) :
    instruction (machine aCode sCode M start hdr) (physical aCode sCode w)=
      (M w.state (w.store (pos w))).map (fun (z,i) =>
        number aCode sCode (emit (control w) (cell w.store w.radius) z i)) := by
  simp only [instruction,machine,physical,Equiv.symm_apply_apply,table,control,scanned,Option.map_map]
  rfl

theorem act_step (M : Table Γ Q) (start : Q) (hdr : Γ×Γ) (w : World Γ Q) (z i)
    (e : M w.state (w.store (pos w))=some (z,i)) :
    once (machine aCode sCode M start hdr) (physical aCode sCode w)=
      physical aCode sCode (act w z i) := by
  rw [once,translated,e]
  have noneEq : (cell w.store w.radius).isNone=decide (w.radius=0) := by
    cases w.radius <;> simp [cell]
  cases i with
  | move d =>
    simp [emit,number,physical,control,act,P455EffectiveMachine.write_same,noneEq]
  | write b =>
    have pp : pos w=coord w.side w.radius := rfl
    have head : packed (Function.update w.store (pos w) b) 0=
        (if (cell w.store w.radius).isNone then put w.side (packed w.store 0) b else packed w.store 0) := by
      rw [pp,put_packed,noneEq]
      by_cases h : w.radius=0 <;> simp [h,eq_comm]
    have tp : writeAt (fun j=>aCode (cell w.store j)) w.radius
          (aCode ((cell w.store w.radius).map (fun v => put w.side v b))) =
        fun j => aCode (cell (Function.update w.store (pos w) b) j) := by
      funext j
      by_cases e : j=w.radius
      · subst j; by_cases h : w.radius=0 <;> simp [writeAt,cell,h,pp,put_packed]
      · by_cases h : j=0 <;> simp [writeAt,e,cell,h,pp,put_packed]
        omega
    change (⟨_,_,_⟩ : Config g r) = ⟨_,_,_⟩
    simp only [emit,number,physical,control,act,dest,head] at *
    congr 1

end P455FoldMachine

end

/- Begin Problem455WriterSlotsTerminal (from finite-semigroup-identity-bases). -/
section

namespace P455WriterSlots
open P455Witness (Tag Holds Query Marking SlotDefect)
open P455WriterQueryLeaves P455WriterObservations P455WriterProfiles
open Problem455.Slots

def slot (e : Env) (o i a : Nat) :=
  decide (slotStart i) && (events e.2.2.2).any (fun p => decide (sees e.2.2.2 [(o,i),(a,p.2),(o,i+1)]))

def different (e : Env) : W → Bool
  | [] => true
  | a::t => t.all (separate e a) && different e t

def holes (e : Env) (o i : Nat) (xs : W) :=
  decide (xs.length=5) && different e (o::xs) &&
    xs.all (fun a => decide (e.2.2.2.count a=e.1) && slot e o i a)

def terminal (e : Env) (o i : Nat) (defect : SlotDefect) : Bool :=
  match defect with
  | .deficient a => slot e o i a && decide (e.2.2.2.count a < e.1)
  | .overflow xs => holes e o i xs

variable {e : Env} {r : Nat} {allow : Tag → Prop} {mark : Marking} {w : W}

theorem slot_ok (h : ModelsEnv e r allow mark w) (o i a : Nat) :
    slot e o i a=true ↔ Holds r allow mark w (.slot o i a) := by
  simp only [slot,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,h.word,Holds,occupies]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,_,s⟩; exact ⟨p.2,s⟩
  · rintro ⟨j,s⟩; exact ⟨(a,j),s.subset (by simp),s⟩

theorem different_ok (h : ModelsEnv e r allow mark w) (xs : W) :
    different e xs=true ↔ Holds r allow mark w (P455Witness.differentBlocks xs) := by
  induction xs with
  | nil => simp [different,P455Witness.differentBlocks,Holds]
  | cons a xs ih =>
    simp [different,P455Witness.differentBlocks,Holds,P455PortReflection.holds_all,List.all_eq_true,ih,separate_ok h]

theorem terminal_ok (h : ModelsEnv e r allow mark w) (o i d) :
    terminal e o i d=true ↔ Holds r allow mark w (P455Witness.terminalSlot r o i d) := by
  cases d with
  | deficient a => simp only [terminal,Bool.and_eq_true,slot_ok h,decide_eq_true_eq,h.word,h.lim,P455Witness.terminalSlot,Holds]
  | overflow xs =>
    simp [terminal,holes,Bool.and_eq_true,slot_ok h,decide_eq_true_eq,h.word,h.lim,different_ok h,List.all_eq_true,
      P455Witness.terminalSlot,P455PortReflection.holds_all,Holds,and_assoc]

variable {A : Type} [Primcodable A]

theorem slotRec {e : A → Env} {o i a : A → Nat} (he : Primrec e) (ho : Primrec o) (hi : Primrec i) (ha : Primrec a) :
    Primrec fun x => slot (e x) (o x) (i x) (a x) := by
  have fixed : Primrec fun x => decide (slotStart (i x)) := by
    have hit := memRec hi (Primrec.const [0,1,3,5,7,9,11])
    apply Primrec.of_eq hit
    intro x
    apply Bool.eq_iff_iff.mpr
    simp [slotStart]
  apply Primrec.and.comp fixed
  apply P455GraphPrim.anyB (eventsRec.comp (wordRec he))
  apply Primrec₂.mk
  let cons := @Primrec.list_cons Event _
  have o' := ho.comp (Primrec.fst (β := Event))
  have i' := hi.comp (Primrec.fst (β := Event))
  exact seesRec ((wordRec he).comp Primrec.fst) (cons.comp (o'.pair i') (cons.comp
    (Primrec.pair (ha.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (cons.comp (o'.pair (Primrec.succ.comp i')) (.const []))))

theorem differentRec {e : A → Env} {l : A → W} (he : Primrec e) (hl : Primrec l) :
    Primrec fun x => different (e x) (l x) := by
  let h (x : A) (p : Nat×W×Bool) := p.2.1.all (separate (e x) p.1) && p.2.2
  have hh : Primrec₂ h := by
    apply Primrec₂.mk
    apply Primrec.and.comp _ (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    apply P455FramePrim.allB (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    exact (separateRec ((he.comp Primrec.fst).comp Primrec.fst) ((Primrec.fst.comp Primrec.snd).comp Primrec.fst) Primrec.snd).to₂
  apply (Primrec.list_rec hl (.const true) hh).of_eq
  intro x
  induction l x with
  | nil => rfl
  | cons a xs ih => exact congrArg (fun b => h x (a,xs,b)) ih

theorem holesRec {e : A → Env} {o i : A → Nat} {xs : A → W} (he : Primrec e) (ho : Primrec o)
    (hi : Primrec i) (hl : Primrec xs) : Primrec fun x => holes (e x) (o x) (i x) (xs x) := by
  apply Primrec.and.comp (Primrec.and.comp (Primrec.eq.comp (Primrec.list_length.comp hl) (.const 5)).decide
    (differentRec he (Primrec.list_cons.comp ho hl)))
  apply P455FramePrim.allB hl
  exact (Primrec.and.comp (Primrec.eq.comp (P455CataloguePrim.count'.comp ((wordRec he).comp Primrec.fst) Primrec.snd)
    ((limRec he).comp Primrec.fst)).decide (slotRec (he.comp Primrec.fst) (ho.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd)).to₂

theorem terminalRec {e : A → Env} {o i : A → Nat} {d : A → SlotDefect}
    (he : Primrec e) (ho : Primrec o) (hi : Primrec i) (hd : Primrec d) :
    Primrec fun x => terminal (e x) (o x) (i x) (d x) := by
  let a (x : A) (z : Nat) := slot (e x) (o x) (i x) z && decide ((e x).2.2.2.count z < (e x).1)
  have ha : Primrec₂ a := Primrec.and.comp
    (slotRec (he.comp Primrec.fst) (ho.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd)
    (Primrec.nat_lt.comp (P455CataloguePrim.count'.comp ((wordRec he).comp Primrec.fst) Primrec.snd) ((limRec he).comp Primrec.fst)).decide
  let b (x : A) (xs : W) := holes (e x) (o x) (i x) xs
  have hb : Primrec₂ b := holesRec (he.comp Primrec.fst) (ho.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd
  apply (Primrec.sumCasesOn (defectCodeRec.comp hd) ha hb).of_eq
  intro x
  cases d x <;> rfl

end P455WriterSlots

end

/- Begin Problem455WriterSlotContact (from finite-semigroup-identity-bases). -/
section
namespace P455WriterSlots
open P455Witness (Tag Holds Marking ContactChoice)
open P455WriterQueryLeaves P455WriterProfiles Problem455.Slots

def portTest (e : Env) (a b : Nat) (p : Fin 5) (rev : Bool) :=
  let i := 3+2*p.val
  let x := if rev then b else a
  let y := if rev then a else b
  decide (a≠b ∧ e.2.2.2.count a=e.1 ∧ e.2.2.2.count b=e.1) && earlyDisjoint e [a] [b] &&
    order e [(x,i),(y,i),(x,i+1),(y,i+1)]

def contact (e : Env) (a b : Nat) : ContactChoice → Bool
  | .record t v => if v then record e b a t else record e a b t
  | .port p v => portTest e a b p v

theorem contact_ok {e : Env} {r : Nat} {allow : Tag → Prop} {mark : Marking} {w : W}
    (h : ModelsEnv e r allow mark w) (a b c) :
    contact e a b c=true ↔ Holds r allow mark w (P455Witness.contact r a b c) := by
  cases c with
  | record t v => cases v <;> simp [contact,P455Witness.contact,record_ok h]
  | port p v =>
    simp [contact,portTest,P455Witness.contact,Bool.and_eq_true,earlyDisjoint_ok h,order_ok h,
      h.lim,h.word,P455Witness.allQ,Holds,and_assoc]

variable {A : Type} [Primcodable A]

theorem portRec {e : A → Env} {a b : A → Nat} {p : A → Fin 5} {v : A → Bool}
    (he : Primrec e) (ha : Primrec a) (hb : Primrec b) (hp : Primrec p) (hv : Primrec v) :
    Primrec fun x => portTest (e x) (a x) (b x) (p x) (v x) := by
  have i := Primrec.nat_add.comp (.const 3) (Primrec.nat_mul.comp (.const 2) (Primrec.fin_val.comp hp))
  have cond := Primrec.eq.comp hv (.const true)
  have x := Primrec.ite cond hb ha
  have y := Primrec.ite cond ha hb
  let cons := @Primrec.list_cons Event _
  have pat := cons.comp (x.pair i) (cons.comp (y.pair i)
    (cons.comp (x.pair (Primrec.succ.comp i)) (cons.comp (y.pair (Primrec.succ.comp i)) (.const []))))
  exact Primrec.and.comp (Primrec.and.comp (PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp ha hb))
      (PrimrecPred.and (Primrec.eq.comp (P455CataloguePrim.count'.comp (wordRec he) ha) (limRec he))
        (Primrec.eq.comp (P455CataloguePrim.count'.comp (wordRec he) hb) (limRec he)))).decide
    (earlyDisjointRec he (Primrec.list_cons.comp ha (.const [])) (Primrec.list_cons.comp hb (.const [])))) (orderRec he pat)

theorem contactRec {e : A → Env} {a b : A → Nat} {c : A → ContactChoice}
    (he : Primrec e) (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => contact (e x) (a x) (b x) (c x) := by
  let f (x : A) (p : Tag × Bool) := if p.2 then record (e x) (b x) (a x) p.1 else record (e x) (a x) (b x) p.1
  have hf : Primrec₂ f := Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (.const true))
    (recordRec (he.comp Primrec.fst) (hb.comp Primrec.fst) (ha.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (recordRec (he.comp Primrec.fst) (ha.comp Primrec.fst) (hb.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  let g (x : A) (p : Fin 5 × Bool) := portTest (e x) (a x) (b x) p.1 p.2
  have hg : Primrec₂ g := portRec (he.comp Primrec.fst) (ha.comp Primrec.fst) (hb.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  apply (Primrec.sumCasesOn (contactCodeRec.comp hc) hf hg).of_eq
  intro x
  cases c x <;> rfl

end P455WriterSlots

end

/- Begin Problem455WriterEdgePorts (from finite-semigroup-identity-bases). -/
section

set_option maxHeartbeats 25000
namespace P455WriterEdge
open P455Witness P455PaddedTiles P455WriterQueryLeaves

abbrev roles (a : Node) := [a.owner,a.mate]
def order2 (e : Env) (a i b j : Nat) := order e [(a,i),(b,j)]
def nodeRecord (e : Env) (a : Node) := record e a.owner a.mate a.tag
def nodeMarked (e : Env) (a : Node) (bit : Bool) := marked e a.owner a.mate a.tag bit

def port (e : Env) (p : Nat) (a b : Node) :=
  let i := 3+2*p
  nodeRecord e a && (nodeRecord e b && (P455WriterQueryLeaves.earlyDisjoint e (roles a) (roles b) &&
    order e [(a.owner,i),(a.mate,i),(b.owner,i),(b.mate,i),(a.owner,i+1),(a.mate,i+1),(b.owner,i+1),(b.mate,i+1)]))

theorem port_ok (h : ModelsEnv e r allow mark w) (p a b) :
    port e p a b=true ↔ Holds r allow mark w (orientedPort p a b) := by
  simp only [port,nodeRecord,Bool.and_eq_true,record_ok h,earlyDisjoint_ok h,order_ok h]
  change (_ ∧ (_ ∧ (_ ∧ _))) ↔ (_ ∧ (_ ∧ (_ ∧ (_ ∧ True))))
  exact Iff.intro (fun ⟨a,b,c,d⟩ => ⟨a,b,c,d,trivial⟩) (fun ⟨a,b,c,d,_⟩=>⟨a,b,c,d⟩)

def rightB (e : Env) (n : Nat) (a b : Node) :=
  P455WriterTiles.horizontal n a.tag b.tag && (port e (if (system n).oddColumn a.tag then 1 else 0) a b &&
    order2 e a.owner (13+a.tag.length) b.owner (13+a.tag.length))
def downB (e : Env) (n : Nat) (a b : Node) :=
  P455WriterTiles.vertical n a.tag b.tag && port e (if (system n).oddRow a.tag then 3 else 2) a b

def neighborB (e : Env) (n : Nat) (a b : Node) : Dir → Bool
  | .right => rightB e n a b | .left => rightB e n b a | .down => downB e n a b | .up => downB e n b a

theorem right_ok (h : ModelsEnv e r allow mark w) (n a b) : rightB e n a b=true ↔ Holds r allow mark w (rightward (system n) a b) := by
  simp only [rightB,order2,Bool.and_eq_true,P455WriterTiles.horizontal_correct,port_ok h,order_ok h]
  exact Iff.intro (fun ⟨a,b,c⟩=>⟨a,b,c,trivial⟩) (fun ⟨a,b,c,_⟩=>⟨a,b,c⟩)
theorem down_ok (h : ModelsEnv e r allow mark w) (n a b) : downB e n a b=true ↔ Holds r allow mark w (downward (system n) a b) := by
  simp only [downB,Bool.and_eq_true,P455WriterTiles.vertical_correct,port_ok h]; rfl
theorem neighbor_ok (h : ModelsEnv e r allow mark w) (n a b d) : neighborB e n a b d=true ↔ Holds r allow mark w (neighbor (system n) a b d) := by
  cases d with
  | right => exact right_ok h n a b
  | left => exact right_ok h n b a
  | down => exact down_ok h n a b
  | up => exact down_ok h n b a

def role (b : Bool) (a : Node) := if b then a.mate else a.owner
def funcB (e : Env) (n : Nat) (f : FunctionalityCertificate) :=
  nodeMarked e f.anchor f.bit && (neighborB e n f.anchor f.b f.dir && (neighborB e n f.anchor f.c f.dir &&
    separate e (role f.distinguishMate f.b) (role f.distinguishMate f.c)))

theorem func_ok (h : ModelsEnv e r allow mark w) (n f) : funcB e n f=true ↔ Holds r allow mark w (f.query (system n)) := by
  simp only [funcB,nodeMarked,Bool.and_eq_true,marked_ok h,neighbor_ok h,separate_ok h]
  exact Iff.intro (fun ⟨a,b,c,d⟩=>⟨a,b,c,d,trivial⟩) (fun ⟨a,b,c,d,_⟩=>⟨a,b,c,d⟩)

def funcAccept (e : Env) (n a b : Nat) :=
  (P455Enum.functionalities e.2.2.2 e.2.1).any fun f => decide (f.anchor.owner=a ∧ f.anchor.mate=b) && funcB e n f

theorem funcAccept_ok (M : MachineTable n) (h : ModelsEnv e r (allowed M) mark w) (tags : e.2.1=P455Enum.tags M) (a b) :
    funcAccept e n a b=true ↔ ∃ f : FunctionalityCertificate, f.anchor.owner=a ∧ f.anchor.mate=b ∧ Holds r (allowed M) mark w (f.query (system n)) := by
  simp only [funcAccept,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,func_ok h,h.word,tags]
  constructor
  · rintro ⟨f,_,⟨ha,hb⟩,hf⟩; exact ⟨f,ha,hb,hf⟩
  · rintro ⟨f,ha,hb,hf⟩; exact ⟨f,P455Enum.func_mem M f hf,⟨ha,hb⟩,hf⟩

end P455WriterEdge

end

/- Begin Problem455WriterStructural (from finite-semigroup-identity-bases). -/
section
namespace P455WriterStructural
open P455WriterTiles P455WriterProfiles P455PaddedTiles P455StructuralProduct

def wordAt (r i : Nat) := (templates r)[i]?.getD []

def test (r : Nat) (ts : Tags) (w : W) :=
  P455EffectiveQMove.capB r w && compressedB r w &&
    ((widthB 4 w && overlapB r ts w) || (widthB 3 w && intrusionB r ts w))

theorem test_correct {r : Nat} (pos : 0<r) (M : MachineTable n) (w : W) :
    test r (P455Enum.tags M) w=true ↔ P455Closure.Cap r w ∧ P455SourceFamilies.Compressed r w ∧
      P455Structural.Structural w r (allowed M) := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,P455EffectiveQMove.cap_iff,compressed_correct pos,
    width_correct,overlap_correct,intrusion_correct,P455Structural.Structural,and_assoc]

def indexKey (i : Index r allow) := i.pos.val

theorem key_injective : Function.Injective (@indexKey r allow) := by
  rintro ⟨i,_,_,_⟩ ⟨j,_,_,_⟩ h
  change i.val=j.val at h
  cases Fin.ext h
  rfl

def indices (r : Nat) (ts : Tags) :=
  (List.range (templates r).length).filter fun i => test r ts (wordAt r i)

theorem getWord (r : Nat) (i : Fin (templates r).length) : wordAt r i.val=(templates r).get i := by
  simp [wordAt,i.isLt]

theorem attachIndices {n : Nat} (xs : List (Fin n)) :
    xs.attach.map (fun x => x.val.val) = xs.map Fin.val :=
  @List.attach_map_val (Fin n) Nat xs Fin.val

theorem indices_correct {r : Nat} (pos : 0<r) (M : MachineTable n) :
    (P455Enum.structural pos M).list.map indexKey = indices r (P455Enum.tags M) := by
  unfold indices
  rw [←p455MapFinRange,List.filter_map]
  unfold P455Enum.structural
  simp only [P455Enum.Cover.map,P455Enum.coverSub,P455Enum.selectSub,List.map_map,Function.comp_def,indexKey]
  rw [attachIndices]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,getWord,test_correct pos]

def structural (r : Nat) (ts : Tags) : List P455Packed.Spec :=
  (P455Table.distinct (indices r ts)).map fun i => (wordAt r i,none)

theorem structural_correct {r : Nat} (pos : 0<r) (M : MachineTable n) :
    structural r (P455Enum.tags M) =
      P455Packed.names (P455Encoded.useCover (P455Enum.structural pos M)) P455Packed.structSpec := by
  unfold structural
  rw [←indices_correct pos,←P455CataloguePrim.map_distinct indexKey key_injective,List.map_map]
  unfold P455Packed.names P455Encoded.useCover
  apply List.map_congr_left
  intro i _
  change (wordAt r i.pos.val,none) = _
  rw [getWord]
  rfl

variable {A : Type} [Primcodable A]

theorem templatesRec : Primrec templates :=
  P455GraphPrim.wordsUpTo.comp (.const (List.range 4)) (Primrec.nat_mul.comp (.const 4) Primrec.id)

theorem wordAtRec : Primrec₂ wordAt :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (templatesRec.comp Primrec.fst) Primrec.snd) (.const [])

theorem testRec {r : A → Nat} {ts : A → Tags} {w : A → W}
    (hr : Primrec r) (ht : Primrec ts) (hw : Primrec w) :
    Primrec fun a => test (r a) (ts a) (w a) :=
  Primrec.and.comp (Primrec.and.comp (P455FrameProof.capCheck hr hw) (compressedRec hr hw))
    (Primrec.or.comp (Primrec.and.comp (widthRec (.const 4) hw) (overlapRec hr ht hw))
                    (Primrec.and.comp (widthRec (.const 3) hw) (intrusionRec hr ht hw)))

theorem structuralRec {r : A → Nat} {ts : A → Tags} (hr : Primrec r) (ht : Primrec ts) :
    Primrec fun a => structural (r a) (ts a) := by
  have ids := Primrec.list_range.comp (Primrec.list_length.comp (templatesRec.comp hr))
  have w := wordAtRec.comp (hr.comp (Primrec.fst (β := Nat))) Primrec.snd
  have valid : Primrec₂ (fun a i => test (r a) (ts a) (wordAt (r a) i)) :=
    testRec (hr.comp Primrec.fst) (ht.comp Primrec.fst) w
  have idx := P455GraphPrim.filter ids valid
  exact Primrec.list_map (P455CataloguePrim.distinct'.comp idx) (Primrec.pair w (.const none)).to₂

end P455WriterStructural

end

/- Begin Problem455FoldRun (from finite-semigroup-identity-bases). -/
section

namespace P455FoldRun
open Turing P455MachineLocal P455MachineTable P455MachineCleanup P455EffectiveMachine
open P455WriterSweep P455FoldWorld P455FoldMachine

def Marked (flag : Γ → Bool) (w : World Γ Q) := ∀ p, flag (w.store p)=true ↔ p=0

theorem survives (flag : Γ→Bool) (M : Table Γ Q) (w : World Γ Q)
    (guard : ∀ q a z b, M q a=some (z,.write b) → flag b=flag a)
    {z i} (step : M w.state (w.store (pos w))=some (z,i)) (h : Marked flag w) :
    Marked flag (act w z i) := by
  cases i with
  | move d => exact h
  | write b =>
    intro p
    change flag (Function.update w.store (pos w) b p)=true ↔ p=0
    by_cases eq : p=pos w
    · subst p; simpa [guard _ _ _ _ step] using h (pos w)
    · simpa [Function.update_of_ne eq] using h p

variable [Inhabited Γ] [Inhabited Q]
variable (aCode : Sym Γ ≃ Fin g) (sCode : Ctrl Γ Q ≃ Fin r)

theorem lift_reaches (M : TM0.Machine Γ Q) (header : Γ×Γ) (flag : Γ→Bool)
    (guard : ∀ q a z b, M q a=some (z,.write b) → flag b=flag a)
    {u v : TM0.Cfg Γ Q} (path : StateTransition.Reaches (TM0.step M) u v)
    (w₀ : World Γ Q) (d₀ : Describes w₀ u) (m₀ : Marked flag w₀) :
    ∃ w, Describes w v ∧ Marked flag w ∧
      reach (machine aCode sCode M default header)
        (physical aCode sCode w₀) (physical aCode sCode w) := by
  induction path with
  | refl => exact ⟨_,d₀,m₀,0,rfl⟩
  | @tail a b _ step ih =>
    obtain ⟨w,d,m,h⟩ := ih
    obtain ⟨q,T⟩ := a
    rcases Option.map_eq_some_iff.mp step with ⟨⟨z,i⟩,e,rfl⟩
    change M q T.head=some (z,i) at e
    have scan : T.head=w.store (pos w) := by simpa using d.2 0
    have exec : M w.state (w.store (pos w))=some (z,i) := by rw [d.1,←scan]; exact e
    exact ⟨_,act_describes d z i,survives flag M w guard exec m,
      P455WriterSweep.trans h (single (act_step aCode sCode M default header w z i exec))⟩

end P455FoldRun

end

/- Begin Problem455FoldInput (from finite-semigroup-identity-bases). -/
section

namespace P455FoldInput
open Turing P455MachineLocal P455MachineTable P455MachineCleanup P455EffectiveMachine
open P455FoldWorld P455FoldMachine

structure Wire (Γ : Type) [Inhabited Γ] where
  first : Γ
  second : Γ
  letter : Bool→Γ
  ink : ∀ b, letter b≠default
  distinct : letter false≠letter true
  flag : Γ→Bool
  flags : flag first=true ∧ flag second=false ∧ flag default=false ∧ ∀ b, flag (letter b)=false

variable [Inhabited Γ]

def stream (C : Wire Γ) (x : List Bool) := C.first::C.second::x.map C.letter
def layout (C : Wire Γ) (x : List Bool) : Int→Γ
  | .negSucc _ => default
  | .ofNat 0 => C.first
  | .ofNat 1 => C.second
  | .ofNat (i+2) => (x[i]?).elim default C.letter

theorem nth_stream (C : Wire Γ) (x : List Bool) (i : Int) :
    (Tape.mk₁ (stream C x)).nth i=layout C x i := by
  cases i with
  | negSucc n =>
    change (ListBlank.mk ([] : List Γ)).nth n=default
    simp [ListBlank.nth_mk]
  | ofNat n =>
    change (Tape.mk' _ (ListBlank.mk (stream C x))).nth (n : Int)=_
    rw [Tape.mk'_nth_nat,ListBlank.nth_mk,List.getI_eq_getElem?_getD]
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [stream,List.getElem?_cons_succ,List.getElem?_map,layout]
        cases x[n]? <;> rfl

theorem marked (C : Wire Γ) (x : List Bool) (p : Int) :
    C.flag (layout C x p)=true ↔ p=0 := by
  obtain ⟨one,two,b,all⟩ := C.flags
  cases p with
  | negSucc n => simp [layout,b]
  | ofNat n =>
    cases n with
    | zero => simp [layout,one]
    | succ n =>
      cases n with
      | zero => simp [layout,two]
      | succ n => cases e : x[n]? <;> simp [layout,e,b,all] <;> omega

def initWorld [Inhabited Q] (C : Wire Γ) (x : List Bool) : World Γ Q :=
  ⟨layout C x,false,0,default⟩

theorem describes_init [Inhabited Q] (C : Wire Γ) (x : List Bool) :
    Describes (initWorld (Q:=Q) C x) (TM0.init (stream C x)) := by
  refine ⟨rfl,fun i => ?_⟩
  simpa [TM0.init,initWorld,pos,coord] using nth_stream C x i

variable [Inhabited Q]
variable (aCode : Sym Γ ≃ Fin g) (sCode : Ctrl Γ Q ≃ Fin r)

def inputAlpha (M : Table Γ Q) (C : Wire Γ) :
    Alphabet (machine aCode sCode M default (C.first,C.second)) where
  bit b := aCode (some (default,C.letter b))
  away b eq := by
    have hh : (some (default,C.letter b) : Sym Γ) = none := aCode.injective eq
    cases hh
  ink b eq := C.ink b (congrArg Prod.snd (Option.some.inj (aCode.injective eq)))
  distinct eq := C.distinct (congrArg Prod.snd (Option.some.inj (aCode.injective eq)))

theorem cell_layout (M : Table Γ Q) (C : Wire Γ) (x : List Bool) :
    (fun j => aCode (cell (layout C x) j))=
      inputTape _ (inputAlpha aCode sCode M C) x := by
  funext j; cases j with
  | zero => rfl
  | succ j =>
    change aCode (some (packed (layout C x) (j+1)))=(x[j]?).elim (aCode (some (default,default)))
        (fun b => aCode (some (default,C.letter b)))
    have left : coord false (j+1)=Int.negSucc j := by simp [coord]; omega
    have right : coord true (j+1)=Int.ofNat (j+2) := by simp [coord]; omega
    simp only [packed,left,right,layout]
    cases x[j]? <;> rfl

theorem initial (M : Table Γ Q) (C : Wire Γ) (x : List Bool) :
    physical aCode sCode (initWorld (Q:=Q) C x)=
      inputConfig _ (inputAlpha aCode sCode M C) x := by
  change (⟨_,0,sCode (default,false,packed (layout C x) 0)⟩ : Config g r)=
    ⟨_,0,sCode (default,false,(C.first,C.second))⟩
  dsimp only [initWorld]
  rw [cell_layout aCode sCode M C x]
  rfl

end P455FoldInput

end

/- Begin Problem455WriterSlots (from finite-semigroup-identity-bases). -/
section
namespace P455WriterSlots
open P455Witness (Tag Holds Marking ContactChoice SlotCertificate)
open P455WriterQueryLeaves P455WriterProfiles P455WriterEdge

abbrev Step := Nat × ContactChoice
def visit (e : Env) (s : Nat×Bool) (b : Step) := (b.1, s.2 && contact e s.1 b.1 b.2)
def walk (e : Env) (s : Nat×Bool) (bs : List Step) := bs.foldl (visit e) s

def sat (e : Env) (s : SlotCertificate) :=
  let start := if s.startAtMate then s.anchor.mate else s.anchor.owner
  let last := walk e (start,true) s.steps
  marked e s.anchor.owner s.anchor.mate s.anchor.tag s.bit && decide (s.steps.length≤6) &&
    last.2 && terminal e last.1 s.terminalIndex s.defect

variable {e : Env} {r : Nat} {allow : Tag → Prop} {mark : Marking} {w : W}

theorem walk_ok (h : ModelsEnv e r allow mark w) (s : Nat × Bool) (bs : List Step) (i d) :
    ((walk e s bs).2=true ∧ terminal e (walk e s bs).1 i d=true) ↔
      s.2=true ∧ Holds r allow mark w (P455Witness.route r s.1 bs (fun a => P455Witness.terminalSlot r a i d)) := by
  induction bs generalizing s with
  | nil => simp only [walk,List.foldl_nil,P455Witness.route,terminal_ok h]
  | cons b bs ih =>
    change (_ ∧ _) ↔ s.2=true ∧ Holds r allow mark w (.both _ _)
    rw [show walk e s (b::bs) = walk e (visit e s b) bs by rfl,ih]
    simp only [visit,Holds,Bool.and_eq_true,contact_ok h,and_assoc]

theorem sat_ok (h : ModelsEnv e r allow mark w) (s : SlotCertificate) :
    sat e s=true ↔ Holds r allow mark w (s.query r) := by
  simp only [sat,Bool.and_eq_true,and_assoc,walk_ok h,true_and,marked_ok h,decide_eq_true_eq,
    P455Witness.SlotCertificate.query,P455Witness.allQ,Holds,P455Witness.markedNode,and_true]

variable {A : Type} [Primcodable A]

theorem walkRec {e : A → Env} {s : A → Nat×Bool} {bs : A → List Step}
    (he : Primrec e) (hs : Primrec s) (hb : Primrec bs) : Primrec fun a => walk (e a) (s a) (bs a) := by
  let step (a : A) (p : (Nat×Bool)×Step) := visit (e a) p.1 p.2
  apply Primrec.list_foldl (h:=step) hb hs
  apply Primrec₂.mk
  have p := Primrec.snd (α := A) (β := (Nat×Bool) × Step)
  have i := Primrec.fst.comp (Primrec.fst.comp p)
  have yes := Primrec.snd.comp (Primrec.fst.comp p)
  have j := Primrec.fst.comp (Primrec.snd.comp p)
  have c := Primrec.snd.comp (Primrec.snd.comp p)
  exact j.pair (Primrec.and.comp yes (contactRec (he.comp Primrec.fst) i j c))

theorem satRec {e : A → Env} {s : A → SlotCertificate} (he : Primrec e) (hs : Primrec s) :
    Primrec fun a => sat (e a) (s a) := by
  have z := slotCodeRec.comp hs
  have node := Primrec.fst.comp z
  have a := ownerRec.comp node
  have b := mateRec.comp node
  have tag := tagRec.comp node
  have tail1 := Primrec.snd.comp z
  have bit := Primrec.fst.comp tail1
  have tail2 := Primrec.snd.comp tail1
  have atMate := Primrec.fst.comp tail2
  have tail3 := Primrec.snd.comp tail2
  have steps := Primrec.fst.comp tail3
  have tail4 := Primrec.snd.comp tail3
  have i := Primrec.fst.comp tail4
  have d := Primrec.snd.comp tail4
  have start := Primrec.ite (Primrec.eq.comp atMate (.const true)) b a
  have last := walkRec he (start.pair (.const true)) steps
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (markedRec he a b tag bit)
    (Primrec.nat_le.comp (Primrec.list_length.comp steps) (.const 6)).decide) (Primrec.snd.comp last))
    (terminalRec he (Primrec.fst.comp last) i d)

def slotAccept (e : Env) (a b : Nat) :=
  (P455Enum.slots e.2.2.2 e.2.1).any fun s =>
    decide (s.anchor.owner=a ∧ s.anchor.mate=b) && sat e s

theorem slotAcceptRec {e : A → Env} {a b : A → Nat} (he : Primrec e) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => slotAccept (e x) (a x) (b x) := by
  apply P455GraphPrim.anyB (slotsRec (wordRec he) (tagsRec he))
  apply Primrec₂.mk
  have s := Primrec.snd (α := A) (β := SlotCertificate)
  have node := Primrec.fst.comp (slotCodeRec.comp s)
  exact Primrec.and.comp (PrimrecPred.and (Primrec.eq.comp (ownerRec.comp node) (ha.comp Primrec.fst))
    (Primrec.eq.comp (mateRec.comp node) (hb.comp Primrec.fst))).decide (satRec (he.comp Primrec.fst) s)

theorem slotAccept_ok (M : P455PaddedTiles.MachineTable n) {e : Env} {r : Nat} {mark : Marking} {w : W}
    (h : ModelsEnv e r (P455PaddedTiles.allowed M) mark w) (ht : e.2.1=P455Enum.tags M) (a b) :
    slotAccept e a b=true ↔ ∃ s : SlotCertificate, s.anchor.owner=a ∧ s.anchor.mate=b ∧
      Holds r (P455PaddedTiles.allowed M) mark w (s.query r) := by
  simp only [slotAccept,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,sat_ok h,h.word,ht]
  constructor
  · rintro ⟨s,_,⟨ha,hb⟩,ok⟩; exact ⟨s,ha,hb,ok⟩
  · rintro ⟨s,ha,hb,ok⟩; exact ⟨s,P455Enum.slot_mem M s ok,⟨ha,hb⟩,ok⟩

end P455WriterSlots

end

/- Begin Problem455WriterEdgeTests (from finite-semigroup-identity-bases). -/
section

set_option maxHeartbeats 30000
namespace P455WriterEdge
open P455Witness P455PaddedTiles P455WriterQueryLeaves

def whenB (b p : Bool) := if b then p else true

theorem when_ok {e : Env} {v : Bool} {z : Query} (b : Bool) (h : v=true ↔ Holds e.1 allow mark w z) :
    whenB b v=true ↔ Holds e.1 allow mark w (flagQ b z) := by cases b <;> simp [whenB,flagQ,Holds,h]

def localB (env : Env) (n : Nat) (e : EdgeCertificate) :=
  let a := e.a
  let ts := system n
  whenB (!ts.right a.tag) (rightB env n a e.right) &&
    (whenB (!ts.left a.tag) (rightB env n e.left a) &&
    (whenB (!ts.bottom a.tag) (downB env n a e.down) &&
    (whenB (!ts.top a.tag) (downB env n e.up a) &&
     whenB (!ts.right a.tag && !ts.bottom a.tag) (downB env n e.right e.diagonal && rightB env n e.down e.diagonal))))

theorem local_ok (h : ModelsEnv env r allow mark w) (n) (e : EdgeCertificate) :
    localB env n e=true ↔ Holds r allow mark w (localCert (system n) e) := by
  have flag {v : Bool} {z : Query} (b : Bool) (hv : v=true ↔ Holds r allow mark w z) :
      whenB b v=true ↔ Holds r allow mark w (flagQ b z) := by cases b <;> simp [whenB,flagQ,Holds,hv]
  have diag : (downB env n e.right e.diagonal && rightB env n e.down e.diagonal)=true ↔
      Holds r allow mark w (.both (downward (system n) e.right e.diagonal) (rightward (system n) e.down e.diagonal)) := by
    simp only [Bool.and_eq_true,down_ok h,right_ok h]; rfl
  simp only [localB,Bool.and_eq_true,flag _ (right_ok h ..),flag _ (down_ok h ..),flag _ diag]
  simp only [localCert,allQ,Holds,and_true]

def chosenB (env : Env) (n : Nat) (e : EdgeCertificate) :=
  let a := e.a; let b := e.b; let ts := system n
  if endOfRow ts a && ts.bottom a.tag then
    (ts.top b.tag && ts.left b.tag && !ts.oddRow b.tag && !ts.oddColumn b.tag) &&
    ((port env 4 a b || port env 4 b a) && order2 env b.owner 0 a.owner 0)
  else
    let next := if endOfRow ts a then e.down else if ts.oddRow a.tag then e.left else e.right
    decide (next=b) && order2 env a.owner 0 b.owner 0

theorem chosen_ok (h : ModelsEnv env r allow mark w) (n) (e : EdgeCertificate) :
    chosenB env n e=true ↔ Holds r allow mark w (chosenSuccessor (system n) e) := by
  dsimp only [chosenB,chosenSuccessor]
  split <;> simp only [allQ,Holds,Bool.and_eq_true,Bool.or_eq_true,port_ok h,order2,order_ok h,
    earlier,decide_eq_true_eq,and_true]

def queryB (env : Env) (n : Nat) (e : EdgeCertificate) :=
  nodeMarked env e.a true && (nodeMarked env e.b false && (localB env n e && chosenB env n e))

theorem query_ok (h : ModelsEnv env r allow mark w) (n) (e : EdgeCertificate) :
    queryB env n e=true ↔ Holds r allow mark w (e.query (system n)) := by
  simp only [queryB,Bool.and_eq_true,nodeMarked,marked_ok h,local_ok h,chosen_ok h]
  simp only [EdgeCertificate.query,allQ,Holds,markedNode,and_true]

def sameNames (xs ys : List Nat) := xs.all (fun x => decide (x∈ys)) && ys.all (fun y => decide (y∈xs))
theorem same_ok (xs ys : List Nat) : sameNames xs ys=true ↔ ∀ x, x∈xs ↔ x∈ys := by
  simp only [sameNames,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨f,g⟩ x => ⟨f x,g x⟩, fun h => ⟨fun x => (h x).1,fun y => (h y).2⟩⟩

def env (r : Nat) (ts : List (List Bool)) (w : List Nat) (k : Quad) : Env := (r,ts,[(k.1,k.2.1),(k.2.2.1,k.2.2.2)],w)
def tests (r n : Nat) (ts : List (List Bool)) (w : List Nat) (k : Quad) :=
  P455EffectiveQMove.capB r w && (P455Enum.certificates w ts).any fun e =>
    decide (e.a.owner=k.1 ∧ e.a.mate=k.2.1 ∧ e.b.owner=k.2.2.1 ∧ e.b.mate=k.2.2.2) &&
    (sameNames w (P455EdgeProjection.names (system n) e) && queryB (env r ts w k) n e)

theorem tests_ok (M : MachineTable n) (hr : 0<r) (w k) :
    tests r n (P455Enum.tags M) w k=true ↔ ValidKey M r w k := by
  have h : ModelsEnv (env r (P455Enum.tags M) w k) r (allowed M)
      (P455EdgeProduct.marks k.1 k.2.1 k.2.2.1 k.2.2.2) w :=
    ⟨rfl,fun _ => P455Enum.mem_tags,fun _ _ => by rcases k with ⟨a,b,c,d⟩; simp [env,P455EdgeProduct.marks],rfl,hr⟩
  simp only [tests,Bool.and_eq_true,P455EffectiveQMove.cap_iff,List.any_eq_true,decide_eq_true_eq,
    same_ok,query_ok h,ValidKey]
  constructor
  · rintro ⟨cap,e,_,⟨a,b,c,d⟩,ns,hq⟩; exact ⟨cap,e,a,b,c,d,ns,hq⟩
  · rintro ⟨cap,e,a,b,c,d,ns,hq⟩
    obtain ⟨z,za,zb,ne,zq,hz⟩ := P455CatalogueBounds.bounded_edge cap (P455Enum.tags M)
      (fun _ ht => P455Enum.mem_tags.mpr ht) e hq
    exact ⟨cap,z,P455Enum.bounded_mem z hz,⟨za ▸ a,za ▸ b,zb ▸ c,zb ▸ d⟩,ne ▸ ns,zq⟩

def edges (r n : Nat) (ts : List (List Bool)) := family r (tests r n ts)

theorem edges_correct (M : MachineTable n) (hr : 0<r) : edges r n (P455Enum.tags M)=
    P455Packed.names (P455Encoded.useCover (P455Enum.edge hr M)) P455Packed.twoSpec :=
  family_correct M hr _ (tests_ok M hr)

end P455WriterEdge

end

/- Begin Problem455WriterEdgePortsRec (from finite-semigroup-identity-bases). -/
section

set_option maxHeartbeats 30000
namespace P455WriterEdge
open P455Witness P455PaddedTiles P455WriterQueryLeaves
variable {A : Type} [Primcodable A]

theorem rolesRec : Primrec roles :=
  Primrec.list_cons.comp ownerRec (Primrec.list_cons.comp mateRec (.const []))

theorem order2Rec {e : A→Env} {a i b j : A→Nat} (he : Primrec e) (ha : Primrec a) (hi : Primrec i)
    (hb : Primrec b) (hj : Primrec j) : Primrec fun x => order2 (e x) (a x) (i x) (b x) (j x) :=
  orderRec he (Primrec.list_cons.comp (ha.pair hi) (Primrec.list_cons.comp (hb.pair hj) (.const [])))

theorem nodeRecordRec {e : A→Env} {a : A→Node} (he : Primrec e) (ha : Primrec a) :
    Primrec fun x => nodeRecord (e x) (a x) := recordRec he (ownerRec.comp ha) (mateRec.comp ha) (tagRec.comp ha)
theorem nodeMarkedRec {e : A→Env} {a : A→Node} {v : A→Bool} (he : Primrec e) (ha : Primrec a) (hv : Primrec v) :
    Primrec fun x => nodeMarked (e x) (a x) (v x) := markedRec he (ownerRec.comp ha) (mateRec.comp ha) (tagRec.comp ha) hv

theorem portRec {e : A→Env} {p : A→Nat} {a b : A→Node} (he : Primrec e) (hp : Primrec p) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => port (e x) (p x) (a x) (b x) := by
  have i := Primrec.nat_add.comp (.const 3) (Primrec.nat_mul.comp (.const 2) hp)
  have j := Primrec.nat_add.comp i (.const 1)
  have u := ownerRec.comp ha; have v := mateRec.comp ha; have y := ownerRec.comp hb; have z := mateRec.comp hb
  let cons := @Primrec.list_cons (Nat × Nat) _
  have upper := cons.comp (u.pair j) (cons.comp (v.pair j) (cons.comp (y.pair j) (cons.comp (z.pair j) (.const []))))
  have pat := cons.comp (u.pair i) (cons.comp (v.pair i) (cons.comp (y.pair i) (cons.comp (z.pair i) upper)))
  exact Primrec.and.comp (nodeRecordRec he ha) (Primrec.and.comp (nodeRecordRec he hb) (Primrec.and.comp
    (earlyDisjointRec he (rolesRec.comp ha) (rolesRec.comp hb)) (orderRec he pat)))

theorem flagRec (i : Nat) {a : A→Node} (ha : Primrec a) : Primrec fun x => (a x).tag[i]?.getD false :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (tagRec.comp ha) (.const i)) (.const false)

theorem rightRec {e : A→Env} {n : A→Nat} {a b : A→Node} (he : Primrec e) (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => rightB (e x) (n x) (a x) (b x) := by
  have t := tagRec.comp ha
  have i := Primrec.nat_add.comp (.const 13) (Primrec.list_length.comp t)
  exact Primrec.and.comp (P455WriterTiles.horizontalRec hn t (tagRec.comp hb)) (Primrec.and.comp
    (portRec he (Primrec.ite (Primrec.eq.comp (flagRec 5 ha) (.const true)) (.const 1) (.const 0)) ha hb)
    (order2Rec he (ownerRec.comp ha) i (ownerRec.comp hb) i))

theorem downRec {e : A→Env} {n : A→Nat} {a b : A→Node} (he : Primrec e) (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => downB (e x) (n x) (a x) (b x) := Primrec.and.comp
    (P455WriterTiles.verticalRec hn (tagRec.comp ha) (tagRec.comp hb))
    (portRec he (Primrec.ite (Primrec.eq.comp (flagRec 4 ha) (.const true)) (.const 3) (.const 2)) ha hb)

def selectDir (d : Dir) (rt lt dn up : Bool) :=
  bif (dirCode d).1 then (bif (dirCode d).2 then up else dn) else (bif (dirCode d).2 then lt else rt)

theorem chosenDir (e : Env) (n : Nat) (a b : Node) (d : Dir) :
    selectDir d (rightB e n a b) (rightB e n b a) (downB e n a b) (downB e n b a)=neighborB e n a b d := by
  cases d <;> simp only [selectDir,dirCode,Equiv.coe_fn_mk,cond_true,cond_false,neighborB]

theorem neighborRec {e : A→Env} {n : A→Nat} {a b : A→Node} {d : A→Dir}
    (he : Primrec e) (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) (hd : Primrec d) :
    Primrec fun x => neighborB (e x) (n x) (a x) (b x) (d x) := by
  have pair := dirCodeRec.comp hd
  have test : Primrec (fun x => selectDir (d x) (rightB (e x) (n x) (a x) (b x)) (rightB (e x) (n x) (b x) (a x))
       (downB (e x) (n x) (a x) (b x)) (downB (e x) (n x) (b x) (a x))) :=
    Primrec.cond (Primrec.fst.comp pair)
      (Primrec.cond (Primrec.snd.comp pair) (downRec he hn hb ha) (downRec he hn ha hb))
      (Primrec.cond (Primrec.snd.comp pair) (rightRec he hn hb ha) (rightRec he hn ha hb))
  exact test.of_eq (fun x => chosenDir (e x) (n x) (a x) (b x) (d x))

theorem roleRec {b : A→Bool} {a : A→Node} (hb : Primrec b) (ha : Primrec a) :
    Primrec fun x => role (b x) (a x) := Primrec.ite (Primrec.eq.comp hb (.const true)) (mateRec.comp ha) (ownerRec.comp ha)

theorem funcRec {e : A→Env} {n : A→Nat} {f : A→FunctionalityCertificate} (he : Primrec e) (hn : Primrec n) (hf : Primrec f) :
    Primrec fun x => funcB (e x) (n x) (f x) := by
  have a := funcAnchorRec.comp hf; have b := funcBRec.comp hf; have c := funcCRec.comp hf
  have d := funcDirRec.comp hf; have v := funcDistinguishMateRec.comp hf
  exact Primrec.and.comp (nodeMarkedRec he a (funcBitRec.comp hf)) (Primrec.and.comp (neighborRec he hn a b d)
    (Primrec.and.comp (neighborRec he hn a c d) (separateRec he (roleRec v b) (roleRec v c))))

theorem funcAcceptRec {e : A→Env} {n a b : A→Nat} (he : Primrec e) (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => funcAccept (e x) (n x) (a x) (b x) := by
  have F := Primrec.snd (α:=A) (β:=FunctionalityCertificate)
  have anc := funcAnchorRec.comp F
  exact P455GraphPrim.anyB (functionalitiesRec (wordRec he) (tagsRec he)) (Primrec.and.comp
    ((Primrec.eq.comp (ownerRec.comp anc) (ha.comp Primrec.fst)).and (Primrec.eq.comp (mateRec.comp anc) (hb.comp Primrec.fst))).decide
    (funcRec (he.comp Primrec.fst) (hn.comp Primrec.fst) F)).to₂

end P455WriterEdge

end

/- Begin Problem455FoldDelivery (from finite-semigroup-identity-bases). -/
section

namespace P455FoldDelivery
open Turing P455MachineLocal P455MachineTable P455MachineCleanup P455EffectiveMachine P455EffectiveChain
open P455FoldWorld P455FoldMachine P455FoldRun P455FoldInput

/-- A finite supported bilateral writer whose bottom flag is preserved becomes
    an ordinary finite one-sided writer with the exact physical bit-list convention. -/
theorem exact_delivery {Γ Q : Type} [Inhabited Γ] [Inhabited Q] [Fintype Γ] [Fintype Q]
    (M : TM0.Machine Γ Q) (C : Wire Γ)
    (guard : ∀ q a z b, M q a=some (z,.write b) → C.flag b=C.flag a)
    (f : List Bool → List Bool) (run : ∀ x, ∃ q, (⟨q,Tape.mk₁ (stream C (f x))⟩ : TM0.Cfg Γ Q) ∈
      StateTransition.eval (TM0.step M) (TM0.init (stream C x))) :
    ∃ (g r : Nat) (W : Ordinary g r) (A : Alphabet W), ∀ x, Delivers W A x W A (f x) := by
  classical
  let ac := Fintype.equivFin (Sym Γ)
  let sc := Fintype.equivFin (Ctrl Γ Q)
  let W := machine ac sc M default (C.first,C.second)
  let A := inputAlpha ac sc M C
  refine ⟨_,_,W,A,?_⟩
  intro x
  obtain ⟨q,last⟩ := run x
  obtain ⟨steps,halt⟩ := StateTransition.mem_eval.mp last
  obtain ⟨w,descr,mark,t,arrive⟩ := lift_reaches ac sc M (C.first,C.second) C.flag guard steps
    (initWorld C x) (describes_init C x) (marked C x)
  rw [initial ac sc M C] at arrive
  have eq (i : Int) : layout C (f x) i=w.store (pos w+i) :=
    (nth_stream C (f x) i).symm.trans (descr.2 i)
  have head : pos w=0 := by
    apply (mark (pos w)).mp
    have he : C.first=w.store (pos w) := by simpa [layout] using eq 0
    rw [←he]; exact C.flags.1
  have rad : w.radius=0 := by
    unfold pos at head
    cases e : w.side <;> simp [e,coord] at head <;> omega
  have storeEq : w.store=layout C (f x) := by
    funext i; simpa [head] using (eq i).symm
  have hM : M q (Tape.mk₁ (stream C (f x))).head=none := by
    change (M q _).map _=none at halt
    exact Option.map_eq_none_iff.mp halt
  have scan := descr.2 0
  simp only [Tape.nth_zero,Int.add_zero] at scan
  have ended : M w.state (w.store (pos w))=none := by rw [descr.1,←scan]; exact hM
  refine ⟨t,?_⟩
  change follow W (inputConfig W A x) t=physical ac sc w at arrive
  dsimp only
  rw [arrive]
  refine ⟨?_,rad,?_⟩
  · change instruction (machine ac sc M default (C.first,C.second)) (physical ac sc w)=none
    rw [translated,ended]; rfl
  · change (fun j => ac (cell w.store j))=inputTape _ _ _
    rw [storeEq]; exact cell_layout ac sc M C (f x)

end P455FoldDelivery

end

/- Begin Problem455WriterGuardSpec (from finite-semigroup-identity-bases). -/
section
namespace P455WriterGuard
open P455WriterTiles (choices choicesRec)
open P455WriterQueryLeaves (Env ModelsEnv)
open P455PaddedTiles P455GuardProduct
open P455Witness (Tag Holds)
abbrev Key := Bool × Nat × Nat × Nat

def environment (r : Nat) (ts : List Tag) (w : List Nat) (a b : Nat) : Env := (r,ts,[(a,b)],w)
def checker (r n : Nat) (ts : List Tag) (w : List Nat) (k : Bool) (a b : Nat) :=
  let e := environment r ts w a b
  P455EffectiveQMove.capB r w && (if k then P455WriterEdge.funcAccept e n a b else P455WriterSlots.slotAccept e a b)

def ValidKey (r : Nat) (M : MachineTable n) (w : List Nat) (k : Bool) (a b : Nat) :=
  P455Closure.Cap r w ∧ ∃ g : Guard, g.isFunc=k ∧ g.anchor.owner=a ∧ g.anchor.mate=b ∧
    Holds r (allowed M) (P455SlotProduct.pairMark a b) w (g.query r (system n))

theorem checker_ok {r : Nat} (hr : 0<r) (M : MachineTable n) (w k a b) :
    checker r n (P455Enum.tags M) w k a b=true ↔ ValidKey r M w k a b := by
  let e := environment r (P455Enum.tags M) w a b
  have h : ModelsEnv e r (allowed M) (P455SlotProduct.pairMark a b) w :=
    ⟨rfl,fun _ => P455Enum.mem_tags,fun _ _ => by simp [e,environment,P455SlotProduct.pairMark],rfl,hr⟩
  unfold checker ValidKey
  simp only [Bool.and_eq_true,P455EffectiveQMove.cap_iff]
  apply and_congr_right
  intro _
  cases k with
  | false =>
    change P455WriterSlots.slotAccept e a b=true ↔ _
    rw [P455WriterSlots.slotAccept_ok M h rfl]
    constructor
    · rintro ⟨s,ha,hb,ok⟩; exact ⟨.slot s,rfl,ha,hb,ok⟩
    · rintro ⟨s|f,k,ha,hb,ok⟩; exact ⟨s,ha,hb,ok⟩; cases k
  | true =>
    change P455WriterEdge.funcAccept e n a b=true ↔ _
    rw [P455WriterEdge.funcAccept_ok M h rfl]
    constructor
    · rintro ⟨f,ha,hb,ok⟩; exact ⟨.func f,rfl,ha,hb,ok⟩
    · rintro ⟨s|f,k,ha,hb,ok⟩; cases k; exact ⟨f,ha,hb,ok⟩

def wordAt (r : Nat) (kind : Bool) (i : Nat) := (words r kind)[i]?.getD []
def base (r : Nat) (k : Bool) := choices (List.range (words r k).length)
  (choices (List.range (width k)) (List.range (width k)))
def keys (r : Nat) : List Key := [false,true].flatMap fun k => (base r k).map (Prod.mk k)
def filtered (r n : Nat) (ts : List Tag) :=
  (keys r).filter fun k => checker r n ts (wordAt r k.1 k.2.1) k.1 k.2.2.1 k.2.2.2
def spec (r : Nat) (k : Key) : P455Packed.Spec := (wordAt r k.1 k.2.1,some [(k.2.2.1,k.2.2.2)])
def family (r n : Nat) (ts : List Tag) := (P455Table.distinct (filtered r n ts)).map (spec r)

def key (i : Index r allow ts) : Key := (i.kind,i.pos.val,i.a.val,i.b.val)

theorem key_inj : Function.Injective (@key r allow ts) := by
  rintro ⟨k,i,a,b,_,_⟩ ⟨k',i',a',b',_,_⟩ h
  change (k,i.val,a.val,b.val)=(k',i'.val,a'.val,b'.val) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,hi,ha,hb⟩ := h
  cases Fin.ext hi; cases Fin.ext ha; cases Fin.ext hb; rfl

def vals (x : P455Enum.GuardKey r) : Key := (x.1,x.2.1.val,x.2.2.1.val,x.2.2.2.val)
theorem attachKeys (xs : List (P455Enum.GuardKey r)) :
    xs.attach.map (fun x => vals x.val) = xs.map vals := List.attach_map_val ..

theorem wordAt_get (r : Nat) (k : Bool) (i : Fin (words r k).length) :
    wordAt r k i.val=(words r k).get i := by simp [wordAt,i.isLt]

def coreKeys (r : Nat) : List (P455Enum.GuardKey r) :=
  (P455Enum.sigmaCover P455Enum.bools _ (fun k =>
    P455Enum.pairCover (P455Enum.fins (words r k).length) (P455Enum.pairCover (P455Enum.fins (width k)) (P455Enum.fins (width k))))).list

theorem key_order (r : Nat) : (coreKeys r).map vals = keys r := by
  have one (k : Bool) : ((P455Enum.pairCover (P455Enum.fins (words r k).length)
      (P455Enum.pairCover (P455Enum.fins (width k)) (P455Enum.fins (width k)))).list.map
        (fun p => @vals r ⟨k,p⟩)) = (base r k).map (Prod.mk k) := by
    unfold base vals
    rw [←p455MapFinRange,←p455MapFinRange (n:=width k)]
    simp only [P455Enum.pairCover,P455Enum.Cover.bind,P455Enum.fins,choices,List.map_flatMap,List.map_map,List.flatMap_map,Function.comp_def]
  unfold coreKeys keys
  simp only [P455Enum.sigmaCover,List.map_flatMap,List.map_map,Function.comp_def]
  exact congrArg (List.flatMap · [false,true]) (funext one)

theorem filtered_ok (M : MachineTable n) (hr : 0<r) :
    (P455Enum.guard hr M).list.map key = filtered r n (P455Enum.tags M) := by
  unfold filtered
  rw [←key_order,List.filter_map]
  unfold P455Enum.guard
  simp only [P455Enum.Cover.map,P455Enum.coverSub,P455Enum.selectSub,List.map_map,Function.comp_def,key]
  change (List.map (fun x => @vals r x.val) (List.attach (_ : List (P455Enum.GuardKey r)))) = _
  rw [@attachKeys r]
  apply congrArg (List.map vals); apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,vals,wordAt_get,checker_ok hr,ValidKey]

theorem family_ok (M : MachineTable n) (hr : 0<r) :
    family r n (P455Enum.tags M)=P455Packed.names (P455Encoded.useCover (P455Enum.guard hr M)) P455Packed.oneSpec := by
  unfold family
  rw [←filtered_ok M hr,←P455CataloguePrim.map_distinct key key_inj,List.map_map]
  unfold P455Packed.names P455Encoded.useCover
  apply List.map_congr_left
  intro i _
  change (wordAt r i.kind i.pos.val,_) = _
  rw [wordAt_get]
  rfl

end P455WriterGuard

end

/- Begin Problem455WriterEdgeRec (from finite-semigroup-identity-bases). -/
section

set_option maxHeartbeats 30000
namespace P455WriterEdge
open P455Witness P455PaddedTiles P455WriterQueryLeaves
variable {A : Type} [Primcodable A]

theorem whenRec {b p : A→Bool} (hb : Primrec b) (hp : Primrec p) : Primrec fun x => whenB (b x) (p x) :=
  Primrec.ite (Primrec.eq.comp hb (.const true)) hp (.const true)

theorem localRec {v : A→Env} {n : A→Nat} {f : A→EdgeCertificate} (hv : Primrec v) (hn : Primrec n) (hf : Primrec f) :
    Primrec fun x => localB (v x) (n x) (f x) := by
  have a := edgeARec.comp hf; have rt := edgeRightRec.comp hf; have dn := edgeDownRec.comp hf; have di := edgeDiagonalRec.comp hf
  have rightActive := Primrec.not.comp (flagRec 1 a); have bottom := Primrec.not.comp (flagRec 3 a)
  exact Primrec.and.comp (whenRec rightActive (rightRec hv hn a rt)) <|
    Primrec.and.comp (whenRec (Primrec.not.comp (flagRec 0 a)) (rightRec hv hn (edgeLeftRec.comp hf) a)) <|
    Primrec.and.comp (whenRec bottom (downRec hv hn a dn)) <|
    Primrec.and.comp (whenRec (Primrec.not.comp (flagRec 2 a)) (downRec hv hn (edgeUpRec.comp hf) a))
    (whenRec (Primrec.and.comp rightActive bottom) (Primrec.and.comp (downRec hv hn rt di) (rightRec hv hn dn di)))

theorem chosenRec {v : A→Env} {n : A→Nat} {f : A→EdgeCertificate} (hv : Primrec v) (_hn : Primrec n) (hf : Primrec f) :
    Primrec fun x => chosenB (v x) (n x) (f x) := by
  have a := edgeARec.comp hf; have b := edgeBRec.comp hf
  have odd := Primrec.eq.comp (flagRec 4 a) (.const true)
  have last := Primrec.ite odd (flagRec 0 a) (flagRec 1 a)
  have next := Primrec.ite (Primrec.eq.comp last (.const true)) (edgeDownRec.comp hf) (Primrec.ite odd (edgeLeftRec.comp hf) (edgeRightRec.comp hf))
  have corner := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (flagRec 2 b) (flagRec 0 b))
    (Primrec.not.comp (flagRec 4 b))) (Primrec.not.comp (flagRec 5 b))
  exact Primrec.ite (Primrec.eq.comp (Primrec.and.comp last (flagRec 3 a)) (.const true))
    (Primrec.and.comp corner (Primrec.and.comp (Primrec.or.comp (portRec hv (.const 4) a b) (portRec hv (.const 4) b a))
      (order2Rec hv (ownerRec.comp b) (.const 0) (ownerRec.comp a) (.const 0))))
    (Primrec.and.comp (Primrec.eq.comp next b).decide (order2Rec hv (ownerRec.comp a) (.const 0) (ownerRec.comp b) (.const 0)))

theorem queryRec {v : A→Env} {n : A→Nat} {f : A→EdgeCertificate} (hv : Primrec v) (hn : Primrec n) (hf : Primrec f) :
    Primrec fun x => queryB (v x) (n x) (f x) :=
  Primrec.and.comp (nodeMarkedRec hv (edgeARec.comp hf) (.const true)) (Primrec.and.comp
    (nodeMarkedRec hv (edgeBRec.comp hf) (.const false)) (Primrec.and.comp (localRec hv hn hf) (chosenRec hv hn hf)))

theorem namesRec {n : A→Nat} {f : A→EdgeCertificate} (_hn : Primrec n) (hf : Primrec f) :
    Primrec fun x => P455EdgeProjection.names (system (n x)) (f x) := by
  have a := edgeARec.comp hf; have b := edgeBRec.comp hf
  have rightActive := Primrec.not.comp (flagRec 1 a); have bottom := Primrec.not.comp (flagRec 3 a)
  let cons := @Primrec.list_cons (Node × Bool) _
  have fin := cons.comp ((edgeDiagonalRec.comp hf).pair (Primrec.and.comp rightActive bottom)) (.const [])
  have up := cons.comp ((edgeUpRec.comp hf).pair (Primrec.not.comp (flagRec 2 a))) fin
  have down := cons.comp ((edgeDownRec.comp hf).pair bottom) up
  have leftList := cons.comp ((edgeLeftRec.comp hf).pair (Primrec.not.comp (flagRec 0 a))) down
  have rest := cons.comp ((edgeRightRec.comp hf).pair rightActive) leftList
  have candidates := cons.comp (a.pair (.const true)) (cons.comp (b.pair (.const true)) rest)
  have active := P455GraphPrim.filter candidates (Primrec.snd.comp Primrec.snd).to₂
  have nodes := Primrec.list_map active (Primrec.fst.comp Primrec.snd).to₂
  exact Primrec.list_flatMap nodes (rolesRec.comp Primrec.snd).to₂

theorem sameRec {s t : A→List Nat} (hs : Primrec s) (ht : Primrec t) : Primrec fun x => sameNames (s x) (t x) :=
  Primrec.and.comp (P455FramePrim.allB hs (memRec Primrec.snd (ht.comp Primrec.fst)).to₂)
    (P455FramePrim.allB ht (memRec Primrec.snd (hs.comp Primrec.fst)).to₂)

theorem envRec {r : A→Nat} {ts : A→List (List Bool)} {w : A→List Nat} {k : A→Quad}
    (hr : Primrec r) (ht : Primrec ts) (hw : Primrec w) (hk : Primrec k) :
    Primrec fun x => env (r x) (ts x) (w x) (k x) := by
  have z := Primrec.snd.comp hk
  exact hr.pair (ht.pair ((Primrec.list_cons.comp ((Primrec.fst.comp hk).pair (Primrec.fst.comp z))
    (Primrec.list_cons.comp (Primrec.snd.comp z) (.const []))).pair hw))

theorem testsRec {r n : A→Nat} {ts : A→List (List Bool)} {w : A→List Nat} {k : A→Quad}
    (hr : Primrec r) (hn : Primrec n) (ht : Primrec ts) (hw : Primrec w) (hk : Primrec k) :
    Primrec fun x => tests (r x) (n x) (ts x) (w x) (k x) := by
  have p := Primrec.fst (α:=A) (β:=EdgeCertificate)
  have f := Primrec.snd (α:=A) (β:=EdgeCertificate)
  have a := edgeARec.comp f; have b := edgeBRec.comp f; have k := hk.comp p
  have z := Primrec.snd.comp k; have t := Primrec.snd.comp z
  have eqB := (Primrec.eq.comp (ownerRec.comp a) (Primrec.fst.comp k)).and <|
    (Primrec.eq.comp (mateRec.comp a) (Primrec.fst.comp z)).and <|
    (Primrec.eq.comp (ownerRec.comp b) (Primrec.fst.comp t)).and (Primrec.eq.comp (mateRec.comp b) (Primrec.snd.comp t))
  exact Primrec.and.comp (P455FrameProof.capCheck hr hw) (P455GraphPrim.anyB (certificatesRec hw ht) (Primrec.and.comp eqB.decide
    (Primrec.and.comp (sameRec (hw.comp p) (namesRec (hn.comp p) f)) (queryRec ((envRec hr ht hw hk).comp p) (hn.comp p) f))).to₂)

theorem edgesRec {r n : A→Nat} {ts : A→List (List Bool)} (hr : Primrec r) (hn : Primrec n) (ht : Primrec ts) :
    Primrec fun x => edges (r x) (n x) (ts x) := by
  apply familyRec hr
  have p := Primrec.fst.comp (Primrec.fst (α:=A × List Nat) (β:=Quad))
  exact testsRec (hr.comp p) (hn.comp p) (ht.comp p) (Primrec.snd.comp Primrec.fst) Primrec.snd

end P455WriterEdge

end

/- Begin Problem455ComputableWriter (from finite-semigroup-identity-bases). -/
section



namespace P455ComputableWriter
open Turing P455MachineCleanup P455EffectiveMachine P455EffectiveChain
open P455MathlibTM P455MathlibCode P455FoldInput

def wire : Wire Track where
  first := cell true .cons
  second := cell false .bit1
  letter b := cell false (P455MathlibCode.letter b)
  ink b eq := by
    have h := congrArg (fun (a : Track) => a.2 Turing.PartrecToTM2.K'.main) eq
    simp [cell,TM2to1.Γ'.inhabited] at h
  distinct eq := by
    have h := congrArg (fun (a : Track) => a.2 Turing.PartrecToTM2.K'.main) eq
    simp [cell,P455MathlibCode.letter] at h
  flag := Prod.fst
  flags := ⟨rfl,rfl,rfl,fun _ => rfl⟩

theorem realizes {f : List Bool → List Bool} (hf : Computable f) :
    ∃ (g r : Nat) (W : Ordinary g r) (A : Alphabet W), ∀ x, Delivers W A x W A (f x) := by
  obtain ⟨Q,fs,ih,M,guard,run⟩ := P455MathlibFinite.finite_machine hf
  exact P455FoldDelivery.exact_delivery M wire guard f run

end P455ComputableWriter

end

/- Begin Problem455WriterCatalogueSpec (from finite-semigroup-identity-bases). -/
section
/- The complete five-family catalogue from a finite numerical local table. -/
namespace P455WriterCatalogue
open P455PaddedTiles P455WriterTiles

def capSize (n : Nat) := widthCode n + 16
def build (D : MachineData) : P455SerializePrim.Data :=
  let n := size D
  let r := capSize n
  let ts := tags D
  (r, ts, P455CataloguePrim.primitive r, P455WriterGuard.family r n ts,
   P455WriterEdge.edges r n ts, P455WriterBinary.bin r ts, P455WriterStructural.structural r ts)

theorem build_correct {D : MachineData} {M : MachineTable n} (h : Models D M) :
    build D = P455SerializePrim.ofPayload (P455Packed.prepared M) := by
  have hr : 0 < capSize n := by unfold capSize; omega
  simp only [build,h.dim,tags_correct h]
  rw [P455WriterGuard.family_ok M hr,P455WriterEdge.edges_correct M hr,P455WriterBinary.bin_correct M,
    P455WriterStructural.structural_correct hr M]
  have p := P455PayloadBridge.primitive_field M
  unfold P455SerializePrim.ofPayload P455Packed.prepared
  dsimp only [P455Encoded.indices]
  simp only [capSize]
  rw [←p]
  simp only [P455Packed.prepared,P455Encoded.indices]
  rfl

def table (D : MachineData) := P455Packed.serialize (P455SerializePrim.asPayload (build D))
def bits (D : MachineData) := P455TableBits.encode (table D)

theorem table_correct {D : MachineData} {M : MachineTable n} (h : Models D M) :
    table D = P455Packed.serialize (P455Packed.prepared M) := by
  unfold table
  rw [build_correct h,P455SerializePrim.as_of]

theorem table_represents {D : MachineData} {M : MachineTable n} (h : Models D M) :
    P455NumericProduct.Represents (table D) (P455Global.monoid M) := by
  rw [table_correct h]
  exact P455Packed.serialize_represents M

end P455WriterCatalogue

end

/- Begin Problem455WriterGuard (from finite-semigroup-identity-bases). -/
section
namespace P455WriterGuard
open P455WriterTiles (choicesRec)
open P455PaddedTiles P455GuardProduct
open P455Witness (Tag)
variable {A : Type} [Primcodable A]

theorem widthRec : Primrec width := Primrec.ite (Primrec.eq.comp Primrec.id (.const true)) (.const 8) (.const 43)
theorem wordsRec {r : A → Nat} {k : A → Bool} (hr : Primrec r) (hk : Primrec k) :
    Primrec fun a => words (r a) (k a) := P455GraphPrim.wordsUpTo.comp (Primrec.list_range.comp (widthRec.comp hk))
      (Primrec.nat_mul.comp (widthRec.comp hk) hr)
theorem wordAtRec {r i : A → Nat} {k : A → Bool} (hr : Primrec r) (hk : Primrec k) (hi : Primrec i) :
    Primrec fun a => wordAt (r a) (k a) (i a) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (wordsRec hr hk) hi) (.const [])
theorem keysRec : Primrec keys := by
  apply Primrec.list_flatMap (.const [false,true])
  apply Primrec₂.mk
  have r := Primrec.fst (α := Nat) (β := Bool)
  have k := Primrec.snd (α := Nat) (β := Bool)
  have ws := Primrec.list_range.comp (widthRec.comp k)
  apply Primrec.list_map (choicesRec (Primrec.list_range.comp (Primrec.list_length.comp (wordsRec r k))) (choicesRec ws ws))
  exact (Primrec.pair (k.comp Primrec.fst) Primrec.snd).to₂

theorem checkerRec {r n a b : A → Nat} {ts : A → List Tag} {w : A → List Nat} {k : A → Bool}
    (hr : Primrec r) (hn : Primrec n) (ht : Primrec ts) (hw : Primrec w) (hk : Primrec k) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => checker (r x) (n x) (ts x) (w x) (k x) (a x) (b x) := by
  have mark := Primrec.list_cons.comp (ha.pair hb) (.const [])
  have e := hr.pair (ht.pair (mark.pair hw))
  exact Primrec.and.comp (P455FrameProof.capCheck hr hw) (Primrec.ite (Primrec.eq.comp hk (.const true))
    (P455WriterEdge.funcAcceptRec e hn ha hb) (P455WriterSlots.slotAcceptRec e ha hb))

theorem familyRec {r n : A → Nat} {ts : A → List Tag} (hr : Primrec r) (hn : Primrec n) (ht : Primrec ts) :
    Primrec fun a => family (r a) (n a) (ts a) := by
  have p := Primrec.snd (α := A) (β := Key)
  have src := Primrec.fst (α := A) (β := Key)
  have k := Primrec.fst.comp p
  have i := Primrec.fst.comp (Primrec.snd.comp p)
  have a := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp p))
  have b := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp p))
  have w := wordAtRec (hr.comp src) k i
  have pr : Primrec₂ (fun x (t : Key) => checker (r x) (n x) (ts x) (wordAt (r x) t.1 t.2.1) t.1 t.2.2.1 t.2.2.2) :=
    checkerRec (hr.comp src) (hn.comp src) (ht.comp src) w k a b
  have f := P455GraphPrim.filter (keysRec.comp hr) pr
  exact Primrec.list_map (P455CataloguePrim.distinct'.comp f)
    (w.pair (Primrec.option_some.comp (Primrec.list_cons.comp (a.pair b) (.const [])))).to₂
end P455WriterGuard

end

/- Begin Problem455CertifiedReduction (from finite-semigroup-identity-bases). -/
section

namespace P455CertifiedReduction
open P455WriterTiles P455WriterProgram P455SerializePrim P455Table P455TableSemantics
open P455MachineCleanup P455MachineTable P455EffectiveMachine P455EffectiveWriter P455EffectiveChain
open P455NumericProduct P455PaddedTiles

abbrev Catalogue := MachineData → Data
def Correct (c : Catalogue) := ∀ {n} (M : MachineTable n) (d : MachineData), Models d M →
  asPayload (c d)=P455Packed.prepared M

def materialize (c : Catalogue) (d : MachineData) :=
  P455TableValidate.safe (P455Packed.serialize (asPayload (c d)))
def codeTable (c : Catalogue) (s : List Bool) := materialize c (fromCodeBits s)
def selfTable (c : Catalogue) (s : List Bool) := materialize c (fromBits s)

theorem buildRec {c : Catalogue} (hc : Primrec c) : Primrec (materialize c) :=
  P455TableValidate.safeRec.comp (P455SerializePrim.serialize.comp hc)
theorem codeRec {c : Catalogue} (hc : Primrec c) : Primrec (codeTable c) := (buildRec hc).comp Cert.fromCodeBits'
theorem selfRec {c : Catalogue} (hc : Primrec c) : Primrec (selfTable c) := (buildRec hc).comp Cert.fromBits'
theorem finite_monoid (c : Catalogue) (d : MachineData) :
    SemigroupTable (materialize c d) ∧ HasUnit (materialize c d) := P455TableValidate.monoid _

theorem builds {c : Catalogue} (hc : Correct c) (M : Ordinary ng nq) {d : MachineData}
    (h : Models d (compile (normalized M))) :
    Represents (materialize c d) (P455MachineReduction.model M) := by
  unfold materialize; rw [hc _ d h]
  obtain ⟨X,e,⟨iso⟩⟩ := P455PackedOutput.alternative_represents M
  change P455Packed.serialize _=matrix X at e
  exact ⟨X,by rw [e,P455TableValidate.identity (output_laws iso)],⟨iso⟩⟩

theorem code_presents {c : Catalogue} (hc : Correct c) (C : Code ng nq) (s : C.Safe) :
    Represents (codeTable c C.bits) (P455MachineReduction.model (C.machine s)) :=
  builds hc _ (fromCodeBits_spec C s)

theorem code_basis {c : Catalogue} (hc : Correct c) (C : Code ng nq) (s : C.Safe) :
    P455PureSemigroup.Basis (codeTable c C.bits) ↔ ¬ ∃ t, stopped (C.machine s) t := by
  obtain ⟨X,e,⟨iso⟩⟩ := code_presents hc C s
  rw [e,P455PureSemigroup.basis_iff (output_laws iso).1,P455TableSemantics.basis_iff iso]
  exact P455Decision.ordinary_equivalence _

theorem self_presents {c : Catalogue} (hc : Correct c) (P : Ordinary ng nq) (B : Alphabet P) :
    Represents (selfTable c (selfBits P B)) (P455MachineReduction.model (diagonalInput P B).2) :=
  builds hc _ (fromBits_self P B)

theorem self_basis {c : Catalogue} (hc : Correct c) (P : Ordinary ng nq) (B : Alphabet P) :
    P455PureSemigroup.Basis (selfTable c (selfBits P B)) ↔ ¬ SelfHalt P B := by
  obtain ⟨X,e,⟨iso⟩⟩ := self_presents hc P B
  rw [e,P455PureSemigroup.basis_iff (output_laws iso).1,P455TableSemantics.basis_iff iso]
  exact diagonal_basis P B

theorem presentation {c : Catalogue} (hc : Correct c) (recProof : Primrec c) :
    P455TableDecision.PresentationWriterExists := by
  have hf := P455NumericProductPrim.encode.comp (selfRec recProof)
  obtain ⟨g,q,W,A,run⟩ := P455ComputableWriter.realizes hf.to_comp
  refine ⟨g,q,W,A,A,?_⟩
  intro k s P B
  obtain ⟨X,e,iso⟩ := self_presents hc P B
  refine ⟨X,iso,?_⟩
  simpa only [Function.comp_apply,←e] using run (selfBits P B)

end P455CertifiedReduction

end

/- Begin Problem455ComputableReduction (from finite-semigroup-identity-bases). -/
section

namespace P455ComputableReduction

/-- The previously isolated operational assumption follows from the
    standard computability of the first-order machine-to-catalogue map. -/
theorem presentation (code : Computable P455PayloadBridge.selfPayload) :
    P455TableDecision.PresentationWriterExists := by
  obtain ⟨g,r,W,A,run⟩ := P455ComputableWriter.realizes
    (P455PayloadBridge.selfOutput_computable code)
  exact ⟨g,r,W,A,A,P455PackedOutput.delivers_presentation W A A run⟩

theorem reduction (code : Computable P455PayloadBridge.selfPayload) :
    ¬ P455TableDecision.PureDeciderExists :=
  P455TableDecision.no_table_algorithm_of_presentation_writer (presentation code)

end P455ComputableReduction

end

/- Begin Problem455WriterCatalogue (from finite-semigroup-identity-bases). -/
section
namespace P455WriterCatalogue
open P455PaddedTiles P455WriterTiles

theorem capRec : Primrec capSize :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (.const 6)
    (Primrec.nat_mul.comp (.const 4) (Primrec.succ.comp Primrec.id))) (.const 16)

theorem buildRec : Primrec build := by
  have n : Primrec size := Primrec.fst
  have r := capRec.comp n
  have ts := P455WriterTiles.tagsRec
  exact r.pair (ts.pair ((P455CataloguePrim.primitive'.comp r).pair
    ((P455WriterGuard.familyRec r n ts).pair ((P455WriterEdge.edgesRec r n ts).pair
    ((P455WriterBinary.binRec r ts).pair (P455WriterStructural.structuralRec r ts))))))

theorem tableRec : Primrec table := P455SerializePrim.serialize.comp buildRec
theorem bitsRec : Primrec bits := P455SerializePrim.bits.comp buildRec

end P455WriterCatalogue

end

/- Begin Problem455StandardDecision (from finite-semigroup-identity-bases). -/
section

namespace P455StandardDecision
open P455MachineCleanup P455EffectiveMachine P455EffectiveChain P455RelabeledChain
open P455TableBits P455BooleanReader

theorem bit_decider {f : List Bool → Bool} (hf : Computable f) :
    ∃ (g q : Nat) (M : Ordinary g q) (A : Alphabet M) (ans : Fin q → Bool),
      ∀ x, Answers M A ans x (f x) := by
  have single : Computable (fun x => [f x]) :=
    Primrec.list_cons.to_comp.comp hf (Computable.const [])
  obtain ⟨g,r,W,A,writer⟩ := P455ComputableWriter.realizes single
  refine ⟨_,_,combined W A reader bits,inputs W A A reader bits,out r ans,?_⟩
  intro x
  exact answers_combined W A A reader bits ans (writer _) (reads_bit _)

theorem ordinary_of_standard : StandardDecider → P455TableDecision.PureDeciderExists := by
  rintro ⟨f,hf,correct⟩
  obtain ⟨g,q,M,A,ans,run⟩ := bit_decider hf
  exact ⟨g,q,M,A,ans,fun T valid => ⟨_,run (encode T),correct T valid⟩⟩

theorem standard_reduction (code : Computable P455PayloadBridge.selfPayload) : ¬StandardDecider :=
  fun alleged => P455ComputableReduction.reduction code (ordinary_of_standard alleged)

theorem table_valid (x : List Bool) : P455TableSemantics.SemigroupTable (P455PackedOutput.selfTable x) := by
  unfold P455PackedOutput.selfTable
  cases P455MachineParse.blankSource x with
  | none => exact (P455TableSemantics.output_laws P455RawReduction.singletonPresents).1
  | some src =>
    obtain ⟨_,_,M⟩ := src
    obtain ⟨_,h,⟨pres⟩⟩ := P455PackedOutput.alternative_represents M
    change P455TableSemantics.SemigroupTable (P455PackedOutput.alternative M)
    rw [h]
    exact (P455TableSemantics.output_laws pres).1

def PromiseOn {α : Type} [Primcodable α] (representation : P455Table.Matrix → α) :=
  ∃ p : α →. Bool, Partrec p ∧ ∀ T, P455TableSemantics.SemigroupTable T →
    ∃ b ∈ p (representation T), (b=true ↔ P455PureSemigroup.Basis T)

/-- Only the composite on machine codes is totalized. The alleged table
    decider is not required to return any answer on invalid encodings. -/
theorem promise_of_encoding {α : Type} [Primcodable α] (representation : P455Table.Matrix → α)
    (tables : List Bool → P455Table.Matrix)
    (computes : Computable (fun x => representation (tables x)))
    (valid : ∀ x, P455TableSemantics.SemigroupTable (tables x))
    (correct : ∀ {g q} (M : Ordinary g q) (A : Alphabet M),
      P455PureSemigroup.Basis (tables (selfBits M A)) ↔ ¬SelfHalt M A) :
    ¬PromiseOn representation := by
  rintro ⟨p,hp,good⟩
  let bits x := representation (tables x)
  have total (x : List Bool) : (p (bits x)).Dom := by
    obtain ⟨b,hb,_⟩ := good _ (valid x)
    exact Part.dom_iff_mem.mpr ⟨_,hb⟩
  let f (x : List Bool) := (p (bits x)).get (total x)
  have hf : Computable f := (hp.comp computes).of_eq_tot
    (fun x => Part.get_mem (total x))
  have exact_result (x : List Bool) : f x=true ↔ P455PureSemigroup.Basis (tables x) := by
    obtain ⟨b,hb,claim⟩ := good _ (valid x)
    have same : f x=b := Part.mem_unique (Part.get_mem (total x)) hb
    rw [same]; exact claim
  obtain ⟨_,_,D,A,ans,run⟩ := bit_decider hf
  apply no_self_decider D A (fun q => !(ans q))
  intro g q M B
  let x := selfBits M B
  obtain ⟨t,stop,verdict⟩ := run x
  refine ⟨t,stop,?_⟩
  have hs := (exact_result x).trans (correct M B)
  change (!(ans (follow D (inputConfig D A x) t).state))=true ↔ SelfHalt M B
  rw [verdict]
  classical
  cases eq : f x <;> simp_all

/-- A partial decider on canonically serialized rows. -/
theorem promise_of_bits (tables : List Bool → P455Table.Matrix)
    (computes : Computable (fun x => P455TableBits.encode (tables x)))
    (valid : ∀ x, P455TableSemantics.SemigroupTable (tables x))
    (correct : ∀ {g q} (M : Ordinary g q) (A : Alphabet M),
      P455PureSemigroup.Basis (tables (selfBits M A)) ↔ ¬SelfHalt M A) :
    ¬PromiseDecider :=
  promise_of_encoding P455TableBits.encode tables computes valid correct

/-- The natural matrix itself is the input. A decider may diverge on every
    malformed or nonassociative matrix. -/
theorem numeric_promise (tables : List Bool → P455Table.Matrix)
    (computes : Computable tables) (valid : ∀ x, P455TableSemantics.SemigroupTable (tables x))
    (correct : ∀ {g q} (M : Ordinary g q) (A : Alphabet M),
      P455PureSemigroup.Basis (tables (selfBits M A)) ↔ ¬SelfHalt M A) :
    ¬PromiseOn (id : P455Table.Matrix → P455Table.Matrix) :=
  promise_of_encoding id tables computes valid correct

theorem promise_of_tables (tables : List Bool → P455Table.Matrix)
    (computes : Computable tables) (valid : ∀ x, P455TableSemantics.SemigroupTable (tables x))
    (correct : ∀ {g q} (M : Ordinary g q) (A : Alphabet M),
      P455PureSemigroup.Basis (tables (selfBits M A)) ↔ ¬SelfHalt M A) :
    ¬PromiseDecider :=
  promise_of_bits tables (P455NumericProductPrim.encode.to_comp.comp computes) valid correct

theorem promise_reduction (code : Computable P455PayloadBridge.selfPayload) : ¬PromiseDecider :=
  promise_of_bits P455PackedOutput.selfTable (P455PayloadBridge.selfOutput_computable code)
    table_valid P455PackedOutput.pure_basis_on_self

end P455StandardDecision

end

/- Begin Problem455Undecidability (from finite-semigroup-identity-bases). -/
section



namespace P455Undecidability
open P455Table P455TableSemantics P455EffectiveMachine P455MachineCleanup
open P455PureSemigroup P455BinaryTerms P455CertifiedReduction

theorem catalogue_ok : Correct P455WriterCatalogue.build := by
  intro n M d h
  rw [P455WriterCatalogue.build_correct h,P455SerializePrim.as_of]

/-- Total numerical array function on all binary inputs, with a proof in
    mathlib's standard primitive recursive model. -/
def multiplicationTable := codeTable P455WriterCatalogue.build

theorem table_primitive_recursive : Primrec multiplicationTable :=
  codeRec P455WriterCatalogue.buildRec

theorem table_is_finite_monoid (s : List Bool) :
    SemigroupTable (multiplicationTable s) ∧ HasUnit (multiplicationTable s) :=
  finite_monoid P455WriterCatalogue.build (P455WriterProgram.fromCodeBits s)

theorem presents_exact_model (C : Code ng nq) (safe : C.Safe) :
    P455NumericProduct.Represents (multiplicationTable C.bits) (P455MachineReduction.model (C.machine safe)) :=
  code_presents catalogue_ok C safe

theorem blank_tape_reduction (C : Code ng nq) (safe : C.Safe) :
    Basis (multiplicationTable C.bits) ↔ ¬ ∃ t, stopped (C.machine safe) t :=
  code_basis catalogue_ok C safe

theorem presentation_writer_exists : P455TableDecision.PresentationWriterExists :=
  presentation catalogue_ok P455WriterCatalogue.buildRec

theorem no_table_decider : ¬P455TableDecision.PureDeciderExists :=
  P455TableDecision.no_table_algorithm_of_presentation_writer presentation_writer_exists

theorem no_bit_promise_decider : ¬P455BooleanReader.PromiseDecider :=
  P455StandardDecision.promise_of_tables (selfTable P455WriterCatalogue.build)
    (selfRec P455WriterCatalogue.buildRec).to_comp (fun x => (finite_monoid P455WriterCatalogue.build (P455WriterProgram.fromBits x)).1)
    (self_basis catalogue_ok)

theorem no_matrix_promise_decider : ¬P455StandardDecision.PromiseOn (id : Matrix→Matrix) :=
  P455StandardDecision.numeric_promise (selfTable P455WriterCatalogue.build)
    (selfRec P455WriterCatalogue.buildRec).to_comp (fun x => (finite_monoid P455WriterCatalogue.build (P455WriterProgram.fromBits x)).1)
    (self_basis catalogue_ok)

/-- On every finite associative nonempty multiplication array, the
    alleged algorithm must terminate and correctly test equality of
    its identity theory with the semantic consequences of a finite list
    of equations in the language having only variables and multiplication. -/
theorem finite_semigroup_finite_basis_undecidable :
    ¬ ∃ p : Matrix →. Bool, Partrec p ∧ ∀ T (valid : SemigroupTable T),
      ∃ b ∈ p T, (b=true ↔ ∃ R : List (Term×Term), ∀ s t,
        (∀ a : Nat→Fin T.length, P455StatementAudit.val valid a s=P455StatementAudit.val valid a t) ↔
        P455SemanticConsequence.entails (fun u v => (u,v)∈R) s t) := by
  rintro ⟨p,hp,answers⟩
  apply no_matrix_promise_decider
  refine ⟨p,hp,?_⟩
  intro T valid
  obtain ⟨b,halt,spec⟩ := answers T valid
  exact ⟨b,halt,spec.trans (P455SemanticConsequence.public_basis valid).symm⟩

end P455Undecidability

end



end
