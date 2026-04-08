import ClusterMempool.OptimalityDiagram
import ClusterMempool.Optimality
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open scoped Classical

/-!
# Spanning Forest Cluster Linearization

Defines a spanning forest as a subset of dependency edges whose undirected
(symmetric) closure is acyclic, and constructs a `Chunking` whose chunks are
the connected components of the undirected active-edge graph.

## Definitions
* `SpanningForest G` — active edges forming an acyclic undirected forest
* `chunking_of_spanning_forest` — the induced chunking by connected components
* `NoSplit G sf` — the no-split termination condition

## Main results
* `spanForest_decomp` — decomposition of a chunk into a component and botComps
* `reflTransGen_components_pde` — equivalence classes of `ReflTransGen R` within a
  finite set are pairwise disjoint or equal (private helper)
* `noSplit_implies_chunkOptimal` — no-split implies each chunk is individually optimal
* `sfl_correctness` — main correctness theorem: no-merge + no-split ⟹ optimal linearization
-/

namespace TxGraph

variable {α : Type*} [DecidableEq α]

/-! ## Spanning forest structure -/

/-- A **spanning forest** for a transaction graph `G`: a subset of the
    dependency edges whose undirected (symmetric) closure has no cycles. -/
structure SpanningForest (G : TxGraph α) where
  /-- The active edge set (a subset of `G.dep`). -/
  active         : α → α → Prop
  /-- Active edges are genuine dependencies of `G`. -/
  active_sub_dep : ∀ p c, active p c → G.dep p c
  /-- The undirected simple graph given by the active edges contains no
      simple cycle (`SimpleGraph.IsAcyclic`). -/
  acyclic        : (SimpleGraph.fromRel active).IsAcyclic

namespace SpanningForest

variable {G : TxGraph α} (sf : SpanningForest G)

/-- The undirected simple graph induced by the active edges. -/
def toSimpleGraph : SimpleGraph α := SimpleGraph.fromRel sf.active

/-! ### Symmetric closure and connectivity -/

/-- The symmetric closure of the active edge relation. -/
def symActive (a b : α) : Prop := sf.active a b ∨ sf.active b a

theorem symActive_symm {a b : α} (h : sf.symActive a b) : sf.symActive b a :=
  h.elim Or.inr Or.inl

/-- Active edges connect distinct vertices (since `dep` is acyclic). -/
theorem active_ne {a b : α} (h : sf.active a b) : a ≠ b := by
  intro heq; subst heq
  exact G.acyclic a (Relation.TransGen.single (sf.active_sub_dep a a h))

/-- `symActive` is equivalent to adjacency in the induced `SimpleGraph`. -/
theorem symActive_iff_adj {a b : α} :
    sf.symActive a b ↔ sf.toSimpleGraph.Adj a b := by
  simp only [symActive, toSimpleGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h => ⟨h.elim (fun h => sf.active_ne h) (fun h => (sf.active_ne h).symm), h⟩,
         And.right⟩

/-- Two vertices are **connected** in the spanning forest iff they are
    related by the reflexive-transitive closure of the symmetric active edges. -/
def connected (a b : α) : Prop :=
  Relation.ReflTransGen sf.symActive a b

theorem connected_refl (a : α) : sf.connected a a :=
  Relation.ReflTransGen.refl

theorem connected_symm {a b : α} (h : sf.connected a b) : sf.connected b a :=
  Relation.ReflTransGen.symmetric (fun _ _ h => sf.symActive_symm h) h

theorem connected_trans {a b c : α} (hab : sf.connected a b) (hbc : sf.connected b c) :
    sf.connected a c :=
  hab.trans hbc

/-! ### Connected components as chunks -/

/-- The **chunk** (connected component) of `t`: all transactions in `G.txs`
    reachable from `t` via undirected active edges. -/
noncomputable def chunk (t : α) : Finset α :=
  G.txs.filter (fun s => sf.connected t s)

theorem mem_chunk_iff {t s : α} : s ∈ sf.chunk t ↔ s ∈ G.txs ∧ sf.connected t s :=
  Finset.mem_filter

/-- Active edges have both endpoints in `G.txs`. -/
theorem active_mem_txs {p c : α} (h : sf.active p c) : p ∈ G.txs ∧ c ∈ G.txs :=
  G.dep_mem p c (sf.active_sub_dep p c h)

/-- If `t ∉ G.txs`, the only vertex connected to `t` is `t` itself. -/
private theorem connected_eq_of_not_mem {t s : α} (ht : t ∉ G.txs)
    (h : sf.connected t s) : s = t := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    exfalso; rw [ih] at hbc
    exact ht (hbc.elim (fun h => (sf.active_mem_txs h).1) (fun h => (sf.active_mem_txs h).2))

/-! ### Chunking axioms -/

theorem chunk_mem_self {t : α} (ht : t ∈ G.txs) : t ∈ sf.chunk t :=
  sf.mem_chunk_iff.mpr ⟨ht, sf.connected_refl t⟩

theorem chunk_sub_txs (t : α) : sf.chunk t ⊆ G.txs :=
  fun _ hs => (sf.mem_chunk_iff.mp hs).1

/-- Connected vertices have equal chunks. -/
theorem chunk_eq_of_connected {s t : α} (hconn : sf.connected s t) :
    sf.chunk s = sf.chunk t :=
  Finset.filter_congr fun _ _ =>
    ⟨fun hsx => sf.connected_trans (sf.connected_symm hconn) hsx,
     fun htx => sf.connected_trans hconn htx⟩

theorem chunk_disj_or_eq {s t : α} (_hs : s ∈ G.txs) (_ht : t ∈ G.txs) :
    Disjoint (sf.chunk s) (sf.chunk t) ∨ sf.chunk s = sf.chunk t := by
  by_cases h : ∃ x, x ∈ sf.chunk s ∧ x ∈ sf.chunk t
  · right
    obtain ⟨x, hxs, hxt⟩ := h
    rw [sf.chunk_eq_of_connected (sf.mem_chunk_iff.mp hxs).2,
        sf.chunk_eq_of_connected (sf.mem_chunk_iff.mp hxt).2]
  · exact Or.inl (Finset.disjoint_left.mpr fun a ha hat => h ⟨a, ha, hat⟩)

theorem chunk_out_txs {t : α} (ht : t ∉ G.txs) : sf.chunk t = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hx =>
    let ⟨hxG, hconn⟩ := sf.mem_chunk_iff.mp hx
    ht ((sf.connected_eq_of_not_mem ht hconn) ▸ hxG)

/-! ### Edge-excluding symmetric closure and top/bottom components -/

/-- Symmetric closure of active, excluding the edge (p,c)/(c,p). -/
def symActiveExcl (p c a b : α) : Prop :=
  sf.symActive a b ∧ ¬(a = p ∧ b = c) ∧ ¬(a = c ∧ b = p)

/-- A `symActiveExcl` step gives adjacency in the SimpleGraph with edge s(p,c) removed. -/
theorem symActiveExcl_adj_sdiff {p c a b : α} (h : sf.symActiveExcl p c a b) :
    (sf.toSimpleGraph \ SimpleGraph.fromEdgeSet {s(p, c)}).Adj a b := by
  constructor
  · exact sf.symActive_iff_adj.mp h.1
  · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
    intro ⟨heq, _⟩
    simp only [Sym2.eq, Sym2.rel_iff'] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.2.1 ⟨rfl, rfl⟩
    · exact h.2.2 ⟨rfl, rfl⟩

/-- `ReflTransGen symActiveExcl` gives reachability in the edge-deleted graph. -/
theorem reflTransGen_symActiveExcl_reachable {p c a b : α}
    (h : Relation.ReflTransGen (sf.symActiveExcl p c) a b) :
    (sf.toSimpleGraph \ SimpleGraph.fromEdgeSet {s(p, c)}).Reachable a b :=
  (SimpleGraph.reachable_iff_reflTransGen ..).mpr
    (h.mono fun _ _ => sf.symActiveExcl_adj_sdiff)

/-- If `active p c`, removing edge s(p,c) disconnects p from c (bridge property). -/
theorem active_not_reachable_sdiff {p c : α} (h : sf.active p c) :
    ¬ (sf.toSimpleGraph \ SimpleGraph.fromEdgeSet {s(p, c)}).Reachable p c := by
  exact (SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp sf.acyclic
      (sf.symActive_iff_adj.mp (Or.inl h)))).2

/-- The **bottom component** of active edge (p,c): vertices in chunk(p)
    connected to c in the forest with edge (p,c) removed. -/
noncomputable def botComp (p c : α) : Finset α :=
  (sf.chunk p).filter (fun x => Relation.ReflTransGen (sf.symActiveExcl p c) c x)

/-- The **top component** of active edge (p,c): complement of botComp in chunk. -/
noncomputable def topComp (p c : α) : Finset α :=
  sf.chunk p \ sf.botComp p c

/-! ### Structural theorems -/

/-- Active edges connect transactions within the same chunk. -/
theorem active_intra {p c : α} (h : sf.active p c) :
    sf.chunk p = sf.chunk c :=
  sf.chunk_eq_of_connected (Relation.ReflTransGen.single (Or.inl h))

/-- The child lies in the bottom component. -/
theorem bot_mem {p c : α} (h : sf.active p c) : c ∈ sf.botComp p c :=
  Finset.mem_filter.mpr
    ⟨sf.mem_chunk_iff.mpr ⟨(sf.active_mem_txs h).2, Relation.ReflTransGen.single (Or.inl h)⟩,
     Relation.ReflTransGen.refl⟩

/-- The two components partition the chunk. -/
theorem comp_union {p c : α} (_h : sf.active p c) :
    sf.topComp p c ∪ sf.botComp p c = sf.chunk p :=
  Finset.sdiff_union_of_subset (Finset.filter_subset _ _)

/-- The two components are disjoint. -/
theorem comp_disj {p c : α} (_h : sf.active p c) :
    Disjoint (sf.topComp p c) (sf.botComp p c) :=
  disjoint_sdiff_self_left

/-- If a `symActiveExcl(p1,c1)` path stays within a set that doesn't contain `p2`,
    then every step also satisfies `symActiveExcl(p2,c2)`.
    (An active edge step that doesn't touch `p2` can't be the edge `(p2,c2)/(c2,p2)`.) -/
theorem symActiveExcl_of_avoid {p1 c1 p2 c2 a b : α}
    (h : sf.symActiveExcl p1 c1 a b)
    (ha_ne_p2 : a ≠ p2) (hb_ne_p2 : b ≠ p2) :
    sf.symActiveExcl p2 c2 a b :=
  ⟨h.1, fun ⟨ha, _⟩ => ha_ne_p2 ha, fun ⟨_, hb⟩ => hb_ne_p2 hb⟩

/-- `symActiveExcl` is symmetric in its step arguments. -/
theorem symActiveExcl_symm {p c a b : α} (h : sf.symActiveExcl p c a b) :
    sf.symActiveExcl p c b a :=
  ⟨sf.symActive_symm h.1,
   fun ⟨hb, ha⟩ => h.2.2 ⟨ha, hb⟩,
   fun ⟨ha, hb⟩ => h.2.1 ⟨hb, ha⟩⟩

/-- Reverse a `ReflTransGen symActiveExcl` path. -/
theorem reflTransGen_symActiveExcl_symm {p c a b : α}
    (h : Relation.ReflTransGen (sf.symActiveExcl p c) a b) :
    Relation.ReflTransGen (sf.symActiveExcl p c) b a :=
  Relation.ReflTransGen.symmetric (fun _ _ h => sf.symActiveExcl_symm h) h

/-- Lift a `ReflTransGen(symActiveExcl(p2,c2))` path to `symActiveExcl(p1,c1)`:
    if all vertices on the path are in `botComp(p2,c2)` (which excludes `p1`),
    then each step also satisfies `symActiveExcl(p1,c1)`.

    We prove the stronger statement that `b ∈ botComp(p2,c2)` simultaneously,
    since we need intermediate vertices to be in botComp to know they avoid `p1`. -/
theorem reflTransGen_symActiveExcl_lift {p1 c1 p2 c2 a b : α}
    (hpath : Relation.ReflTransGen (sf.symActiveExcl p2 c2) a b)
    (haBot : a ∈ sf.botComp p2 c2)
    (hp1_not_bot2 : p1 ∉ sf.botComp p2 c2) :
    Relation.ReflTransGen (sf.symActiveExcl p1 c1) a b ∧
    b ∈ sf.botComp p2 c2 := by
  induction hpath with
  | refl => exact ⟨Relation.ReflTransGen.refl, haBot⟩
  | @tail x y hprev hstep ih =>
    obtain ⟨ih_path, hxBot⟩ := ih
    -- y ∈ botComp(p2,c2): extend the path c2 →* a →* x → y
    have hyC : y ∈ sf.chunk p2 :=
      sf.mem_chunk_iff.mpr
        ⟨hstep.1.elim (fun h => (sf.active_mem_txs h).2) (fun h => (sf.active_mem_txs h).1),
         sf.connected_trans (sf.mem_chunk_iff.mp (Finset.mem_filter.mp hxBot).1).2
           (Relation.ReflTransGen.single hstep.1)⟩
    have hyBot : y ∈ sf.botComp p2 c2 :=
      Finset.mem_filter.mpr ⟨hyC, (Finset.mem_filter.mp hxBot).2.tail hstep⟩
    -- Lift the step: x ≠ p1 and y ≠ p1 (both in botComp, p1 not in botComp)
    have hx_ne : x ≠ p1 := fun h => hp1_not_bot2 (h ▸ hxBot)
    have hy_ne : y ≠ p1 := fun h => hp1_not_bot2 (h ▸ hyBot)
    exact ⟨ih_path.tail (sf.symActiveExcl_of_avoid hstep hx_ne hy_ne), hyBot⟩

end SpanningForest

/-! ## Chunking from connected components -/

/-- Construct a `Chunking` from a `SpanningForest`: the chunks are the
    connected components of the undirected graph given by the active edges. -/
noncomputable def chunking_of_spanning_forest {G : TxGraph α}
    (sf : SpanningForest G) : Chunking G where
  chunk      := sf.chunk
  mem_self   := fun _ ht => sf.chunk_mem_self ht
  chunk_sub  := fun _ _ => sf.chunk_sub_txs _
  disj_or_eq := fun _ _ hs ht => sf.chunk_disj_or_eq hs ht
  out_txs    := fun _ ht => sf.chunk_out_txs ht

/-- **Decomposition lemma**: Let `A` be the connected component of `a` in the
    spanning forest restricted to `S` (a chunk of the restriction to `S`).
    Then `sf.chunk t` is the disjoint union of `A` and the bottom components
    of all boundary active edges from `A` into `sf.chunk t \ A`. -/
theorem spanForest_decomp {G : TxGraph α} (sf : SpanningForest G)
    {t : α} {S : Finset α} (hSC : S ⊆ sf.chunk t)
    (hTVR : TopValidRestricted G S (sf.chunk t))
    (a : α) (ha : a ∈ S) :
    let A := S.filter (fun x =>
      Relation.ReflTransGen (fun u v => sf.symActive u v ∧ u ∈ S ∧ v ∈ S) a x)
    ∃ I : Finset (α × α),
      (∀ e ∈ I, sf.active e.1 e.2) ∧
      (∀ e ∈ I, e.1 ∈ A) ∧
      (∀ e ∈ I, sf.botComp e.1 e.2 ⊆ sf.chunk t \ A) ∧
      sf.chunk t = A ∪ I.biUnion (fun e => sf.botComp e.1 e.2) ∧
      Disjoint A (I.biUnion (fun e => sf.botComp e.1 e.2)) := by
  intro A
  -- A is closed under symActive edges within S
  have hA_closed : ∀ x ∈ A, ∀ y, sf.symActive x y → y ∈ S → y ∈ A := by
    intro x hx y hxy hyS
    exact Finset.mem_filter.mpr ⟨hyS,
      (Finset.mem_filter.mp hx).2.tail ⟨hxy, (Finset.mem_filter.mp hx).1, hyS⟩⟩
  have hA_sub_S : A ⊆ S := Finset.filter_subset _ _
  have ha_mem_A : a ∈ A := Finset.mem_filter.mpr ⟨ha, Relation.ReflTransGen.refl⟩
  -- Define I: boundary active edges from A
  let I := (sf.chunk t ×ˢ sf.chunk t).filter (fun e =>
    sf.active e.1 e.2 ∧ e.1 ∈ A ∧ e.2 ∉ A)
  -- Helper: any path within S lifts to symActiveExcl(p,c) when c ∉ S
  have lift_path_in_S {p c : α} (hc_not_S : c ∉ S) :
      ∀ u v, Relation.ReflTransGen (fun u v => sf.symActive u v ∧ u ∈ S ∧ v ∈ S) u v →
        Relation.ReflTransGen (sf.symActiveExcl p c) u v :=
    fun _ _ h => h.mono fun _ _ hstep => ⟨hstep.1,
      fun ⟨_, hv⟩ => hc_not_S (hv ▸ hstep.2.2),
      fun ⟨hu, _⟩ => hc_not_S (hu ▸ hstep.2.1)⟩
  -- (1) Each edge in I is active
  have hIact : ∀ e ∈ I, sf.active e.1 e.2 :=
    fun e he => (Finset.mem_filter.mp he).2.1
  -- (2) Each parent is in A
  have hIinA : ∀ e ∈ I, e.1 ∈ A :=
    fun e he => (Finset.mem_filter.mp he).2.2.1
  -- (3) botComp ⊆ chunk t \ A (bridge argument)
  have hIbot : ∀ e ∈ I, sf.botComp e.1 e.2 ⊆ sf.chunk t \ A := by
    intro e he x hx
    have hact := (Finset.mem_filter.mp he).2.1
    have hp_in_A := (Finset.mem_filter.mp he).2.2.1
    have hc_not_A := (Finset.mem_filter.mp he).2.2.2
    -- e.2 ∉ S: if e.2 ∈ S then closedness gives e.2 ∈ A, contradicting hc_not_A
    have hc_not_S : e.2 ∉ S := fun hcS =>
      hc_not_A (hA_closed e.1 hp_in_A e.2 (Or.inl hact) hcS)
    -- Extract from botComp membership
    obtain ⟨hx_chunk_e1, hx_path⟩ := Finset.mem_filter.mp hx
    -- x ∈ chunk t
    have hx_chunk : x ∈ sf.chunk t :=
      (sf.chunk_eq_of_connected (sf.mem_chunk_iff.mp (hSC (hA_sub_S hp_in_A))).2) ▸ hx_chunk_e1
    -- x ∉ A: bridge argument
    have hx_not_A : x ∉ A := by
      intro hxA
      -- Lift paths a →* e.1 and a →* x (within S) to symActiveExcl(e.1, e.2)
      have lifted_e1 := lift_path_in_S (p := e.1) hc_not_S a e.1 (Finset.mem_filter.mp hp_in_A).2
      have lifted_x := lift_path_in_S (p := e.1) hc_not_S a x (Finset.mem_filter.mp hxA).2
      -- Convert to Reachable in tree \ {e.1, e.2}
      have reach_a_e1 := sf.reflTransGen_symActiveExcl_reachable lifted_e1
      have reach_a_x := sf.reflTransGen_symActiveExcl_reachable lifted_x
      have reach_e2_x := sf.reflTransGen_symActiveExcl_reachable hx_path
      -- Compose: e.1 ← a → x ← e.2, contradicting bridge property
      exact sf.active_not_reachable_sdiff hact
        ((reach_a_e1.symm.trans reach_a_x).trans reach_e2_x.symm)
    exact Finset.mem_sdiff.mpr ⟨hx_chunk, hx_not_A⟩
  -- (4) chunk t = A ∪ ⋃ botComps (path induction on connected a v)
  --   For v ∈ chunk t, induct on ReflTransGen symActive a v.
  --   Base: v = a ∈ A.
  --   Step (path to b, step b→y):
  --     • b ∈ A, y ∈ A: done.
  --     • b ∈ A, y ∉ A: closedness ⟹ y ∉ S. TVR ⟹ active(b,y).
  --       y ∈ botComp(b,y) by bot_mem. (b,y) ∈ I.
  --     • b ∈ botComp(p₀,c₀), y ∈ A: done.
  --     • b ∈ botComp(p₀,c₀), y ∉ A: step can't be edge (p₀,c₀)/(c₀,p₀)
  --       since that would give y = p₀ ∈ A. So symActiveExcl holds,
  --       extend botComp path: y ∈ botComp(p₀,c₀).
  have hIeq : sf.chunk t = A ∪ I.biUnion (fun e => sf.botComp e.1 e.2) := by
    have ha_chunk : a ∈ sf.chunk t := hSC (hA_sub_S ha_mem_A)
    -- Classify each vertex by induction on the path from a
    have h_classify : ∀ v, sf.connected a v →
        v ∈ A ∨ ∃ e ∈ I, v ∈ sf.botComp e.1 e.2 := by
      intro v hconn
      induction hconn with
      | refl => left; exact ha_mem_A
      | @tail b y hprev hstep ih =>
        have hy_txs : y ∈ G.txs :=
          hstep.elim (fun h => (sf.active_mem_txs h).2)
            (fun h => (sf.active_mem_txs h).1)
        have hy_chunk : y ∈ sf.chunk t :=
          sf.mem_chunk_iff.mpr ⟨hy_txs,
            sf.connected_trans (sf.mem_chunk_iff.mp ha_chunk).2 (hprev.tail hstep)⟩
        rcases ih with hbA | ⟨⟨p₀, c₀⟩, he₀, hb_bot⟩
        · -- Case: b ∈ A
          by_cases hyA : y ∈ A
          · left; exact hyA
          · -- y ∉ A ⟹ y ∉ S (closedness) ⟹ active(b,y) (TVR)
            right
            have hy_not_S : y ∉ S := fun hyS => hyA (hA_closed b hbA y hstep hyS)
            have hact_by : sf.active b y := by
              rcases hstep with hfwd | hbwd
              · exact hfwd
              · exfalso; exact hy_not_S
                  (hTVR y b (sf.active_sub_dep y b hbwd) hy_chunk
                    (hSC (hA_sub_S hbA)) (hA_sub_S hbA))
            exact ⟨(b, y), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hSC (hA_sub_S hbA), hy_chunk⟩,
               hact_by, hbA, hyA⟩, sf.bot_mem hact_by⟩
        · -- Case: b ∈ botComp(p₀, c₀)
          by_cases hyA : y ∈ A
          · left; exact hyA
          · -- y ∉ A: extend the botComp path
            right
            have hb_not_A := (Finset.mem_sdiff.mp (hIbot ⟨p₀, c₀⟩ he₀ hb_bot)).2
            have hb_ne_p0 : b ≠ p₀ := fun h => hb_not_A (h ▸ hIinA ⟨p₀, c₀⟩ he₀)
            have hy_ne_p0 : y ≠ p₀ := fun h => hyA (h ▸ hIinA ⟨p₀, c₀⟩ he₀)
            have hstep_excl : sf.symActiveExcl p₀ c₀ b y :=
              ⟨hstep, fun ⟨hb, _⟩ => hb_ne_p0 hb, fun ⟨_, hy⟩ => hy_ne_p0 hy⟩
            have hp0_chunk_eq : sf.chunk p₀ = sf.chunk t :=
              (sf.chunk_eq_of_connected
                (sf.mem_chunk_iff.mp (hSC (hA_sub_S (hIinA ⟨p₀, c₀⟩ he₀)))).2).symm
            exact ⟨⟨p₀, c₀⟩, he₀,
              Finset.mem_filter.mpr ⟨hp0_chunk_eq.symm ▸ hy_chunk,
                (Finset.mem_filter.mp hb_bot).2.tail hstep_excl⟩⟩
    -- Combine into the set equality
    ext v; constructor
    · intro hv
      rcases h_classify v (sf.connected_trans
        (sf.connected_symm (sf.mem_chunk_iff.mp ha_chunk).2)
        (sf.mem_chunk_iff.mp hv).2) with hvA | ⟨e, he, hBot⟩
      · exact Finset.mem_union.mpr (Or.inl hvA)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨e, he, hBot⟩))
    · intro hv
      rcases Finset.mem_union.mp hv with hvA | hvBU
      · exact hSC (hA_sub_S hvA)
      · obtain ⟨e, he, hBot⟩ := Finset.mem_biUnion.mp hvBU
        exact (Finset.mem_sdiff.mp (hIbot e he hBot)).1
  -- (5) Disjoint: follows from (3), all botComps ⊆ chunk t \ A
  have hIdisj : Disjoint A (I.biUnion (fun e => sf.botComp e.1 e.2)) :=
    (Finset.disjoint_biUnion_right _ _ _).mpr fun e he =>
      disjoint_sdiff_self_right.mono_right (hIbot e he)
  exact ⟨I, hIact, hIinA, hIbot, hIeq, hIdisj⟩


/-! ## No-split condition and bridge (§2.1.4) -/

/-- The **no-split** termination condition: for every active edge (p, c), the
    top component has feerate ≤ the bottom component. -/
def NoSplit {G : TxGraph α} (sf : SpanningForest G) : Prop :=
  ∀ p c, sf.active p c → SetFeerateLE G (sf.topComp p c) (sf.botComp p c)

/-- Equivalence classes of `Relation.ReflTransGen R` within a finite set `S` are
    pairwise disjoint or equal, provided `R` is symmetric. -/
private theorem reflTransGen_components_pde {R : α → α → Prop}
    (hR_symm : ∀ u v, R u v → R v u) (S : Finset α) :
    ∀ i ∈ S, ∀ j ∈ S,
      Disjoint (S.filter (Relation.ReflTransGen R i ·))
               (S.filter (Relation.ReflTransGen R j ·)) ∨
      S.filter (Relation.ReflTransGen R i ·) =
               S.filter (Relation.ReflTransGen R j ·) := by
  intro i _hi j _hj
  by_cases h : ∃ x, x ∈ S.filter (Relation.ReflTransGen R i ·) ∧
                   x ∈ S.filter (Relation.ReflTransGen R j ·)
  · right
    obtain ⟨x, hxi, hxj⟩ := h
    have hix := (Finset.mem_filter.mp hxi).2
    have hjx := (Finset.mem_filter.mp hxj).2
    have sym := Relation.ReflTransGen.symmetric hR_symm
    ext y; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hyS, hiy⟩ => ⟨hyS, (hjx.trans (sym hix)).trans hiy⟩,
           fun ⟨hyS, hjy⟩ => ⟨hyS, (hix.trans (sym hjx)).trans hjy⟩⟩
  · exact Or.inl (Finset.disjoint_left.mpr fun a ha hat => h ⟨a, ha, hat⟩)

/-- **Bridge lemma**: no-split implies chunk-optimality for every chunk. -/
theorem noSplit_implies_chunkOptimal {G : TxGraph α} (sf : SpanningForest G)
    (hNS : NoSplit sf) (t : α) : ChunkOptimal G (sf.chunk t) := by
  -- Proof by contradiction following the plan:
  -- 1. Assume S has feerate > chunk t.
  -- 2. Decompose S into forest-components, find a bad component A.
  -- 3. Apply spanForest_decomp: chunk t = A ∪ ⋃ botComps.
  -- 4. NoSplit ⟹ feerate(chunk t) ≤ feerate(botComp) for each boundary edge.
  -- 5. feerateLE_of_complement_ge ⟹ feerate(A) ≤ feerate(chunk t). Contradiction.
  intro S hSC hSne hSneC hTVR
  by_contra hNotLE
  -- === Step 2: Decompose S into forest-connected components ===
  -- R is the forest connectivity relation restricted to S
  let R : α → α → Prop := fun u v => sf.symActive u v ∧ u ∈ S ∧ v ∈ S
  -- compOf a = connected component of a within S
  let compOf : α → Finset α := fun a =>
    S.filter (fun x => Relation.ReflTransGen R a x)
  -- S = ⋃_{a ∈ S} compOf(a)
  have hS_eq : S = S.biUnion compOf := by
    ext x; simp only [Finset.mem_biUnion, compOf, Finset.mem_filter]
    exact ⟨fun hx => ⟨x, hx, hx, Relation.ReflTransGen.refl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  -- Components are pairwise disjoint-or-equal (equivalence classes of ReflTransGen R)
  have hcomp_pde : ∀ i ∈ S, ∀ j ∈ S,
      Disjoint (compOf i) (compOf j) ∨ compOf i = compOf j :=
    reflTransGen_components_pde
      (fun _ _ ⟨hsym, hu, hv⟩ => ⟨sf.symActive_symm hsym, hv, hu⟩) S
  -- By weighted average contrapositive: some component has feerate > chunk t
  have ⟨a, haS, hBad⟩ : ∃ a ∈ S, ¬ SetFeerateLE G (compOf a) (sf.chunk t) := by
    rw [hS_eq] at hNotLE
    exact exists_gt_of_biUnion_gt' G hNotLE hcomp_pde
  -- === Step 3: Apply spanForest_decomp ===
  -- compOf a is definitionally equal to the A in spanForest_decomp
  -- This gives: chunk t = A ∪ ⋃ botComps, with boundary edges I
  obtain ⟨I, hIact, hIinA, hIbot, hIeq, hIdisj⟩ :=
    spanForest_decomp sf hSC hTVR a haS
  -- === Step 4: NoSplit ⟹ feerate(chunk t) ≤ feerate(botComp) for each edge ===
  have hbot_ge : ∀ e ∈ I, SetFeerateLE G (sf.chunk t) (sf.botComp e.1 e.2) := by
    intro e he
    have hact := hIact e he
    -- NoSplit: feerate(topComp) ≤ feerate(botComp)
    have hNS_e := hNS e.1 e.2 hact
    -- e.1 ∈ A ⊆ S ⊆ chunk t, so chunk e.1 = chunk t
    have he1_chunk : sf.chunk e.1 = sf.chunk t :=
      (sf.chunk_eq_of_connected
        (sf.mem_chunk_iff.mp (hSC ((Finset.filter_subset _ S) (hIinA e he)))).2).symm
    -- chunk t = topComp ∪ botComp
    have hunion := sf.comp_union hact
    rw [he1_chunk] at hunion
    -- feerate(topComp ∪ botComp) ≤ feerate(botComp) by A2
    rw [← hunion]
    exact feerateLE_union_of_le G hNS_e (sf.comp_disj hact)
  -- BotComps are pairwise disjoint-or-equal (forest acyclicity)
  have hbot_pde : ∀ i ∈ I, ∀ j ∈ I,
      Disjoint (sf.botComp i.1 i.2) (sf.botComp j.1 j.2) ∨
      sf.botComp i.1 i.2 = sf.botComp j.1 j.2 := by
    intro i hi j hj
    by_cases h : ∃ x, x ∈ sf.botComp i.1 i.2 ∧ x ∈ sf.botComp j.1 j.2
    · -- Shared element ⟹ equal
      right
      obtain ⟨x, hxi, hxj⟩ := h
      have hacti := hIact i hi
      have hactj := hIact j hj
      -- Parents in A, botComps ⊆ chunk t \ A, so parents ∉ other's botComp
      have hj1_not_boti : j.1 ∉ sf.botComp i.1 i.2 :=
        fun hmem => (Finset.mem_sdiff.mp (hIbot i hi hmem)).2 (hIinA j hj)
      have hi1_not_botj : i.1 ∉ sf.botComp j.1 j.2 :=
        fun hmem => (Finset.mem_sdiff.mp (hIbot j hj hmem)).2 (hIinA i hi)
      -- chunk(i.1) = chunk(t) = chunk(j.1)
      have hchunk_i_t : sf.chunk i.1 = sf.chunk t :=
        (sf.chunk_eq_of_connected
          (sf.mem_chunk_iff.mp (hSC (Finset.filter_subset _ S (hIinA i hi)))).2).symm
      have hchunk_j_t : sf.chunk j.1 = sf.chunk t :=
        (sf.chunk_eq_of_connected
          (sf.mem_chunk_iff.mp (hSC (Finset.filter_subset _ S (hIinA j hj)))).2).symm
      -- Children in their own botComps
      have hci_bot := sf.bot_mem hacti
      have hcj_bot := sf.bot_mem hactj
      -- Extract paths from x's botComp membership
      have path_ci_x := (Finset.mem_filter.mp hxi).2
      have path_cj_x := (Finset.mem_filter.mp hxj).2
      -- Lift c_i →* x to also avoid edge (j.1, j.2), then reverse
      have lift_ci_x : Relation.ReflTransGen (sf.symActiveExcl j.1 j.2) i.2 x :=
        (sf.reflTransGen_symActiveExcl_lift path_ci_x hci_bot hj1_not_boti).1
      have rev_x_ci := sf.reflTransGen_symActiveExcl_symm lift_ci_x
      -- Lift c_j →* x to also avoid edge (i.1, i.2), then reverse
      have lift_cj_x : Relation.ReflTransGen (sf.symActiveExcl i.1 i.2) j.2 x :=
        (sf.reflTransGen_symActiveExcl_lift path_cj_x hcj_bot hi1_not_botj).1
      have rev_x_cj := sf.reflTransGen_symActiveExcl_symm lift_cj_x
      -- Mutual inclusion via path composition
      apply Finset.Subset.antisymm
      · -- botComp(i) ⊆ botComp(j)
        intro y hy
        simp only [SpanningForest.botComp, Finset.mem_filter] at hy ⊢
        refine ⟨by rw [hchunk_j_t, ← hchunk_i_t]; exact hy.1, ?_⟩
        -- Lift c_i →* y to also avoid (j.1, j.2), compose c_j →* x →* c_i →* y
        exact path_cj_x.trans (rev_x_ci.trans
          (sf.reflTransGen_symActiveExcl_lift hy.2 hci_bot hj1_not_boti).1)
      · -- botComp(j) ⊆ botComp(i)
        intro y hy
        simp only [SpanningForest.botComp, Finset.mem_filter] at hy ⊢
        refine ⟨by rw [hchunk_i_t, ← hchunk_j_t]; exact hy.1, ?_⟩
        -- Lift c_j →* y to also avoid (i.1, i.2), compose c_i →* x →* c_j →* y
        exact path_ci_x.trans (rev_x_cj.trans
          (sf.reflTransGen_symActiveExcl_lift hy.2 hcj_bot hi1_not_botj).1)
    · exact Or.inl (Finset.disjoint_left.mpr fun a ha hat => h ⟨a, ha, hat⟩)
  -- Aggregate: feerate(chunk t) ≤ feerate(⋃ botComps)
  have hT_ge : SetFeerateLE G (sf.chunk t)
      (I.biUnion (fun e => sf.botComp e.1 e.2)) :=
    feerateLE_biUnion_of_all_ge' G hbot_ge hbot_pde
  -- === Step 5: Complement argument ⟹ feerate(A) ≤ feerate(chunk t) ===
  -- chunk t = A ∪ ⋃ botComps (hIeq), disjoint (hIdisj),
  -- feerate(chunk t) ≤ feerate(⋃ botComps) (hT_ge)
  -- Therefore feerate(A) ≤ feerate(chunk t), contradicting hBad.
  exact hBad (feerateLE_of_complement_ge G hIeq.symm hIdisj hT_ge)

/-- The no-split condition implies `AllChunksOptimal`. -/
theorem noSplit_implies_allChunksOptimal {G : TxGraph α} (sf : SpanningForest G)
    (hNS : NoSplit sf) : AllChunksOptimal G (chunking_of_spanning_forest sf) :=
  fun t _ => noSplit_implies_chunkOptimal sf hNS t

/-! ## Full Correctness Theorem -/

/-- **Theorem (Correctness for Spanning Forest Linearization)**: if the SFL algorithm terminates in a
    state where the spanning forest satisfies no-merge and no-split, then the
    output is an optimal linearization of G.

    Proof sketch:
    1. `noSplit_implies_allChunksOptimal`: the no-split condition implies that every chunk
       of the spanning-forest chunking is individually optimal (`AllChunksOptimal`).
    2. `optimal_of_no_merge_and_all_chunks_optimal`: the no-merge condition together with
       all chunks being optimal implies the output linearization is inductively optimal
       (`IsOptimalLinearizationInductive`).
    3. `isOptimalLinearizationDiag_iff`: converts the inductive optimality criterion to the
       diagram-based criterion `IsOptimalLinearization` used in the theorem statement. -/
theorem sfl_correctness {G : TxGraph α} (sf : SpanningForest G)
    (hNM : NoMerge (chunking_of_spanning_forest sf))
    (hNS : NoSplit sf) :
    IsOptimalLinearization G
      (chunkingToLinearization (chunking_of_spanning_forest sf)) :=
    (isOptimalLinearizationDiag_iff _).2 (
    optimal_of_no_merge_and_all_chunks_optimal (chunking_of_spanning_forest sf) hNM
    (noSplit_implies_allChunksOptimal sf hNS))

end TxGraph
