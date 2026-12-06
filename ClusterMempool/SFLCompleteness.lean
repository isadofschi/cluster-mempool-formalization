import ClusterMempool.SpanningForestLinearization
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Card
import Mathlib.Order.WellFoundedSet

open scoped Classical

/-!
# Spanning-Forest Linearization: Step Soundness, PAV + Chunk Refinement, and Completeness

This module extends the partial correctness theorem (`sfl_correctness` in
`SpanningForestLinearization.lean`) in three clearly delimited stages:

1. **Section 1 — Primitive spanning-forest operations**: structural soundness of the
   single-edge SFL operations (`empty`, `mergeEdge`, `splitEdge`, `swapEdge`), plus the
   bulk intra-chunk reset helper `clearChunk` (used only by Section 2's chunk-refinement
   procedure, not a single-edge SFL transition).
2. **Section 2 — Chunk-level feerate diagram, single-edge split progress, and PAV +
   chunk-refinement termination**:
   * `OrderedChunkState.splitEdgeStep_diagLT` proves strict feerate-diagram improvement
     for legal back-edge-free single-edge SFL splits.
   * `OrderedChunkState.pavChunkRefine_terminates_optimal` proves finite termination of a
     **PAV + chunk-refinement** procedure (alternating PAV merge/swap normalization with
     `splitNonOptimalChunk`, which uses `clearChunk`) at a `NoMerge ∧ AllChunksOptimal`
     state yielding an `IsOptimalLinearization G`.
   * **Scope boundary**: Section 2 does *not* prove termination of Wuille's single-edge
     SFL transition loop at `NoSplit`. Specifically: (a) `splitNonOptimalChunk` uses
     `clearChunk` to delete all active edges inside a non-optimal chunk at once rather
     than performing a single-edge split; and (b) `AllChunksOptimal` does not imply
     `NoSplit` on an arbitrary spanning tree of a chunk (back-edges require
     diagram-preserving `swapEdge` pivots and an anti-cycling rule such as strongly
     feasible trees / perturbation outside the strict `ChunkDiagLT` order).
3. **Section 3 — Exact converse (`ChunkOptimal → NoSplit`) and completeness of the SFL
   characterization**: `chunkOptimal_exists_noSplit_forest` (via integer Ford-Fulkerson
   augmenting paths and cycle cancellation) reconstructs a `NoSplit` spanning forest on
   each optimal chunk, yielding `exists_noMerge_noSplit_spanningForest` and
   `sfl_characterization_total`: every finite `TxGraph G` admits a `SpanningForest G`
   satisfying `NoMerge ∧ NoSplit`, whose `chunkingToLinearization` is an
   `IsOptimalLinearization G`.

## Main definitions
* `SpanningForest.empty` — initial empty spanning forest (singleton chunks)
* `SpanningForest.mergeEdge` — single-edge SFL merge step adding a cross-chunk dependency edge
* `SpanningForest.splitEdge` — single-edge SFL split step removing an active edge
* `SpanningForest.swapEdge` — single-edge SFL tree-edge swap preserving chunks identically
* `SpanningForest.clearChunk` — bulk removal of all active edges within a chunk (for PAV
  chunk refinement; not a single-edge SFL step)
* `OrderedChunkState` — spanning forest paired with a topological ordering of its chunks
* `chunkDiag`, `ChunkDiagLE`, `ChunkDiagLT` — chunk-level feerate diagram and strict order
* `OrderedChunkState.pavMerge`, `pavSwap`, `pavNormalize` — Pool-Adjacent-Violators merge phase
* `OrderedChunkState.splitEdgeStep` — legal back-edge-free single-edge SFL split step
* `OrderedChunkState.splitNonOptimalChunk` — bulk `clearChunk`-based refinement of a non-optimal chunk

## Main theorems
* `SpanningForest.mergeEdge_chunk_eq_union`, `mergeEdge_chunkCount_lt` — merge soundness
* `SpanningForest.splitEdge_chunk_top`, `splitEdge_chunk_bot`, `splitEdge_chunkCount_gt` — split soundness
* `SpanningForest.swapEdge_chunk_eq` — swap preserves all chunks identically
* `OrderedChunkState.pavNormalize_noMerge`, `pavNormalize_diagLE` — PAV merge/swap phase restores
  `NoMerge` without lowering the feerate diagram
* `OrderedChunkState.splitEdgeStep_diagLT` — back-edge-free single-edge split strictly raises
  the feerate diagram
* `OrderedChunkState.pavChunkRefine_terminates_optimal` — PAV + chunk-refinement procedure
  (using `clearChunk`) terminates in finitely many steps at `NoMerge ∧ AllChunksOptimal`,
  yielding an `IsOptimalLinearization G`
* `chunkOptimal_exists_noSplit_forest` — exact converse of `noSplit_implies_chunkOptimal`
  (via integer max-flow / min-cut and cycle cancellation)
* `exists_noMerge_noSplit_spanningForest` — every finite DAG has a `NoMerge ∧ NoSplit` spanning forest
* `sfl_characterization_total` — total correctness / completeness of the SFL characterization
  combining `exists_noMerge_noSplit_spanningForest` with `sfl_correctness`
-/

namespace TxGraph

variable {α : Type*} [DecidableEq α]

/-! ## Section 1: Spanning Forest Primitive Steps and Soundness -/

namespace SpanningForest

variable {G : TxGraph α}

/-- The parent of an active edge belongs to its top component. -/
theorem top_mem (sf : SpanningForest G) {p c : α} (h : sf.active p c) :
    p ∈ sf.topComp p c := by
  rw [topComp, Finset.mem_sdiff]
  refine ⟨sf.chunk_mem_self (sf.active_mem_txs h).1, ?_⟩
  intro hpBot
  have hreach := sf.reflTransGen_symActiveExcl_reachable (Finset.mem_filter.mp hpBot).2
  exact sf.active_not_reachable_sdiff h hreach.symm

/-- Every vertex in `topComp p c` is connected to `p` without using `(p, c)`. -/
theorem mem_topComp_reachable_excl (sf : SpanningForest G) {p c x : α}
    (h : sf.active p c) (hx : x ∈ sf.topComp p c) :
    Relation.ReflTransGen (sf.symActiveExcl p c) p x := by
  have hxChunk : x ∈ sf.chunk p := (Finset.mem_sdiff.mp hx).1
  have hxNotBot : x ∉ sf.botComp p c := (Finset.mem_sdiff.mp hx).2
  have hconn : sf.connected p x := (sf.mem_chunk_iff.mp hxChunk).2
  -- Walk from p to x in symActive; classify vertices into reachable from p or from c via excl.
  have hcls : ∀ y, sf.connected p y →
      Relation.ReflTransGen (sf.symActiveExcl p c) p y ∨
      Relation.ReflTransGen (sf.symActiveExcl p c) c y := by
    intro y hy
    induction hy with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      by_cases hpc : (u = p ∧ v = c) ∨ (u = c ∧ v = p)
      · rcases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr Relation.ReflTransGen.refl
        · exact Or.inl Relation.ReflTransGen.refl
      · have hexcl : sf.symActiveExcl p c u v :=
          ⟨huv, fun h => hpc (Or.inl h), fun h => hpc (Or.inr h)⟩
        rcases ih with ihp | ihc
        · exact Or.inl (ihp.tail hexcl)
        · exact Or.inr (ihc.tail hexcl)
  rcases hcls x hconn with hp | hc
  · exact hp
  · exfalso
    exact hxNotBot (Finset.mem_filter.mpr ⟨hxChunk, hc⟩)

/-- `topComp p c` is characterized as vertices in `chunk p` reachable from `p` via `symActiveExcl p c`. -/
theorem mem_topComp_iff (sf : SpanningForest G) {p c x : α} (h : sf.active p c) :
    x ∈ sf.topComp p c ↔ x ∈ sf.chunk p ∧ Relation.ReflTransGen (sf.symActiveExcl p c) p x := by
  constructor
  · intro hx
    exact ⟨(Finset.mem_sdiff.mp hx).1, sf.mem_topComp_reachable_excl h hx⟩
  · rintro ⟨hxChunk, hpath⟩
    rw [topComp, Finset.mem_sdiff]
    refine ⟨hxChunk, fun hxBot => ?_⟩
    have h1 := sf.reflTransGen_symActiveExcl_reachable hpath
    have h2 := sf.reflTransGen_symActiveExcl_reachable (Finset.mem_filter.mp hxBot).2
    exact sf.active_not_reachable_sdiff h (h1.trans h2.symm)

/-! ### Initial empty spanning forest -/

/-- The empty spanning forest with no active edges. -/
def empty (G : TxGraph α) : SpanningForest G where
  active         := fun _ _ => False
  active_sub_dep := fun _ _ h => h.elim
  acyclic        := by
    intro v p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons hadj _ =>
      rw [SimpleGraph.fromRel_adj] at hadj
      exact hadj.2.elim id id

theorem empty_connected_iff {a b : α} :
    (SpanningForest.empty G).connected a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ => exact hstep.elim False.elim False.elim
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem empty_chunk (t : α) :
    (SpanningForest.empty G).chunk t = if t ∈ G.txs then {t} else ∅ := by
  ext s
  by_cases ht : t ∈ G.txs
  · simp only [ht, ↓reduceIte, mem_chunk_iff, empty_connected_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h ▸ ht, h.symm⟩⟩
  · simp only [ht, ↓reduceIte, Finset.notMem_empty, iff_false]
    rw [chunk_out_txs _ ht]; exact Finset.notMem_empty s

theorem empty_noSplit (G : TxGraph α) : NoSplit (SpanningForest.empty G) :=
  fun _ _ h => h.elim

/-! ### Number of chunks -/

/-- The finite set of distinct chunks of a spanning forest. -/
noncomputable def chunkSet (sf : SpanningForest G) : Finset (Finset α) :=
  G.txs.image sf.chunk

/-- The number of chunks (connected components within `G.txs`) of `sf`. -/
noncomputable def chunkCount (sf : SpanningForest G) : ℕ :=
  sf.chunkSet.card

/-! ### Merge step -/

/-- Helper: if a path in `sf ∪ {s(p, c)}` traverses edge `s(p, c)`, its endpoints are
    connected in `sf` to `p` and `c` respectively (in one of the two orientations). -/
private theorem path_using_added_edge {sf : SpanningForest G} {p c : α}
    {H : SimpleGraph α}
    (hH : ∀ u v, H.Adj u v → sf.symActive u v ∨ s(u, v) = s(p, c))
    {u v : α} (q : H.Walk u v) (hq : q.IsPath) (he : s(p, c) ∈ q.edges) :
    (sf.connected u p ∧ sf.connected c v) ∨ (sf.connected u c ∧ sf.connected p v) := by
  induction q with
  | nil => simp at he
  | @cons a b d hab q' ih =>
    have hq' : q'.IsPath := hq.of_cons
    have ha_not_in : a ∉ q'.support := (List.nodup_cons.mp hq.support_nodup).1
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | he'
    · -- First edge is s(p, c); remaining walk q' cannot visit a, hence cannot use s(p, c).
      have hq'_sf : sf.connected b d := by
        have hno : ∀ x y, s(x, y) ∈ q'.edges → sf.symActive x y := by
          intro x y hxy
          have hxy_adj : H.Adj x y := q'.adj_of_mem_edges hxy
          rcases hH x y hxy_adj with hsf | hpc_eq
          · exact hsf
          · exfalso
            have ha_mem : a ∈ s(p, c) := by rw [heq]; simp
            rw [← hpc_eq] at ha_mem
            rcases Sym2.mem_iff.mp ha_mem with rfl | rfl
            · exact ha_not_in (q'.fst_mem_support_of_mem_edges hxy)
            · exact ha_not_in (q'.snd_mem_support_of_mem_edges hxy)
        clear ih heq hq ha_not_in hab
        induction q' with
        | nil => exact Relation.ReflTransGen.refl
        | @cons x y z hxy q'' ih'' =>
          have hstep := hno x y (by simp)
          exact Relation.ReflTransGen.head hstep
            (ih'' (hq'.of_cons) (fun u w huw => hno u w (by simp [huw])))
      have heq' : (a = p ∧ b = c) ∨ (a = c ∧ b = p) := by
        simpa [Sym2.eq, Sym2.rel_iff'] using heq.symm
      rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨sf.connected_refl a, hq'_sf⟩
      · exact Or.inr ⟨sf.connected_refl a, hq'_sf⟩
    · -- First edge is not s(p, c) (since q is a path, edges are nodup)
      have hab_ne : s(a, b) ≠ s(p, c) := by
        intro heq
        have hnd := hq.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 (heq ▸ he')
      have hab_sf : sf.symActive a b := (hH a b hab).resolve_right hab_ne
      rcases ih hq' he' with ⟨hbp, hcd⟩ | ⟨hbc, hpd⟩
      · exact Or.inl ⟨Relation.ReflTransGen.head hab_sf hbp, hcd⟩
      · exact Or.inr ⟨Relation.ReflTransGen.head hab_sf hbc, hpd⟩

/-- **SFL Merge Step**: adding a dependency edge `(p, c)` between two disconnected
    transactions produces a valid `SpanningForest G`. -/
def mergeEdge (sf : SpanningForest G) {p c : α}
    (hdep : G.dep p c) (hnc : ¬ sf.connected p c) : SpanningForest G where
  active a b := sf.active a b ∨ (a = p ∧ b = c)
  active_sub_dep := by
    intro a b hab
    rcases hab with h | ⟨rfl, rfl⟩
    · exact sf.active_sub_dep a b h
    · exact hdep
  acyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro a b hadj
    rw [SimpleGraph.isBridge_iff]
    refine ⟨hadj, ?_⟩
    set G' := SimpleGraph.fromRel (fun x y => sf.active x y ∨ (x = p ∧ y = c))
    intro hreach
    obtain ⟨w⟩ := hreach
    set q := w.toPath
    have hq_path : q.val.IsPath := q.property
    have hH : ∀ u v, (G' \ SimpleGraph.fromEdgeSet {s(a, b)}).Adj u v →
        sf.symActive u v ∨ s(u, v) = s(p, c) := by
      intro u v huv
      have h1 := huv.1
      rw [SimpleGraph.fromRel_adj] at h1
      rcases h1 with ⟨_, (h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩)⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Sym2.eq_swap)
    by_cases hpc_in : s(p, c) ∈ q.val.edges
    · -- Walk uses s(p, c): implies a and b are connected to p and c in sf.
      -- First, s(a, b) ≠ s(p, c) because s(a, b) is removed from G' \ {s(a, b)}.
      have hab_ne_pc : s(a, b) ≠ s(p, c) := by
        intro heq
        have hadj_pc : (G' \ SimpleGraph.fromEdgeSet {s(a, b)}).Adj p c := by
          have := q.val.adj_of_mem_edges hpc_in
          simpa using this
        have hnot := hadj_pc.2
        simp [SimpleGraph.fromEdgeSet_adj, heq, show p ≠ c from fun h => hnc (h ▸ sf.connected_refl p)] at hnot
      have hab_sf : sf.symActive a b := by
        have hadj' := hadj
        rw [SimpleGraph.fromRel_adj] at hadj'
        rcases hadj' with ⟨_, (h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩)⟩
        · exact Or.inl h
        · exact absurd rfl hab_ne_pc
        · exact Or.inr h
        · exact absurd Sym2.eq_swap hab_ne_pc
      rcases path_using_added_edge hH q.val hq_path hpc_in with ⟨hap, hcb⟩ | ⟨hac, hpb⟩
      · exact hnc ((sf.connected_symm hap).trans (Relation.ReflTransGen.head hab_sf (sf.connected_symm hcb)))
      · exact hnc (hpb.trans (Relation.ReflTransGen.head (sf.symActive_symm hab_sf) hac))
    · -- Walk does not use s(p, c): it lives entirely in sf.toSimpleGraph \ {s(a, b)}.
      have hsf_reach : (sf.toSimpleGraph \ SimpleGraph.fromEdgeSet {s(a, b)}).Reachable a b := by
        have hstep : ∀ u v, s(u, v) ∈ q.val.edges →
            (sf.toSimpleGraph \ SimpleGraph.fromEdgeSet {s(a, b)}).Adj u v := by
          intro u v huv
          have huv' := q.val.adj_of_mem_edges huv
          have hsf : sf.symActive u v :=
            (hH u v huv').resolve_right (fun heq => hpc_in (heq ▸ huv))
          exact ⟨sf.symActive_iff_adj.mp hsf, huv'.2⟩
        have hwalk_reach : ∀ {x y} (r : (G' \ SimpleGraph.fromEdgeSet {s(a, b)}).Walk x y),
            (∀ u v, s(u, v) ∈ r.edges →
              (sf.toSimpleGraph \ SimpleGraph.fromEdgeSet {s(a, b)}).Adj u v) →
            (sf.toSimpleGraph \ SimpleGraph.fromEdgeSet {s(a, b)}).Reachable x y := by
          intro x y r hr
          induction r with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u v z huv r' ihr =>
            exact (SimpleGraph.Adj.reachable (hr u v (by simp))).trans
              (ihr (fun a' b' hab' => hr a' b' (by simp [hab'])))
        exact hwalk_reach q.val hstep
      -- If s(a, b) = s(p, c), then hsf_reach gives sf.connected p c (contradiction).
      by_cases hab_pc : s(a, b) = s(p, c)
      · have hsf_conn : sf.connected a b := by
          have hle : sf.toSimpleGraph \ SimpleGraph.fromEdgeSet {s(a, b)} ≤ sf.toSimpleGraph :=
            fun _ _ h => h.1
          have hr : sf.toSimpleGraph.Reachable a b := hsf_reach.mono hle
          exact ((SimpleGraph.reachable_iff_reflTransGen ..).mp hr).mono
            (fun _ _ h => sf.symActive_iff_adj.mpr h)
        have : (a = p ∧ b = c) ∨ (a = c ∧ b = p) := by
          simpa [Sym2.eq, Sym2.rel_iff'] using hab_pc
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnc hsf_conn
        · exact hnc (sf.connected_symm hsf_conn)
      · have hab_sf : sf.symActive a b := by
          have hadj' := hadj
          rw [SimpleGraph.fromRel_adj] at hadj'
          rcases hadj' with ⟨_, (h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩)⟩
          · exact Or.inl h
          · exact absurd rfl hab_pc
          · exact Or.inr h
          · exact absurd Sym2.eq_swap hab_pc
        exact (SimpleGraph.isBridge_iff.mp
          (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp sf.acyclic
            (sf.symActive_iff_adj.mp hab_sf))).2 hsf_reach

theorem mergeEdge_connected_iff (sf : SpanningForest G) {p c : α}
    (hdep : G.dep p c) (hnc : ¬ sf.connected p c) (u v : α) :
    (sf.mergeEdge hdep hnc).connected u v ↔
      sf.connected u v ∨
      (sf.connected u p ∧ sf.connected c v) ∨
      (sf.connected u c ∧ sf.connected p v) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (sf.connected_refl u)
    | @tail x y _ hxy ih =>
      have hxy' : sf.symActive x y ∨ (x = p ∧ y = c) ∨ (x = c ∧ y = p) := by
        rcases hxy with (h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      rcases hxy' with hsf | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hux | ⟨hup, hcx⟩ | ⟨huc, hpx⟩
        · exact Or.inl (hux.tail hsf)
        · exact Or.inr (Or.inl ⟨hup, hcx.tail hsf⟩)
        · exact Or.inr (Or.inr ⟨huc, hpx.tail hsf⟩)
      · rcases ih with hup | ⟨hup, _⟩ | ⟨huc, _⟩
        · exact Or.inr (Or.inl ⟨hup, sf.connected_refl y⟩)
        · exact Or.inr (Or.inl ⟨hup, sf.connected_refl y⟩)
        · exact Or.inl huc
      · rcases ih with huc | ⟨hup, _⟩ | ⟨huc, _⟩
        · exact Or.inr (Or.inr ⟨huc, sf.connected_refl y⟩)
        · exact Or.inl hup
        · exact Or.inr (Or.inr ⟨huc, sf.connected_refl y⟩)
  · intro h
    have hmono : ∀ a b, sf.connected a b → (sf.mergeEdge hdep hnc).connected a b :=
      fun _ _ hab => hab.mono fun _ _ s => s.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
    have hpc : (sf.mergeEdge hdep hnc).connected p c :=
      Relation.ReflTransGen.single (Or.inl (Or.inr ⟨rfl, rfl⟩))
    rcases h with huv | ⟨hup, hcv⟩ | ⟨huc, hpv⟩
    · exact hmono u v huv
    · exact (hmono u p hup).trans (hpc.trans (hmono c v hcv))
    · exact (hmono u c huc).trans ((connected_symm _ hpc).trans (hmono p v hpv))

/-- Merging `(p, c)` replaces `chunk p` and `chunk c` with their union. -/
theorem mergeEdge_chunk_eq_union (sf : SpanningForest G) {p c : α}
    (hdep : G.dep p c) (hnc : ¬ sf.connected p c) {t : α}
    (ht : t ∈ sf.chunk p ∪ sf.chunk c) :
    (sf.mergeEdge hdep hnc).chunk t = sf.chunk p ∪ sf.chunk c := by
  ext s
  simp only [mem_chunk_iff, Finset.mem_union, mergeEdge_connected_iff]
  rcases Finset.mem_union.mp ht with htp | htc
  · have hconn_tp : sf.connected t p := sf.connected_symm (sf.mem_chunk_iff.mp htp).2
    constructor
    · rintro ⟨hsG, hts | ⟨_, hcs⟩ | ⟨htc', _⟩⟩
      · exact Or.inl ⟨hsG, (sf.connected_symm hconn_tp).trans hts⟩
      · exact Or.inr ⟨hsG, hcs⟩
      · exact absurd ((sf.connected_symm hconn_tp).trans htc') hnc
    · rintro (⟨hsG, hps⟩ | ⟨hsG, hcs⟩)
      · exact ⟨hsG, Or.inl (hconn_tp.trans hps)⟩
      · exact ⟨hsG, Or.inr (Or.inl ⟨hconn_tp, hcs⟩)⟩
  · have hconn_tc : sf.connected t c := sf.connected_symm (sf.mem_chunk_iff.mp htc).2
    constructor
    · rintro ⟨hsG, hts | ⟨htp', _⟩ | ⟨_, hps⟩⟩
      · exact Or.inr ⟨hsG, (sf.connected_symm hconn_tc).trans hts⟩
      · exact absurd ((sf.connected_symm htp').trans hconn_tc) hnc
      · exact Or.inl ⟨hsG, hps⟩
    · rintro (⟨hsG, hps⟩ | ⟨hsG, hcs⟩)
      · exact ⟨hsG, Or.inr (Or.inr ⟨hconn_tc, hps⟩)⟩
      · exact ⟨hsG, Or.inl (hconn_tc.trans hcs)⟩

/-- Merging `(p, c)` leaves all chunks other than `chunk p` and `chunk c` unchanged. -/
theorem mergeEdge_chunk_other (sf : SpanningForest G) {p c : α}
    (hdep : G.dep p c) (hnc : ¬ sf.connected p c) {t : α}
    (ht : t ∉ sf.chunk p ∪ sf.chunk c) :
    (sf.mergeEdge hdep hnc).chunk t = sf.chunk t := by
  by_cases htG : t ∈ G.txs
  · have htp : ¬ sf.connected t p := fun h =>
      ht (Finset.mem_union.mpr (Or.inl (sf.mem_chunk_iff.mpr ⟨htG, sf.connected_symm h⟩)))
    have htc : ¬ sf.connected t c := fun h =>
      ht (Finset.mem_union.mpr (Or.inr (sf.mem_chunk_iff.mpr ⟨htG, sf.connected_symm h⟩)))
    ext s
    simp only [mem_chunk_iff, mergeEdge_connected_iff]
    exact ⟨fun ⟨hsG, h⟩ => ⟨hsG, h.elim id (fun h' => h'.elim (fun ⟨h1, _⟩ => absurd h1 htp)
            (fun ⟨h1, _⟩ => absurd h1 htc))⟩,
           fun ⟨hsG, h⟩ => ⟨hsG, Or.inl h⟩⟩
  · rw [chunk_out_txs _ htG, chunk_out_txs _ htG]

/-- Merging `(p, c)` strictly decreases the chunk count by 1. -/
theorem mergeEdge_chunkCount_lt (sf : SpanningForest G) {p c : α}
    (hdep : G.dep p c) (hnc : ¬ sf.connected p c) :
    (sf.mergeEdge hdep hnc).chunkCount < sf.chunkCount := by
  have hpG : p ∈ G.txs := (G.dep_mem p c hdep).1
  have hcG : c ∈ G.txs := (G.dep_mem p c hdep).2
  have hpc_ne : sf.chunk p ≠ sf.chunk c := fun heq =>
    hnc (sf.mem_chunk_iff.mp (heq ▸ sf.chunk_mem_self hcG)).2
  have hmem_p : sf.chunk p ∈ sf.chunkSet := Finset.mem_image_of_mem _ hpG
  have hmem_c : sf.chunk c ∈ sf.chunkSet := Finset.mem_image_of_mem _ hcG
  -- Show chunkSet (mergeEdge) = insert (chunk p ∪ chunk c) (chunkSet.erase (chunk p) |>.erase (chunk c))
  set S' := (sf.chunkSet.erase (sf.chunk p)).erase (sf.chunk c)
  have hUnion_not_mem : sf.chunk p ∪ sf.chunk c ∉ S' := by
    intro hmem
    have hmem_orig : sf.chunk p ∪ sf.chunk c ∈ sf.chunkSet :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    obtain ⟨u, huG, huEq⟩ := Finset.mem_image.mp hmem_orig
    have hp_in : p ∈ sf.chunk u := huEq ▸ Finset.mem_union_left _ (sf.chunk_mem_self hpG)
    have hc_in : c ∈ sf.chunk u := huEq ▸ Finset.mem_union_right _ (sf.chunk_mem_self hcG)
    exact hnc ((sf.connected_symm (sf.mem_chunk_iff.mp hp_in).2).trans
      (sf.mem_chunk_iff.mp hc_in).2)
  have hset_eq : (sf.mergeEdge hdep hnc).chunkSet = insert (sf.chunk p ∪ sf.chunk c) S' := by
    ext C
    simp only [chunkSet, Finset.mem_image, Finset.mem_insert, S', Finset.mem_erase]
    constructor
    · rintro ⟨t, htG, rfl⟩
      by_cases ht : t ∈ sf.chunk p ∪ sf.chunk c
      · exact Or.inl (sf.mergeEdge_chunk_eq_union hdep hnc ht)
      · right
        rw [sf.mergeEdge_chunk_other hdep hnc ht]
        refine ⟨fun heq => ht (Finset.mem_union_right _ (heq ▸ sf.chunk_mem_self htG)),
                fun heq => ht (Finset.mem_union_left _ (heq ▸ sf.chunk_mem_self htG)),
                t, htG, rfl⟩
    · rintro (rfl | ⟨hne_c, hne_p, t, htG, rfl⟩)
      · exact ⟨p, hpG, sf.mergeEdge_chunk_eq_union hdep hnc
          (Finset.mem_union_left _ (sf.chunk_mem_self hpG))⟩
      · have ht : t ∉ sf.chunk p ∪ sf.chunk c := by
          intro hmem
          rcases Finset.mem_union.mp hmem with htp | htc
          · exact hne_p (sf.chunk_eq_of_connected (sf.mem_chunk_iff.mp htp).2).symm
          · exact hne_c (sf.chunk_eq_of_connected (sf.mem_chunk_iff.mp htc).2).symm
        exact ⟨t, htG, sf.mergeEdge_chunk_other hdep hnc ht⟩
  have hc_mem_er : sf.chunk c ∈ sf.chunkSet.erase (sf.chunk p) :=
    Finset.mem_erase.mpr ⟨hpc_ne.symm, hmem_c⟩
  have hcard_S' : S'.card + 2 = sf.chunkSet.card := by
    have h1 : S'.card + 1 = (sf.chunkSet.erase (sf.chunk p)).card :=
      Finset.card_erase_add_one hc_mem_er
    have h2 : (sf.chunkSet.erase (sf.chunk p)).card + 1 = sf.chunkSet.card :=
      Finset.card_erase_add_one hmem_p
    omega
  rw [chunkCount, chunkCount, hset_eq, Finset.card_insert_of_notMem hUnion_not_mem]
  omega

/-! ### Split step -/

/-- **SFL Split Step**: removing an active edge `(p, c)` produces a valid `SpanningForest G`. -/
def splitEdge (sf : SpanningForest G) {p c : α} (_hact : sf.active p c) : SpanningForest G where
  active a b := sf.active a b ∧ ¬(a = p ∧ b = c)
  active_sub_dep := fun a b h => sf.active_sub_dep a b h.1
  acyclic := by
    intro v w hw
    have hle : SimpleGraph.fromRel (fun a b => sf.active a b ∧ ¬(a = p ∧ b = c)) ≤
        sf.toSimpleGraph := by
      intro a b hab
      rw [SimpleGraph.fromRel_adj] at hab
      rw [toSimpleGraph, SimpleGraph.fromRel_adj]
      exact ⟨hab.1, hab.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
    exact sf.acyclic (w.mapLe hle) (hw.mapLe hle)

theorem splitEdge_symActive_iff (sf : SpanningForest G) {p c : α} (hact : sf.active p c)
    (a b : α) :
    (sf.splitEdge hact).symActive a b ↔ sf.symActiveExcl p c a b := by
  simp only [symActive, symActiveExcl, splitEdge]
  constructor
  · rintro (⟨h, hne⟩ | ⟨h, hne⟩)
    · refine ⟨Or.inl h, hne, ?_⟩
      rintro ⟨rfl, rfl⟩
      exact G.acyclic a ((Relation.TransGen.single (sf.active_sub_dep a b h)).trans
        (Relation.TransGen.single (sf.active_sub_dep b a hact)))
    · refine ⟨Or.inr h, ?_, fun ⟨ha, hb⟩ => hne ⟨hb, ha⟩⟩
      rintro ⟨rfl, rfl⟩
      exact G.acyclic a ((Relation.TransGen.single (sf.active_sub_dep a b hact)).trans
        (Relation.TransGen.single (sf.active_sub_dep b a h)))
  · rintro ⟨h | h, h1, h2⟩
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, fun ⟨hb, ha⟩ => h2 ⟨ha, hb⟩⟩

theorem splitEdge_connected_iff (sf : SpanningForest G) {p c : α} (hact : sf.active p c)
    (a b : α) :
    (sf.splitEdge hact).connected a b ↔ Relation.ReflTransGen (sf.symActiveExcl p c) a b := by
  have heq : (sf.splitEdge hact).symActive = sf.symActiveExcl p c := by
    funext x y; exact propext (sf.splitEdge_symActive_iff hact x y)
  simp only [connected, heq]

/-- In `sf.splitEdge hact`, every vertex in `botComp p c` has chunk `botComp p c`. -/
theorem splitEdge_chunk_bot (sf : SpanningForest G) {p c : α} (hact : sf.active p c)
    {t : α} (ht : t ∈ sf.botComp p c) :
    (sf.splitEdge hact).chunk t = sf.botComp p c := by
  have hct : Relation.ReflTransGen (sf.symActiveExcl p c) c t := (Finset.mem_filter.mp ht).2
  ext s
  simp only [mem_chunk_iff, splitEdge_connected_iff, botComp, Finset.mem_filter]
  constructor
  · rintro ⟨hsG, hts⟩
    have hcs := hct.trans hts
    have hps : sf.connected p s :=
      (Relation.ReflTransGen.single (r := sf.symActive) (Or.inl hact)).trans
        (hcs.mono fun _ _ h => h.1)
    exact ⟨⟨hsG, hps⟩, hcs⟩
  · rintro ⟨⟨hsG, _⟩, hcs⟩
    exact ⟨hsG, (sf.reflTransGen_symActiveExcl_symm hct).trans hcs⟩

/-- In `sf.splitEdge hact`, every vertex in `topComp p c` has chunk `topComp p c`. -/
theorem splitEdge_chunk_top (sf : SpanningForest G) {p c : α} (hact : sf.active p c)
    {t : α} (ht : t ∈ sf.topComp p c) :
    (sf.splitEdge hact).chunk t = sf.topComp p c := by
  have hpt : Relation.ReflTransGen (sf.symActiveExcl p c) p t :=
    sf.mem_topComp_reachable_excl hact ht
  ext s
  rw [mem_chunk_iff, splitEdge_connected_iff, sf.mem_topComp_iff hact, mem_chunk_iff]
  constructor
  · rintro ⟨hsG, hts⟩
    have hps_excl := hpt.trans hts
    exact ⟨⟨hsG, hps_excl.mono fun _ _ h => h.1⟩, hps_excl⟩
  · rintro ⟨⟨hsG, _⟩, hps_excl⟩
    exact ⟨hsG, (sf.reflTransGen_symActiveExcl_symm hpt).trans hps_excl⟩

/-- In `sf.splitEdge hact`, vertices outside `chunk p` keep their exact same chunk. -/
theorem splitEdge_chunk_other (sf : SpanningForest G) {p c : α} (hact : sf.active p c)
    {t : α} (ht : t ∉ sf.chunk p) :
    (sf.splitEdge hact).chunk t = sf.chunk t := by
  by_cases htG : t ∈ G.txs
  · ext s
    simp only [mem_chunk_iff, splitEdge_connected_iff]
    constructor
    · rintro ⟨hsG, hts⟩; exact ⟨hsG, hts.mono fun _ _ h => h.1⟩
    · rintro ⟨hsG, hts⟩
      refine ⟨hsG, ?_⟩
      -- No step along a symActive path starting at t ∉ chunk p can touch p.
      have hlift : ∀ x, sf.connected t x →
          Relation.ReflTransGen (sf.symActiveExcl p c) t x := by
        intro x htx
        induction htx with
        | refl => exact Relation.ReflTransGen.refl
        | @tail u v htu huv ih =>
          have hu_ne : u ≠ p := fun h => by
            subst h; exact ht (sf.mem_chunk_iff.mpr ⟨htG, sf.connected_symm htu⟩)
          have hv_ne : v ≠ p := fun h => by
            subst h; exact ht (sf.mem_chunk_iff.mpr ⟨htG, sf.connected_symm (htu.tail huv)⟩)
          exact ih.tail ⟨huv, fun ⟨h, _⟩ => hu_ne h, fun ⟨_, h⟩ => hv_ne h⟩
      exact hlift s hts
  · rw [chunk_out_txs _ htG, chunk_out_txs _ htG]

/-- Splitting an active edge strictly increases the chunk count by 1. -/
theorem splitEdge_chunkCount_gt (sf : SpanningForest G) {p c : α} (hact : sf.active p c) :
    sf.chunkCount < (sf.splitEdge hact).chunkCount := by
  have hpG : p ∈ G.txs := (sf.active_mem_txs hact).1
  have hcG : c ∈ G.txs := (sf.active_mem_txs hact).2
  have hnc : ¬ (sf.splitEdge hact).connected p c := by
    rw [splitEdge_connected_iff]
    intro h
    exact sf.active_not_reachable_sdiff hact (sf.reflTransGen_symActiveExcl_reachable h)
  -- Re-merging (p, c) into splitEdge recovers the exact same chunking!
  have hback : ((sf.splitEdge hact).mergeEdge (sf.active_sub_dep p c hact) hnc).chunkSet =
      sf.chunkSet := by
    ext C
    simp only [chunkSet, Finset.mem_image]
    constructor
    · rintro ⟨t, htG, rfl⟩
      refine ⟨t, htG, ?_⟩
      by_cases ht : t ∈ sf.chunk p
      · have ht' : t ∈ (sf.splitEdge hact).chunk p ∪ (sf.splitEdge hact).chunk c := by
          rw [sf.splitEdge_chunk_top hact (sf.top_mem hact),
              sf.splitEdge_chunk_bot hact (sf.bot_mem hact), sf.comp_union hact]
          exact ht
        rw [mergeEdge_chunk_eq_union _ _ _ ht',
            sf.splitEdge_chunk_top hact (sf.top_mem hact),
            sf.splitEdge_chunk_bot hact (sf.bot_mem hact), sf.comp_union hact,
            (sf.chunk_eq_of_connected (sf.mem_chunk_iff.mp ht).2).symm]
      · have ht' : t ∉ (sf.splitEdge hact).chunk p ∪ (sf.splitEdge hact).chunk c := by
          rw [sf.splitEdge_chunk_top hact (sf.top_mem hact),
              sf.splitEdge_chunk_bot hact (sf.bot_mem hact), sf.comp_union hact]
          exact ht
        rw [mergeEdge_chunk_other _ _ _ ht', sf.splitEdge_chunk_other hact ht]
    · rintro ⟨t, htG, rfl⟩
      refine ⟨t, htG, ?_⟩
      by_cases ht : t ∈ sf.chunk p
      · have ht' : t ∈ (sf.splitEdge hact).chunk p ∪ (sf.splitEdge hact).chunk c := by
          rw [sf.splitEdge_chunk_top hact (sf.top_mem hact),
              sf.splitEdge_chunk_bot hact (sf.bot_mem hact), sf.comp_union hact]
          exact ht
        rw [mergeEdge_chunk_eq_union _ _ _ ht',
            sf.splitEdge_chunk_top hact (sf.top_mem hact),
            sf.splitEdge_chunk_bot hact (sf.bot_mem hact), sf.comp_union hact,
            (sf.chunk_eq_of_connected (sf.mem_chunk_iff.mp ht).2).symm]
      · have ht' : t ∉ (sf.splitEdge hact).chunk p ∪ (sf.splitEdge hact).chunk c := by
          rw [sf.splitEdge_chunk_top hact (sf.top_mem hact),
              sf.splitEdge_chunk_bot hact (sf.bot_mem hact), sf.comp_union hact]
          exact ht
        rw [mergeEdge_chunk_other _ _ _ ht', sf.splitEdge_chunk_other hact ht]
  have hlt := (sf.splitEdge hact).mergeEdge_chunkCount_lt (sf.active_sub_dep p c hact) hnc
  rwa [chunkCount, hback] at hlt

/-! ### Edge swap step -/

/-- Helper: in `sf.splitEdge hact`, a vertex in `botComp p c` is disconnected from
    a vertex in `topComp p c`. -/
theorem splitEdge_not_connected_bot_top (sf : SpanningForest G) {p c x y : α}
    (hact : sf.active p c) (hx : x ∈ sf.botComp p c) (hy : y ∈ sf.topComp p c) :
    ¬ (sf.splitEdge hact).connected x y := by
  intro hconn
  have hchunk : (sf.splitEdge hact).chunk x = (sf.splitEdge hact).chunk y :=
    chunk_eq_of_connected _ hconn
  rw [sf.splitEdge_chunk_bot hact hx, sf.splitEdge_chunk_top hact hy] at hchunk
  have hy_bot : y ∈ sf.botComp p c := hchunk ▸ hy
  exact Finset.disjoint_left.mp (sf.comp_disj hact) hy hy_bot

/-- **SFL Edge Swap Step**: replacing an active edge `(p, c)` with a dependency edge `(x, y)`
    connecting `botComp p c` back to `topComp p c` produces a valid `SpanningForest G`. -/
def swapEdge (sf : SpanningForest G) {p c x y : α}
    (hact : sf.active p c) (hdep : G.dep x y)
    (hx : x ∈ sf.botComp p c) (hy : y ∈ sf.topComp p c) : SpanningForest G :=
  (sf.splitEdge hact).mergeEdge hdep (sf.splitEdge_not_connected_bot_top hact hx hy)

/-- Swapping `(p, c)` for `(x, y)` across `botComp p c` and `topComp p c` preserves
    every chunk identically. -/
theorem swapEdge_chunk_eq (sf : SpanningForest G) {p c x y : α}
    (hact : sf.active p c) (hdep : G.dep x y)
    (hx : x ∈ sf.botComp p c) (hy : y ∈ sf.topComp p c) (t : α) :
    (sf.swapEdge hact hdep hx hy).chunk t = sf.chunk t := by
  have hunion : (sf.splitEdge hact).chunk x ∪ (sf.splitEdge hact).chunk y = sf.chunk p := by
    rw [sf.splitEdge_chunk_bot hact hx, sf.splitEdge_chunk_top hact hy,
        Finset.union_comm, sf.comp_union hact]
  by_cases ht : t ∈ sf.chunk p
  · rw [swapEdge, mergeEdge_chunk_eq_union _ _ _ (hunion ▸ ht), hunion]
    exact sf.chunk_eq_of_connected (sf.mem_chunk_iff.mp ht).2
  · rw [swapEdge, mergeEdge_chunk_other _ _ _ (hunion ▸ ht), sf.splitEdge_chunk_other hact ht]

/-- Swapping an active edge preserves the induced `Chunking` identically. -/
theorem swapEdge_chunking_eq (sf : SpanningForest G) {p c x y : α}
    (hact : sf.active p c) (hdep : G.dep x y)
    (hx : x ∈ sf.botComp p c) (hy : y ∈ sf.topComp p c) :
    chunking_of_spanning_forest (sf.swapEdge hact hdep hx hy) =
    chunking_of_spanning_forest sf := by
  have hfun : (sf.swapEdge hact hdep hx hy).chunk = sf.chunk :=
    funext (sf.swapEdge_chunk_eq hact hdep hx hy)
  simp only [chunking_of_spanning_forest]
  congr 1

/-! ### Bulk removal of all active edges within a single chunk (chunk-refinement helper) -/

/-- Remove all active edges whose endpoints lie inside `C`.
    Note: this is a bulk chunk-reset operation used by `OrderedChunkState.splitNonOptimalChunk`,
    not a single-edge SFL transition. -/
def clearChunk (sf : SpanningForest G) (C : Finset α) : SpanningForest G where
  active a b := sf.active a b ∧ ¬(a ∈ C ∧ b ∈ C)
  active_sub_dep := fun a b h => sf.active_sub_dep a b h.1
  acyclic := by
    intro v w hw
    have hle : SimpleGraph.fromRel (fun a b => sf.active a b ∧ ¬(a ∈ C ∧ b ∈ C)) ≤
        sf.toSimpleGraph := by
      intro a b hab
      rw [SimpleGraph.fromRel_adj] at hab
      rw [toSimpleGraph, SimpleGraph.fromRel_adj]
      exact ⟨hab.1, hab.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
    exact sf.acyclic (w.mapLe hle) (hw.mapLe hle)

/-- Inside a chunk `C = sf.chunk t₀`, `clearChunk C` leaves every vertex as a singleton chunk. -/
theorem clearChunk_chunk_mem (sf : SpanningForest G) {t₀ x : α}
    (_ht₀ : t₀ ∈ G.txs) (hx : x ∈ sf.chunk t₀) :
    (sf.clearChunk (sf.chunk t₀)).chunk x = {x} := by
  have hxG : x ∈ G.txs := sf.chunk_sub_txs t₀ hx
  ext s
  simp only [mem_chunk_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hconn⟩
    have hEq : ∀ y, (sf.clearChunk (sf.chunk t₀)).connected x y → y = x := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail u v _ huv ih =>
        subst ih
        exfalso
        rcases huv with ⟨hact, hnot⟩ | ⟨hact, hnot⟩
        · have hv : v ∈ sf.chunk t₀ := by
            have := sf.active_intra hact
            have hx_eq := sf.chunk_eq_of_connected (sf.mem_chunk_iff.mp hx).2
            rw [hx_eq, this]
            exact sf.chunk_mem_self (sf.active_mem_txs hact).2
          exact hnot ⟨hx, hv⟩
        · have hv : v ∈ sf.chunk t₀ := by
            have := sf.active_intra hact
            have hx_eq := sf.chunk_eq_of_connected (sf.mem_chunk_iff.mp hx).2
            rw [hx_eq, ← this]
            exact sf.chunk_mem_self (sf.active_mem_txs hact).1
          exact hnot ⟨hv, hx⟩
    exact hEq s hconn
  · rintro rfl
    exact ⟨hxG, Relation.ReflTransGen.refl⟩

/-- Outside a chunk `C = sf.chunk t₀`, `clearChunk C` preserves all chunks unchanged. -/
theorem clearChunk_chunk_not_mem (sf : SpanningForest G) {t₀ x : α}
    (hx : x ∉ sf.chunk t₀) :
    (sf.clearChunk (sf.chunk t₀)).chunk x = sf.chunk x := by
  by_cases hxG : x ∈ G.txs
  · ext s
    simp only [mem_chunk_iff]
    constructor
    · rintro ⟨hsG, hconn⟩
      exact ⟨hsG, hconn.mono fun _ _ h => h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
    · rintro ⟨hsG, hconn⟩
      refine ⟨hsG, ?_⟩
      have hlift : ∀ y, sf.connected x y → (sf.clearChunk (sf.chunk t₀)).connected x y := by
        intro y hy
        induction hy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail u v hxu huv ih =>
          have hu_not : u ∉ sf.chunk t₀ := fun huC =>
            hx (sf.mem_chunk_iff.mpr ⟨hxG,
              (sf.mem_chunk_iff.mp huC).2.trans (sf.connected_symm hxu)⟩)
          have hv_not : v ∉ sf.chunk t₀ := fun hvC =>
            hx (sf.mem_chunk_iff.mpr ⟨hxG,
              (sf.mem_chunk_iff.mp hvC).2.trans (sf.connected_symm (hxu.tail huv))⟩)
          rcases huv with h | h
          · exact ih.tail (Or.inl ⟨h, fun ⟨hu, _⟩ => hu_not hu⟩)
          · exact ih.tail (Or.inr ⟨h, fun ⟨hv, _⟩ => hv_not hv⟩)
      exact hlift s hconn
  · rw [chunk_out_txs _ hxG, chunk_out_txs _ hxG]

end SpanningForest

/-! ## Section 2: Chunk-Level Feerate Diagram, Single-Edge Split Progress, and PAV + Chunk Refinement

This section defines the chunk-level feerate diagram `chunkDiag` and strict order `ChunkDiagLT`
on `OrderedChunkState G`, proves:
* PAV merge/swap normalization (`pavNormalize_noMerge`, `pavNormalize_diagLE`),
* strict diagram progress for a legal back-edge-free single-edge SFL split (`splitEdgeStep_diagLT`),
* finite termination of the PAV + chunk-refinement procedure (`pavChunkRefine_terminates_optimal`)
  at a `NoMerge ∧ AllChunksOptimal` state yielding an `IsOptimalLinearization G`.

**Scope note on Wuille's single-edge SFL loop**:
* `pavChunkRefine_terminates_optimal` uses `splitNonOptimalChunk` (which calls `clearChunk` to
  delete all active edges in a non-optimal chunk at once) rather than single-edge SFL splits
  (for example, on `a → b ← c` with fees `(4, 0, 0)` and both edges active, `clearChunk` deletes
  both edges at once, whereas single-edge SFL splits only `a → b` and retains `c → b`).
* `pavChunkRefine_terminates_optimal` stops at `NoMerge ∧ AllChunksOptimal`, which does **not**
  imply `NoSplit` on an arbitrary spanning tree of a chunk (for example, on `a → b, b → c, a → c`
  with fees `(0, 1, 5)` and active edges `a → b, a → c`, the chunk is `ChunkOptimal` with rate
  `2`, yet `a → b` violates `NoSplit` with `topComp = {a, c}` of rate `5/2 > 1 = rate({b})` and
  back-edge `b → c`). Handling diagram-preserving `swapEdge` pivots under back-edges requires an
  anti-cycling rule (e.g., strongly feasible trees / perturbation) outside `ChunkDiagLT`.
  Section 3 instead establishes existence of a `NoMerge ∧ NoSplit` forest via the exact converse
  `chunkOptimal_exists_noSplit_forest`. -/

/-! ### Chunk-level prefix points and feerate diagram -/

/-- Cumulative size of the first `k` chunks in a chunk list `cs`. -/
def chunkPrefixSize (G : TxGraph α) (cs : List (Finset α)) (k : ℕ) : ℕ :=
  ((cs.take k).map G.totalSize).sum

/-- Cumulative fee of the first `k` chunks in a chunk list `cs`. -/
def chunkPrefixFee (G : TxGraph α) (cs : List (Finset α)) (k : ℕ) : ℕ :=
  ((cs.take k).map G.totalFee).sum

@[simp] theorem chunkPrefixSize_zero (G : TxGraph α) (cs : List (Finset α)) :
    G.chunkPrefixSize cs 0 = 0 := by
  simp [chunkPrefixSize]

@[simp] theorem chunkPrefixFee_zero (G : TxGraph α) (cs : List (Finset α)) :
    G.chunkPrefixFee cs 0 = 0 := by
  simp [chunkPrefixFee]

theorem chunkPrefixSize_mono (G : TxGraph α) (cs : List (Finset α)) {j k : ℕ} (hjk : j ≤ k) :
    G.chunkPrefixSize cs j ≤ G.chunkPrefixSize cs k := by
  simp only [chunkPrefixSize]
  have htj : cs.take j = (cs.take k).take j := by rw [List.take_take, Nat.min_eq_left hjk]
  have htake : cs.take k = cs.take j ++ (cs.take k).drop j := by
    rw [htj, List.take_append_drop]
  conv_rhs => rw [htake, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem chunkPrefixFee_mono (G : TxGraph α) (cs : List (Finset α)) {j k : ℕ} (hjk : j ≤ k) :
    G.chunkPrefixFee cs j ≤ G.chunkPrefixFee cs k := by
  simp only [chunkPrefixFee]
  have htj : cs.take j = (cs.take k).take j := by rw [List.take_take, Nat.min_eq_left hjk]
  have htake : cs.take k = cs.take j ++ (cs.take k).drop j := by
    rw [htj, List.take_append_drop]
  conv_rhs => rw [htake, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem chunkPrefixSize_append_left (G : TxGraph α) (l₁ l₂ : List (Finset α)) {k : ℕ}
    (hk : k ≤ l₁.length) :
    G.chunkPrefixSize (l₁ ++ l₂) k = G.chunkPrefixSize l₁ k := by
  simp [chunkPrefixSize, List.take_append_of_le_length hk]

theorem chunkPrefixFee_append_left (G : TxGraph α) (l₁ l₂ : List (Finset α)) {k : ℕ}
    (hk : k ≤ l₁.length) :
    G.chunkPrefixFee (l₁ ++ l₂) k = G.chunkPrefixFee l₁ k := by
  simp [chunkPrefixFee, List.take_append_of_le_length hk]

theorem chunkPrefixSize_append_right (G : TxGraph α) (l₁ l₂ : List (Finset α)) (j : ℕ) :
    G.chunkPrefixSize (l₁ ++ l₂) (l₁.length + j) =
      (l₁.map G.totalSize).sum + G.chunkPrefixSize l₂ j := by
  simp [chunkPrefixSize, List.take_add]

theorem chunkPrefixFee_append_right (G : TxGraph α) (l₁ l₂ : List (Finset α)) (j : ℕ) :
    G.chunkPrefixFee (l₁ ++ l₂) (l₁.length + j) =
      (l₁.map G.totalFee).sum + G.chunkPrefixFee l₂ j := by
  simp [chunkPrefixFee, List.take_add]

/-- The defining set of the chunk-level feerate diagram at `x`: values at `x` of all
    affine functions `t ↦ b * t + a` dominating every chunk prefix point. -/
abbrev chunkDiagSet (G : TxGraph α) (cs : List (Finset α)) (x : ℝ) : Set ℝ :=
  { y : ℝ | ∃ a b : ℝ,
    (∀ k : ℕ, k ≤ cs.length →
      b * (G.chunkPrefixSize cs k : ℝ) + a ≥ (G.chunkPrefixFee cs k : ℝ)) ∧
    b * x + a = y }

/-- The **chunk-level feerate diagram** of a chunk list `cs` at `x`: the upper concave
    envelope of the chunk prefix points `(chunkPrefixSize G cs k, chunkPrefixFee G cs k)`. -/
noncomputable def chunkDiag (G : TxGraph α) (cs : List (Finset α)) (x : ℝ) : ℝ :=
  sInf (G.chunkDiagSet cs x)

theorem chunkDiag_set_nonempty (G : TxGraph α) (cs : List (Finset α)) (x : ℝ) :
    (G.chunkDiagSet cs x).Nonempty := by
  refine ⟨(G.chunkPrefixFee cs cs.length : ℝ), (G.chunkPrefixFee cs cs.length : ℝ), 0, ?_, by ring⟩
  intro k hk
  simp only [zero_mul, zero_add, ge_iff_le]
  exact_mod_cast chunkPrefixFee_mono G cs hk

theorem chunkDiag_bddBelow (G : TxGraph α) (cs : List (Finset α)) {x : ℝ}
    (hx0 : 0 ≤ x) (hxT : x ≤ (G.chunkPrefixSize cs cs.length : ℝ)) :
    BddBelow (G.chunkDiagSet cs x) := by
  refine ⟨0, fun y hy => ?_⟩
  obtain ⟨a, b, hdom, rfl⟩ := hy
  have ha : 0 ≤ a := by
    have h0 := hdom 0 (Nat.zero_le _)
    simp only [chunkPrefixSize_zero, chunkPrefixFee_zero, Nat.cast_zero, mul_zero,
      zero_add, ge_iff_le] at h0
    linarith
  have hbn : 0 ≤ b * (G.chunkPrefixSize cs cs.length : ℝ) + a :=
    le_trans (Nat.cast_nonneg _) (hdom cs.length le_rfl)
  by_cases hb : 0 ≤ b
  · linarith [mul_nonneg hb hx0]
  · push_neg at hb
    linarith [mul_le_mul_of_nonpos_left hxT hb.le]

theorem chunkDiag_ge_prefixFee (G : TxGraph α) (cs : List (Finset α))
    {k : ℕ} (hk : k ≤ cs.length) :
    G.chunkDiag cs (G.chunkPrefixSize cs k) ≥ (G.chunkPrefixFee cs k : ℝ) := by
  simp only [chunkDiag, ge_iff_le]
  apply le_csInf (chunkDiag_set_nonempty G cs _)
  rintro y ⟨a, b, hdom, rfl⟩
  exact hdom k hk

/-- Pointwise comparison of chunk-level feerate diagrams on `[0, totalSize G.txs]`. -/
def ChunkDiagLE (G : TxGraph α) (cs₁ cs₂ : List (Finset α)) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ (G.totalSize G.txs : ℝ) →
    G.chunkDiag cs₁ x ≤ G.chunkDiag cs₂ x

/-- Strict dominance in the chunk-level feerate diagram order. -/
def ChunkDiagLT (G : TxGraph α) (cs₁ cs₂ : List (Finset α)) : Prop :=
  ChunkDiagLE G cs₁ cs₂ ∧ ¬ ChunkDiagLE G cs₂ cs₁

theorem chunkDiagLE_refl (G : TxGraph α) (cs : List (Finset α)) : ChunkDiagLE G cs cs :=
  fun _ _ _ => le_refl _

theorem chunkDiagLE_trans (G : TxGraph α) {cs₁ cs₂ cs₃ : List (Finset α)}
    (h₁₂ : ChunkDiagLE G cs₁ cs₂) (h₂₃ : ChunkDiagLE G cs₂ cs₃) :
    ChunkDiagLE G cs₁ cs₃ :=
  fun x hx0 hxT => le_trans (h₁₂ x hx0 hxT) (h₂₃ x hx0 hxT)

theorem chunkDiagLT_irrefl (G : TxGraph α) (cs : List (Finset α)) : ¬ ChunkDiagLT G cs cs :=
  fun ⟨_, h⟩ => h (chunkDiagLE_refl G cs)

theorem chunkDiagLT_trans (G : TxGraph α) {cs₁ cs₂ cs₃ : List (Finset α)}
    (h₁₂ : ChunkDiagLT G cs₁ cs₂) (h₂₃ : ChunkDiagLT G cs₂ cs₃) :
    ChunkDiagLT G cs₁ cs₃ :=
  ⟨chunkDiagLE_trans G h₁₂.1 h₂₃.1, fun h₃₁ => h₁₂.2 (chunkDiagLE_trans G h₂₃.1 h₃₁)⟩

theorem chunkDiagLT_of_le_of_lt (G : TxGraph α) {cs₁ cs₂ cs₃ : List (Finset α)}
    (h₁₂ : ChunkDiagLE G cs₁ cs₂) (h₂₃ : ChunkDiagLT G cs₂ cs₃) :
    ChunkDiagLT G cs₁ cs₃ :=
  ⟨chunkDiagLE_trans G h₁₂ h₂₃.1, fun h₃₁ => h₂₃.2 (chunkDiagLE_trans G h₃₁ h₁₂)⟩

theorem chunkDiagLT_of_lt_of_le (G : TxGraph α) {cs₁ cs₂ cs₃ : List (Finset α)}
    (h₁₂ : ChunkDiagLT G cs₁ cs₂) (h₂₃ : ChunkDiagLE G cs₂ cs₃) :
    ChunkDiagLT G cs₁ cs₃ :=
  ⟨chunkDiagLE_trans G h₁₂.1 h₂₃, fun h₃₁ => h₁₂.2 (chunkDiagLE_trans G h₂₃ h₃₁)⟩

/-- Helper: if an affine function dominates `(x₀, y₀)` and `(x₀ + sA + sB, y₀ + fA + fB)`
    and `feerate(A) ≤ feerate(B)` (`fA * sB ≤ fB * sA`) with `sA + sB > 0`,
    then it also dominates the interior point `(x₀ + sA, y₀ + fA)`. -/
private lemma affine_dom_interp {a b x₀ y₀ sA fA sB fB : ℝ}
    (hsA : 0 ≤ sA) (hsB : 0 ≤ sB) (hsum : 0 < sA + sB)
    (hle : fA * sB ≤ fB * sA)
    (h0 : b * x₀ + a ≥ y₀)
    (h2 : b * (x₀ + sA + sB) + a ≥ y₀ + fA + fB) :
    b * (x₀ + sA) + a ≥ y₀ + fA := by
  have h1 : (sA + sB) * (b * (x₀ + sA) + a) =
      sB * (b * x₀ + a) + sA * (b * (x₀ + sA + sB) + a) := by ring
  have hcomb : (sA + sB) * (y₀ + fA) ≤
      sB * (b * x₀ + a) + sA * (b * (x₀ + sA + sB) + a) := by
    nlinarith [mul_le_mul_of_nonneg_left h0 hsB, mul_le_mul_of_nonneg_left h2 hsA]
  nlinarith

/-- **PAV Merge diagram invariance**: merging two adjacent chunks `A, B` with `r(A) < r(B)`
    leaves the chunk-level feerate diagram completely unchanged. -/
theorem chunkDiag_pavMerge_eq (G : TxGraph α) (l₁ l₂ : List (Finset α)) (A B : Finset α)
    (hdisj : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hinv : ¬ SetFeerateLE G B A) (x : ℝ) :
    G.chunkDiag (l₁ ++ (A ∪ B) :: l₂) x = G.chunkDiag (l₁ ++ A :: B :: l₂) x := by
  have hAB_sz : G.totalSize (A ∪ B) = G.totalSize A + G.totalSize B := by
    simp [totalSize, Finset.sum_union hdisj]
  have hAB_fee : G.totalFee (A ∪ B) = G.totalFee A + G.totalFee B := by
    simp [totalFee, Finset.sum_union hdisj]
  have hle_AB : G.totalFee A * G.totalSize B ≤ G.totalFee B * G.totalSize A := by
    simp only [SetFeerateLE, not_le] at hinv; omega
  have hset_eq : G.chunkDiagSet (l₁ ++ (A ∪ B) :: l₂) x = G.chunkDiagSet (l₁ ++ A :: B :: l₂) x := by
    ext y
    simp only [chunkDiagSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, hdom, rfl⟩
      refine ⟨a, b, ?_, rfl⟩
      intro k hk
      by_cases hk1 : k ≤ l₁.length
      · have h := hdom k (by simp at hk ⊢; omega)
        rwa [chunkPrefixSize_append_left G l₁ _ hk1, chunkPrefixFee_append_left G l₁ _ hk1] at h ⊢
      · by_cases hkeq : k = l₁.length + 1
        · subst hkeq
          have h0 := hdom l₁.length (by simp)
          have h2 := hdom (l₁.length + 1) (by simp)
          rw [chunkPrefixSize_append_left G l₁ _ le_rfl,
              chunkPrefixFee_append_left G l₁ _ le_rfl] at h0
          have h2s : G.chunkPrefixSize (l₁ ++ (A ∪ B) :: l₂) (l₁.length + 1) =
              G.chunkPrefixSize l₁ l₁.length + G.totalSize A + G.totalSize B := by
            rw [chunkPrefixSize_append_right, chunkPrefixSize, chunkPrefixSize, List.take_length]
            simp [hAB_sz, Nat.add_assoc]
          have h2f : G.chunkPrefixFee (l₁ ++ (A ∪ B) :: l₂) (l₁.length + 1) =
              G.chunkPrefixFee l₁ l₁.length + G.totalFee A + G.totalFee B := by
            rw [chunkPrefixFee_append_right, chunkPrefixFee, chunkPrefixFee, List.take_length]
            simp [hAB_fee, Nat.add_assoc]
          have h1s : G.chunkPrefixSize (l₁ ++ A :: B :: l₂) (l₁.length + 1) =
              G.chunkPrefixSize l₁ l₁.length + G.totalSize A := by
            rw [chunkPrefixSize_append_right, chunkPrefixSize, chunkPrefixSize, List.take_length]
            simp
          have h1f : G.chunkPrefixFee (l₁ ++ A :: B :: l₂) (l₁.length + 1) =
              G.chunkPrefixFee l₁ l₁.length + G.totalFee A := by
            rw [chunkPrefixFee_append_right, chunkPrefixFee, chunkPrefixFee, List.take_length]
            simp
          rw [h2s, h2f] at h2
          rw [h1s, h1f]
          push_cast at h2 ⊢
          have hsA : (0 : ℝ) < G.totalSize A := by
            exact_mod_cast G.totalSize_pos A hAne.ne_empty
          have hsB : (0 : ℝ) < G.totalSize B := by
            exact_mod_cast G.totalSize_pos B hBne.ne_empty
          exact affine_dom_interp hsA.le hsB.le (by linarith) (by exact_mod_cast hle_AB) h0 h2
        · -- k ≥ l₁.length + 2
          obtain ⟨j, rfl⟩ : ∃ j, k = l₁.length + (j + 2) := ⟨k - l₁.length - 2, by omega⟩
          have h := hdom (l₁.length + (j + 1)) (by simp at hk ⊢; omega)
          have hs : G.chunkPrefixSize (l₁ ++ A :: B :: l₂) (l₁.length + (j + 2)) =
              G.chunkPrefixSize (l₁ ++ (A ∪ B) :: l₂) (l₁.length + (j + 1)) := by
            rw [chunkPrefixSize_append_right, chunkPrefixSize_append_right]
            simp [chunkPrefixSize, hAB_sz, Nat.add_assoc]
          have hf : G.chunkPrefixFee (l₁ ++ A :: B :: l₂) (l₁.length + (j + 2)) =
              G.chunkPrefixFee (l₁ ++ (A ∪ B) :: l₂) (l₁.length + (j + 1)) := by
            rw [chunkPrefixFee_append_right, chunkPrefixFee_append_right]
            simp [chunkPrefixFee, hAB_fee, Nat.add_assoc]
          rwa [hs, hf]
    · rintro ⟨a, b, hdom, rfl⟩
      refine ⟨a, b, ?_, rfl⟩
      intro k hk
      by_cases hk1 : k ≤ l₁.length
      · have h := hdom k (by simp at hk ⊢; omega)
        rwa [chunkPrefixSize_append_left G l₁ _ hk1, chunkPrefixFee_append_left G l₁ _ hk1] at h ⊢
      · obtain ⟨j, rfl⟩ : ∃ j, k = l₁.length + (j + 1) := ⟨k - l₁.length - 1, by omega⟩
        have h := hdom (l₁.length + (j + 2)) (by simp at hk ⊢; omega)
        have hs : G.chunkPrefixSize (l₁ ++ (A ∪ B) :: l₂) (l₁.length + (j + 1)) =
            G.chunkPrefixSize (l₁ ++ A :: B :: l₂) (l₁.length + (j + 2)) := by
          rw [chunkPrefixSize_append_right, chunkPrefixSize_append_right]
          simp [chunkPrefixSize, hAB_sz, Nat.add_assoc]
        have hf : G.chunkPrefixFee (l₁ ++ (A ∪ B) :: l₂) (l₁.length + (j + 1)) =
            G.chunkPrefixFee (l₁ ++ A :: B :: l₂) (l₁.length + (j + 2)) := by
          rw [chunkPrefixFee_append_right, chunkPrefixFee_append_right]
          simp [chunkPrefixFee, hAB_fee, Nat.add_assoc]
        rwa [hs, hf]
  simp only [chunkDiag, hset_eq]

/-- **PAV Swap diagram monotonicity**: swapping two adjacent chunks `A, B` with `r(A) < r(B)`
    never lowers the chunk-level feerate diagram. -/
theorem chunkDiag_pavSwap_le (G : TxGraph α) (l₁ l₂ : List (Finset α)) (A B : Finset α)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hinv : ¬ SetFeerateLE G B A) (x : ℝ)
    (hx0 : 0 ≤ x) (hxT : x ≤ (G.chunkPrefixSize (l₁ ++ A :: B :: l₂) (l₁ ++ A :: B :: l₂).length : ℝ)) :
    G.chunkDiag (l₁ ++ A :: B :: l₂) x ≤ G.chunkDiag (l₁ ++ B :: A :: l₂) x := by
  have hle_AB : G.totalFee A * G.totalSize B ≤ G.totalFee B * G.totalSize A := by
    simp only [SetFeerateLE, not_le] at hinv; omega
  apply csInf_le_csInf (chunkDiag_bddBelow G _ hx0 hxT) (chunkDiag_set_nonempty G _ x)
  rintro y ⟨a, b, hdom, rfl⟩
  refine ⟨a, b, ?_, rfl⟩
  intro k hk
  by_cases hk1 : k ≤ l₁.length
  · have h := hdom k (by simp at hk ⊢; omega)
    rwa [chunkPrefixSize_append_left G l₁ _ hk1, chunkPrefixFee_append_left G l₁ _ hk1] at h ⊢
  · by_cases hkeq : k = l₁.length + 1
    · subst hkeq
      have h0 := hdom l₁.length (by simp)
      have h2 := hdom (l₁.length + 2) (by simp)
      rw [chunkPrefixSize_append_left G l₁ _ le_rfl,
          chunkPrefixFee_append_left G l₁ _ le_rfl] at h0
      have h2s : G.chunkPrefixSize (l₁ ++ B :: A :: l₂) (l₁.length + 2) =
          G.chunkPrefixSize l₁ l₁.length + G.totalSize A + G.totalSize B := by
        rw [chunkPrefixSize_append_right, chunkPrefixSize, chunkPrefixSize, List.take_length]
        simp; omega
      have h2f : G.chunkPrefixFee (l₁ ++ B :: A :: l₂) (l₁.length + 2) =
          G.chunkPrefixFee l₁ l₁.length + G.totalFee A + G.totalFee B := by
        rw [chunkPrefixFee_append_right, chunkPrefixFee, chunkPrefixFee, List.take_length]
        simp; omega
      have h1s : G.chunkPrefixSize (l₁ ++ A :: B :: l₂) (l₁.length + 1) =
          G.chunkPrefixSize l₁ l₁.length + G.totalSize A := by
        rw [chunkPrefixSize_append_right, chunkPrefixSize, chunkPrefixSize, List.take_length]
        simp
      have h1f : G.chunkPrefixFee (l₁ ++ A :: B :: l₂) (l₁.length + 1) =
          G.chunkPrefixFee l₁ l₁.length + G.totalFee A := by
        rw [chunkPrefixFee_append_right, chunkPrefixFee, chunkPrefixFee, List.take_length]
        simp
      rw [h2s, h2f] at h2
      rw [h1s, h1f]
      push_cast at h2 ⊢
      have hsA : (0 : ℝ) < G.totalSize A := by exact_mod_cast G.totalSize_pos A hAne.ne_empty
      have hsB : (0 : ℝ) < G.totalSize B := by exact_mod_cast G.totalSize_pos B hBne.ne_empty
      exact affine_dom_interp hsA.le hsB.le (by linarith) (by exact_mod_cast hle_AB) h0 h2
    · obtain ⟨j, rfl⟩ : ∃ j, k = l₁.length + (j + 2) := ⟨k - l₁.length - 2, by omega⟩
      have h := hdom (l₁.length + (j + 2)) (by simp at hk ⊢; omega)
      have hs : G.chunkPrefixSize (l₁ ++ A :: B :: l₂) (l₁.length + (j + 2)) =
          G.chunkPrefixSize (l₁ ++ B :: A :: l₂) (l₁.length + (j + 2)) := by
        rw [chunkPrefixSize_append_right, chunkPrefixSize_append_right]
        simp [chunkPrefixSize]; omega
      have hf : G.chunkPrefixFee (l₁ ++ A :: B :: l₂) (l₁.length + (j + 2)) =
          G.chunkPrefixFee (l₁ ++ B :: A :: l₂) (l₁.length + (j + 2)) := by
        rw [chunkPrefixFee_append_right, chunkPrefixFee_append_right]
        simp [chunkPrefixFee]; omega
      rwa [hs, hf]

/-- Helper: if every chunk `D ∈ l` has feerate ≥ `C`, then `(l.map fee).sum * sC ≥ fC * (l.map size).sum`. -/
private lemma list_feerate_ge_of_forall {G : TxGraph α} {C : Finset α} {l : List (Finset α)}
    (h : ∀ D ∈ l, SetFeerateLE G C D) :
    G.totalFee C * (l.map G.totalSize).sum ≤ (l.map G.totalFee).sum * G.totalSize C := by
  induction l with
  | nil => simp
  | cons D rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hD : G.totalFee C * G.totalSize D ≤ G.totalFee D * G.totalSize C :=
      h D (List.mem_cons_self ..)
    have hrest := ih (fun X hX => h X (List.mem_cons_of_mem _ hX))
    nlinarith

/-- Helper: if every chunk `D ∈ l` has feerate ≤ `C`, then `(l.map fee).sum * sC ≤ fC * (l.map size).sum`. -/
private lemma list_feerate_le_of_forall {G : TxGraph α} {C : Finset α} {l : List (Finset α)}
    (h : ∀ D ∈ l, SetFeerateLE G D C) :
    (l.map G.totalFee).sum * G.totalSize C ≤ G.totalFee C * (l.map G.totalSize).sum := by
  induction l with
  | nil => simp
  | cons D rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hD : G.totalFee D * G.totalSize C ≤ G.totalFee C * G.totalSize D :=
      h D (List.mem_cons_self ..)
    have hrest := ih (fun X hX => h X (List.mem_cons_of_mem _ hX))
    nlinarith

/-- **Strict Feerate-Diagram Improvement on Split**:
    In a feerate-sorted chunk list `l₁ ++ C :: l₂`, replacing `C` by a refinement `lT ++ lB`
    whose prefix `lT` covers a nonempty subset `T` with `feerate(T) > feerate(C)` strictly
    improves the chunk-level feerate diagram (`ChunkDiagLT`). -/
theorem chunkDiag_split_lt (G : TxGraph α) (l₁ l₂ lT lB : List (Finset α)) (C : Finset α)
    (hCne : C.Nonempty)
    (hsumT_sz : (lT.map G.totalSize).sum + (lB.map G.totalSize).sum = G.totalSize C)
    (hsumT_fee : (lT.map G.totalFee).sum + (lB.map G.totalFee).sum = G.totalFee C)
    (htot : G.chunkPrefixSize (l₁ ++ C :: l₂) (l₁ ++ C :: l₂).length = G.totalSize G.txs)
    (hpre : ∀ D ∈ l₁, SetFeerateLE G C D)
    (hpost : ∀ D ∈ l₂, SetFeerateLE G D C)
    (hstrict : G.totalFee C * (lT.map G.totalSize).sum < (lT.map G.totalFee).sum * G.totalSize C) :
    ChunkDiagLT G (l₁ ++ C :: l₂) (l₁ ++ (lT ++ lB) ++ l₂) := by
  set cs₁ := l₁ ++ C :: l₂
  set cs₂ := l₁ ++ (lT ++ lB) ++ l₂
  have hle : ChunkDiagLE G cs₁ cs₂ := by
    intro x hx0 hxT
    apply csInf_le_csInf (chunkDiag_bddBelow G cs₁ hx0 (htot.symm ▸ hxT))
      (chunkDiag_set_nonempty G cs₂ x)
    rintro y ⟨a, b, hdom, rfl⟩
    refine ⟨a, b, ?_, rfl⟩
    intro k hk
    by_cases hk1 : k ≤ l₁.length
    · have h := hdom k (by simp [cs₁, cs₂] at hk ⊢; omega)
      have hs1 : G.chunkPrefixSize cs₁ k = G.chunkPrefixSize l₁ k :=
        chunkPrefixSize_append_left G l₁ _ hk1
      have hf1 : G.chunkPrefixFee cs₁ k = G.chunkPrefixFee l₁ k :=
        chunkPrefixFee_append_left G l₁ _ hk1
      have hs2 : G.chunkPrefixSize cs₂ k = G.chunkPrefixSize l₁ k := by
        rw [show cs₂ = l₁ ++ ((lT ++ lB) ++ l₂) by simp [cs₂, List.append_assoc]]
        exact chunkPrefixSize_append_left G l₁ _ hk1
      have hf2 : G.chunkPrefixFee cs₂ k = G.chunkPrefixFee l₁ k := by
        rw [show cs₂ = l₁ ++ ((lT ++ lB) ++ l₂) by simp [cs₂, List.append_assoc]]
        exact chunkPrefixFee_append_left G l₁ _ hk1
      rw [hs2, hf2] at h; rwa [hs1, hf1]
    · obtain ⟨j, rfl⟩ : ∃ j, k = l₁.length + (j + 1) := ⟨k - l₁.length - 1, by omega⟩
      have h := hdom (l₁.length + (lT.length + lB.length) + j) (by simp [cs₁, cs₂] at hk ⊢; omega)
      have hcs2_eq : cs₂ = (l₁ ++ (lT ++ lB)) ++ l₂ := rfl
      have hs : G.chunkPrefixSize cs₂ (l₁.length + (lT.length + lB.length) + j) =
          G.chunkPrefixSize cs₁ (l₁.length + (j + 1)) := by
        have hlen : (l₁ ++ (lT ++ lB)).length = l₁.length + (lT.length + lB.length) := by simp
        rw [hcs2_eq, ← hlen, chunkPrefixSize_append_right]
        rw [show cs₁ = l₁ ++ (C :: l₂) from rfl, chunkPrefixSize_append_right]
        simp [chunkPrefixSize, List.map_append, List.sum_append, hsumT_sz, Nat.add_assoc]
      have hf : G.chunkPrefixFee cs₂ (l₁.length + (lT.length + lB.length) + j) =
          G.chunkPrefixFee cs₁ (l₁.length + (j + 1)) := by
        have hlen : (l₁ ++ (lT ++ lB)).length = l₁.length + (lT.length + lB.length) := by simp
        rw [hcs2_eq, ← hlen, chunkPrefixFee_append_right]
        rw [show cs₁ = l₁ ++ (C :: l₂) from rfl, chunkPrefixFee_append_right]
        simp [chunkPrefixFee, List.map_append, List.sum_append, hsumT_fee, Nat.add_assoc]
      rwa [hs, hf] at h
  refine ⟨hle, fun hrev => ?_⟩
  -- Evaluate at the split boundary x₀ = size(l₁) + size(lT)
  set xpre : ℕ := (l₁.map G.totalSize).sum
  set ypre : ℕ := (l₁.map G.totalFee).sum
  set sT : ℕ := (lT.map G.totalSize).sum
  set fT : ℕ := (lT.map G.totalFee).sum
  set x₀ : ℝ := ((xpre + sT : ℕ) : ℝ)
  have hx0_nonneg : 0 ≤ x₀ := Nat.cast_nonneg _
  have hx0_le : x₀ ≤ (G.totalSize G.txs : ℝ) := by
    rw [← htot]
    have hle_nat : xpre + sT ≤ G.chunkPrefixSize cs₁ cs₁.length := by
      simp only [cs₁, chunkPrefixSize, List.take_length, List.map_append, List.map_cons,
        List.sum_append, List.sum_cons, xpre, sT]
      omega
    simp only [x₀]
    exact_mod_cast hle_nat
  -- Lower bound on chunkDiag cs₂ x₀: (x₀, ypre + fT) is prefix point l₁.length + lT.length of cs₂!
  have hge₂ : ((ypre + fT : ℕ) : ℝ) ≤ G.chunkDiag cs₂ x₀ := by
    have hk_le : l₁.length + lT.length ≤ cs₂.length := by simp [cs₂]
    have hpf := chunkDiag_ge_prefixFee G cs₂ hk_le
    have hsz : G.chunkPrefixSize cs₂ (l₁.length + lT.length) = xpre + sT := by
      simp only [cs₂, chunkPrefixSize, xpre, sT]
      rw [show l₁ ++ (lT ++ lB) ++ l₂ = (l₁ ++ lT) ++ (lB ++ l₂) by simp [List.append_assoc],
          show l₁.length + lT.length = (l₁ ++ lT).length by simp,
          List.take_left, List.map_append, List.sum_append]
    have hfe : G.chunkPrefixFee cs₂ (l₁.length + lT.length) = ypre + fT := by
      simp only [cs₂, chunkPrefixFee, ypre, fT]
      rw [show l₁ ++ (lT ++ lB) ++ l₂ = (l₁ ++ lT) ++ (lB ++ l₂) by simp [List.append_assoc],
          show l₁.length + lT.length = (l₁ ++ lT).length by simp,
          List.take_left, List.map_append, List.sum_append]
    rw [hsz, hfe] at hpf
    exact hpf
  -- Upper bound on chunkDiag cs₁ x₀ via supporting tangent line of slope fC / sC through (xpre, ypre)
  have hsC_pos : (0 : ℝ) < (G.totalSize C : ℝ) := by
    exact_mod_cast G.totalSize_pos C hCne.ne_empty
  set slope : ℝ := (G.totalFee C : ℝ) / (G.totalSize C : ℝ)
  set icpt : ℝ := (ypre : ℝ) - slope * (xpre : ℝ)
  have hmem₁ : slope * x₀ + icpt ∈ G.chunkDiagSet cs₁ x₀ := by
    refine ⟨icpt, slope, ?_, rfl⟩
    intro k hk
    by_cases hk1 : k ≤ l₁.length
    · -- k ≤ l₁.length: remaining prefix chunks in l₁.drop k all have feerate ≥ C
      rw [show cs₁ = l₁ ++ (C :: l₂) from rfl,
          chunkPrefixSize_append_left G l₁ _ hk1, chunkPrefixFee_append_left G l₁ _ hk1]
      have hsplit_sz : G.chunkPrefixSize l₁ k + ((l₁.drop k).map G.totalSize).sum = xpre := by
        simp only [chunkPrefixSize, xpre]
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      have hsplit_fee : G.chunkPrefixFee l₁ k + ((l₁.drop k).map G.totalFee).sum = ypre := by
        simp only [chunkPrefixFee, ypre]
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      have hfr := list_feerate_ge_of_forall (G := G) (C := C) (l := l₁.drop k)
        (fun D hD => hpre D (List.mem_of_mem_drop hD))
      have hfr_r : (G.totalFee C : ℝ) * (((l₁.drop k).map G.totalSize).sum : ℝ) ≤
          (((l₁.drop k).map G.totalFee).sum : ℝ) * (G.totalSize C : ℝ) := by exact_mod_cast hfr
      have hsz_r : (G.chunkPrefixSize l₁ k : ℝ) + (((l₁.drop k).map G.totalSize).sum : ℝ) = (xpre : ℝ) := by
        exact_mod_cast hsplit_sz
      have hfe_r : (G.chunkPrefixFee l₁ k : ℝ) + (((l₁.drop k).map G.totalFee).sum : ℝ) = (ypre : ℝ) := by
        exact_mod_cast hsplit_fee
      have hslope_mul : slope * (G.totalSize C : ℝ) = (G.totalFee C : ℝ) :=
        div_mul_cancel₀ _ (ne_of_gt hsC_pos)
      have hkey : (slope * (G.chunkPrefixSize l₁ k : ℝ) + icpt - (G.chunkPrefixFee l₁ k : ℝ)) *
          (G.totalSize C : ℝ) ≥ 0 := by
        have heq : (slope * (G.chunkPrefixSize l₁ k : ℝ) + icpt - (G.chunkPrefixFee l₁ k : ℝ)) *
            (G.totalSize C : ℝ) =
            (((l₁.drop k).map G.totalFee).sum : ℝ) * (G.totalSize C : ℝ) -
            (G.totalFee C : ℝ) * (((l₁.drop k).map G.totalSize).sum : ℝ) := by
          simp only [icpt]
          linear_combination ((G.chunkPrefixSize l₁ k : ℝ) - (xpre : ℝ)) * hslope_mul
            - (G.totalSize C : ℝ) * hfe_r + (G.totalFee C : ℝ) * hsz_r
        linarith
      nlinarith
    · -- k ≥ l₁.length + 1: chunks in l₂.take j all have feerate ≤ C
      obtain ⟨j, rfl⟩ : ∃ j, k = l₁.length + (j + 1) := ⟨k - l₁.length - 1, by omega⟩
      rw [show cs₁ = l₁ ++ (C :: l₂) from rfl,
          chunkPrefixSize_append_right, chunkPrefixFee_append_right]
      have hs : G.chunkPrefixSize (C :: l₂) (j + 1) = G.totalSize C + ((l₂.take j).map G.totalSize).sum := by
        simp [chunkPrefixSize]
      have hf : G.chunkPrefixFee (C :: l₂) (j + 1) = G.totalFee C + ((l₂.take j).map G.totalFee).sum := by
        simp [chunkPrefixFee]
      rw [hs, hf]
      have hfr := list_feerate_le_of_forall (G := G) (C := C) (l := l₂.take j)
        (fun D hD => hpost D (List.mem_of_mem_take hD))
      have hfr_r : (((l₂.take j).map G.totalFee).sum : ℝ) * (G.totalSize C : ℝ) ≤
          (G.totalFee C : ℝ) * (((l₂.take j).map G.totalSize).sum : ℝ) := by exact_mod_cast hfr
      have hslope_mul : slope * (G.totalSize C : ℝ) = (G.totalFee C : ℝ) :=
        div_mul_cancel₀ _ (ne_of_gt hsC_pos)
      have hkey : (slope * (((l₁.map G.totalSize).sum + (G.totalSize C + ((l₂.take j).map G.totalSize).sum) : ℕ) : ℝ) +
          icpt - (((l₁.map G.totalFee).sum + (G.totalFee C + ((l₂.take j).map G.totalFee).sum) : ℕ) : ℝ)) *
          (G.totalSize C : ℝ) ≥ 0 := by
        simp only [Nat.cast_add]
        have heq : (slope * ((xpre : ℝ) + ((G.totalSize C : ℝ) + (((l₂.take j).map G.totalSize).sum : ℝ))) +
            icpt - ((ypre : ℝ) + ((G.totalFee C : ℝ) + (((l₂.take j).map G.totalFee).sum : ℝ)))) *
            (G.totalSize C : ℝ) =
            (G.totalFee C : ℝ) * (((l₂.take j).map G.totalSize).sum : ℝ) -
            (((l₂.take j).map G.totalFee).sum : ℝ) * (G.totalSize C : ℝ) := by
          simp only [icpt]
          linear_combination ((G.totalSize C : ℝ) + (((l₂.take j).map G.totalSize).sum : ℝ)) * hslope_mul
        linarith
      nlinarith
  have hle₁ : G.chunkDiag cs₁ x₀ ≤ slope * x₀ + icpt :=
    csInf_le (chunkDiag_bddBelow G cs₁ hx0_nonneg (htot.symm ▸ hx0_le)) hmem₁
  have hstrict_r : (G.totalFee C : ℝ) * (sT : ℝ) < (fT : ℝ) * (G.totalSize C : ℝ) := by
    exact_mod_cast hstrict
  have hslope_mul : slope * (G.totalSize C : ℝ) = (G.totalFee C : ℝ) :=
    div_mul_cancel₀ _ (ne_of_gt hsC_pos)
  have hlt_line : slope * x₀ + icpt < ((ypre + fT : ℕ) : ℝ) := by
    have hdiff : (((ypre + fT : ℕ) : ℝ) - (slope * x₀ + icpt)) * (G.totalSize C : ℝ) =
        (fT : ℝ) * (G.totalSize C : ℝ) - (G.totalFee C : ℝ) * (sT : ℝ) := by
      simp only [x₀, icpt]
      push_cast
      linear_combination -(sT : ℝ) * hslope_mul
    nlinarith
  have hrev_x0 := hrev x₀ hx0_nonneg hx0_le
  linarith

/-! ### Ordered Chunk State (Spanning Forest + Topological Chunk Order) -/

/-- An **ordered chunk state** pairs a `SpanningForest G` with a duplicate-free topological
    ordering of its distinct chunks (connected components within `G.txs`), used for PAV
    normalization and chunk-level refinement. -/
structure OrderedChunkState (G : TxGraph α) where
  sf        : SpanningForest G
  chunks    : List (Finset α)
  nodup     : chunks.Nodup
  mem_iff   : ∀ C, C ∈ chunks ↔ ∃ t ∈ G.txs, C = sf.chunk t
  top_order : ∀ (i j : ℕ) (hi : i < chunks.length) (hj : j < chunks.length) (p c : α),
    G.dep p c → p ∈ chunks[i] → c ∈ chunks[j] → i ≤ j

namespace OrderedChunkState

variable {G : TxGraph α}

theorem mem_nonempty (st : OrderedChunkState G) {C : Finset α} (hC : C ∈ st.chunks) :
    C.Nonempty := by
  obtain ⟨t, ht, rfl⟩ := (st.mem_iff C).mp hC
  exact ⟨t, st.sf.chunk_mem_self ht⟩

theorem mem_subset_txs (st : OrderedChunkState G) {C : Finset α} (hC : C ∈ st.chunks) :
    C ⊆ G.txs := by
  obtain ⟨t, _, rfl⟩ := (st.mem_iff C).mp hC
  exact st.sf.chunk_sub_txs t

theorem pairwise_disjoint (st : OrderedChunkState G) :
    st.chunks.Pairwise Disjoint := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  obtain ⟨s, hs, hsi⟩ := (st.mem_iff st.chunks[i]).mp (List.getElem_mem hi)
  obtain ⟨t, ht, htj⟩ := (st.mem_iff st.chunks[j]).mp (List.getElem_mem hj)
  have hne : st.chunks[i] ≠ st.chunks[j] := fun heq =>
    Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff st.nodup).mp heq)
  rw [hsi, htj] at hne ⊢
  exact (st.sf.chunk_disj_or_eq hs ht).resolve_right hne

theorem toFinset_eq_chunkSet (st : OrderedChunkState G) :
    st.chunks.toFinset = st.sf.chunkSet := by
  ext C
  simp only [List.mem_toFinset, st.mem_iff, SpanningForest.chunkSet, Finset.mem_image]
  exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩⟩

theorem length_le_card (st : OrderedChunkState G) : st.chunks.length ≤ G.txs.card := by
  rw [← List.toFinset_card_of_nodup st.nodup, st.toFinset_eq_chunkSet]
  exact Finset.card_image_le

theorem sum_sizes_eq_totalSize (st : OrderedChunkState G) :
    (st.chunks.map G.totalSize).sum = G.totalSize G.txs := by
  have hbiUnion : st.chunks.toFinset.biUnion id = G.txs := by
    ext t
    simp only [Finset.mem_biUnion, List.mem_toFinset, st.mem_iff, id]
    constructor
    · rintro ⟨C, ⟨s, _, rfl⟩, htC⟩; exact st.sf.chunk_sub_txs s htC
    · intro htG; exact ⟨st.sf.chunk t, ⟨t, htG, rfl⟩, st.sf.chunk_mem_self htG⟩
  have hpd : Set.PairwiseDisjoint (st.chunks.toFinset : Set (Finset α)) id := by
    intro A hA B hB hne
    rw [Finset.mem_coe, List.mem_toFinset] at hA hB
    obtain ⟨s, hs, rfl⟩ := (st.mem_iff A).mp hA
    obtain ⟨t, ht, rfl⟩ := (st.mem_iff B).mp hB
    exact (st.sf.chunk_disj_or_eq hs ht).resolve_right hne
  have hsum : (st.chunks.map G.totalSize).sum = ∑ C ∈ st.chunks.toFinset, G.totalSize C := by
    rw [← List.sum_toFinset _ st.nodup]
  rw [hsum]
  simp only [totalSize]
  rw [← hbiUnion, Finset.sum_biUnion hpd]
  rfl

theorem prefixSize_length_eq (st : OrderedChunkState G) :
    G.chunkPrefixSize st.chunks st.chunks.length = G.totalSize G.txs := by
  simp only [chunkPrefixSize, List.take_length]
  exact st.sum_sizes_eq_totalSize

/-- A chunk list is feerate-sorted (non-increasing feerates from left to right). -/
def IsSorted (st : OrderedChunkState G) : Prop :=
  st.chunks.Pairwise (fun A B => SetFeerateLE G B A)

/-- Feerate-sortedness of an `OrderedChunkState` implies `NoMerge`. -/
theorem isSorted_noMerge (st : OrderedChunkState G) (hS : st.IsSorted) :
    NoMerge (chunking_of_spanning_forest st.sf) := by
  intro p c hdep hne
  have hpG : p ∈ G.txs := (G.dep_mem p c hdep).1
  have hcG : c ∈ G.txs := (G.dep_mem p c hdep).2
  have hp_mem : st.sf.chunk p ∈ st.chunks := (st.mem_iff _).mpr ⟨p, hpG, rfl⟩
  have hc_mem : st.sf.chunk c ∈ st.chunks := (st.mem_iff _).mpr ⟨c, hcG, rfl⟩
  obtain ⟨i, hi, hip⟩ := List.getElem_of_mem hp_mem
  obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hc_mem
  have hij_le : i ≤ j :=
    st.top_order i j hi hj p c hdep (hip.symm ▸ st.sf.chunk_mem_self hpG)
      (hjc.symm ▸ st.sf.chunk_mem_self hcG)
  have hij_ne : i ≠ j := fun h => by subst h; exact hne (hip.symm.trans hjc)
  have hij_lt : i < j := lt_of_le_of_ne hij_le hij_ne
  have hpw := List.pairwise_iff_getElem.mp hS i j hi hj hij_lt
  simpa [chunking_of_spanning_forest, hip, hjc] using hpw

/-- Construct the initial `OrderedChunkState G` from any valid linearization `L` of `G`,
    starting with the empty spanning forest (`SpanningForest.empty G`) and singleton chunks. -/
noncomputable def ofLinearization (G : TxGraph α) (L : List α) (hL : IsLinearization G L) :
    OrderedChunkState G where
  sf := SpanningForest.empty G
  chunks := L.map (fun t => ({t} : Finset α))
  nodup := hL.nodup.map (fun _ _ h => Finset.singleton_injective h)
  mem_iff := by
    intro C
    simp only [List.mem_map]
    constructor
    · rintro ⟨t, htL, rfl⟩
      have htG : t ∈ G.txs := hL.coverage ▸ List.mem_toFinset.mpr htL
      exact ⟨t, htG, by rw [SpanningForest.empty_chunk, if_pos htG]⟩
    · rintro ⟨t, htG, rfl⟩
      have htL : t ∈ L := List.mem_toFinset.mp (hL.coverage.symm ▸ htG)
      exact ⟨t, htL, by rw [SpanningForest.empty_chunk, if_pos htG]⟩
  top_order := by
    intro i j hi hj p c hdep hp hc
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map, Finset.mem_singleton] at hp hc
    subst hp; subst hc
    have hidx := hL.order L[i] L[j] hdep
    rw [List.Nodup.idxOf_getElem hL.nodup i hi, List.Nodup.idxOf_getElem hL.nodup j hj] at hidx
    exact le_of_lt hidx

/-! ### PAV Merge and Swap steps on `OrderedChunkState` -/

/-- Helper: decomposing a list at adjacent positions `k, k+1`. -/
private lemma list_eq_take_cons_cons_drop {β : Type*} (l : List β) {k : ℕ}
    (hk : k + 1 < l.length) :
    l = l.take k ++ l[k] :: l[k + 1] :: l.drop (k + 2) := by
  have h2 : l.drop k = l[k] :: l.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
  have h3 : l.drop (k + 1) = l[k + 1] :: l.drop (k + 2) := List.drop_eq_getElem_cons hk
  conv_lhs => rw [← List.take_append_drop k l]
  rw [h2, h3]

/-- Helper: decomposing a list at position `k`. -/
private lemma list_eq_take_cons_drop {β : Type*} (l : List β) {k : ℕ}
    (hk : k < l.length) :
    l = l.take k ++ l[k] :: l.drop (k + 1) := by
  rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-- **PAV Merge Step**: when adjacent chunks `A = st.chunks[k]` and `B = st.chunks[k+1]`
    have a dependency `(p, c)` (`p ∈ A`, `c ∈ B`), merge them via `SpanningForest.mergeEdge`. -/
noncomputable def pavMerge (st : OrderedChunkState G) {k : ℕ} (hk : k + 1 < st.chunks.length)
    {p c : α} (hdep : G.dep p c) (hp : p ∈ st.chunks[k]) (hc : c ∈ st.chunks[k + 1]) :
    OrderedChunkState G :=
  let hdisj : Disjoint st.chunks[k] st.chunks[k + 1] :=
    List.pairwise_iff_getElem.mp st.pairwise_disjoint k (k + 1) (by omega) hk (Nat.lt_succ_self k)
  let hpG : p ∈ G.txs := (G.dep_mem p c hdep).1
  let hcG : c ∈ G.txs := (G.dep_mem p c hdep).2
  let hp_eq : st.sf.chunk p = st.chunks[k] := by
    obtain ⟨s, hs, hsk⟩ := (st.mem_iff st.chunks[k]).mp (List.getElem_mem (by omega))
    rw [hsk] at hp ⊢
    exact (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp hp).2).symm
  let hc_eq : st.sf.chunk c = st.chunks[k + 1] := by
    obtain ⟨t, ht, htk⟩ := (st.mem_iff st.chunks[k + 1]).mp (List.getElem_mem hk)
    rw [htk] at hc ⊢
    exact (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp hc).2).symm
  let hnc : ¬ st.sf.connected p c := fun hconn => by
    have heq : st.chunks[k] = st.chunks[k + 1] := by
      rw [← hp_eq, ← hc_eq]; exact st.sf.chunk_eq_of_connected hconn
    exact Finset.disjoint_left.mp hdisj hp (heq ▸ hp)
  let sf' := st.sf.mergeEdge hdep hnc
  let l₁ := st.chunks.take k
  let l₂ := st.chunks.drop (k + 2)
  let A := st.chunks[k]
  let B := st.chunks[k + 1]
  { sf := sf'
    chunks := l₁ ++ (A ∪ B) :: l₂
    nodup := by
      have hdecomp := list_eq_take_cons_cons_drop st.chunks hk
      have hnd := hdecomp ▸ st.nodup
      rw [List.nodup_append] at hnd ⊢
      obtain ⟨hnd1, hnd2, hdj⟩ := hnd
      rw [List.nodup_cons] at hnd2
      obtain ⟨hA_not, hnd3⟩ := hnd2
      rw [List.nodup_cons] at hnd3
      obtain ⟨hB_not, hnd_l2⟩ := hnd3
      have hk' : k < st.chunks.length := by omega
      have hAB_not_l1 : A ∪ B ∉ l₁ := fun hmem => by
        have hmem_orig : A ∪ B ∈ st.chunks := hdecomp ▸ List.mem_append_left _ hmem
        have hA_in : A ∈ st.chunks := List.getElem_mem hk'
        have hne_A : A ∪ B ≠ A := fun heq => by
          have hcA : c ∈ A := by rw [← heq]; exact Finset.mem_union_right _ hc
          exact Finset.disjoint_left.mp hdisj hcA hc
        have hdisj_AB_A : Disjoint (A ∪ B) A := by
          obtain ⟨u, hu, huEq⟩ := (st.mem_iff (A ∪ B)).mp hmem_orig
          obtain ⟨v, hv, hvEq⟩ := (st.mem_iff A).mp hA_in
          rw [huEq, hvEq] at hne_A ⊢
          exact (st.sf.chunk_disj_or_eq hu hv).resolve_right hne_A
        exact Finset.disjoint_left.mp hdisj_AB_A (Finset.mem_union_left _ hp) hp
      have hAB_not_l2 : A ∪ B ∉ l₂ := fun hmem => by
        have hmem_orig : A ∪ B ∈ st.chunks :=
          hdecomp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
        have hA_in : A ∈ st.chunks := List.getElem_mem hk'
        have hne_A : A ∪ B ≠ A := fun heq => by
          have hcA : c ∈ A := by rw [← heq]; exact Finset.mem_union_right _ hc
          exact Finset.disjoint_left.mp hdisj hcA hc
        have hdisj_AB_A : Disjoint (A ∪ B) A := by
          obtain ⟨u, hu, huEq⟩ := (st.mem_iff (A ∪ B)).mp hmem_orig
          obtain ⟨v, hv, hvEq⟩ := (st.mem_iff A).mp hA_in
          rw [huEq, hvEq] at hne_A ⊢
          exact (st.sf.chunk_disj_or_eq hu hv).resolve_right hne_A
        exact Finset.disjoint_left.mp hdisj_AB_A (Finset.mem_union_left _ hp) hp
      refine ⟨hnd1, List.nodup_cons.mpr ⟨hAB_not_l2, hnd_l2⟩, ?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy2
      · exact fun h => hAB_not_l1 (h ▸ hx)
      · exact hdj x hx y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy2))
    mem_iff := by
      intro C
      have hdecomp := list_eq_take_cons_cons_drop st.chunks hk
      have hp_eq' : st.sf.chunk p = A := hp_eq
      have hc_eq' : st.sf.chunk c = B := hc_eq
      have hunion_eq : st.sf.chunk p ∪ st.sf.chunk c = A ∪ B := by rw [hp_eq', hc_eq']
      constructor
      · intro hC
        rcases List.mem_append.mp hC with h1 | h2
        · have hC_orig : C ∈ st.chunks := hdecomp ▸ List.mem_append_left _ h1
          obtain ⟨t, htG, rfl⟩ := (st.mem_iff C).mp hC_orig
          have ht_not : t ∉ st.sf.chunk p ∪ st.sf.chunk c := by
            intro hmem
            rw [hunion_eq] at hmem
            have hnd := hdecomp ▸ st.nodup
            have hdj := (List.nodup_append.mp hnd).2.2
            rcases Finset.mem_union.mp hmem with htA | htB
            · have ht_p : t ∈ st.sf.chunk p := by rw [hp_eq']; exact htA
              have heq : st.sf.chunk t = A := by
                rw [← hp_eq']; exact (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp ht_p).2).symm
              exact hdj (st.sf.chunk t) h1 A (List.mem_cons_self ..) heq
            · have ht_c : t ∈ st.sf.chunk c := by rw [hc_eq']; exact htB
              have heq : st.sf.chunk t = B := by
                rw [← hc_eq']; exact (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp ht_c).2).symm
              exact hdj (st.sf.chunk t) h1 B (List.mem_cons_of_mem _ (List.mem_cons_self ..)) heq
          exact ⟨t, htG, (st.sf.mergeEdge_chunk_other hdep hnc ht_not).symm⟩
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact ⟨p, hpG, by
              rw [st.sf.mergeEdge_chunk_eq_union hdep hnc
                (Finset.mem_union_left _ (st.sf.chunk_mem_self hpG)), hunion_eq]⟩
          · have hC_orig : C ∈ st.chunks :=
              hdecomp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2'))
            obtain ⟨t, htG, rfl⟩ := (st.mem_iff C).mp hC_orig
            have ht_not : t ∉ st.sf.chunk p ∪ st.sf.chunk c := by
              intro hmem
              rw [hunion_eq] at hmem
              have hnd := (List.nodup_append.mp (hdecomp ▸ st.nodup)).2.1
              have hA_not : A ∉ B :: l₂ := (List.nodup_cons.mp hnd).1
              have hB_not : B ∉ l₂ := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
              rcases Finset.mem_union.mp hmem with htA | htB
              · have ht_p : t ∈ st.sf.chunk p := by rw [hp_eq']; exact htA
                have heq : st.sf.chunk t = A := by
                  rw [← hp_eq']; exact (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp ht_p).2).symm
                exact hA_not (List.mem_cons_of_mem _ (heq ▸ h2'))
              · have ht_c : t ∈ st.sf.chunk c := by rw [hc_eq']; exact htB
                have heq : st.sf.chunk t = B := by
                  rw [← hc_eq']; exact (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp ht_c).2).symm
                exact hB_not (heq ▸ h2')
            exact ⟨t, htG, (st.sf.mergeEdge_chunk_other hdep hnc ht_not).symm⟩
      · rintro ⟨t, htG, rfl⟩
        by_cases ht : t ∈ st.sf.chunk p ∪ st.sf.chunk c
        · rw [st.sf.mergeEdge_chunk_eq_union hdep hnc ht, hunion_eq]
          exact List.mem_append_right _ (List.mem_cons_self ..)
        · rw [st.sf.mergeEdge_chunk_other hdep hnc ht]
          have hmem : st.sf.chunk t ∈ st.chunks := (st.mem_iff _).mpr ⟨t, htG, rfl⟩
          rw [hdecomp] at hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact List.mem_append_left _ h1
          · rcases List.mem_cons.mp h2 with heqA | h2'
            · exfalso
              have heqA' : st.sf.chunk t = A := heqA
              have htA : t ∈ A := by rw [← heqA']; exact st.sf.chunk_mem_self htG
              exact ht (by rw [hunion_eq]; exact Finset.mem_union_left _ htA)
            · rcases List.mem_cons.mp h2' with heqB | h2''
              · exfalso
                have heqB' : st.sf.chunk t = B := heqB
                have htB : t ∈ B := by rw [← heqB']; exact st.sf.chunk_mem_self htG
                exact ht (by rw [hunion_eq]; exact Finset.mem_union_right _ htB)
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2'')
    top_order := by
      intro i j hi hj u v huv hu hv
      have hl1 : l₁.length = k := List.length_take_of_le (by omega)
      -- Map each index in l₁ ++ (A ∪ B) :: l₂ back to its original index in st.chunks
      have map_idx : ∀ (idx : ℕ) (hidx : idx < (l₁ ++ (A ∪ B) :: l₂).length) (w : α),
          w ∈ (l₁ ++ (A ∪ B) :: l₂)[idx] →
          ∃ idx₀ : ℕ, ∃ (hidx₀ : idx₀ < st.chunks.length), w ∈ st.chunks[idx₀] ∧
            ((idx < k ∧ idx₀ = idx) ∨
             (idx = k ∧ (idx₀ = k ∨ idx₀ = k + 1)) ∨
             (k < idx ∧ idx₀ = idx + 1)) := by
        intro idx hidx w hw
        by_cases hlt : idx < k
        · have hget : (l₁ ++ (A ∪ B) :: l₂)[idx] = st.chunks[idx] := by
            rw [List.getElem_append_left (by omega)]
            simp [l₁]
          exact ⟨idx, by omega, hget ▸ hw, Or.inl ⟨hlt, rfl⟩⟩
        · by_cases heq : idx = k
          · subst heq
            have hget : (l₁ ++ (A ∪ B) :: l₂)[idx] = A ∪ B := by
              rw [List.getElem_append_right (by omega)]
              simp [hl1]
            rw [hget] at hw
            rcases Finset.mem_union.mp hw with hwA | hwB
            · exact ⟨idx, by omega, hwA, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
            · exact ⟨idx + 1, hk, hwB, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
          · have hgt : k < idx := by omega
            have hidx1 : idx + 1 < st.chunks.length := by
              simp only [List.length_append, List.length_cons, hl1, l₂, List.length_drop] at hidx
              omega
            have hget : (l₁ ++ (A ∪ B) :: l₂)[idx] = st.chunks[idx + 1] := by
              rw [List.getElem_append_right (by omega)]
              have hsub : idx - l₁.length = (idx - k - 1) + 1 := by omega
              simp only [hsub, List.getElem_cons_succ, l₂, List.getElem_drop]
              congr 1; omega
            exact ⟨idx + 1, hidx1, hget ▸ hw, Or.inr (Or.inr ⟨hgt, rfl⟩)⟩
      obtain ⟨i₀, hi₀, hu₀, hci⟩ := map_idx i hi u hu
      obtain ⟨j₀, hj₀, hv₀, hcj⟩ := map_idx j hj v hv
      have hle := st.top_order i₀ j₀ hi₀ hj₀ u v huv hu₀ hv₀
      rcases hci with ⟨_, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨_, rfl⟩ <;>
        rcases hcj with ⟨_, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨_, rfl⟩ <;> omega }

theorem pavMerge_chunks (st : OrderedChunkState G) {k : ℕ} (hk : k + 1 < st.chunks.length)
    {p c : α} (hdep : G.dep p c) (hp : p ∈ st.chunks[k]) (hc : c ∈ st.chunks[k + 1]) :
    (st.pavMerge hk hdep hp hc).chunks =
      st.chunks.take k ++ (st.chunks[k] ∪ st.chunks[k + 1]) :: st.chunks.drop (k + 2) := rfl

theorem pavMerge_length (st : OrderedChunkState G) {k : ℕ} (hk : k + 1 < st.chunks.length)
    {p c : α} (hdep : G.dep p c) (hp : p ∈ st.chunks[k]) (hc : c ∈ st.chunks[k + 1]) :
    (st.pavMerge hk hdep hp hc).chunks.length + 1 = st.chunks.length := by
  rw [pavMerge_chunks]
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

theorem pavMerge_diagLE (st : OrderedChunkState G) {k : ℕ} (hk : k + 1 < st.chunks.length)
    {p c : α} (hdep : G.dep p c) (hp : p ∈ st.chunks[k]) (hc : c ∈ st.chunks[k + 1])
    (hinv : ¬ SetFeerateLE G st.chunks[k + 1] st.chunks[k]) :
    ChunkDiagLE G st.chunks (st.pavMerge hk hdep hp hc).chunks := by
  intro x hx0 hxT
  rw [pavMerge_chunks]
  have hdecomp := list_eq_take_cons_cons_drop st.chunks hk
  have hdisj : Disjoint st.chunks[k] st.chunks[k + 1] :=
    List.pairwise_iff_getElem.mp st.pairwise_disjoint k (k + 1) (by omega) hk (Nat.lt_succ_self k)
  have hk' : k < st.chunks.length := by omega
  have hAne := st.mem_nonempty (List.getElem_mem hk')
  have hBne := st.mem_nonempty (List.getElem_mem hk)
  have heq := chunkDiag_pavMerge_eq G (st.chunks.take k) (st.chunks.drop (k + 2))
    st.chunks[k] st.chunks[k + 1] hdisj hAne hBne hinv x
  rw [← hdecomp] at heq
  exact ge_of_eq heq

/-- **PAV Swap Step**: when adjacent chunks `A = st.chunks[k]` and `B = st.chunks[k+1]`
    have NO dependency edge from `A` to `B`, swap their order without changing `sf`. -/
def pavSwap (st : OrderedChunkState G) {k : ℕ} (hk : k + 1 < st.chunks.length)
    (hnodep : ∀ p ∈ st.chunks[k], ∀ c ∈ st.chunks[k + 1], ¬ G.dep p c) :
    OrderedChunkState G :=
  let l₁ := st.chunks.take k
  let l₂ := st.chunks.drop (k + 2)
  let A := st.chunks[k]
  let B := st.chunks[k + 1]
  { sf := st.sf
    chunks := l₁ ++ B :: A :: l₂
    nodup := by
      have hdecomp := list_eq_take_cons_cons_drop st.chunks hk
      have hnd := hdecomp ▸ st.nodup
      rw [List.nodup_append] at hnd ⊢
      obtain ⟨hnd1, hnd2, hdj⟩ := hnd
      rw [List.nodup_cons] at hnd2
      obtain ⟨hA_not, hnd3⟩ := hnd2
      rw [List.nodup_cons] at hnd3
      obtain ⟨hB_not, hnd_l2⟩ := hnd3
      have hAB_ne : A ≠ B := fun h => hA_not (List.mem_cons.mpr (Or.inl h))
      have hA_not_l2 : A ∉ l₂ := fun h => hA_not (List.mem_cons_of_mem _ h)
      refine ⟨hnd1, List.nodup_cons.mpr ⟨fun h => by
        rcases List.mem_cons.mp h with heq | hl2
        · exact hAB_ne heq.symm
        · exact hB_not hl2,
        List.nodup_cons.mpr ⟨hA_not_l2, hnd_l2⟩⟩, ?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hdj x hx B (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · rcases List.mem_cons.mp hy' with rfl | hy''
        · exact hdj x hx A (List.mem_cons_self ..)
        · exact hdj x hx y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy''))
    mem_iff := by
      intro C
      have hdecomp := list_eq_take_cons_cons_drop st.chunks hk
      rw [← st.mem_iff, hdecomp]
      simp only [List.mem_append, List.mem_cons]
      tauto
    top_order := by
      intro i j hi hj u v huv hu hv
      have hl1 : l₁.length = k := List.length_take_of_le (by omega)
      have map_idx : ∀ (idx : ℕ) (hidx : idx < (l₁ ++ B :: A :: l₂).length) (w : α),
          w ∈ (l₁ ++ B :: A :: l₂)[idx] →
          ∃ idx₀ : ℕ, ∃ (hidx₀ : idx₀ < st.chunks.length), w ∈ st.chunks[idx₀] ∧
            ((idx < k ∧ idx₀ = idx) ∨
             (idx = k ∧ idx₀ = k + 1) ∨
             (idx = k + 1 ∧ idx₀ = k) ∨
             (k + 1 < idx ∧ idx₀ = idx)) := by
        intro idx hidx w hw
        by_cases hlt : idx < k
        · have hget : (l₁ ++ B :: A :: l₂)[idx] = st.chunks[idx] := by
            rw [List.getElem_append_left (by omega)]; simp [l₁]
          exact ⟨idx, by omega, hget ▸ hw, Or.inl ⟨hlt, rfl⟩⟩
        · by_cases heq : idx = k
          · subst heq
            have hget : (l₁ ++ B :: A :: l₂)[idx] = B := by
              rw [List.getElem_append_right (by omega)]; simp [hl1]
            have hwB : w ∈ B := by rwa [hget] at hw
            exact ⟨idx + 1, hk, hwB, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · by_cases heq1 : idx = k + 1
            · subst heq1
              have hget : (l₁ ++ B :: A :: l₂)[k + 1] = A := by
                rw [List.getElem_append_right (by omega)]
                have hsub : k + 1 - l₁.length = 1 := by omega
                simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
              exact ⟨k, by omega, hget ▸ hw, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
            · have hgt : k + 1 < idx := by omega
              have hidx₀ : idx < st.chunks.length := by
                simp only [List.length_append, List.length_cons, hl1, l₂, List.length_drop] at hidx
                omega
              have hget : (l₁ ++ B :: A :: l₂)[idx] = st.chunks[idx] := by
                rw [List.getElem_append_right (by omega)]
                have hsub : idx - l₁.length = (idx - k - 2) + 2 := by omega
                simp only [hsub, List.getElem_cons_succ, l₂, List.getElem_drop]
                congr 1; omega
              exact ⟨idx, hidx₀, hget ▸ hw, Or.inr (Or.inr (Or.inr ⟨hgt, rfl⟩))⟩
      obtain ⟨i₀, hi₀, hu₀, hci⟩ := map_idx i hi u hu
      obtain ⟨j₀, hj₀, hv₀, hcj⟩ := map_idx j hj v hv
      have hle := st.top_order i₀ j₀ hi₀ hj₀ u v huv hu₀ hv₀
      rcases hci with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases hcj with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      all_goals try omega
      -- Only remaining case: i = k+1 (u ∈ A) and j = k (v ∈ B), excluded by hnodep!
      exact absurd huv (hnodep u hu₀ v hv₀) }

theorem pavSwap_chunks (st : OrderedChunkState G) {k : ℕ} (hk : k + 1 < st.chunks.length)
    (hnodep : ∀ p ∈ st.chunks[k], ∀ c ∈ st.chunks[k + 1], ¬ G.dep p c) :
    (st.pavSwap hk hnodep).chunks =
      st.chunks.take k ++ st.chunks[k + 1] :: st.chunks[k] :: st.chunks.drop (k + 2) := rfl

theorem pavSwap_length (st : OrderedChunkState G) {k : ℕ} (hk : k + 1 < st.chunks.length)
    (hnodep : ∀ p ∈ st.chunks[k], ∀ c ∈ st.chunks[k + 1], ¬ G.dep p c) :
    (st.pavSwap hk hnodep).chunks.length = st.chunks.length := by
  rw [pavSwap_chunks]
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

theorem pavSwap_diagLE (st : OrderedChunkState G) {k : ℕ} (hk : k + 1 < st.chunks.length)
    (hnodep : ∀ p ∈ st.chunks[k], ∀ c ∈ st.chunks[k + 1], ¬ G.dep p c)
    (hinv : ¬ SetFeerateLE G st.chunks[k + 1] st.chunks[k]) :
    ChunkDiagLE G st.chunks (st.pavSwap hk hnodep).chunks := by
  intro x hx0 hxT
  rw [pavSwap_chunks]
  have hdecomp := list_eq_take_cons_cons_drop st.chunks hk
  have hk' : k < st.chunks.length := by omega
  have hAne := st.mem_nonempty (List.getElem_mem hk')
  have hBne := st.mem_nonempty (List.getElem_mem hk)
  have hxT' : x ≤ (G.chunkPrefixSize (st.chunks.take k ++ st.chunks[k] :: st.chunks[k + 1] :: st.chunks.drop (k + 2))
      (st.chunks.take k ++ st.chunks[k] :: st.chunks[k + 1] :: st.chunks.drop (k + 2)).length : ℝ) := by
    rw [← hdecomp, st.prefixSize_length_eq]; exact hxT
  have hle := chunkDiag_pavSwap_le G (st.chunks.take k) (st.chunks.drop (k + 2))
    st.chunks[k] st.chunks[k + 1] hAne hBne hinv x hx0 hxT'
  rwa [← hdecomp] at hle

/-! ### Inversion count and PAV Normalization termination -/

/-- Number of feerate inversions `(i, j)` with `i < j` and `feerate(cs[i]) < feerate(cs[j])`. -/
noncomputable def inversions (G : TxGraph α) (cs : List (Finset α)) : ℕ :=
  ((Finset.range cs.length ×ˢ Finset.range cs.length).filter (fun p =>
    ∃ (hi : p.1 < cs.length) (hj : p.2 < cs.length),
      p.1 < p.2 ∧ ¬ SetFeerateLE G cs[p.2] cs[p.1])).card

private lemma inversions_le_sq (G : TxGraph α) (cs : List (Finset α)) :
    inversions G cs ≤ cs.length * cs.length := by
  calc inversions G cs
      ≤ (Finset.range cs.length ×ˢ Finset.range cs.length).card := Finset.card_filter_le _ _
    _ = cs.length * cs.length := by simp

/-- Swapping an inverted adjacent pair `(k, k+1)` strictly decreases the inversion count by 1. -/
theorem pavSwap_inversions_lt (st : OrderedChunkState G) {k : ℕ} (hk : k + 1 < st.chunks.length)
    (hnodep : ∀ p ∈ st.chunks[k], ∀ c ∈ st.chunks[k + 1], ¬ G.dep p c)
    (hinv : ¬ SetFeerateLE G st.chunks[k + 1] st.chunks[k]) :
    inversions G (st.pavSwap hk hnodep).chunks < inversions G st.chunks := by
  set cs := st.chunks
  set cs' := (st.pavSwap hk hnodep).chunks
  have hlen : cs'.length = cs.length := st.pavSwap_length hk hnodep
  -- Transposition σ swapping k and k+1
  let σ : ℕ → ℕ := fun i => if i = k then k + 1 else if i = k + 1 then k else i
  have hσ_invol : ∀ i, σ (σ i) = i := by
    intro i; simp only [σ]; split_ifs <;> omega
  have hσ_lt : ∀ i, i < cs.length → σ i < cs.length := by
    intro i hi; simp only [σ]; split_ifs <;> omega
  have hcs'_get : ∀ (i : ℕ) (hi : i < cs'.length), cs'[i] = cs[σ i]'(hσ_lt i (hlen ▸ hi)) := by
    intro i hi
    have hl1 : (st.chunks.take k).length = k := List.length_take_of_le (by omega)
    simp only [cs', pavSwap_chunks, σ]
    split_ifs with h1 h2
    · subst h1
      rw [List.getElem_append_right (by omega)]
      simp only [hl1, Nat.sub_self, List.getElem_cons_zero]
      rfl
    · subst h2
      rw [List.getElem_append_right (by omega)]
      have hsub : k + 1 - (st.chunks.take k).length = 1 := by omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
      rfl
    · by_cases hlt : i < k
      · rw [List.getElem_append_left (by omega)]
        simp [cs]
      · rw [List.getElem_append_right (by omega)]
        have hsub : i - (st.chunks.take k).length = (i - k - 2) + 2 := by omega
        simp only [hsub, List.getElem_cons_succ, List.getElem_drop, cs]
        congr 1; omega
  -- Map each inversion (i, j) of cs' to (σ i, σ j) in inversions of cs, missing (k, k+1)
  set S' := (Finset.range cs'.length ×ˢ Finset.range cs'.length).filter (fun p =>
    ∃ (hi : p.1 < cs'.length) (hj : p.2 < cs'.length),
      p.1 < p.2 ∧ ¬ SetFeerateLE G cs'[p.2] cs'[p.1])
  set S := (Finset.range cs.length ×ˢ Finset.range cs.length).filter (fun p =>
    ∃ (hi : p.1 < cs.length) (hj : p.2 < cs.length),
      p.1 < p.2 ∧ ¬ SetFeerateLE G cs[p.2] cs[p.1])
  have hmap_sub : S'.image (fun p => (σ p.1, σ p.2)) ⊆ S.erase (k, k + 1) := by
    intro q hq
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, hi, hj, hlt, hnle⟩ := Finset.mem_filter.mp hij
    rw [hcs'_get i hi, hcs'_get j hj] at hnle
    have hnot_kk1 : (σ i, σ j) ≠ (k, k + 1) := by
      intro heq
      have h1 : σ i = k := congrArg Prod.fst heq
      have h2 : σ j = k + 1 := congrArg Prod.snd heq
      have hi' : i = k + 1 := by rw [← hσ_invol i, h1]; simp [σ]
      have hj' : j = k := by rw [← hσ_invol j, h2]; simp [σ]
      omega
    have hnot_kk1_orig : ¬ (i = k ∧ j = k + 1) := by
      rintro ⟨rfl, rfl⟩
      have h1 : σ i = i + 1 := by simp [σ]
      have h2 : σ (i + 1) = i := by simp [σ]
      simp only [σ, ↓reduceIte, show i + 1 ≠ i by omega] at hnle
      simp only [cs, SetFeerateLE, not_le] at hinv hnle
      omega
    have hσ_lt_pair : σ i < σ j := by
      simp only [σ]
      split_ifs <;> omega
    exact Finset.mem_erase.mpr ⟨hnot_kk1, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hσ_lt i (hlen ▸ hi)),
                               Finset.mem_range.mpr (hσ_lt j (hlen ▸ hj))⟩,
       hσ_lt i (hlen ▸ hi), hσ_lt j (hlen ▸ hj), hσ_lt_pair, hnle⟩⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (σ p.1, σ p.2)) (S' : Set (ℕ × ℕ)) := by
    intro ⟨a, b⟩ _ ⟨c, d⟩ _ heq
    have h1 := congrArg σ (congrArg Prod.fst heq)
    have h2 := congrArg σ (congrArg Prod.snd heq)
    rw [hσ_invol, hσ_invol] at h1 h2
    exact Prod.ext h1 h2
  have hkk1_mem : (k, k + 1) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr hk⟩, by omega, hk, Nat.lt_succ_self k, hinv⟩
  have hcard1 : S'.card = (S'.image (fun p => (σ p.1, σ p.2))).card :=
    (Finset.card_image_of_injOn hinj).symm
  have hcard2 : (S'.image (fun p => (σ p.1, σ p.2))).card ≤ (S.erase (k, k + 1)).card :=
    Finset.card_le_card hmap_sub
  have hcard3 : (S.erase (k, k + 1)).card < S.card :=
    Finset.card_erase_lt_of_mem hkk1_mem
  show S'.card < S.card
  omega

/-- If an `OrderedChunkState` is not feerate-sorted, it has an adjacent inverted pair. -/
theorem exists_adj_inversion_of_not_sorted (st : OrderedChunkState G) (h : ¬ st.IsSorted) :
    ∃ (k : ℕ) (hk : k + 1 < st.chunks.length),
      ¬ SetFeerateLE G st.chunks[k + 1] st.chunks[k] := by
  by_contra hall
  push_neg at hall
  apply h
  rw [IsSorted, List.pairwise_iff_getElem]
  intro i j hi hj hij
  -- Induct on j - i using transitivity of SetFeerateLE (all chunks are nonempty)
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  induction d with
  | zero => exact hall i hj
  | succ d ih =>
    have hmid_ne : st.chunks[i + d + 1]'(by omega) ≠ ∅ :=
      (st.mem_nonempty (List.getElem_mem (by omega))).ne_empty
    exact setFeerateLE_trans hmid_ne (hall (i + d + 1) hj) (ih (by omega) (by omega))

/-- Termination measure for the PAV merge/swap phase. -/
noncomputable def pavMeasure (st : OrderedChunkState G) : ℕ :=
  st.chunks.length * (G.txs.card * G.txs.card + 1) + inversions G st.chunks

/-- **PAV Normalization**: starting from any `OrderedChunkState G`, repeatedly apply `pavMerge`
    and `pavSwap` until the chunk list is feerate-sorted (`IsSorted`, hence `NoMerge`). -/
noncomputable def pavNormalize (st : OrderedChunkState G) : OrderedChunkState G :=
  if hS : st.IsSorted then st
  else
    let hex := st.exists_adj_inversion_of_not_sorted hS
    let k := hex.choose
    let hk := hex.choose_spec.choose
    if hdep : ∃ p ∈ st.chunks[k], ∃ c ∈ st.chunks[k + 1], G.dep p c then
      let p := hdep.choose
      let hp := hdep.choose_spec.1
      let c := hdep.choose_spec.2.choose
      let hc := hdep.choose_spec.2.choose_spec.1
      let hpc := hdep.choose_spec.2.choose_spec.2
      (st.pavMerge hk hpc hp hc).pavNormalize
    else
      have hnodep : ∀ p ∈ st.chunks[k], ∀ c ∈ st.chunks[k + 1], ¬ G.dep p c := by
        intro p hp c hc hd; exact hdep ⟨p, hp, c, hc, hd⟩
      (st.pavSwap hk hnodep).pavNormalize
termination_by st.pavMeasure
decreasing_by
  · -- pavMerge strictly decreases chunks.length
    simp only [pavMeasure]
    have hlen := st.pavMerge_length hk hpc hp hc
    have hinv_le := inversions_le_sq G (st.pavMerge hk hpc hp hc).chunks
    have hcard := (st.pavMerge hk hpc hp hc).length_le_card
    have hsq : (st.pavMerge hk hpc hp hc).chunks.length *
        (st.pavMerge hk hpc hp hc).chunks.length ≤ G.txs.card * G.txs.card :=
      Nat.mul_le_mul hcard hcard
    have hmul : (st.pavMerge hk hpc hp hc).chunks.length * (G.txs.card * G.txs.card + 1) +
        (G.txs.card * G.txs.card + 1) =
        st.chunks.length * (G.txs.card * G.txs.card + 1) := by
      calc (st.pavMerge hk hpc hp hc).chunks.length * (G.txs.card * G.txs.card + 1) +
              (G.txs.card * G.txs.card + 1)
          = ((st.pavMerge hk hpc hp hc).chunks.length + 1) * (G.txs.card * G.txs.card + 1) := by ring
        _ = st.chunks.length * (G.txs.card * G.txs.card + 1) := by rw [hlen]
    omega
  · -- pavSwap preserves chunks.length and strictly decreases inversions
    simp only [pavMeasure]
    have hlen := st.pavSwap_length hk hnodep
    have hlt := st.pavSwap_inversions_lt hk hnodep hex.choose_spec.choose_spec
    rw [hlen]
    omega

theorem pavNormalize_isSorted (st : OrderedChunkState G) : st.pavNormalize.IsSorted := by
  have : ∀ n (st' : OrderedChunkState G), st'.pavMeasure = n → st'.pavNormalize.IsSorted := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro st' hmeas
      unfold pavNormalize
      by_cases hS : st'.IsSorted
      · simp only [dif_pos hS]; exact hS
      · simp only [dif_neg hS]
        set hex := st'.exists_adj_inversion_of_not_sorted hS
        set k := hex.choose
        set hk := hex.choose_spec.choose
        by_cases hdep : ∃ p ∈ st'.chunks[k], ∃ c ∈ st'.chunks[k + 1], G.dep p c
        · rw [dif_pos hdep]
          set p := hdep.choose
          set hp := hdep.choose_spec.1
          set c := hdep.choose_spec.2.choose
          set hc := hdep.choose_spec.2.choose_spec.1
          set hpc := hdep.choose_spec.2.choose_spec.2
          have hlt : (st'.pavMerge hk hpc hp hc).pavMeasure < n := by
            rw [← hmeas]; simp only [pavMeasure]
            have hlen := st'.pavMerge_length hk hpc hp hc
            have hinv_le := inversions_le_sq G (st'.pavMerge hk hpc hp hc).chunks
            have hcard := (st'.pavMerge hk hpc hp hc).length_le_card
            have hsq := Nat.mul_le_mul hcard hcard
            have hmul : (st'.pavMerge hk hpc hp hc).chunks.length * (G.txs.card * G.txs.card + 1) +
                (G.txs.card * G.txs.card + 1) =
                st'.chunks.length * (G.txs.card * G.txs.card + 1) := by
              calc _ = ((st'.pavMerge hk hpc hp hc).chunks.length + 1) * (G.txs.card * G.txs.card + 1) := by ring
                _ = st'.chunks.length * (G.txs.card * G.txs.card + 1) := by rw [hlen]
            omega
          exact ih _ hlt _ rfl
        · rw [dif_neg hdep]
          have hnodep : ∀ p ∈ st'.chunks[k], ∀ c ∈ st'.chunks[k + 1], ¬ G.dep p c := by
            intro p hp c hc hd; exact hdep ⟨p, hp, c, hc, hd⟩
          have hlt : (st'.pavSwap hk hnodep).pavMeasure < n := by
            rw [← hmeas]; simp only [pavMeasure]
            have hlen := st'.pavSwap_length hk hnodep
            have hinv := st'.pavSwap_inversions_lt hk hnodep hex.choose_spec.choose_spec
            rw [hlen]; omega
          exact ih _ hlt _ rfl
  exact this _ st rfl

theorem pavNormalize_noMerge (st : OrderedChunkState G) :
    NoMerge (chunking_of_spanning_forest st.pavNormalize.sf) :=
  st.pavNormalize.isSorted_noMerge st.pavNormalize_isSorted

theorem pavNormalize_diagLE (st : OrderedChunkState G) :
    ChunkDiagLE G st.chunks st.pavNormalize.chunks := by
  have : ∀ n (st' : OrderedChunkState G), st'.pavMeasure = n →
      ChunkDiagLE G st'.chunks st'.pavNormalize.chunks := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro st' hmeas
      unfold pavNormalize
      by_cases hS : st'.IsSorted
      · simp only [dif_pos hS]; exact chunkDiagLE_refl G _
      · simp only [dif_neg hS]
        set hex := st'.exists_adj_inversion_of_not_sorted hS
        set k := hex.choose
        set hk := hex.choose_spec.choose
        by_cases hdep : ∃ p ∈ st'.chunks[k], ∃ c ∈ st'.chunks[k + 1], G.dep p c
        · rw [dif_pos hdep]
          set p := hdep.choose
          set hp := hdep.choose_spec.1
          set c := hdep.choose_spec.2.choose
          set hc := hdep.choose_spec.2.choose_spec.1
          set hpc := hdep.choose_spec.2.choose_spec.2
          have hlt : (st'.pavMerge hk hpc hp hc).pavMeasure < n := by
            rw [← hmeas]; simp only [pavMeasure]
            have hlen := st'.pavMerge_length hk hpc hp hc
            have hinv_le := inversions_le_sq G (st'.pavMerge hk hpc hp hc).chunks
            have hcard := (st'.pavMerge hk hpc hp hc).length_le_card
            have hsq := Nat.mul_le_mul hcard hcard
            have hmul : (st'.pavMerge hk hpc hp hc).chunks.length * (G.txs.card * G.txs.card + 1) +
                (G.txs.card * G.txs.card + 1) =
                st'.chunks.length * (G.txs.card * G.txs.card + 1) := by
              calc _ = ((st'.pavMerge hk hpc hp hc).chunks.length + 1) * (G.txs.card * G.txs.card + 1) := by ring
                _ = st'.chunks.length * (G.txs.card * G.txs.card + 1) := by rw [hlen]
            omega
          exact chunkDiagLE_trans G
            (st'.pavMerge_diagLE hk hpc hp hc hex.choose_spec.choose_spec)
            (ih _ hlt _ rfl)
        · rw [dif_neg hdep]
          have hnodep : ∀ p ∈ st'.chunks[k], ∀ c ∈ st'.chunks[k + 1], ¬ G.dep p c := by
            intro p hp c hc hd; exact hdep ⟨p, hp, c, hc, hd⟩
          have hlt : (st'.pavSwap hk hnodep).pavMeasure < n := by
            rw [← hmeas]; simp only [pavMeasure]
            have hlen := st'.pavSwap_length hk hnodep
            have hinv := st'.pavSwap_inversions_lt hk hnodep hex.choose_spec.choose_spec
            rw [hlen]; omega
          exact chunkDiagLE_trans G
            (st'.pavSwap_diagLE hk hnodep hex.choose_spec.choose_spec)
            (ih _ hlt _ rfl)
  exact this _ st rfl

/-! ### Split steps with strict feerate-diagram progress -/

/-- **Topologically-valid SFL Edge Split Step**:
    Given an active edge `(p, c)` in chunk `st.chunks[k]` with no back-dependency from
    `botComp p c` to `topComp p c`, splitting `(p, c)` via `SpanningForest.splitEdge`
    replaces `st.chunks[k]` by `[topComp p c, botComp p c]` and preserves `OrderedChunkState G`. -/
noncomputable def splitEdgeStep (st : OrderedChunkState G) {k : ℕ} (hk : k < st.chunks.length)
    {p c : α} (hact : st.sf.active p c) (hpC : st.sf.chunk p = st.chunks[k])
    (hnoback : ∀ x ∈ st.sf.botComp p c, ∀ y ∈ st.sf.topComp p c, ¬ G.dep x y) :
    OrderedChunkState G :=
  let sf' := st.sf.splitEdge hact
  let l₁ := st.chunks.take k
  let l₂ := st.chunks.drop (k + 1)
  let T := st.sf.topComp p c
  let B := st.sf.botComp p c
  { sf := sf'
    chunks := l₁ ++ T :: B :: l₂
    nodup := by
      have hdecomp := list_eq_take_cons_drop st.chunks hk
      have hnd := hdecomp ▸ st.nodup
      rw [List.nodup_append] at hnd ⊢
      obtain ⟨hnd1, hnd2, hdj⟩ := hnd
      rw [List.nodup_cons] at hnd2
      obtain ⟨hC_not_l2, hnd_l2⟩ := hnd2
      have hTB_ne : T ≠ B := fun heq => by
        have hpB : p ∈ B := by rw [← heq]; exact st.sf.top_mem hact
        exact Finset.disjoint_left.mp (st.sf.comp_disj hact) (st.sf.top_mem hact) hpB
      have hT_sub : T ⊆ st.chunks[k] := by
        rw [← hpC, ← st.sf.comp_union hact]; exact Finset.subset_union_left
      have hB_sub : B ⊆ st.chunks[k] := by
        rw [← hpC, ← st.sf.comp_union hact]; exact Finset.subset_union_right
      have hT_not_other : ∀ D ∈ l₁ ++ l₂, D ≠ T := by
        intro D hD heq
        subst heq
        have hD_in : T ∈ st.chunks := by
          rw [hdecomp]
          rcases List.mem_append.mp hD with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        have hT_ne_C : T ≠ st.chunks[k] := fun h => by
          have hcT : c ∈ T := by
            rw [h, ← hpC, ← st.sf.comp_union hact]
            exact Finset.mem_union_right _ (st.sf.bot_mem hact)
          exact Finset.disjoint_left.mp (st.sf.comp_disj hact) hcT (st.sf.bot_mem hact)
        obtain ⟨u, hu, huEq⟩ := (st.mem_iff T).mp hD_in
        obtain ⟨v, hv, hvEq⟩ := (st.mem_iff st.chunks[k]).mp (List.getElem_mem hk)
        have hdisj := (st.sf.chunk_disj_or_eq hu hv).resolve_right (by rw [← huEq, ← hvEq]; exact hT_ne_C)
        rw [← huEq, ← hvEq] at hdisj
        exact Finset.disjoint_left.mp hdisj (st.sf.top_mem hact) (hT_sub (st.sf.top_mem hact))
      have hB_not_other : ∀ D ∈ l₁ ++ l₂, D ≠ B := by
        intro D hD heq
        subst heq
        have hD_in : B ∈ st.chunks := by
          rw [hdecomp]
          rcases List.mem_append.mp hD with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        have hB_ne_C : B ≠ st.chunks[k] := fun h => by
          have hpB : p ∈ B := by
            rw [h, ← hpC, ← st.sf.comp_union hact]
            exact Finset.mem_union_left _ (st.sf.top_mem hact)
          exact Finset.disjoint_left.mp (st.sf.comp_disj hact) (st.sf.top_mem hact) hpB
        obtain ⟨u, hu, huEq⟩ := (st.mem_iff B).mp hD_in
        obtain ⟨v, hv, hvEq⟩ := (st.mem_iff st.chunks[k]).mp (List.getElem_mem hk)
        have hdisj := (st.sf.chunk_disj_or_eq hu hv).resolve_right (by rw [← huEq, ← hvEq]; exact hB_ne_C)
        rw [← huEq, ← hvEq] at hdisj
        exact Finset.disjoint_left.mp hdisj (st.sf.bot_mem hact) (hB_sub (st.sf.bot_mem hact))
      refine ⟨hnd1, List.nodup_cons.mpr ⟨fun h => by
        rcases List.mem_cons.mp h with heq | hl2
        · exact hTB_ne heq
        · exact hT_not_other T (List.mem_append_right _ hl2) rfl,
        List.nodup_cons.mpr ⟨fun h => hB_not_other B (List.mem_append_right _ h) rfl, hnd_l2⟩⟩, ?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hT_not_other x (List.mem_append_left _ hx)
      · rcases List.mem_cons.mp hy' with rfl | hy''
        · exact hB_not_other x (List.mem_append_left _ hx)
        · exact hdj x hx y (List.mem_cons_of_mem _ hy'')
    mem_iff := by
      intro C
      have hdecomp := list_eq_take_cons_drop st.chunks hk
      constructor
      · intro hC
        rcases List.mem_append.mp hC with h1 | h2
        · have hC_orig : C ∈ st.chunks := hdecomp ▸ List.mem_append_left _ h1
          obtain ⟨t, htG, rfl⟩ := (st.mem_iff C).mp hC_orig
          have ht_not : t ∉ st.sf.chunk p := fun htP => by
            have hnd := (List.nodup_append.mp (hdecomp ▸ st.nodup)).2.2
            have heq : st.sf.chunk t = st.chunks[k] := by
              rw [← hpC]; exact (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp htP).2).symm
            exact hnd (st.sf.chunk t) h1 st.chunks[k] (List.mem_cons_self ..) heq
          exact ⟨t, htG, (st.sf.splitEdge_chunk_other hact ht_not).symm⟩
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact ⟨p, (st.sf.active_mem_txs hact).1,
              (st.sf.splitEdge_chunk_top hact (st.sf.top_mem hact)).symm⟩
          · rcases List.mem_cons.mp h2' with rfl | h2''
            · exact ⟨c, (st.sf.active_mem_txs hact).2,
                (st.sf.splitEdge_chunk_bot hact (st.sf.bot_mem hact)).symm⟩
            · have hC_orig : C ∈ st.chunks :=
                hdecomp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h2'')
              obtain ⟨t, htG, rfl⟩ := (st.mem_iff C).mp hC_orig
              have ht_not : t ∉ st.sf.chunk p := fun htP => by
                have hnd := (List.nodup_cons.mp (List.nodup_append.mp (hdecomp ▸ st.nodup)).2.1).1
                have heq : st.sf.chunk t = st.chunks[k] := by
                  rw [← hpC]; exact (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp htP).2).symm
                exact hnd (heq ▸ h2'')
              exact ⟨t, htG, (st.sf.splitEdge_chunk_other hact ht_not).symm⟩
      · rintro ⟨t, htG, rfl⟩
        by_cases ht : t ∈ st.sf.chunk p
        · rw [← st.sf.comp_union hact] at ht
          rcases Finset.mem_union.mp ht with htT | htB
          · rw [st.sf.splitEdge_chunk_top hact htT]
            exact List.mem_append_right _ (List.mem_cons_self ..)
          · rw [st.sf.splitEdge_chunk_bot hact htB]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · rw [st.sf.splitEdge_chunk_other hact ht]
          have hmem : st.sf.chunk t ∈ st.chunks := (st.mem_iff _).mpr ⟨t, htG, rfl⟩
          rw [hdecomp] at hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact List.mem_append_left _ h1
          · rcases List.mem_cons.mp h2 with heqC | h2'
            · exfalso; exact ht (hpC.symm ▸ (heqC ▸ st.sf.chunk_mem_self htG))
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2'))
    top_order := by
      intro i j hi hj u v huv hu hv
      have hl1 : l₁.length = k := List.length_take_of_le (by omega)
      have map_idx : ∀ (idx : ℕ) (hidx : idx < (l₁ ++ T :: B :: l₂).length) (w : α),
          w ∈ (l₁ ++ T :: B :: l₂)[idx] →
          ∃ idx₀ : ℕ, ∃ (hidx₀ : idx₀ < st.chunks.length), w ∈ st.chunks[idx₀] ∧
            ((idx < k ∧ idx₀ = idx) ∨
             (idx = k ∧ idx₀ = k ∧ w ∈ T) ∨
             (idx = k + 1 ∧ idx₀ = k ∧ w ∈ B) ∨
             (k + 1 < idx ∧ idx₀ = idx - 1)) := by
        intro idx hidx w hw
        by_cases hlt : idx < k
        · have hget : (l₁ ++ T :: B :: l₂)[idx] = st.chunks[idx] := by
            rw [List.getElem_append_left (by omega)]; simp [l₁]
          exact ⟨idx, by omega, hget ▸ hw, Or.inl ⟨hlt, rfl⟩⟩
        · by_cases heq : idx = k
          · subst heq
            have hget : (l₁ ++ T :: B :: l₂)[idx] = T := by
              rw [List.getElem_append_right (by omega)]; simp [hl1]
            have hwT : w ∈ T := hget ▸ hw
            exact ⟨idx, hk, hpC ▸ (st.sf.comp_union hact ▸ Finset.mem_union_left _ hwT),
              Or.inr (Or.inl ⟨rfl, rfl, hwT⟩)⟩
          · by_cases heq1 : idx = k + 1
            · subst heq1
              have hget : (l₁ ++ T :: B :: l₂)[k + 1] = B := by
                rw [List.getElem_append_right (by omega)]
                have hsub : k + 1 - l₁.length = 1 := by omega
                simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
              have hwB : w ∈ B := by rwa [hget] at hw
              exact ⟨k, hk, by rw [← hpC, ← st.sf.comp_union hact]; exact Finset.mem_union_right _ hwB,
                Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hwB⟩))⟩
            · have hgt : k + 1 < idx := by omega
              have hidx₀ : idx - 1 < st.chunks.length := by
                simp only [List.length_append, List.length_cons, hl1, l₂, List.length_drop] at hidx
                omega
              have hget : (l₁ ++ T :: B :: l₂)[idx] = st.chunks[idx - 1] := by
                rw [List.getElem_append_right (by omega)]
                have hsub : idx - l₁.length = (idx - k - 2) + 2 := by omega
                simp only [hsub, List.getElem_cons_succ, l₂, List.getElem_drop]
                congr 1; omega
              exact ⟨idx - 1, hidx₀, hget ▸ hw, Or.inr (Or.inr (Or.inr ⟨hgt, rfl⟩))⟩
      obtain ⟨i₀, hi₀, hu₀, hci⟩ := map_idx i hi u hu
      obtain ⟨j₀, hj₀, hv₀, hcj⟩ := map_idx j hj v hv
      have hle := st.top_order i₀ j₀ hi₀ hj₀ u v huv hu₀ hv₀
      rcases hci with ⟨_, rfl⟩ | ⟨rfl, rfl, huT⟩ | ⟨rfl, rfl, huB⟩ | ⟨_, rfl⟩ <;>
        rcases hcj with ⟨_, rfl⟩ | ⟨rfl, rfl, hvT⟩ | ⟨rfl, rfl, hvB⟩ | ⟨_, rfl⟩
      all_goals try omega
      exact absurd huv (hnoback u huB v hvT) }

/-- **Strict Feerate-Diagram Progress of `splitEdgeStep`**:
    Splitting a back-edge-free `NoSplit`-violating edge in a feerate-sorted state strictly
    improves the chunk-level feerate diagram. -/
theorem splitEdgeStep_diagLT (st : OrderedChunkState G) (hS : st.IsSorted)
    {k : ℕ} (hk : k < st.chunks.length)
    {p c : α} (hact : st.sf.active p c) (hpC : st.sf.chunk p = st.chunks[k])
    (hnoback : ∀ x ∈ st.sf.botComp p c, ∀ y ∈ st.sf.topComp p c, ¬ G.dep x y)
    (hviol : ¬ SetFeerateLE G (st.sf.topComp p c) (st.sf.botComp p c)) :
    ChunkDiagLT G st.chunks (st.splitEdgeStep hk hact hpC hnoback).chunks := by
  have hdecomp := list_eq_take_cons_drop st.chunks hk
  have hdisj := st.sf.comp_disj hact
  have hunion := st.sf.comp_union hact
  have hsz : G.totalSize (st.sf.topComp p c) + G.totalSize (st.sf.botComp p c) =
      G.totalSize st.chunks[k] := by
    rw [← hpC, ← hunion]; simp [totalSize, Finset.sum_union hdisj]
  have hfe : G.totalFee (st.sf.topComp p c) + G.totalFee (st.sf.botComp p c) =
      G.totalFee st.chunks[k] := by
    rw [← hpC, ← hunion]; simp [totalFee, Finset.sum_union hdisj]
  have hstrict : G.totalFee st.chunks[k] * G.totalSize (st.sf.topComp p c) <
      G.totalFee (st.sf.topComp p c) * G.totalSize st.chunks[k] := by
    simp only [SetFeerateLE, not_le] at hviol
    rw [← hsz, ← hfe]; nlinarith
  have hpw : (st.chunks.take k ++ st.chunks[k] :: st.chunks.drop (k + 1)).Pairwise
      (fun A B => SetFeerateLE G B A) := by
    unfold IsSorted at hS
    rwa [← hdecomp]
  have hpw' := List.pairwise_append.mp hpw
  have hpre : ∀ D ∈ st.chunks.take k, SetFeerateLE G st.chunks[k] D :=
    fun D hD => hpw'.2.2 D hD st.chunks[k] (List.mem_cons_self ..)
  have hpost : ∀ D ∈ st.chunks.drop (k + 1), SetFeerateLE G D st.chunks[k] :=
    (List.pairwise_cons.mp hpw'.2.1).1
  have htot : G.chunkPrefixSize (st.chunks.take k ++ st.chunks[k] :: st.chunks.drop (k + 1))
      (st.chunks.take k ++ st.chunks[k] :: st.chunks.drop (k + 1)).length = G.totalSize G.txs := by
    rw [← hdecomp]; exact st.prefixSize_length_eq
  have hlt := chunkDiag_split_lt G (st.chunks.take k) (st.chunks.drop (k + 1))
    [st.sf.topComp p c] [st.sf.botComp p c] st.chunks[k]
    (st.mem_nonempty (List.getElem_mem hk))
    (by simpa using hsz) (by simpa using hfe) htot hpre hpost (by simpa using hstrict)
  rw [← hdecomp] at hlt
  simpa [splitEdgeStep] using hlt

/-- **Bulk refinement of a non-optimal chunk** (used by `pavChunkRefine_terminates_optimal`):
    if `C = st.chunks[k]` is not `ChunkOptimal G C`, let `T ⊂neq C` be a nonempty
    `TopValidRestricted` subset with `feerate(T) > feerate(C)`. Removing all active edges
    inside `C` via `clearChunk` (a bulk reset, not a single-edge SFL split) and ordering
    `T` before `C \ T` yields a valid `OrderedChunkState G` with a strictly better feerate
    diagram. -/
noncomputable def splitNonOptimalChunk (st : OrderedChunkState G) {k : ℕ} (hk : k < st.chunks.length)
    {T : Finset α} (hTsub : T ⊆ st.chunks[k]) (_hTne : T ≠ ∅) (_hTneC : T ≠ st.chunks[k])
    (hTVR : TopValidRestricted G T st.chunks[k]) :
    OrderedChunkState G :=
  let C := st.chunks[k]
  let B := C \ T
  let headT := (linearizationExists (G.restrict T)).choose
  let headB := (linearizationExists (G.restrict B)).choose
  let lT := headT.map (fun t => ({t} : Finset α))
  let lB := headB.map (fun t => ({t} : Finset α))
  let l₁ := st.chunks.take k
  let l₂ := st.chunks.drop (k + 1)
  let hC_mem := (st.mem_iff C).mp (List.getElem_mem hk)
  let t₀ := hC_mem.choose
  let ht₀ := hC_mem.choose_spec.1
  let hC_eq : C = st.sf.chunk t₀ := hC_mem.choose_spec.2
  let sf' := st.sf.clearChunk (st.sf.chunk t₀)
  { sf := sf'
    chunks := l₁ ++ (lT ++ lB) ++ l₂
    nodup := by
      have hdecomp := list_eq_take_cons_drop st.chunks hk
      have hnd := hdecomp ▸ st.nodup
      obtain ⟨hnd1, hnd2, hdj⟩ := List.nodup_append.mp hnd
      obtain ⟨hC_not_l2, hnd_l2⟩ := List.nodup_cons.mp hnd2
      have hheadT := (linearizationExists (G.restrict T)).choose_spec
      have hheadB := (linearizationExists (G.restrict B)).choose_spec
      have hTcov : headT.toFinset = T := by simpa [headT] using hheadT.coverage
      have hBcov : headB.toFinset = B := by simpa [headB] using hheadB.coverage
      have hndT : lT.Nodup := hheadT.nodup.map (fun _ _ h => Finset.singleton_injective h)
      have hndB : lB.Nodup := hheadB.nodup.map (fun _ _ h => Finset.singleton_injective h)
      have hdisj_TB : ∀ x ∈ lT, ∀ y ∈ lB, x ≠ y := by
        intro x hx y hy heq
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        obtain ⟨v, hv, hvy⟩ := List.mem_map.mp hy
        have huv : u = v := Finset.singleton_injective (heq.trans hvy.symm)
        subst huv
        have huT : u ∈ T := hTcov ▸ List.mem_toFinset.mpr hu
        have huB : u ∈ B := hBcov ▸ List.mem_toFinset.mpr hv
        exact (Finset.mem_sdiff.mp huB).2 huT
      have hndTB : (lT ++ lB).Nodup := List.nodup_append.mpr ⟨hndT, hndB, hdisj_TB⟩
      -- Any singleton {u} with u ∈ C cannot equal any other chunk D ∈ l₁ ++ l₂
      have hsing_not_other : ∀ D ∈ l₁ ++ l₂, ∀ X ∈ lT ++ lB, D ≠ X := by
        intro D hD X hX heq
        subst heq
        have huC : ∃ u ∈ C, D = {u} := by
          rcases List.mem_append.mp hX with hXT | hXB
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hXT
            exact ⟨u, hTsub (hTcov ▸ List.mem_toFinset.mpr hu), rfl⟩
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hXB
            exact ⟨u, Finset.sdiff_subset (hBcov ▸ List.mem_toFinset.mpr hu), rfl⟩
        obtain ⟨u, huC, rfl⟩ := huC
        have hD_in : ({u} : Finset α) ∈ st.chunks := by
          rw [hdecomp]
          rcases List.mem_append.mp hD with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        have hne_C : ({u} : Finset α) ≠ C := by
          intro h
          rcases List.mem_append.mp hD with h1 | h2
          · exact hdj {u} h1 C (List.mem_cons_self ..) h
          · have hC_not_l2' : C ∉ l₂ := hC_not_l2
            exact hC_not_l2' (h ▸ h2)
        obtain ⟨v, hv, hvEq⟩ := (st.mem_iff {u}).mp hD_in
        have hdisj := (st.sf.chunk_disj_or_eq hv ht₀).resolve_right (by rw [← hvEq, ← hC_eq]; exact hne_C)
        rw [← hvEq, ← hC_eq] at hdisj
        exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self u) huC
      rw [List.append_assoc, List.nodup_append]
      refine ⟨hnd1, List.nodup_append.mpr ⟨hndTB, hnd_l2, fun x hx y hy =>
        (hsing_not_other y (List.mem_append_right _ hy) x hx).symm⟩, ?_⟩
      intro x hx y hy
      rcases List.mem_append.mp hy with hTB | hl2
      · exact hsing_not_other x (List.mem_append_left _ hx) y hTB
      · exact hdj x hx y (List.mem_cons_of_mem _ hl2)
    mem_iff := by
      intro D
      have hdecomp := list_eq_take_cons_drop st.chunks hk
      have hheadT := (linearizationExists (G.restrict T)).choose_spec
      have hheadB := (linearizationExists (G.restrict B)).choose_spec
      have hTcov : headT.toFinset = T := by simpa [headT] using hheadT.coverage
      have hBcov : headB.toFinset = B := by simpa [headB] using hheadB.coverage
      have hTB_mem : ∀ X, X ∈ lT ++ lB ↔ ∃ u ∈ C, X = {u} := by
        intro X
        simp only [List.mem_append, lT, lB, List.mem_map]
        constructor
        · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
          · exact ⟨u, hTsub (hTcov ▸ List.mem_toFinset.mpr hu), rfl⟩
          · exact ⟨u, Finset.sdiff_subset (hBcov ▸ List.mem_toFinset.mpr hu), rfl⟩
        · rintro ⟨u, huC, rfl⟩
          by_cases huT : u ∈ T
          · left; exact ⟨u, List.mem_toFinset.mp (hTcov.symm ▸ huT), rfl⟩
          · right; exact ⟨u, List.mem_toFinset.mp (hBcov.symm ▸ Finset.mem_sdiff.mpr ⟨huC, huT⟩), rfl⟩
      constructor
      · intro hD
        rw [List.append_assoc] at hD
        rcases List.mem_append.mp hD with h1 | hrest
        · have hD_orig : D ∈ st.chunks := hdecomp ▸ List.mem_append_left _ h1
          obtain ⟨t, htG, rfl⟩ := (st.mem_iff D).mp hD_orig
          have ht_not : t ∉ st.sf.chunk t₀ := fun htC => by
            have hdj := (List.nodup_append.mp (hdecomp ▸ st.nodup)).2.2
            have heq : st.sf.chunk t = C := by
              rw [hC_eq]; exact (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp htC).2).symm
            exact hdj (st.sf.chunk t) h1 C (List.mem_cons_self ..) heq
          exact ⟨t, htG, (st.sf.clearChunk_chunk_not_mem ht_not).symm⟩
        · rcases List.mem_append.mp hrest with hTB | h2
          · obtain ⟨u, huC, rfl⟩ := (hTB_mem D).mp hTB
            have huG : u ∈ G.txs := st.mem_subset_txs (List.getElem_mem hk) huC
            exact ⟨u, huG, (st.sf.clearChunk_chunk_mem ht₀ (hC_eq ▸ huC)).symm⟩
          · have hD_orig : D ∈ st.chunks := hdecomp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h2)
            obtain ⟨t, htG, rfl⟩ := (st.mem_iff D).mp hD_orig
            have ht_not : t ∉ st.sf.chunk t₀ := fun htC => by
              have hC_not : C ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp (hdecomp ▸ st.nodup)).2.1).1
              have heq : st.sf.chunk t = C := by
                rw [hC_eq]; exact (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp htC).2).symm
              exact hC_not (heq ▸ h2)
            exact ⟨t, htG, (st.sf.clearChunk_chunk_not_mem ht_not).symm⟩
      · rintro ⟨t, htG, rfl⟩
        by_cases ht : t ∈ st.sf.chunk t₀
        · rw [st.sf.clearChunk_chunk_mem ht₀ ht]
          exact List.mem_append_left _ (List.mem_append_right _ ((hTB_mem _).mpr ⟨t, hC_eq.symm ▸ ht, rfl⟩))
        · rw [st.sf.clearChunk_chunk_not_mem ht]
          have hmem : st.sf.chunk t ∈ st.chunks := (st.mem_iff _).mpr ⟨t, htG, rfl⟩
          rw [hdecomp] at hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · rcases List.mem_cons.mp h2 with heqC | h2'
            · exfalso
              have heqC' : st.sf.chunk t = C := heqC
              have htC : t ∈ C := by rw [← heqC']; exact st.sf.chunk_mem_self htG
              exact ht (by rw [← hC_eq]; exact htC)
            · exact List.mem_append_right _ h2'
    top_order := by
      intro i j hi hj u v huv hu hv
      have hl1 : l₁.length = k := List.length_take_of_le (by omega)
      have hheadT := (linearizationExists (G.restrict T)).choose_spec
      have hheadB := (linearizationExists (G.restrict B)).choose_spec
      have hTcov : headT.toFinset = T := by simpa [headT] using hheadT.coverage
      have hBcov : headB.toFinset = B := by simpa [headB] using hheadB.coverage
      -- Classify any index in l₁ ++ (lT ++ lB) ++ l₂
      have map_idx : ∀ (idx : ℕ) (hidx : idx < (l₁ ++ (lT ++ lB) ++ l₂).length) (w : α),
          w ∈ (l₁ ++ (lT ++ lB) ++ l₂)[idx] →
          (∃ (h : idx < st.chunks.length), idx < k ∧ w ∈ st.chunks[idx]) ∨
          (∃ (tIdx : ℕ) (ht : tIdx < headT.length), idx = k + tIdx ∧ w = headT[tIdx] ∧ w ∈ T) ∨
          (∃ (bIdx : ℕ) (hb : bIdx < headB.length), idx = k + headT.length + bIdx ∧ w = headB[bIdx] ∧ w ∈ B) ∨
          (∃ (h : idx - (lT.length + lB.length) + 1 < st.chunks.length),
            k + lT.length + lB.length ≤ idx ∧ w ∈ st.chunks[idx - (lT.length + lB.length) + 1]) := by
        intro idx hidx w hw
        by_cases h1 : idx < k
        · have hget : (l₁ ++ (lT ++ lB) ++ l₂)[idx] = st.chunks[idx] := by
            rw [List.getElem_append_left (by simp [hl1]; omega),
                List.getElem_append_left (by omega)]
            simp [l₁]
          exact Or.inl ⟨by omega, h1, hget ▸ hw⟩
        · by_cases h2 : idx < k + lT.length
          · have htIdx : idx - k < headT.length := by simp [lT] at h2; omega
            have hget : (l₁ ++ (lT ++ lB) ++ l₂)[idx] = {headT[idx - k]} := by
              rw [List.getElem_append_left (by simp [hl1]; omega),
                  List.getElem_append_right (by omega),
                  List.getElem_append_left (by omega)]
              simp [lT, hl1]
            have hw_eq : w = headT[idx - k] := Finset.mem_singleton.mp (hget ▸ hw)
            have hwT : w ∈ T := hTcov ▸ List.mem_toFinset.mpr (hw_eq ▸ List.getElem_mem htIdx)
            exact Or.inr (Or.inl ⟨idx - k, htIdx, by omega, hw_eq, hwT⟩)
          · by_cases h3 : idx < k + lT.length + lB.length
            · have hbIdx : idx - k - headT.length < headB.length := by simp [lT, lB] at h2 h3; omega
              have hget : (l₁ ++ (lT ++ lB) ++ l₂)[idx] = {headB[idx - k - headT.length]} := by
                rw [List.getElem_append_left (by simp [hl1]; omega),
                    List.getElem_append_right (by omega),
                    List.getElem_append_right (by simp [lT, hl1] at h2 ⊢; omega)]
                simp only [lB, List.getElem_map, hl1, lT, List.length_map]
              have hw_eq : w = headB[idx - k - headT.length] := Finset.mem_singleton.mp (hget ▸ hw)
              have hwB : w ∈ B := hBcov ▸ List.mem_toFinset.mpr (hw_eq ▸ List.getElem_mem hbIdx)
              exact Or.inr (Or.inr (Or.inl ⟨idx - k - headT.length, hbIdx, by simp [lT] at h2; omega, hw_eq, hwB⟩))
            · have hidx_orig : idx - (lT.length + lB.length) + 1 < st.chunks.length := by
                simp only [List.length_append, hl1, l₂, List.length_drop] at hidx
                omega
              have hget : (l₁ ++ (lT ++ lB) ++ l₂)[idx] = st.chunks[idx - (lT.length + lB.length) + 1] := by
                rw [List.getElem_append_right (by simp [hl1]; omega)]
                simp only [l₂, List.getElem_drop, List.length_append, hl1]
                congr 1; omega
              exact Or.inr (Or.inr (Or.inr ⟨hidx_orig, by omega, hget ▸ hw⟩))
      obtain hci := map_idx i hi u hu
      obtain hcj := map_idx j hj v hv
      have hlenT : lT.length = headT.length := by simp [lT]
      have hlenB : lB.length = headB.length := by simp [lB]
      rcases hci with ⟨hi₀, h1i, hu₀⟩ | ⟨ti, hti, rfl, rfl, huT⟩ | ⟨bi, hbi, rfl, rfl, huB⟩ | ⟨hi₀, h4i, hu₀⟩
      · rcases hcj with ⟨hj₀, h1j, hv₀⟩ | ⟨tj, htj, rfl, rfl, hvT⟩ | ⟨bj, hbj, rfl, rfl, hvB⟩ | ⟨hj₀, h4j, hv₀⟩
        · exact st.top_order i j hi₀ hj₀ u v huv hu₀ hv₀
        · omega
        · omega
        · omega
      · rcases hcj with ⟨hj₀, h1j, hv₀⟩ | ⟨tj, htj, rfl, rfl, hvT⟩ | ⟨bj, hbj, rfl, rfl, hvB⟩ | ⟨hj₀, h4j, hv₀⟩
        · have := st.top_order k j hk hj₀ _ v huv (hTsub huT) hv₀; omega
        · have hord := hheadT.order _ _ ⟨huv, huT, hvT⟩
          rw [List.Nodup.idxOf_getElem hheadT.nodup ti hti,
              List.Nodup.idxOf_getElem hheadT.nodup tj htj] at hord
          omega
        · omega
        · omega
      · rcases hcj with ⟨hj₀, h1j, hv₀⟩ | ⟨tj, htj, rfl, rfl, hvT⟩ | ⟨bj, hbj, rfl, rfl, hvB⟩ | ⟨hj₀, h4j, hv₀⟩
        · have := st.top_order k j hk hj₀ _ v huv (Finset.sdiff_subset huB) hv₀; omega
        · -- u ∈ B = C \ T, v ∈ T, G.dep u v contradicts TopValidRestricted G T C!
          exact absurd (hTVR _ _ huv (Finset.sdiff_subset huB) (hTsub hvT) hvT)
            (Finset.mem_sdiff.mp huB).2
        · have hord := hheadB.order _ _ ⟨huv, huB, hvB⟩
          rw [List.Nodup.idxOf_getElem hheadB.nodup bi hbi,
              List.Nodup.idxOf_getElem hheadB.nodup bj hbj] at hord
          omega
        · omega
      · rcases hcj with ⟨hj₀, h1j, hv₀⟩ | ⟨tj, htj, rfl, rfl, hvT⟩ | ⟨bj, hbj, rfl, rfl, hvB⟩ | ⟨hj₀, h4j, hv₀⟩
        · have := st.top_order _ j hi₀ hj₀ u v huv hu₀ hv₀; omega
        · have := st.top_order _ k hi₀ hk u _ huv hu₀ (hTsub hvT); omega
        · have := st.top_order _ k hi₀ hk u _ huv hu₀ (Finset.sdiff_subset hvB); omega
        · have := st.top_order _ _ hi₀ hj₀ u v huv hu₀ hv₀; omega }

private lemma map_singleton_sum_size (G : TxGraph α) {L : List α} (hnd : L.Nodup) :
    ((L.map (fun t => ({t} : Finset α))).map G.totalSize).sum = G.totalSize L.toFinset := by
  induction L with
  | nil => simp [totalSize]
  | cons a rest ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [ih hnd']
    have ha_not : a ∉ rest.toFinset := by simpa using ha
    simp [totalSize, Finset.sum_insert ha_not]

private lemma map_singleton_sum_fee (G : TxGraph α) {L : List α} (hnd : L.Nodup) :
    ((L.map (fun t => ({t} : Finset α))).map G.totalFee).sum = G.totalFee L.toFinset := by
  induction L with
  | nil => simp [totalFee]
  | cons a rest ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [ih hnd']
    have ha_not : a ∉ rest.toFinset := by simpa using ha
    simp [totalFee, Finset.sum_insert ha_not]

/-- Splitting a non-optimal chunk in a feerate-sorted state strictly improves the feerate diagram. -/
theorem splitNonOptimalChunk_diagLT (st : OrderedChunkState G) (hS : st.IsSorted)
    {k : ℕ} (hk : k < st.chunks.length)
    {T : Finset α} (hTsub : T ⊆ st.chunks[k]) (hTne : T ≠ ∅) (hTneC : T ≠ st.chunks[k])
    (hTVR : TopValidRestricted G T st.chunks[k])
    (hviol : ¬ SetFeerateLE G T st.chunks[k]) :
    ChunkDiagLT G st.chunks (st.splitNonOptimalChunk hk hTsub hTne hTneC hTVR).chunks := by
  have hdecomp := list_eq_take_cons_drop st.chunks hk
  have hheadT := (linearizationExists (G.restrict T)).choose_spec
  have hheadB := (linearizationExists (G.restrict (st.chunks[k] \ T))).choose_spec
  set lT := (linearizationExists (G.restrict T)).choose.map (fun t => ({t} : Finset α))
  set lB := (linearizationExists (G.restrict (st.chunks[k] \ T))).choose.map (fun t => ({t} : Finset α))
  have hlT_sz : (lT.map G.totalSize).sum = G.totalSize T := by
    rw [map_singleton_sum_size G hheadT.nodup, hheadT.coverage]; rfl
  have hlT_fee : (lT.map G.totalFee).sum = G.totalFee T := by
    rw [map_singleton_sum_fee G hheadT.nodup, hheadT.coverage]; rfl
  have hlB_sz : (lB.map G.totalSize).sum = G.totalSize (st.chunks[k] \ T) := by
    rw [map_singleton_sum_size G hheadB.nodup, hheadB.coverage]; rfl
  have hlB_fee : (lB.map G.totalFee).sum = G.totalFee (st.chunks[k] \ T) := by
    rw [map_singleton_sum_fee G hheadB.nodup, hheadB.coverage]; rfl
  have hsz : (lT.map G.totalSize).sum + (lB.map G.totalSize).sum = G.totalSize st.chunks[k] := by
    rw [hlT_sz, hlB_sz]
    simp only [totalSize]
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hTsub]
  have hfe : (lT.map G.totalFee).sum + (lB.map G.totalFee).sum = G.totalFee st.chunks[k] := by
    rw [hlT_fee, hlB_fee]
    simp only [totalFee]
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hTsub]
  have hstrict : G.totalFee st.chunks[k] * (lT.map G.totalSize).sum <
      (lT.map G.totalFee).sum * G.totalSize st.chunks[k] := by
    rw [hlT_sz, hlT_fee]
    simp only [SetFeerateLE, not_le] at hviol
    exact hviol
  have hpw : (st.chunks.take k ++ st.chunks[k] :: st.chunks.drop (k + 1)).Pairwise
      (fun A B => SetFeerateLE G B A) := by
    unfold IsSorted at hS
    rwa [← hdecomp]
  have hpw' := List.pairwise_append.mp hpw
  have hpre : ∀ D ∈ st.chunks.take k, SetFeerateLE G st.chunks[k] D :=
    fun D hD => hpw'.2.2 D hD st.chunks[k] (List.mem_cons_self ..)
  have hpost : ∀ D ∈ st.chunks.drop (k + 1), SetFeerateLE G D st.chunks[k] :=
    (List.pairwise_cons.mp hpw'.2.1).1
  have htot : G.chunkPrefixSize (st.chunks.take k ++ st.chunks[k] :: st.chunks.drop (k + 1))
      (st.chunks.take k ++ st.chunks[k] :: st.chunks.drop (k + 1)).length = G.totalSize G.txs := by
    rw [← hdecomp]; exact st.prefixSize_length_eq
  have hlt := chunkDiag_split_lt G (st.chunks.take k) (st.chunks.drop (k + 1))
    lT lB st.chunks[k] (st.mem_nonempty (List.getElem_mem hk))
    hsz hfe htot hpre hpost hstrict
  rw [← hdecomp] at hlt
  exact hlt

/-! ### Finite state space and well-foundedness of `ChunkDiagLT` -/

/-- The type of valid chunk lists of `G`: duplicate-free lists of subsets of `G.txs`
    of length at most `G.txs.card`. -/
private abbrev ValidChunkList (G : TxGraph α) :=
  { cs : List (Finset α) // cs.length ≤ G.txs.card ∧ ∀ C ∈ cs, C ⊆ G.txs }

/-- `ValidChunkList G` is finite, because each list has bounded length over `G.txs.powerset`. -/
private theorem finite_validChunkList (G : TxGraph α) : Finite (ValidChunkList G) := by
  let f : ValidChunkList G → Fin (G.txs.card + 1) → Option { S : Finset α // S ∈ G.txs.powerset } :=
    fun ⟨cs, _, hsub⟩ i =>
      if h : i.val < cs.length then
        some ⟨cs[i.val], Finset.mem_powerset.mpr (hsub cs[i.val] (List.getElem_mem h))⟩
      else none
  have hf_inj : Function.Injective f := by
    intro ⟨cs₁, h1, hs1⟩ ⟨cs₂, h2, hs2⟩ heq
    have hlen : cs₁.length = cs₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hval := congrFun heq ⟨cs₁.length, Nat.lt_succ_of_le h1⟩
        simp only [f, lt_irrefl, ↓reduceDIte, hlt, reduceCtorEq] at hval
      · have hval := congrFun heq ⟨cs₂.length, Nat.lt_succ_of_le h2⟩
        simp only [f, lt_irrefl, ↓reduceDIte, hgt, reduceCtorEq] at hval
    apply Subtype.ext
    apply List.ext_getElem hlen
    intro i hi₁ hi₂
    have hval := congrFun heq ⟨i, by omega⟩
    simp only [f, hi₁, hi₂, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hval
    exact hval
  exact Finite.of_injective f hf_inj

/-- **Well-foundedness of strict diagram improvement** on `OrderedChunkState G`:
    no infinite strictly improving sequence of chunk-level feerate diagrams exists. -/
theorem chunkDiagLT_wf (G : TxGraph α) :
    WellFounded (fun st₂ st₁ : OrderedChunkState G => ChunkDiagLT G st₁.chunks st₂.chunks) := by
  letI : Finite (ValidChunkList G) := finite_validChunkList G
  let rel : ValidChunkList G → ValidChunkList G → Prop :=
    fun v₂ v₁ => ChunkDiagLT G v₁.val v₂.val
  have hwf_val : WellFounded rel :=
    @Finite.wellFounded_of_trans_of_irrefl (ValidChunkList G) _ rel
      ⟨fun _ _ _ h1 h2 => chunkDiagLT_trans G h2 h1⟩
      ⟨fun a => chunkDiagLT_irrefl G a.val⟩
  let embed : OrderedChunkState G → ValidChunkList G :=
    fun st => ⟨st.chunks, st.length_le_card, fun C hC => st.mem_subset_txs hC⟩
  exact InvImage.wf embed hwf_val

/-- **PAV + Chunk-Refinement Termination Theorem**:
    Starting from any `OrderedChunkState G` (in particular `ofLinearization` on
    `SpanningForest.empty`), repeatedly normalizing via PAV merge/swap (`pavNormalize`)
    and refining any non-optimal chunk via `splitNonOptimalChunk` (which uses `clearChunk`)
    terminates in finitely many steps at a state satisfying `NoMerge ∧ AllChunksOptimal`,
    whose `chunkingToLinearization` is an `IsOptimalLinearization G`.

    Note: this is a PAV + chunk-refinement procedure rather than Wuille's single-edge SFL
    loop, and terminates at `NoMerge ∧ AllChunksOptimal` (which does not imply `NoSplit`
    on the active spanning tree when back-edges are present). See Section 3 for the exact
    converse `chunkOptimal_exists_noSplit_forest` and `exists_noMerge_noSplit_spanningForest`. -/
theorem pavChunkRefine_terminates_optimal (G : TxGraph α) (st₀ : OrderedChunkState G) :
    ∃ st : OrderedChunkState G,
      ChunkDiagLE G st₀.chunks st.chunks ∧
      NoMerge (chunking_of_spanning_forest st.sf) ∧
      AllChunksOptimal G (chunking_of_spanning_forest st.sf) ∧
      IsOptimalLinearization G
        (chunkingToLinearization (chunking_of_spanning_forest st.sf)) := by
  -- First normalize st₀, then induct using well-foundedness of ChunkDiagLT.
  suffices h : ∀ st : OrderedChunkState G, st.IsSorted →
      ∃ st' : OrderedChunkState G,
        ChunkDiagLE G st.chunks st'.chunks ∧
        NoMerge (chunking_of_spanning_forest st'.sf) ∧
        AllChunksOptimal G (chunking_of_spanning_forest st'.sf) ∧
        IsOptimalLinearization G
          (chunkingToLinearization (chunking_of_spanning_forest st'.sf)) by
    obtain ⟨st', hle, hNM, hOpt, hIsOpt⟩ := h st₀.pavNormalize st₀.pavNormalize_isSorted
    exact ⟨st', chunkDiagLE_trans G st₀.pavNormalize_diagLE hle, hNM, hOpt, hIsOpt⟩
  intro st
  induction st using (chunkDiagLT_wf G).induction with
  | h st ih =>
    intro hS
    by_cases hOpt : AllChunksOptimal G (chunking_of_spanning_forest st.sf)
    · have hNM := st.isSorted_noMerge hS
      exact ⟨st, chunkDiagLE_refl G _, hNM, hOpt,
        (isOptimalLinearizationDiag_iff _).2
          (optimal_of_no_merge_and_all_chunks_optimal _ hNM hOpt)⟩
    · -- Some chunk is not ChunkOptimal: split it via clearChunk and PAV-normalize, strictly raising chunkDiag.
      simp only [AllChunksOptimal, ChunkOptimal, chunking_of_spanning_forest] at hOpt
      push_neg at hOpt
      obtain ⟨t, htG, T, hTsub, hTne, hTneC, hTVR, hviol⟩ := hOpt
      have hC_mem : st.sf.chunk t ∈ st.chunks := (st.mem_iff _).mpr ⟨t, htG, rfl⟩
      obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem hC_mem
      rw [← hkEq] at hTsub hTneC hTVR hviol
      set st_split := st.splitNonOptimalChunk hk hTsub hTne.ne_empty hTneC hTVR
      set st_next := st_split.pavNormalize
      have hlt_split : ChunkDiagLT G st.chunks st_split.chunks :=
        st.splitNonOptimalChunk_diagLT hS hk hTsub hTne.ne_empty hTneC hTVR hviol
      have hlt_next : ChunkDiagLT G st.chunks st_next.chunks :=
        chunkDiagLT_of_lt_of_le G hlt_split st_split.pavNormalize_diagLE
      obtain ⟨st', hle', hNM', hOpt', hIsOpt'⟩ := ih st_next hlt_next st_split.pavNormalize_isSorted
      exact ⟨st', chunkDiagLE_trans G hlt_next.1 hle', hNM', hOpt', hIsOpt'⟩

end OrderedChunkState

/-! ## Section 3: Exact Converse (`ChunkOptimal → NoSplit`) and Completeness of the SFL Characterization

We prove that every nonempty `ChunkOptimal` subset `C ⊆ G.txs` admits a `NoSplit`
spanning forest on `G.restrict C` whose components all have the same feerate as `C`.
The proof proceeds in two elementary integer-arithmetic stages:
1. **Integer augmenting paths (Ford-Fulkerson)**: route the integer fee excesses
   `excess G C v = fee(v) * size(C) - fee(C) * size(v)` along reverse dependency edges
   until residual deficit reaches 0 (a zero-cut would violate `ChunkOptimal G C`).
2. **Cycle cancellation**: repeatedly cancel the minimum forward flow around any
   undirected cycle in the support of the flow until the support is acyclic, yielding
   a `SpanningForest (G.restrict C)` satisfying `NoSplit`.

Combining this with `OrderedChunkState.pavChunkRefine_terminates_optimal` yields
`exists_noMerge_noSplit_spanningForest` and `sfl_characterization_total` (completeness
and total correctness of the `NoMerge ∧ NoSplit` spanning-forest characterization). -/

section ConverseAndTotalCorrectness

variable {G : TxGraph α}

/-! ### Integer excess and flows on a chunk `C` -/

/-- Integer fee surplus of transaction `v` relative to the average feerate of `C`. -/
private def excess (G : TxGraph α) (C : Finset α) (v : α) : ℤ :=
  (G.fee v : ℤ) * (G.totalSize C : ℤ) - (G.totalFee C : ℤ) * (G.size v : ℤ)

private lemma sum_excess_eq (G : TxGraph α) (C S : Finset α) :
    ∑ v ∈ S, excess G C v =
      (G.totalFee S : ℤ) * (G.totalSize C : ℤ) - (G.totalFee C : ℤ) * (G.totalSize S : ℤ) := by
  simp only [excess, totalFee, totalSize, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Nat.cast_sum]

private lemma sum_excess_self (G : TxGraph α) (C : Finset α) :
    ∑ v ∈ C, excess G C v = 0 := by
  rw [sum_excess_eq]; ring

private lemma sum_excess_nonpos_of_chunkOptimal {G : TxGraph α} {C : Finset α}
    (hOpt : ChunkOptimal G C) {S : Finset α} (hSC : S ⊆ C)
    (hTVR : TopValidRestricted G S C) :
    ∑ v ∈ S, excess G C v ≤ 0 := by
  by_cases hSne : S = ∅
  · subst hSne; simp
  · by_cases hSeC : S = C
    · subst hSeC; rw [sum_excess_self]
    · have hle : G.totalFee S * G.totalSize C ≤ G.totalFee C * G.totalSize S :=
        hOpt S hSC hSne hSeC hTVR
      rw [sum_excess_eq]
      have hle_z : (G.totalFee S : ℤ) * (G.totalSize C : ℤ) ≤
          (G.totalFee C : ℤ) * (G.totalSize S : ℤ) := by exact_mod_cast hle
      linarith

/-- A non-negative integer flow supported on dependency edges inside `C`. -/
private def FlowValid (G : TxGraph α) (C : Finset α) (f : α → α → ℕ) : Prop :=
  ∀ p c, 0 < f p c → G.dep p c ∧ p ∈ C ∧ c ∈ C

/-- Net integer flow leaving vertex `v` toward its parents minus flow arriving from children. -/
private def netOut (C : Finset α) (f : α → α → ℕ) (v : α) : ℤ :=
  (∑ p ∈ C, (f p v : ℤ)) - (∑ c ∈ C, (f v c : ℤ))

/-- Residual excess at vertex `v` under flow `f`. -/
private def resExcess (G : TxGraph α) (C : Finset α) (f : α → α → ℕ) (v : α) : ℤ :=
  excess G C v - netOut C f v

/-- Total positive residual excess (termination measure for Ford-Fulkerson). -/
private def flowDeficit (G : TxGraph α) (C : Finset α) (f : α → α → ℕ) : ℕ :=
  ∑ v ∈ C, (resExcess G C f v).toNat

omit [DecidableEq α] in
private lemma sum_netOut_eq_zero (C : Finset α) (f : α → α → ℕ) :
    ∑ v ∈ C, netOut C f v = 0 := by
  simp only [netOut, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  ring

private lemma sum_resExcess_eq_zero (G : TxGraph α) (C : Finset α) (f : α → α → ℕ) :
    ∑ v ∈ C, resExcess G C f v = 0 := by
  simp only [resExcess, Finset.sum_sub_distrib, sum_excess_self, sum_netOut_eq_zero, sub_self]

private lemma flowDeficit_eq_zero_iff (G : TxGraph α) (C : Finset α) (f : α → α → ℕ) :
    flowDeficit G C f = 0 ↔ ∀ v ∈ C, resExcess G C f v = 0 := by
  constructor
  · intro h0
    have hall_le : ∀ v ∈ C, resExcess G C f v ≤ 0 := by
      intro v hv
      have hto : (resExcess G C f v).toNat = 0 :=
        (Finset.sum_eq_zero_iff.mp h0) v hv
      omega
    intro v hv
    by_contra hne
    have hlt : resExcess G C f v < 0 := lt_of_le_of_ne (hall_le v hv) hne
    have hsum_neg : ∑ u ∈ C, resExcess G C f u < 0 := by
      have := Finset.sum_lt_sum (f := fun u => resExcess G C f u) (g := fun _ => (0 : ℤ))
        (fun u hu => hall_le u hu) ⟨v, hv, hlt⟩
      simpa using this
    linarith [sum_resExcess_eq_zero G C f]
  · intro hall
    apply Finset.sum_eq_zero
    intro v hv
    rw [hall v hv]; rfl

/-- Updating a single directed edge `(a, b)` in a flow function. -/
private def updateFlow (f : α → α → ℕ) (a b : α) (val : ℕ) : α → α → ℕ :=
  fun x y => if x = a ∧ y = b then val else f x y

private lemma netOut_updateFlow_add (C : Finset α) (f : α → α → ℕ) {a b : α}
    (ha : a ∈ C) (hb : b ∈ C) (δ : ℕ) (x : α) :
    netOut C (updateFlow f a b (f a b + δ)) x =
      netOut C f x + (if x = b then (δ : ℤ) else 0) - (if x = a then (δ : ℤ) else 0) := by
  simp only [netOut, updateFlow]
  have h1 : ∑ p ∈ C, ((if p = a ∧ x = b then f a b + δ else f p x : ℕ) : ℤ) =
      (∑ p ∈ C, (f p x : ℤ)) + (if x = b then (δ : ℤ) else 0) := by
    by_cases hxb : x = b
    · subst hxb
      simp only [and_true, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase C (fun p => (f p x : ℤ)) ha]
      have hrest : ∑ p ∈ C.erase a, ((if p = a then f a x + δ else f p x : ℕ) : ℤ) =
          ∑ p ∈ C.erase a, (f p x : ℤ) :=
        Finset.sum_congr rfl fun p hp => by simp [(Finset.mem_erase.mp hp).1]
      rw [hrest]; simp; ring
    · simp only [hxb, and_false, ↓reduceIte, add_zero]
  have h2 : ∑ c ∈ C, ((if x = a ∧ c = b then f a b + δ else f x c : ℕ) : ℤ) =
      (∑ c ∈ C, (f x c : ℤ)) + (if x = a then (δ : ℤ) else 0) := by
    by_cases hxa : x = a
    · subst hxa
      simp only [true_and, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hb, ← Finset.add_sum_erase C (fun c => (f x c : ℤ)) hb]
      have hrest : ∑ c ∈ C.erase b, ((if c = b then f x b + δ else f x c : ℕ) : ℤ) =
          ∑ c ∈ C.erase b, (f x c : ℤ) :=
        Finset.sum_congr rfl fun c hc => by simp [(Finset.mem_erase.mp hc).1]
      rw [hrest]; simp; ring
    · simp only [hxa, false_and, ↓reduceIte, add_zero]
  rw [h1, h2]; ring

private lemma netOut_updateFlow_sub (C : Finset α) (f : α → α → ℕ) {a b : α}
    (ha : a ∈ C) (hb : b ∈ C) {δ : ℕ} (hδ : δ ≤ f a b) (x : α) :
    netOut C (updateFlow f a b (f a b - δ)) x =
      netOut C f x + (if x = a then (δ : ℤ) else 0) - (if x = b then (δ : ℤ) else 0) := by
  simp only [netOut, updateFlow]
  have h1 : ∑ p ∈ C, ((if p = a ∧ x = b then f a b - δ else f p x : ℕ) : ℤ) =
      (∑ p ∈ C, (f p x : ℤ)) - (if x = b then (δ : ℤ) else 0) := by
    by_cases hxb : x = b
    · subst hxb
      simp only [and_true, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase C (fun p => (f p x : ℤ)) ha]
      have hrest : ∑ p ∈ C.erase a, ((if p = a then f a x - δ else f p x : ℕ) : ℤ) =
          ∑ p ∈ C.erase a, (f p x : ℤ) :=
        Finset.sum_congr rfl fun p hp => by simp [(Finset.mem_erase.mp hp).1]
      rw [hrest]; simp only [↓reduceIte, Nat.cast_sub hδ]; ring
    · simp only [hxb, and_false, ↓reduceIte]; ring
  have h2 : ∑ c ∈ C, ((if x = a ∧ c = b then f a b - δ else f x c : ℕ) : ℤ) =
      (∑ c ∈ C, (f x c : ℤ)) - (if x = a then (δ : ℤ) else 0) := by
    by_cases hxa : x = a
    · subst hxa
      simp only [true_and, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hb, ← Finset.add_sum_erase C (fun c => (f x c : ℤ)) hb]
      have hrest : ∑ c ∈ C.erase b, ((if c = b then f x b - δ else f x c : ℕ) : ℤ) =
          ∑ c ∈ C.erase b, (f x c : ℤ) :=
        Finset.sum_congr rfl fun c hc => by simp [(Finset.mem_erase.mp hc).1]
      rw [hrest]; simp only [↓reduceIte, Nat.cast_sub hδ]; ring
    · simp only [hxa, false_and, ↓reduceIte]; ring
  rw [h1, h2]; ring

/-! ### Stage 1: Integer Ford-Fulkerson augmenting path proof -/

/-- Residual graph step relation: forward edge `c → p` when `G.dep p c`, or backward `p → c` when `0 < f p c`. -/
private def residStep (G : TxGraph α) (C : Finset α) (f : α → α → ℕ) (u v : α) : Prop :=
  (G.dep v u ∧ v ∈ C ∧ u ∈ C) ∨ (0 < f u v)

/-- Any `ReflTransGen R s t` witness can be shortened to a duplicate-free chain from `s` to `t`. -/
private lemma exists_nodup_chain {R : α → α → Prop} {s t : α}
    (h : Relation.ReflTransGen R s t) :
    ∃ l : List α, l.Nodup ∧ l.head? = some s ∧ l.getLast? = some t ∧ l.IsChain R := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[t], List.nodup_singleton t, rfl, rfl, List.isChain_singleton t⟩
  | @head a b hab _ ih =>
    obtain ⟨l, hnd, hhd, hlst, hch⟩ := ih
    by_cases ha : a ∈ l
    · -- Drop everything before the first occurrence of a
      have hex : ∀ (m : List α), m.Nodup → m.getLast? = some t → m.IsChain R → a ∈ m →
          ∃ m' : List α, m'.Nodup ∧ m'.head? = some a ∧ m'.getLast? = some t ∧ m'.IsChain R := by
        intro m
        induction m with
        | nil => intro _ _ _ hmem; exact nomatch hmem
        | cons x xs ihm =>
          intro hndm hlstm hchm hmem
          by_cases hax : a = x
          · subst hax; exact ⟨a :: xs, hndm, rfl, hlstm, hchm⟩
          · have hmem' : a ∈ xs := (List.mem_cons.mp hmem).resolve_left hax
            have hlst' : xs.getLast? = some t := by
              cases xs with
              | nil => exact nomatch hmem'
              | cons y ys => simpa using hlstm
            exact ihm (List.nodup_cons.mp hndm).2 hlst' hchm.tail hmem'
      exact hex l hnd hlst hch ha
    · -- Prepend a to l
      cases l with
      | nil => simp at hhd
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        exact ⟨a :: x :: xs, List.nodup_cons.mpr ⟨ha, hnd⟩, rfl,
          by simpa using hlst, List.IsChain.cons_cons hab hch⟩

/-- Augment a valid flow by 1 unit along a duplicate-free residual chain `l` from `u` to `t`. -/
private lemma augment_along_nodup_chain {G : TxGraph α} {C : Finset α}
    (l : List α) {u t : α} (hnd : l.Nodup)
    (hhd : l.head? = some u) (hlst : l.getLast? = some t)
    (f : α → α → ℕ) (hf : FlowValid G C f)
    (hch : l.IsChain (residStep G C f)) :
    ∃ f' : α → α → ℕ, FlowValid G C f' ∧
      ∀ x ∈ C, netOut C f' x =
        netOut C f x + (if x = u then 1 else 0) - (if x = t then 1 else 0) := by
  induction l generalizing u f with
  | nil => simp at hhd
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlst
      subst hlst
      exact ⟨f, hf, fun x _ => by ring⟩
    | cons b tail =>
      obtain ⟨ha_not_in, hnd_rest⟩ := List.nodup_cons.mp hnd
      have hstep : residStep G C f a b := List.IsChain.rel_head hch
      have hch_rest : (b :: tail).IsChain (residStep G C f) := hch.tail
      have hlst_rest : (b :: tail).getLast? = some t := by simpa using hlst
      -- Single-edge update f₁ along (a, b), which only touches edges incident to a
      have hstep_upd : ∃ f₁ : α → α → ℕ, FlowValid G C f₁ ∧
          (∀ p c, p ≠ a → c ≠ a → f₁ p c = f p c) ∧
          (∀ x ∈ C, netOut C f₁ x =
            netOut C f x + (if x = a then 1 else 0) - (if x = b then 1 else 0)) := by
        rcases hstep with ⟨hdep, hbC, haC⟩ | hpos
        · refine ⟨updateFlow f b a (f b a + 1), ?_, ?_, ?_⟩
          · intro p c hpc
            simp only [updateFlow] at hpc
            split_ifs at hpc with heq
            · exact ⟨heq.1 ▸ heq.2 ▸ hdep, heq.1 ▸ hbC, heq.2 ▸ haC⟩
            · exact hf p c hpc
          · intro p c _ hca; simp [updateFlow, hca]
          · intro x _
            have h := netOut_updateFlow_add C f hbC haC 1 x
            simpa using h
        · obtain ⟨hdep, haC, hbC⟩ := hf a b hpos
          refine ⟨updateFlow f a b (f a b - 1), ?_, ?_, ?_⟩
          · intro p c hpc
            simp only [updateFlow] at hpc
            split_ifs at hpc with heq
            · exact ⟨heq.1 ▸ heq.2 ▸ hdep, heq.1 ▸ haC, heq.2 ▸ hbC⟩
            · exact hf p c hpc
          · intro p c hpa _; simp [updateFlow, hpa]
          · intro x _
            have h := netOut_updateFlow_sub C f haC hbC hpos x
            simpa using h
      obtain ⟨f₁, hf₁, hagree, hnet₁⟩ := hstep_upd
      -- Since a ∉ b :: tail, every residual step along b :: tail remains valid in f₁!
      have hch_f₁ : (b :: tail).IsChain (residStep G C f₁) := by
        have hlift : ∀ m : List α, a ∉ m → m.IsChain (residStep G C f) →
            m.IsChain (residStep G C f₁) := by
          intro m
          induction m with
          | nil => intro _ _; exact List.IsChain.nil
          | cons x xs ihm =>
            intro hna hcm
            cases xs with
            | nil => exact List.isChain_singleton x
            | cons y ys =>
              have hxy := List.IsChain.rel_head hcm
              have hxa : x ≠ a := fun h => hna (h ▸ List.mem_cons_self ..)
              have hya : y ≠ a := fun h => hna (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hxy' : residStep G C f₁ x y := by
                rcases hxy with h | hpos
                · exact Or.inl h
                · exact Or.inr (by rw [hagree x y hxa hya]; exact hpos)
              exact List.IsChain.cons_cons hxy'
                (ihm (fun h => hna (List.mem_cons_of_mem _ h)) hcm.tail)
        exact hlift (b :: tail) ha_not_in hch_rest
      obtain ⟨f₂, hf₂, hnet₂⟩ := ih hnd_rest rfl hlst_rest f₁ hf₁ hch_f₁
      refine ⟨f₂, hf₂, fun x hx => ?_⟩
      rw [hnet₂ x hx, hnet₁ x hx]; ring

/-- **Stage 1 Theorem (Integer Max-Flow Min-Cut for `ChunkOptimal`)**:
    Every `ChunkOptimal` subset `C` admits a valid non-negative integer flow `f`
    with exact flow conservation (`resExcess G C f v = 0` for all `v ∈ C`). -/
private theorem exists_balanced_flow {G : TxGraph α} {C : Finset α}
    (hOpt : ChunkOptimal G C) :
    ∃ f : α → α → ℕ, FlowValid G C f ∧ ∀ v ∈ C, resExcess G C f v = 0 := by
  have hrec : ∀ n (f : α → α → ℕ), FlowValid G C f → flowDeficit G C f = n →
      ∃ f' : α → α → ℕ, FlowValid G C f' ∧ ∀ v ∈ C, resExcess G C f' v = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro f hf hdef
      by_cases hn : n = 0
      · exact ⟨f, hf, (flowDeficit_eq_zero_iff G C f).mp (hdef.trans hn)⟩
      · -- Deficit > 0: pick s ∈ C with resExcess G C f s > 0
        have hex_s : ∃ s ∈ C, 0 < resExcess G C f s := by
          by_contra hall
          push_neg at hall
          have hzero : flowDeficit G C f = 0 := by
            apply Finset.sum_eq_zero
            intro v hv
            have := hall v hv
            omega
          exact hn (hdef.symm.trans hzero)
        obtain ⟨s, hsC, hsPos⟩ := hex_s
        -- Reachable set from s in the residual graph
        let Reach : Finset α := C.filter (fun v => Relation.ReflTransGen (residStep G C f) s v)
        have hsReach : s ∈ Reach := Finset.mem_filter.mpr ⟨hsC, Relation.ReflTransGen.refl⟩
        by_cases hex_t : ∃ t ∈ Reach, resExcess G C f t < 0
        · -- Augment along a simple residual path from s to t, strictly decreasing flowDeficit!
          obtain ⟨t, htReach, htNeg⟩ := hex_t
          obtain ⟨htC, hpath⟩ := Finset.mem_filter.mp htReach
          obtain ⟨l, hnd, hhd, hlst, hch⟩ := exists_nodup_chain hpath
          obtain ⟨f', hf', hnet'⟩ := augment_along_nodup_chain l hnd hhd hlst f hf hch
          have hst : s ≠ t := fun h => by subst h; omega
          have hres' : ∀ x ∈ C, resExcess G C f' x =
              resExcess G C f x - (if x = s then 1 else 0) + (if x = t then 1 else 0) := by
            intro x hx; simp only [resExcess, hnet' x hx]; ring
          have hdef_lt : flowDeficit G C f' < n := by
            rw [← hdef]
            have hle : ∀ x ∈ C, (resExcess G C f' x).toNat ≤ (resExcess G C f x).toNat := by
              intro x hx
              rw [hres' x hx]
              by_cases hxs : x = s <;> by_cases hxt : x = t
              · subst hxs; exact absurd hxt hst
              · subst hxs; simp only [hst, ↓reduceIte]; omega
              · subst hxt; simp only [hxs, ↓reduceIte]; omega
              · simp only [hxs, hxt, ↓reduceIte]; omega
            have hlt_s : (resExcess G C f' s).toNat < (resExcess G C f s).toNat := by
              rw [hres' s hsC]
              simp only [↓reduceIte, hst]
              omega
            exact Finset.sum_lt_sum hle ⟨s, hsC, hlt_s⟩
          exact ih _ hdef_lt f' hf' rfl
        · -- No negative-residual vertex in Reach: Reach is a TopValidRestricted cut violating ChunkOptimal!
          push_neg at hex_t
          exfalso
          have hReach_sub : Reach ⊆ C := Finset.filter_subset _ _
          have hReach_TVR : TopValidRestricted G Reach C := by
            intro p c hdep hpC hcC hcR
            have hpath := (Finset.mem_filter.mp hcR).2
            exact Finset.mem_filter.mpr ⟨hpC, hpath.tail (Or.inl ⟨hdep, hpC, hcC⟩)⟩
          -- No positive flow enters Reach from outside (TopValidRestricted) or leaves Reach (residual backward)
          have hnet_sum : ∑ v ∈ Reach, netOut C f v = 0 := by
            simp only [netOut, Finset.sum_sub_distrib]
            have h1 : ∑ v ∈ Reach, ∑ p ∈ C, (f p v : ℤ) =
                ∑ v ∈ Reach, ∑ p ∈ Reach, (f p v : ℤ) := by
              apply Finset.sum_congr rfl
              intro v hv
              symm
              apply Finset.sum_subset hReach_sub
              intro p hpC hpNotR
              by_contra hne
              have hpos : 0 < f p v := by omega
              have hdep := (hf p v hpos).1
              exact hpNotR (hReach_TVR p v hdep hpC (hReach_sub hv) hv)
            have h2 : ∑ v ∈ Reach, ∑ c ∈ C, (f v c : ℤ) =
                ∑ v ∈ Reach, ∑ c ∈ Reach, (f v c : ℤ) := by
              apply Finset.sum_congr rfl
              intro v hv
              symm
              apply Finset.sum_subset hReach_sub
              intro c hcC hcNotR
              by_contra hne
              have hpos : 0 < f v c := by omega
              have hpath := (Finset.mem_filter.mp hv).2
              exact hcNotR (Finset.mem_filter.mpr ⟨hcC, hpath.tail (Or.inr hpos)⟩)
            rw [h1, h2, Finset.sum_comm]; ring
          have hsum_res : ∑ v ∈ Reach, resExcess G C f v = ∑ v ∈ Reach, excess G C v := by
            simp only [resExcess, Finset.sum_sub_distrib, hnet_sum]; ring
          have hsum_pos : 0 < ∑ v ∈ Reach, resExcess G C f v := by
            have := Finset.sum_lt_sum (f := fun _ => (0 : ℤ)) (g := fun v => resExcess G C f v)
              (fun v hv => hex_t v hv) ⟨s, hsReach, hsPos⟩
            simpa using this
          have hsum_nonpos : ∑ v ∈ Reach, excess G C v ≤ 0 :=
            sum_excess_nonpos_of_chunkOptimal hOpt hReach_sub hReach_TVR
          linarith
  exact hrec _ (fun _ _ => 0) (fun _ _ h => absurd h (Nat.lt_irrefl 0)) rfl

/-! ### Stage 2: Cycle cancellation to obtain an acyclic balanced flow -/

/-- Support size of a flow inside `C`: number of pairs `(p, c) ∈ C × C` with `0 < f p c`. -/
private noncomputable def flowSupportCard (C : Finset α) (f : α → α → ℕ) : ℕ :=
  ((C ×ˢ C).filter (fun e => 0 < f e.1 e.2)).card

/-- Cancel `δ` units of flow along a list of vertices representing an undirected walk in the
    support of `f`: forward edges (`G.dep a b`) decrease by `δ`, backward edges (`G.dep b a`)
    increase by `δ`. -/
private noncomputable def cancelWalk (G : TxGraph α) (δ : ℕ) :
    List α → (α → α → ℕ) → (α → α → ℕ)
  | [], f => f
  | [_], f => f
  | a :: b :: rest, f =>
    let f₁ := if G.dep a b then updateFlow f a b (f a b - δ)
              else updateFlow f b a (f b a + δ)
    cancelWalk G δ (b :: rest) f₁

/-- Consecutive unordered edges along a vertex list. -/
private def listEdges : List α → List (Sym2 α)
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: listEdges (b :: rest)

omit [DecidableEq α] in
private lemma walk_support_listEdges {H : SimpleGraph α} {u v : α} (w : H.Walk u v) :
    listEdges w.support = w.edges := by
  induction w with
  | nil => rfl
  | @cons a b d hab w' ih =>
    cases w' with
    | nil => rfl
    | cons hbc w'' =>
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, listEdges] at ih ⊢
      exact congrArg (s(a, b) :: ·) ih

/-- Properties of `cancelWalk` along any edge-duplicate-free walk in the support of `f`. -/
private lemma cancelWalk_spec {G : TxGraph α} {C : Finset α} (δ : ℕ) (hδpos : 0 < δ) :
    ∀ (l : List α) (u w : α) (f : α → α → ℕ),
      FlowValid G C f →
      l.head? = some u →
      l.getLast? = some w →
      (listEdges l).Nodup →
      l.IsChain (fun a b => 0 < f a b ∨ 0 < f b a) →
      (∀ a b, (a, b) ∈ l.zip l.tail → G.dep a b → δ ≤ f a b) →
      let f' := cancelWalk G δ l f
      FlowValid G C f' ∧
      (∀ p c, 0 < f' p c → 0 < f p c) ∧
      (∀ a b, (a, b) ∈ l.zip l.tail → G.dep a b → f' a b = f a b - δ) ∧
      (∀ x ∈ C, netOut C f' x =
        netOut C f x + (if x = u then (δ : ℤ) else 0) - (if x = w then (δ : ℤ) else 0)) := by
  intro l
  induction l with
  | nil => intro u _ _ _ hhd; simp at hhd
  | cons a rest ih =>
    intro u w f hf hhd hlst hnd hch hmin
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlst
      subst hlst
      refine ⟨hf, fun _ _ h => h, fun _ _ h _ => by simp at h, fun x _ => by simp [cancelWalk]⟩
    | cons b tail =>
      simp only [listEdges, List.nodup_cons] at hnd
      obtain ⟨hab_not_in, hnd_rest⟩ := hnd
      have hab_supp : 0 < f a b ∨ 0 < f b a := (List.isChain_cons_cons.mp hch).1
      have hch_rest : (b :: tail).IsChain (fun x y => 0 < f x y ∨ 0 < f y x) := hch.tail
      have hlst_rest : (b :: tail).getLast? = some w := by simpa using hlst
      -- Define f₁ (one step on a, b)
      let f₁ := if G.dep a b then updateFlow f a b (f a b - δ)
                else updateFlow f b a (f b a + δ)
      have hab_mem_zip : (a, b) ∈ (a :: b :: tail).zip (b :: tail) := by simp
      have hstep_agree : ∀ p c, s(p, c) ≠ s(a, b) → f₁ p c = f p c := by
        intro p c hne
        simp only [f₁]
        split_ifs with hdep
        · simp only [updateFlow]
          rw [if_neg]
          rintro ⟨rfl, rfl⟩; exact hne rfl
        · simp only [updateFlow]
          rw [if_neg]
          rintro ⟨rfl, rfl⟩; exact hne Sym2.eq_swap
      have hnot_dep_ba : G.dep a b → ¬ G.dep b a := fun h1 h2 =>
        G.acyclic a ((Relation.TransGen.single h1).trans (Relation.TransGen.single h2))
      have hf₁_valid : FlowValid G C f₁ := by
        intro p c hpos
        by_cases hpc : s(p, c) = s(a, b)
        · simp only [f₁] at hpos
          split_ifs at hpos with hdep
          · simp only [updateFlow] at hpos
            split_ifs at hpos with heq
            · have hf_ab : 0 < f a b := by omega
              exact heq.1 ▸ heq.2 ▸ hf a b hf_ab
            · exact hf p c hpos
          · simp only [updateFlow] at hpos
            split_ifs at hpos with heq
            · have hf_ba : 0 < f b a := hab_supp.resolve_left (fun h => hdep (hf a b h).1)
              exact heq.1 ▸ heq.2 ▸ hf b a hf_ba
            · exact hf p c hpos
        · rw [hstep_agree p c hpc] at hpos; exact hf p c hpos
      have hf₁_supp : ∀ p c, 0 < f₁ p c → 0 < f p c := by
        intro p c hpos
        by_cases hpc : s(p, c) = s(a, b)
        · simp only [f₁] at hpos
          split_ifs at hpos with hdep
          · simp only [updateFlow] at hpos
            split_ifs at hpos with heq
            · rcases heq with ⟨rfl, rfl⟩; omega
            · exact hpos
          · simp only [updateFlow] at hpos
            split_ifs at hpos with heq
            · rcases heq with ⟨hp, hc⟩
              rw [hp, hc]
              exact hab_supp.resolve_left (fun h => hdep (hf a b h).1)
            · exact hpos
        · rwa [hstep_agree p c hpc] at hpos
      have hf₁_net : ∀ x ∈ C, netOut C f₁ x =
          netOut C f x + (if x = a then (δ : ℤ) else 0) - (if x = b then (δ : ℤ) else 0) := by
        intro x _
        simp only [f₁]
        by_cases hdep : G.dep a b
        · simp only [hdep, ↓reduceIte]
          have hle := hmin a b hab_mem_zip hdep
          have hf_ab : 0 < f a b := lt_of_lt_of_le hδpos hle
          obtain ⟨_, haC, hbC⟩ := hf a b hf_ab
          exact netOut_updateFlow_sub C f haC hbC hle x
        · simp only [hdep, ↓reduceIte]
          have hf_ba : 0 < f b a := hab_supp.resolve_left (fun h => hdep (hf a b h).1)
          obtain ⟨_, hbC, haC⟩ := hf b a hf_ba
          exact netOut_updateFlow_add C f hbC haC δ x
      -- Helper: pairs in (b :: tail).zip tail have unordered edge in listEdges (b :: tail), hence ≠ s(a, b)
      have hzip_mem_edges : ∀ (m : List α) x y, (x, y) ∈ m.zip m.tail → s(x, y) ∈ listEdges m := by
        intro m
        induction m with
        | nil => intro _ _ h; simp at h
        | cons p ps ihm =>
          intro x y h
          cases ps with
          | nil => simp at h
          | cons q qs =>
            simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩ | h'
            · simp [listEdges]
            · exact List.mem_cons_of_mem _ (ihm x y h')
      have hzip_ne : ∀ x y, (x, y) ∈ (b :: tail).zip tail → s(x, y) ≠ s(a, b) := by
        intro x y hmem heq
        exact hab_not_in (heq ▸ hzip_mem_edges (b :: tail) x y hmem)
      have hch_f₁ : (b :: tail).IsChain (fun x y => 0 < f₁ x y ∨ 0 < f₁ y x) := by
        have hlift : ∀ m : List α,
            (∀ x y, (x, y) ∈ m.zip m.tail → s(x, y) ≠ s(a, b)) →
            m.IsChain (fun x y => 0 < f x y ∨ 0 < f y x) →
            m.IsChain (fun x y => 0 < f₁ x y ∨ 0 < f₁ y x) := by
          intro m
          induction m with
          | nil => intro _ _; exact List.IsChain.nil
          | cons p ps ihm =>
            intro hne hcm
            cases ps with
            | nil => exact List.isChain_singleton p
            | cons q qs =>
              have hpq_ne : s(p, q) ≠ s(a, b) := hne p q (by simp)
              have hqp_ne : s(q, p) ≠ s(a, b) := by rwa [Sym2.eq_swap]
              have hpq := List.IsChain.rel_head hcm
              rw [← hstep_agree p q hpq_ne, ← hstep_agree q p hqp_ne] at hpq
              exact List.IsChain.cons_cons hpq
                (ihm (fun x y h => hne x y (List.mem_cons_of_mem _ h)) hcm.tail)
        exact hlift (b :: tail) hzip_ne hch_rest
      have hmin_f₁ : ∀ x y, (x, y) ∈ (b :: tail).zip tail → G.dep x y → δ ≤ f₁ x y := by
        intro x y hmem hdep
        rw [hstep_agree x y (hzip_ne x y hmem)]
        exact hmin x y (List.mem_cons_of_mem _ hmem) hdep
      -- Also: f' agrees with f₁ on (a, b) because s(a, b) ∉ listEdges (b :: tail)!
      have hcancel_agree : ∀ (m : List α) (g : α → α → ℕ) p c,
          s(p, c) ∉ listEdges m → cancelWalk G δ m g p c = g p c := by
        intro m
        induction m with
        | nil => intro _ _ _ _; rfl
        | cons x xs ihm =>
          intro g p c hnot
          cases xs with
          | nil => rfl
          | cons y ys =>
            simp only [listEdges, List.mem_cons, not_or] at hnot
            simp only [cancelWalk]
            rw [ihm _ p c hnot.2]
            split_ifs with hdep
            · simp only [updateFlow]
              rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hnot.1 rfl
            · simp only [updateFlow]
              rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hnot.1 Sym2.eq_swap
      obtain ⟨hf₂_valid, hf₂_supp, hf₂_fwd, hf₂_net⟩ :=
        ih b w f₁ hf₁_valid rfl hlst_rest hnd_rest hch_f₁ hmin_f₁
      refine ⟨hf₂_valid, fun p c h => hf₁_supp p c (hf₂_supp p c h), ?_, ?_⟩
      · intro x y hmem hdep
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨hxa, hyb⟩ | hmem'
        · rw [hxa, hyb] at hdep ⊢
          change cancelWalk G δ (b :: tail) f₁ a b = f a b - δ
          rw [hcancel_agree (b :: tail) f₁ a b hab_not_in]
          simp [f₁, hdep, updateFlow]
        · change cancelWalk G δ (b :: tail) f₁ x y = f x y - δ
          rw [hf₂_fwd x y hmem' hdep, hstep_agree x y (hzip_ne x y hmem')]
      · intro x hx
        change netOut C (cancelWalk G δ (b :: tail) f₁) x = _
        rw [hf₂_net x hx, hf₁_net x hx]
        ring

/-- **Stage 2 Theorem (Cycle Cancellation)**:
    Any balanced valid integer flow on `C` can be reduced to an acyclic balanced valid flow
    (whose support forms a `SpanningForest (G.restrict C)`). -/
private theorem exists_acyclic_balanced_flow {G : TxGraph α} {C : Finset α}
    (f₀ : α → α → ℕ) (hf₀ : FlowValid G C f₀) (hbal₀ : ∀ v ∈ C, resExcess G C f₀ v = 0) :
    ∃ f : α → α → ℕ,
      FlowValid G C f ∧
      (∀ v ∈ C, resExcess G C f v = 0) ∧
      (SimpleGraph.fromRel (fun p c => 0 < f p c)).IsAcyclic := by
  have hrec : ∀ n (f : α → α → ℕ), FlowValid G C f →
      (∀ v ∈ C, resExcess G C f v = 0) → flowSupportCard C f = n →
      ∃ f' : α → α → ℕ,
        FlowValid G C f' ∧
        (∀ v ∈ C, resExcess G C f' v = 0) ∧
        (SimpleGraph.fromRel (fun p c => 0 < f' p c)).IsAcyclic := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro f hf hbal hcard
      by_cases hacyc : (SimpleGraph.fromRel (fun p c => 0 < f p c)).IsAcyclic
      · exact ⟨f, hf, hbal, hacyc⟩
      · -- Extract a simple cycle w : Walk v v
        unfold SimpleGraph.IsAcyclic at hacyc
        push_neg at hacyc
        obtain ⟨v, w, hw⟩ := hacyc
        -- Helper: consecutive pairs in w.support are adjacent in fromRel (0 < f · ·)
        have hwalk_chain : ∀ {x y} (q : (SimpleGraph.fromRel (fun p c => 0 < f p c)).Walk x y),
            q.support.IsChain (fun a b => 0 < f a b ∨ 0 < f b a) := by
          intro x y q
          induction q with
          | nil => exact List.isChain_singleton _
          | @cons a b d hab q' ihq =>
            rw [SimpleGraph.fromRel_adj] at hab
            cases q' with
            | nil => exact List.IsChain.cons_cons hab.2 (List.isChain_singleton _)
            | cons hbc q'' =>
              exact List.IsChain.cons_cons hab.2 ihq
        have hwalk_head : ∀ {x y} (q : (SimpleGraph.fromRel (fun p c => 0 < f p c)).Walk x y),
            q.support.head? = some x := by
          intro x y q; cases q <;> rfl
        have hwalk_last : ∀ {x y} (q : (SimpleGraph.fromRel (fun p c => 0 < f p c)).Walk x y),
            q.support.getLast? = some y := by
          intro x y q
          induction q with
          | nil => rfl
          | @cons a b d _ q' ihq =>
            cases q' with
            | nil => simp
            | cons _ _ => simpa using ihq
        -- Ensure at least one forward edge by orienting w or w.reverse
        have horient : ∃ (q : (SimpleGraph.fromRel (fun p c => 0 < f p c)).Walk v v),
            q.IsCycle ∧ ∃ a b, (a, b) ∈ q.support.zip q.support.tail ∧ G.dep a b := by
          cases w with
          | nil => exact absurd rfl hw.ne_nil
          | @cons _ b _ hvb w' =>
            have hvb' := hvb
            rw [SimpleGraph.fromRel_adj] at hvb'
            rcases hvb'.2 with hfwd | hbwd
            · refine ⟨SimpleGraph.Walk.cons hvb w', hw, v, b, ?_, (hf v b hfwd).1⟩
              cases w' <;> simp
            · refine ⟨(SimpleGraph.Walk.cons hvb w').reverse, hw.reverse, b, v, ?_, (hf b v hbwd).1⟩
              -- (b, v) is the last consecutive pair of (cons hvb w').reverse.support!
              have hrev_supp : (SimpleGraph.Walk.cons hvb w').reverse.support =
                  w'.reverse.support ++ [v] := by
                simp [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_append]
              have hlast_b : w'.reverse.support.getLast? = some b := hwalk_last w'.reverse
              have hmem_last : ∀ (m : List α), m.getLast? = some b →
                  (b, v) ∈ (m ++ [v]).zip (m ++ [v]).tail := by
                intro m
                induction m with
                | nil => intro h; simp at h
                | cons x xs ihm =>
                  intro hl
                  cases xs with
                  | nil => simp at hl; subst hl; simp
                  | cons y ys =>
                    have hl' : (y :: ys).getLast? = some b := by simpa using hl
                    exact List.mem_cons_of_mem _ (ihm hl')
              rw [hrev_supp]
              exact hmem_last w'.reverse.support hlast_b
        obtain ⟨q, hq, a₀, b₀, hab₀_mem, hab₀_dep⟩ := horient
        set l := q.support
        have hq_nd : (listEdges l).Nodup := by
          rw [walk_support_listEdges]; exact hq.edges_nodup
        have hq_ch : l.IsChain (fun a b => 0 < f a b ∨ 0 < f b a) := hwalk_chain q
        -- Collect all forward edges on q in a nonempty Finset and take the minimum flow δ > 0
        let fwdPairs : Finset (α × α) := (l.zip l.tail).toFinset.filter (fun e => G.dep e.1 e.2)
        have hfwd_ne : fwdPairs.Nonempty :=
          ⟨(a₀, b₀), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hab₀_mem, hab₀_dep⟩⟩
        obtain ⟨e_min, he_min_mem, he_min_le⟩ :=
          Finset.exists_min_image fwdPairs (fun e => f e.1 e.2) hfwd_ne
        set δ : ℕ := f e_min.1 e_min.2
        -- Every pair (a, b) in l.zip l.tail with G.dep a b has 0 < f a b
        have hfwd_pos : ∀ a b, (a, b) ∈ l.zip l.tail → G.dep a b → 0 < f a b := by
          intro a b hmem hdep
          have hpair : 0 < f a b ∨ 0 < f b a := by
            have hmem_ch : ∀ (m : List α), m.IsChain (fun x y => 0 < f x y ∨ 0 < f y x) →
                (a, b) ∈ m.zip m.tail → 0 < f a b ∨ 0 < f b a := by
              intro m
              induction m with
              | nil => intro _ h; simp at h
              | cons x xs ihm =>
                intro hcm hm
                cases xs with
                | nil => simp at hm
                | cons y ys =>
                  simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl⟩ | hm'
                  · exact (List.isChain_cons_cons.mp hcm).1
                  · exact ihm hcm.tail hm'
            exact hmem_ch l hq_ch hmem
          exact hpair.resolve_right fun hba =>
            G.acyclic a ((Relation.TransGen.single hdep).trans
              (Relation.TransGen.single (hf b a hba).1))
        have he_min_zip : (e_min.1, e_min.2) ∈ l.zip l.tail :=
          List.mem_toFinset.mp (Finset.mem_filter.mp he_min_mem).1
        have he_min_dep : G.dep e_min.1 e_min.2 := (Finset.mem_filter.mp he_min_mem).2
        have hδ_pos : 0 < δ := hfwd_pos e_min.1 e_min.2 he_min_zip he_min_dep
        have hmin_bound : ∀ a b, (a, b) ∈ l.zip l.tail → G.dep a b → δ ≤ f a b := by
          intro a b hmem hdep
          exact he_min_le (a, b) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, hdep⟩)
        obtain ⟨hf'_valid, hf'_supp, hf'_fwd, hf'_net⟩ :=
          cancelWalk_spec δ hδ_pos l v v f hf (hwalk_head q) (hwalk_last q) hq_nd hq_ch hmin_bound
        set f' := cancelWalk G δ l f
        have hf'_bal : ∀ x ∈ C, resExcess G C f' x = 0 := by
          intro x hx
          have hnet : netOut C f' x = netOut C f x := by
            have := hf'_net x hx; linarith
          simp only [resExcess, hnet]; exact hbal x hx
        -- Support strictly shrinks: e_min drops from δ > 0 to 0!
        have hcard_lt : flowSupportCard C f' < n := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he => ?_, fun heq => ?_⟩
          · obtain ⟨heC, hpos⟩ := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨heC, hf'_supp e.1 e.2 hpos⟩
          · have he_in : e_min ∈ (C ×ˢ C).filter (fun e => 0 < f e.1 e.2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hf e_min.1 e_min.2 hδ_pos).2.1,
                (hf e_min.1 e_min.2 hδ_pos).2.2⟩, hδ_pos⟩
            have he_in' : e_min ∈ (C ×ˢ C).filter (fun e => 0 < f' e.1 e.2) := heq ▸ he_in
            have hpos' : 0 < f' e_min.1 e_min.2 := (Finset.mem_filter.mp he_in').2
            have hzero' : f' e_min.1 e_min.2 = 0 := by
              have := hf'_fwd e_min.1 e_min.2 he_min_zip he_min_dep
              omega
            omega
        exact ih _ hcard_lt f' hf'_valid hf'_bal rfl
  exact hrec _ f₀ hf₀ hbal₀ rfl

/-! ### Exact Converse: `ChunkOptimal → NoSplit SpanningForest` -/

/-- **Exact Converse of `noSplit_implies_chunkOptimal`**:
    Every nonempty `ChunkOptimal` subset `C ⊆ G.txs` admits a `SpanningForest (G.restrict C)`
    satisfying `NoSplit`, whose every connected component has the exact same feerate as `C`. -/
theorem chunkOptimal_exists_noSplit_forest {G : TxGraph α} {C : Finset α}
    (hCne : C.Nonempty) (hOpt : ChunkOptimal G C) :
    ∃ sfC : SpanningForest (G.restrict C),
      NoSplit sfC ∧
      ∀ t ∈ C,
        G.totalFee (sfC.chunk t) * G.totalSize C = G.totalFee C * G.totalSize (sfC.chunk t) := by
  obtain ⟨f₀, hf₀, hbal₀⟩ := exists_balanced_flow hOpt
  obtain ⟨f, hf, hbal, hacyc⟩ := exists_acyclic_balanced_flow f₀ hf₀ hbal₀
  let sfC : SpanningForest (G.restrict C) :=
    { active := fun p c => 0 < f p c
      active_sub_dep := fun p c h => hf p c h
      acyclic := hacyc }
  -- Helper: sum of excess over any component K of sfC is 0
  have hcomp_feerate : ∀ t ∈ C,
      G.totalFee (sfC.chunk t) * G.totalSize C = G.totalFee C * G.totalSize (sfC.chunk t) := by
    intro t htC
    set K := sfC.chunk t
    have hKC : K ⊆ C := sfC.chunk_sub_txs t
    have hnet_K : ∑ v ∈ K, netOut C f v = 0 := by
      simp only [netOut, Finset.sum_sub_distrib]
      have h1 : ∑ v ∈ K, ∑ p ∈ C, (f p v : ℤ) = ∑ v ∈ K, ∑ p ∈ K, (f p v : ℤ) := by
        apply Finset.sum_congr rfl; intro v hv
        symm; apply Finset.sum_subset hKC; intro p hpC hpNotK
        by_contra hne
        have hpos : 0 < f p v := by omega
        have hconn : sfC.connected t p :=
          (sfC.mem_chunk_iff.mp hv).2.trans (Relation.ReflTransGen.single (Or.inr hpos))
        exact hpNotK (sfC.mem_chunk_iff.mpr ⟨hpC, hconn⟩)
      have h2 : ∑ v ∈ K, ∑ c ∈ C, (f v c : ℤ) = ∑ v ∈ K, ∑ c ∈ K, (f v c : ℤ) := by
        apply Finset.sum_congr rfl; intro v hv
        symm; apply Finset.sum_subset hKC; intro c hcC hcNotK
        by_contra hne
        have hpos : 0 < f v c := by omega
        have hconn : sfC.connected t c :=
          (sfC.mem_chunk_iff.mp hv).2.trans (Relation.ReflTransGen.single (Or.inl hpos))
        exact hcNotK (sfC.mem_chunk_iff.mpr ⟨hcC, hconn⟩)
      rw [h1, h2, Finset.sum_comm]; ring
    have hex_K : ∑ v ∈ K, excess G C v = 0 := by
      have hsum : ∑ v ∈ K, resExcess G C f v = 0 :=
        Finset.sum_eq_zero fun v hv => hbal v (hKC hv)
      simp only [resExcess, Finset.sum_sub_distrib, hnet_K] at hsum
      linarith
    rw [sum_excess_eq] at hex_K
    have heq_z : (G.totalFee K : ℤ) * (G.totalSize C : ℤ) =
        (G.totalFee C : ℤ) * (G.totalSize K : ℤ) := by linarith
    exact_mod_cast heq_z
  -- Verify NoSplit sfC by summing netOut over botComp p c
  have hNS : NoSplit sfC := by
    intro p c hact
    have hpC : p ∈ C := (hf p c hact).2.1
    have hcC : c ∈ C := (hf p c hact).2.2
    set B := sfC.botComp p c
    set T := sfC.topComp p c
    have hBC : B ⊆ C := (Finset.filter_subset _ _).trans (sfC.chunk_sub_txs p)
    have hcB : c ∈ B := sfC.bot_mem hact
    have hpNotB : p ∉ B := fun hpB =>
      Finset.disjoint_left.mp (sfC.comp_disj hact) (sfC.top_mem hact) hpB
    -- Sum netOut over B: only edge crossing B's boundary is (p, c), contributing +f p c!
    have hnet_B : ∑ v ∈ B, netOut C f v = (f p c : ℤ) := by
      simp only [netOut, Finset.sum_sub_distrib]
      have h2 : ∑ v ∈ B, ∑ w ∈ C, (f v w : ℤ) = ∑ v ∈ B, ∑ w ∈ B, (f v w : ℤ) := by
        apply Finset.sum_congr rfl; intro v hv
        symm; apply Finset.sum_subset hBC; intro w hwC hwNotB
        by_contra hne
        have hpos : 0 < f v w := by omega
        have hv_ne_p : v ≠ p := fun h => hpNotB (h ▸ hv)
        have hexcl : sfC.symActiveExcl p c v w :=
          ⟨Or.inl hpos, fun ⟨hv', _⟩ => hv_ne_p hv',
           fun ⟨hvc, hwp⟩ =>
             G.acyclic p ((Relation.TransGen.single (hf p c hact).1).trans
               (Relation.TransGen.single (hf c p (hvc ▸ hwp ▸ hpos)).1))⟩
        have hwChunk : w ∈ sfC.chunk p :=
          sfC.mem_chunk_iff.mpr ⟨hwC,
            (sfC.mem_chunk_iff.mp (Finset.mem_filter.mp hv).1).2.trans
              (Relation.ReflTransGen.single (Or.inl hpos))⟩
        exact hwNotB (Finset.mem_filter.mpr ⟨hwChunk, (Finset.mem_filter.mp hv).2.tail hexcl⟩)
      have h1 : ∑ v ∈ B, ∑ u ∈ C, (f u v : ℤ) =
          (∑ v ∈ B, ∑ u ∈ B, (f u v : ℤ)) + (f p c : ℤ) := by
        rw [← Finset.add_sum_erase _ _ hcB, ← Finset.add_sum_erase B (fun v => ∑ u ∈ B, (f u v : ℤ)) hcB]
        have hrest : ∀ v ∈ B.erase c, ∑ u ∈ C, (f u v : ℤ) = ∑ u ∈ B, (f u v : ℤ) := by
          intro v hv
          obtain ⟨hv_ne_c, hvB⟩ := Finset.mem_erase.mp hv
          symm; apply Finset.sum_subset hBC; intro u huC huNotB
          by_contra hne
          have hpos : 0 < f u v := by omega
          have hexcl : sfC.symActiveExcl p c v u :=
            ⟨Or.inr hpos,
             fun ⟨hvp, _⟩ => hpNotB (hvp ▸ hvB),
             fun ⟨hvc, _⟩ => hv_ne_c hvc⟩
          have huChunk : u ∈ sfC.chunk p :=
            sfC.mem_chunk_iff.mpr ⟨huC,
              (sfC.mem_chunk_iff.mp (Finset.mem_filter.mp hvB).1).2.trans
                (Relation.ReflTransGen.single (Or.inr hpos))⟩
          exact huNotB (Finset.mem_filter.mpr ⟨huChunk, (Finset.mem_filter.mp hvB).2.tail hexcl⟩)
        have hc_row : ∑ u ∈ C, (f u c : ℤ) = (∑ u ∈ B, (f u c : ℤ)) + (f p c : ℤ) := by
          have hsub_ins : insert p B ⊆ C := Finset.insert_subset hpC hBC
          have heq_ins : ∑ u ∈ C, (f u c : ℤ) = ∑ u ∈ insert p B, (f u c : ℤ) := by
            symm; apply Finset.sum_subset hsub_ins; intro u huC huNot
            simp only [Finset.mem_insert, not_or] at huNot
            by_contra hne
            have hpos : 0 < f u c := by omega
            have hexcl : sfC.symActiveExcl p c c u :=
              ⟨Or.inr hpos,
               fun ⟨hcp, _⟩ => hpNotB (hcp ▸ hcB),
               fun ⟨_, hup⟩ => huNot.1 hup⟩
            have huChunk : u ∈ sfC.chunk p :=
              sfC.mem_chunk_iff.mpr ⟨huC,
                (sfC.mem_chunk_iff.mp (Finset.mem_filter.mp hcB).1).2.trans
                  (Relation.ReflTransGen.single (Or.inr hpos))⟩
            exact huNot.2 (Finset.mem_filter.mpr ⟨huChunk, (Finset.mem_filter.mp hcB).2.tail hexcl⟩)
          rw [heq_ins, Finset.sum_insert hpNotB]; ring
        rw [Finset.sum_congr rfl hrest, hc_row]; ring
      rw [h1, h2, Finset.sum_comm]; ring
    have hex_B : ∑ v ∈ B, excess G C v = (f p c : ℤ) := by
      have hsum : ∑ v ∈ B, resExcess G C f v = 0 :=
        Finset.sum_eq_zero fun v hv => hbal v (hBC hv)
      simp only [resExcess, Finset.sum_sub_distrib, hnet_B] at hsum
      linarith
    rw [sum_excess_eq] at hex_B
    have hB_ge_C : G.totalFee C * G.totalSize B ≤ G.totalFee B * G.totalSize C := by
      have hpos : (0 : ℤ) ≤ (f p c : ℤ) := Nat.cast_nonneg _
      have : (G.totalFee C : ℤ) * (G.totalSize B : ℤ) ≤
          (G.totalFee B : ℤ) * (G.totalSize C : ℤ) := by linarith
      exact_mod_cast this
    -- Since chunk p = T ∪ B has the same feerate as C and feerate(B) ≥ feerate(C), feerate(T) ≤ feerate(B)!
    have hK_eq := hcomp_feerate p hpC
    have hunion := sfC.comp_union hact
    have hdisj := sfC.comp_disj hact
    have hsz_K : G.totalSize (sfC.chunk p) = G.totalSize T + G.totalSize B := by
      rw [← hunion]; simp [totalSize, Finset.sum_union hdisj, T, B]
    have hfe_K : G.totalFee (sfC.chunk p) = G.totalFee T + G.totalFee B := by
      rw [← hunion]; simp [totalFee, Finset.sum_union hdisj, T, B]
    have hsC_pos : 0 < G.totalSize C := G.totalSize_pos C hCne.ne_empty
    -- Cross-multiply with totalSize C > 0:
    -- (fT * sB) * sC ≤ (fB * sT) * sC follows from (fT + fB) * sC = fC * (sT + sB) and fC * sB ≤ fB * sC
    rw [hsz_K, hfe_K] at hK_eq
    have hkey : G.totalFee T * G.totalSize B * G.totalSize C ≤
        G.totalFee B * G.totalSize T * G.totalSize C := by
      nlinarith
    exact le_of_mul_le_mul_right hkey hsC_pos
  exact ⟨sfC, hNS, hcomp_feerate⟩

/-! ### Completeness: Existence of a `NoMerge ∧ NoSplit` Spanning Forest -/

/-- **Existence of a `NoMerge ∧ NoSplit` Spanning Forest**:
    Every finite transaction graph `G` admits a `SpanningForest G` satisfying both
    `NoMerge (chunking_of_spanning_forest sf)` and `NoSplit sf`. -/
theorem exists_noMerge_noSplit_spanningForest (G : TxGraph α) :
    ∃ sf : SpanningForest G,
      NoMerge (chunking_of_spanning_forest sf) ∧ NoSplit sf := by
  -- Step 1: Run PAV + chunk refinement from SpanningForest.empty to get a NoMerge ∧ AllChunksOptimal state.
  obtain ⟨L₀, hL₀⟩ := linearizationExists G
  obtain ⟨st, _, hNM_st, hOpt_st, _⟩ :=
    OrderedChunkState.pavChunkRefine_terminates_optimal G (OrderedChunkState.ofLinearization G L₀ hL₀)
  -- Step 2: For each chunk C ∈ st.sf.chunkSet, choose a NoSplit forest sfC on G.restrict C.
  have hchoice : ∀ C ∈ st.sf.chunkSet,
      ∃ sfC : SpanningForest (G.restrict C),
        NoSplit sfC ∧
        ∀ t ∈ C,
          G.totalFee (sfC.chunk t) * G.totalSize C = G.totalFee C * G.totalSize (sfC.chunk t) := by
    intro C hC
    obtain ⟨t, htG, rfl⟩ := Finset.mem_image.mp hC
    exact chunkOptimal_exists_noSplit_forest ⟨t, st.sf.chunk_mem_self htG⟩ (hOpt_st t htG)
  -- Active edges of the combined forest: union of active edges inside each chunk C of st.sf.
  let activeComb : α → α → Prop := fun p c =>
    ∃ (h : st.sf.chunk p ∈ st.sf.chunkSet),
      p ∈ st.sf.chunk p ∧ c ∈ st.sf.chunk p ∧
      (hchoice (st.sf.chunk p) h).choose.active p c
  have hact_sub : ∀ p c, activeComb p c → G.dep p c := by
    rintro p c ⟨h, _, _, hact⟩
    exact ((hchoice (st.sf.chunk p) h).choose.active_sub_dep p c hact).1
  have hact_same_chunk : ∀ p c, activeComb p c → st.sf.chunk p = st.sf.chunk c := by
    rintro p c ⟨_, hp, hc, _⟩
    exact st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp hc).2
  have hsf_active_congr : ∀ {C₁ C₂ : Finset α} (h₁ : C₁ ∈ st.sf.chunkSet) (h₂ : C₂ ∈ st.sf.chunkSet),
      C₁ = C₂ → ∀ u w, (hchoice C₁ h₁).choose.active u w ↔ (hchoice C₂ h₂).choose.active u w := by
    rintro C₁ _ h₁ _ rfl u w; rfl
  -- Combined forest is acyclic because active edges never cross between chunks of st.sf.
  let sf : SpanningForest G :=
    { active := activeComb
      active_sub_dep := hact_sub
      acyclic := by
        intro v w hw
        have hvG : v ∈ G.txs := by
          cases w with
          | nil => exact absurd rfl hw.ne_nil
          | cons hadj _ =>
            rw [SimpleGraph.fromRel_adj] at hadj
            rcases hadj.2 with h | h
            · exact (G.dep_mem _ _ (hact_sub _ _ h)).1
            · exact (G.dep_mem _ _ (hact_sub _ _ h)).2
        have hvMem : st.sf.chunk v ∈ st.sf.chunkSet := Finset.mem_image_of_mem _ hvG
        set C := st.sf.chunk v
        set sfC := (hchoice C hvMem).choose
        -- Every step in w connects vertices in the same st.sf-chunk C and is adjacent in sfC!
        have hstep_in_C : ∀ {x y : α}, x ∈ C →
            (SimpleGraph.fromRel activeComb).Adj x y →
            y ∈ C ∧ sfC.toSimpleGraph.Adj x y := by
          intro x y hxC hadj
          have hx_eq : st.sf.chunk x = C :=
            (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp hxC).2).symm
          rw [SimpleGraph.fromRel_adj] at hadj
          rcases hadj.2 with hxy | hyx
          · have hsame := hact_same_chunk x y hxy
            have hyC : y ∈ C := by
              rw [← hx_eq, hsame]; exact st.sf.chunk_mem_self (G.dep_mem _ _ (hact_sub _ _ hxy)).2
            rcases hxy with ⟨hxMem, _, _, hact⟩
            have hactC : sfC.active x y := (hsf_active_congr hxMem hvMem hx_eq x y).mp hact
            exact ⟨hyC, sfC.symActive_iff_adj.mp (Or.inl hactC)⟩
          · have hsame := hact_same_chunk y x hyx
            have hy_eq : st.sf.chunk y = C := hsame.trans hx_eq
            have hyC : y ∈ C := by
              rw [← hy_eq]; exact st.sf.chunk_mem_self (G.dep_mem _ _ (hact_sub _ _ hyx)).1
            rcases hyx with ⟨hyMem, _, _, hact⟩
            have hactC : sfC.active y x := (hsf_active_congr hyMem hvMem hy_eq y x).mp hact
            exact ⟨hyC, sfC.symActive_iff_adj.mp (Or.inr hactC)⟩
        -- Lift walk w in fromRel activeComb to a walk in sfC.toSimpleGraph
        have hlift : ∀ {x y : α} (q : (SimpleGraph.fromRel activeComb).Walk x y),
            x ∈ C → ∃ q' : sfC.toSimpleGraph.Walk x y, q'.support = q.support := by
          intro x y q hxC
          induction q with
          | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
          | @cons a b d hab q' ih =>
            obtain ⟨hbC, habC⟩ := hstep_in_C hxC hab
            obtain ⟨q'', hsupp⟩ := ih hbC
            exact ⟨SimpleGraph.Walk.cons habC q'', by simp [hsupp]⟩
        obtain ⟨w', hsupp⟩ := hlift w (st.sf.chunk_mem_self hvG)
        have hw'_cyc : w'.IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def] at hw ⊢
          refine ⟨?_, ?_, ?_⟩
          · rw [SimpleGraph.Walk.isTrail_def] at hw ⊢
            have heq_edges : w'.edges = w.edges := by
              rw [← walk_support_listEdges w', ← walk_support_listEdges w, hsupp]
            rw [heq_edges]; exact hw.1
          · intro hnil
            have hlen : w'.support.length = w.support.length := congrArg List.length hsupp
            rw [hnil] at hlen
            cases w with
            | nil => exact hw.2.1 rfl
            | cons _ _ => simp at hlen
          · rw [hsupp]; exact hw.2.2
        exact sfC.acyclic w' hw'_cyc }
  -- Helper: for any t ∈ G.txs with C = st.sf.chunk t, sf.chunk t = sfC.chunk t
  have hchunk_eq : ∀ (t : α) (htG : t ∈ G.txs),
      sf.chunk t = (hchoice (st.sf.chunk t) (Finset.mem_image_of_mem _ htG)).choose.chunk t := by
    intro t htG
    set C := st.sf.chunk t
    have hCMem : C ∈ st.sf.chunkSet := Finset.mem_image_of_mem _ htG
    set sfC := (hchoice C hCMem).choose
    have hsym_iff : ∀ a b, a ∈ C → (sf.symActive a b ↔ b ∈ C ∧ sfC.symActive a b) := by
      intro a b haC
      have ha_eq : st.sf.chunk a = C :=
        (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp haC).2).symm
      constructor
      · rintro (hab | hba)
        · have hsame := hact_same_chunk a b hab
          have hbC : b ∈ C := by
            rw [← ha_eq, hsame]; exact st.sf.chunk_mem_self (G.dep_mem _ _ (hact_sub _ _ hab)).2
          rcases hab with ⟨haMem, _, _, hact⟩
          exact ⟨hbC, Or.inl ((hsf_active_congr haMem hCMem ha_eq a b).mp hact)⟩
        · have hsame := hact_same_chunk b a hba
          have hb_eq : st.sf.chunk b = C := hsame.trans ha_eq
          have hbC : b ∈ C := by
            rw [← hb_eq]; exact st.sf.chunk_mem_self (G.dep_mem _ _ (hact_sub _ _ hba)).1
          rcases hba with ⟨hbMem, _, _, hact⟩
          exact ⟨hbC, Or.inr ((hsf_active_congr hbMem hCMem hb_eq b a).mp hact)⟩
      · rintro ⟨hbC, hab | hba⟩
        · exact Or.inl ⟨ha_eq ▸ hCMem, ha_eq.symm ▸ haC, ha_eq.symm ▸ hbC,
            (hsf_active_congr (ha_eq ▸ hCMem) hCMem ha_eq a b).mpr hab⟩
        · have hb_eq : st.sf.chunk b = C :=
            (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp hbC).2).symm
          exact Or.inr ⟨hb_eq ▸ hCMem, hb_eq.symm ▸ hbC, hb_eq.symm ▸ haC,
            (hsf_active_congr (hb_eq ▸ hCMem) hCMem hb_eq b a).mpr hba⟩
    have hconn_iff : ∀ s, sf.connected t s ↔ s ∈ C ∧ sfC.connected t s := by
      intro s
      constructor
      · intro h
        induction h with
        | refl => exact ⟨st.sf.chunk_mem_self htG, sfC.connected_refl t⟩
        | @tail a b _ hab ih =>
          obtain ⟨hbC, habC⟩ := (hsym_iff a b ih.1).mp hab
          exact ⟨hbC, ih.2.tail habC⟩
      · rintro ⟨_, h⟩
        have hlift : ∀ x, sfC.connected t x → x ∈ C ∧ sf.connected t x := by
          intro x hx
          induction hx with
          | refl => exact ⟨st.sf.chunk_mem_self htG, sf.connected_refl t⟩
          | @tail a b _ hab ih =>
            have hbC : b ∈ C := hab.elim (fun h => (sfC.active_mem_txs h).2) (fun h => (sfC.active_mem_txs h).1)
            exact ⟨hbC, ih.2.tail ((hsym_iff a b ih.1).mpr ⟨hbC, hab⟩)⟩
        exact (hlift s h).2
    ext s
    rw [sf.mem_chunk_iff, sfC.mem_chunk_iff, hconn_iff]
    simp only [restrict_txs]
    exact ⟨fun ⟨_, hsC, hconn⟩ => ⟨hsC, hconn⟩, fun ⟨hsC, hconn⟩ => ⟨st.sf.chunk_sub_txs t hsC, hsC, hconn⟩⟩
  -- Prove NoSplit sf
  have hNS : NoSplit sf := by
    intro p c hact
    have hpG : p ∈ G.txs := (G.dep_mem _ _ (hact_sub _ _ hact)).1
    set C := st.sf.chunk p
    have hCMem : C ∈ st.sf.chunkSet := Finset.mem_image_of_mem _ hpG
    set sfC := (hchoice C hCMem).choose
    have hactC : sfC.active p c := by rcases hact with ⟨_, _, _, h⟩; exact h
    -- botComp and topComp in sf agree with those in sfC
    have hsym_iff : ∀ a b, a ∈ C → (sf.symActive a b ↔ b ∈ C ∧ sfC.symActive a b) := by
      intro a b haC
      have ha_eq : st.sf.chunk a = C :=
        (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp haC).2).symm
      constructor
      · rintro (hab | hba)
        · have hsame := hact_same_chunk a b hab
          have hbC : b ∈ C := by
            rw [← ha_eq, hsame]; exact st.sf.chunk_mem_self (G.dep_mem _ _ (hact_sub _ _ hab)).2
          rcases hab with ⟨haMem, _, _, h⟩
          exact ⟨hbC, Or.inl ((hsf_active_congr haMem hCMem ha_eq a b).mp h)⟩
        · have hsame := hact_same_chunk b a hba
          have hb_eq : st.sf.chunk b = C := hsame.trans ha_eq
          have hbC : b ∈ C := by
            rw [← hb_eq]; exact st.sf.chunk_mem_self (G.dep_mem _ _ (hact_sub _ _ hba)).1
          rcases hba with ⟨hbMem, _, _, h⟩
          exact ⟨hbC, Or.inr ((hsf_active_congr hbMem hCMem hb_eq b a).mp h)⟩
      · rintro ⟨hbC, hab | hba⟩
        · exact Or.inl ⟨ha_eq ▸ hCMem, ha_eq.symm ▸ haC, ha_eq.symm ▸ hbC,
            (hsf_active_congr (ha_eq ▸ hCMem) hCMem ha_eq a b).mpr hab⟩
        · have hb_eq : st.sf.chunk b = C :=
            (st.sf.chunk_eq_of_connected (st.sf.mem_chunk_iff.mp hbC).2).symm
          exact Or.inr ⟨hb_eq ▸ hCMem, hb_eq.symm ▸ hbC, hb_eq.symm ▸ haC,
            (hsf_active_congr (hb_eq ▸ hCMem) hCMem hb_eq b a).mpr hba⟩
    have hcC : c ∈ C := (sfC.active_mem_txs hactC).2
    have hbot_eq : sf.botComp p c = sfC.botComp p c := by
      ext s
      simp only [SpanningForest.botComp, Finset.mem_filter, hchunk_eq p hpG]
      constructor
      · rintro ⟨hsCh, hpath⟩
        refine ⟨hsCh, ?_⟩
        have hlift : ∀ x, Relation.ReflTransGen (sf.symActiveExcl p c) c x →
            x ∈ C ∧ Relation.ReflTransGen (sfC.symActiveExcl p c) c x := by
          intro x hx
          induction hx with
          | refl => exact ⟨hcC, Relation.ReflTransGen.refl⟩
          | @tail a b _ hab ih =>
            obtain ⟨hbC, habC⟩ := (hsym_iff a b ih.1).mp hab.1
            exact ⟨hbC, ih.2.tail ⟨habC, hab.2.1, hab.2.2⟩⟩
        exact (hlift s hpath).2
      · rintro ⟨hsCh, hpath⟩
        refine ⟨hsCh, ?_⟩
        have hlift : ∀ x, Relation.ReflTransGen (sfC.symActiveExcl p c) c x →
            x ∈ C ∧ Relation.ReflTransGen (sf.symActiveExcl p c) c x := by
          intro x hx
          induction hx with
          | refl => exact ⟨hcC, Relation.ReflTransGen.refl⟩
          | @tail a b _ hab ih =>
            have hbC : b ∈ C := hab.1.elim (fun h => (sfC.active_mem_txs h).2) (fun h => (sfC.active_mem_txs h).1)
            exact ⟨hbC, ih.2.tail ⟨(hsym_iff a b ih.1).mpr ⟨hbC, hab.1⟩, hab.2.1, hab.2.2⟩⟩
        exact (hlift s hpath).2
    have htop_eq : sf.topComp p c = sfC.topComp p c := by
      simp only [SpanningForest.topComp, hchunk_eq p hpG, hbot_eq]; rfl
    rw [htop_eq, hbot_eq]
    exact (hchoice C hCMem).choose_spec.1 p c hactC
  -- Prove NoMerge (chunking_of_spanning_forest sf)
  have hNM : NoMerge (chunking_of_spanning_forest sf) := by
    intro p c hdep _
    have hpG : p ∈ G.txs := (G.dep_mem p c hdep).1
    have hcG : c ∈ G.txs := (G.dep_mem p c hdep).2
    have hfr_p := (hchoice (st.sf.chunk p) (Finset.mem_image_of_mem _ hpG)).choose_spec.2
      p (st.sf.chunk_mem_self hpG)
    have hfr_c := (hchoice (st.sf.chunk c) (Finset.mem_image_of_mem _ hcG)).choose_spec.2
      c (st.sf.chunk_mem_self hcG)
    rw [← hchunk_eq p hpG] at hfr_p
    rw [← hchunk_eq c hcG] at hfr_c
    have hst_le : SetFeerateLE G (st.sf.chunk c) (st.sf.chunk p) := by
      by_cases heq : st.sf.chunk p = st.sf.chunk c
      · rw [heq]; exact le_rfl
      · exact hNM_st p c hdep heq
    have hcp_le : SetFeerateLE G (sf.chunk c) (st.sf.chunk c) := by
      simp only [SetFeerateLE]; omega
    have hpc_le : SetFeerateLE G (st.sf.chunk p) (sf.chunk p) := by
      simp only [SetFeerateLE]; omega
    have hne_c : st.sf.chunk c ≠ ∅ := (Finset.nonempty_iff_ne_empty.mp ⟨c, st.sf.chunk_mem_self hcG⟩)
    have hne_p : st.sf.chunk p ≠ ∅ := (Finset.nonempty_iff_ne_empty.mp ⟨p, st.sf.chunk_mem_self hpG⟩)
    exact setFeerateLE_trans hne_p (setFeerateLE_trans hne_c hcp_le hst_le) hpc_le
  exact ⟨sf, hNM, hNS⟩

/-- **Total Correctness of the SFL Characterization**:
    Every finite transaction graph `G` admits a `SpanningForest G` satisfying both
    `NoMerge` and `NoSplit`, and its induced linearization `chunkingToLinearization` is optimal. -/
theorem sfl_characterization_total (G : TxGraph α) :
    ∃ sf : SpanningForest G,
      NoMerge (chunking_of_spanning_forest sf) ∧
      NoSplit sf ∧
      IsOptimalLinearization G
        (chunkingToLinearization (chunking_of_spanning_forest sf)) := by
  obtain ⟨sf, hNM, hNS⟩ := exists_noMerge_noSplit_spanningForest G
  exact ⟨sf, hNM, hNS, sfl_correctness sf hNM hNS⟩

end ConverseAndTotalCorrectness

end TxGraph
