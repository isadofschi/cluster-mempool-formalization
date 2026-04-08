import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ext

import ClusterMempool.Basic
import ClusterMempool.Feerate

open scoped Classical

/-!
# Cluster Mempool: Chunking and Optimality Conditions

Formalisation of chunkings (partitions), the no-merge condition and chunk-optimality.

## Definitions
* `Chunking G` — a partition of `G.txs` into chunks
* `NoMerge G ck` — no-merge termination condition
* `ChunkOptimal G C` — a chunk `C` is individually optimal
* `AllChunksOptimal G ck` — every chunk in the chunking is optimal
* `cStar G ck` — union of all maximum-feerate chunks

## Main lemmas
* `allChunksOptimal_cStar_isMax` — under chunk-optimality, `cStar` has the highest
  feerate among all topologically-valid subsets
* `chunk_inter_sdiff_cStar_eq` — `ck.chunk t ∩ (G.txs \ cStar G ck) = ck.chunk t`
  for `t ∈ G.txs \ cStar G ck`
* `restrict_noMerge` — restricting to `G.txs \ cStar` preserves no-merge
* `restrict_allChunksOptimal` — restricting to `G.txs \ cStar` preserves chunk-optimality
-/

namespace TxGraph

variable {α : Type*} [DecidableEq α]

/-! ## Topological validity restricted to a chunk

Within a single chunk, we only check edges whose *both* endpoints lie in that chunk.
This is weaker than global `TopValid`. -/

/-- `TopValidRestricted G S C`: for every dependency `(p, c) ∈ G.dep` with both
    endpoints in `C`, if `c ∈ S` then `p ∈ S`. -/
def TopValidRestricted (G : TxGraph α) (S C : Finset α) : Prop :=
  ∀ p c, G.dep p c → p ∈ C → c ∈ C → c ∈ S → p ∈ S

/-- Intersecting a globally-TV set with a chunk gives a chunk-TV set. -/
theorem topValidRestricted_of_topValid_inter (G : TxGraph α) (S C : Finset α)
    (hTV : TopValid G S) : TopValidRestricted G (S ∩ C) C := by
  intro p c hdep hp _ hcSC
  rw [Finset.mem_inter] at hcSC ⊢
  exact ⟨hTV p c hdep hcSC.1, hp⟩

/-! ## Chunking — a partition of G.txs -/

/-- A **chunking** is a partition of `G.txs` given by a function mapping each
    transaction to its chunk.  Transactions outside `G.txs` have empty chunk. -/
structure Chunking (G : TxGraph α) where
  /-- Map each transaction to its chunk (`Finset α`). -/
  chunk      : α → Finset α
  /-- Every graph transaction belongs to its own chunk. -/
  mem_self   : ∀ t ∈ G.txs, t ∈ chunk t
  /-- Chunks for graph transactions are subsets of `G.txs`. -/
  chunk_sub  : ∀ t ∈ G.txs, chunk t ⊆ G.txs
  /-- Any two chunks are either disjoint or equal. -/
  disj_or_eq : ∀ s t, s ∈ G.txs → t ∈ G.txs →
                 Disjoint (chunk s) (chunk t) ∨ chunk s = chunk t
  /-- Transactions outside the graph have empty chunk. -/
  out_txs    : ∀ t, t ∉ G.txs → chunk t = ∅

namespace Chunking

variable {G : TxGraph α} {ck : Chunking G}

/-- Two graph transactions share a chunk iff their chunk sets are equal. -/
theorem chunk_eq_iff {s t : α} (hs : s ∈ G.txs) (ht : t ∈ G.txs) :
    ck.chunk s = ck.chunk t ↔ s ∈ ck.chunk t :=
  ⟨fun h => h ▸ ck.mem_self s hs,
   fun hst => (ck.disj_or_eq s t hs ht).resolve_left
     (fun hd => absurd hst (Finset.disjoint_left.mp hd (ck.mem_self s hs)))⟩

/-- Distinct chunk sets are disjoint. -/
theorem chunk_disjoint {s t : α} (hs : s ∈ G.txs) (ht : t ∈ G.txs)
    (hne : ck.chunk s ≠ ck.chunk t) : Disjoint (ck.chunk s) (ck.chunk t) :=
  (ck.disj_or_eq s t hs ht).resolve_right hne

/-- The union of all chunks equals `G.txs`. -/
theorem biUnion_chunks_eq : G.txs.biUnion ck.chunk = G.txs := by
  ext t
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨s, hs, hts⟩; exact ck.chunk_sub s hs hts
  · intro ht; exact ⟨t, ht, ck.mem_self t ht⟩

end Chunking

/-! ## No-merge termination condition -/

/-- For every dependency `(p, c)` whose endpoints lie in *different* chunks,
    the child chunk has feerate ≤ the parent chunk.
    (Strict reverse would trigger a merge step.) -/
def NoMerge {G : TxGraph α} (ck : Chunking G) : Prop :=
  ∀ p c, G.dep p c → ck.chunk p ≠ ck.chunk c →
    SetFeerateLE G (ck.chunk c) (ck.chunk p)

/-! ## Chunk optimality -/

/-- A chunk `C` is **optimal**: every non-empty proper subset that is TV within `C`
    has feerate ≤ feerate of `C`. -/
def ChunkOptimal (G : TxGraph α) (C : Finset α) : Prop :=
  ∀ S : Finset α, S ⊆ C → S ≠ ∅ → S ≠ C →
    TopValidRestricted G S C → SetFeerateLE G S C

/-- Every chunk in the chunking is optimal. -/
def AllChunksOptimal (G : TxGraph α) (ck : Chunking G) : Prop :=
  ∀ t ∈ G.txs, ChunkOptimal G (ck.chunk t)


/-- The chunking restricted to `S` (chunk of `t` becomes `ck.chunk t ∩ S`).
    `hUnion` guarantees that `S` is a union of whole chunks: every transaction in
    `S` has its entire chunk inside `S`. -/
noncomputable def Chunking.restrictTo {G : TxGraph α} (ck : Chunking G)
    (S : Finset α) (hS : S ⊆ G.txs)
    (hUnion : ∀ t ∈ G.txs, t ∈ S → ck.chunk t ⊆ S) :
    Chunking (G.restrict S) where
  chunk t    := ck.chunk t ∩ S
  mem_self   := by
    intro t ht
    simp only [restrict_txs] at ht
    exact Finset.mem_inter.mpr ⟨ck.mem_self t (hS ht), ht⟩
  chunk_sub  := by
    intro t _
    exact Finset.inter_subset_right
  disj_or_eq := by
    intro s t hs ht
    simp only [restrict_txs] at hs ht
    rcases ck.disj_or_eq s t (hS hs) (hS ht) with hd | heq
    · exact Or.inl (hd.mono Finset.inter_subset_left Finset.inter_subset_left)
    · right; rw [heq]
  out_txs    := by
    intro t ht
    simp only [restrict_txs] at ht
    by_cases htG : t ∈ G.txs
    · -- t ∈ G.txs but t ∉ S.  Show ck.chunk t ∩ S = ∅.
      -- If some s were in the intersection, s ∈ S would imply ck.chunk s ⊆ S (hUnion),
      -- and ck.chunk s = ck.chunk t (same partition cell), so t ∈ S — contradiction.
      by_contra h_ne
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr h_ne
      obtain ⟨hs_chunk, hs_S⟩ := Finset.mem_inter.mp hs
      have hsG : s ∈ G.txs := ck.chunk_sub t htG hs_chunk
      have heq : ck.chunk s = ck.chunk t := (ck.chunk_eq_iff hsG htG).mpr hs_chunk
      exact ht ((heq ▸ hUnion s hsG hs_S) (ck.mem_self t htG))
    · simp [ck.out_txs t htG]

/-! ## Maximum-feerate chunks -/

/-- `C` is a **max-feerate chunk** of `ck`: it equals some transaction's chunk and
    no other chunk has strictly higher feerate. -/
def IsMaxFeerateChunk (G : TxGraph α) (ck : Chunking G) (C : Finset α) : Prop :=
  (∃ t ∈ G.txs, ck.chunk t = C) ∧
  ∀ u ∈ G.txs, SetFeerateLE G (ck.chunk u) C

/-! ## C* — union of max-feerate chunks -/

/-- `cStar G ck` is the union of all max-feerate chunks: the set of all transactions
    whose chunk achieves the global maximum feerate. -/
noncomputable def cStar (G : TxGraph α) (ck : Chunking G) : Finset α :=
  G.txs.filter (fun t => IsMaxFeerateChunk G ck (ck.chunk t))

theorem mem_cStar_iff {G : TxGraph α} (ck : Chunking G) (t : α) :
    t ∈ cStar G ck ↔ t ∈ G.txs ∧ IsMaxFeerateChunk G ck (ck.chunk t) :=
  Finset.mem_filter

/-- `cStar` is a subset of `G.txs`. -/
theorem cStar_sub_txs {G : TxGraph α} (ck : Chunking G) :
    cStar G ck ⊆ G.txs :=
  Finset.filter_subset _ _

/-! ## Structural lemmas -/

/-- If `C` is a max-feerate chunk, then `C ⊆ cStar G ck`. -/
theorem maxFeerateChunk_sub_cStar {G : TxGraph α} (ck : Chunking G) {C : Finset α}
    (hC : IsMaxFeerateChunk G ck C) : C ⊆ cStar G ck := by
  obtain ⟨⟨s, hs, hs_eq⟩, hmax⟩ := hC
  -- hs_eq : ck.chunk s = C,  hmax : ∀ u ∈ G.txs, SetFeerateLE G (ck.chunk u) C
  intro t ht
  rw [mem_cStar_iff]
  -- ht : t ∈ C;  inline htcs = hs_eq ▸ ht throughout
  have htG : t ∈ G.txs := ck.chunk_sub s hs (hs_eq ▸ ht)
  -- Show ck.chunk s = ck.chunk t using the partition axiom
  have heq : ck.chunk s = ck.chunk t := ((ck.chunk_eq_iff htG hs).mpr (hs_eq ▸ ht)).symm
  -- Now assemble IsMaxFeerateChunk G ck (ck.chunk t)
  refine ⟨htG, ⟨t, htG, rfl⟩, fun u hu => ?_⟩
  -- goal: SetFeerateLE G (ck.chunk u) (ck.chunk t)
  -- hmax gives it for C = ck.chunk s; chain heq and hs_eq
  have h := hmax u hu      -- h : SetFeerateLE G (ck.chunk u) C
  rwa [← hs_eq, heq] at h  -- rewrite C → ck.chunk s → ck.chunk t

/-- If `t ∈ cStar G ck`, then the chunk of `t` is a max-feerate chunk. -/
theorem cStar_chunk_isMax {G : TxGraph α} (ck : Chunking G) {t : α}
    (ht : t ∈ cStar G ck) : IsMaxFeerateChunk G ck (ck.chunk t) :=
  ((mem_cStar_iff ck t).mp ht).2

/-- `cStar` is a union of whole chunks: if `t ∈ cStar` then `ck.chunk t ⊆ cStar`. -/
theorem chunk_sub_cStar {G : TxGraph α} (ck : Chunking G) {t : α}
    (ht : t ∈ cStar G ck) : ck.chunk t ⊆ cStar G ck :=
  maxFeerateChunk_sub_cStar ck (cStar_chunk_isMax ck ht)

/-! ## Helper: complement of cStar is chunk-closed -/

/-- If a transaction lies outside `cStar`, its entire chunk does too.
    Equivalently, `G.txs \ cStar G ck` is a union of whole chunks. -/
theorem chunk_sub_sdiff_cStar {G : TxGraph α} (ck : Chunking G) {t : α}
    (ht : t ∈ G.txs \ cStar G ck) : ck.chunk t ⊆ G.txs \ cStar G ck := by
  intro s hs
  rw [Finset.mem_sdiff] at ht ⊢
  obtain ⟨htG, htNotCS⟩ := ht
  have hsG : s ∈ G.txs := ck.chunk_sub t htG hs
  refine ⟨hsG, fun hsCS => htNotCS ?_⟩
  -- s and t share a chunk (s ∈ ck.chunk t), so ck.chunk s = ck.chunk t
  have heq : ck.chunk s = ck.chunk t := (ck.chunk_eq_iff hsG htG).mpr hs
  -- ck.chunk s ⊆ cStar (since s ∈ cStar), so t ∈ ck.chunk t = ck.chunk s ⊆ cStar
  exact (heq ▸ chunk_sub_cStar ck hsCS) (ck.mem_self t htG)

/-- `cStar` equals the biUnion of its distinct chunk images. -/
theorem cStar_eq_biUnion_image {G : TxGraph α} (ck : Chunking G) :
    cStar G ck = ((cStar G ck).image ck.chunk).biUnion id := by
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_image, id]
  exact ⟨fun ht => ⟨ck.chunk t, ⟨t, ht, rfl⟩, ck.mem_self t (cStar_sub_txs ck ht)⟩,
         fun ⟨_, ⟨s, hs, rfl⟩, htch⟩ => chunk_sub_cStar ck hs htch⟩

/-! ## Existence of max-feerate chunk and non-emptiness of cStar -/

/-- Among elements of a non-empty `S ⊆ G.txs`, some chunk achieves max feerate. -/
private theorem exists_max_feerate_in (G : TxGraph α) (ck : Chunking G)
    {S : Finset α} (hSG : S ⊆ G.txs) (hSne : S.Nonempty) :
    ∃ t ∈ S, ∀ u ∈ S, SetFeerateLE G (ck.chunk u) (ck.chunk t) := by
  induction S using Finset.induction with
  | empty => exact absurd rfl hSne.ne_empty
  | insert a s hna IH =>
    by_cases hsne : s.Nonempty
    · obtain ⟨t, ht, hmax⟩ := IH (fun x hx => hSG (Finset.mem_insert_of_mem hx)) hsne
      rcases setFeerateLE_total G (ck.chunk a) (ck.chunk t) with h | h
      · exact ⟨t, Finset.mem_insert_of_mem ht, fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hus
          · exact h
          · exact hmax u hus⟩
      · refine ⟨a, Finset.mem_insert_self a s, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hus
        · exact le_refl _
        · exact setFeerateLE_trans
            (Finset.nonempty_iff_ne_empty.mp ⟨t, ck.mem_self t (hSG (Finset.mem_insert_of_mem ht))⟩)
            (hmax u hus) h
    · simp only [Finset.not_nonempty_iff_eq_empty] at hsne
      subst hsne
      exact ⟨a, Finset.mem_insert_self a ∅, fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | h
        · exact le_refl _
        · exact nomatch h⟩

/-- When `G.txs` is non-empty, there exists a max-feerate chunk. -/
theorem exists_maxFeerateChunk (G : TxGraph α) (ck : Chunking G)
    (hne : G.txs.Nonempty) :
    ∃ t ∈ G.txs, IsMaxFeerateChunk G ck (ck.chunk t) :=
  let ⟨t, ht, hmax⟩ := exists_max_feerate_in G ck (fun _ hx => hx) hne
  ⟨t, ht, ⟨t, ht, rfl⟩, hmax⟩

/-- When `G.txs` is non-empty, `cStar G ck` is non-empty. -/
theorem cStar_nonempty (G : TxGraph α) (ck : Chunking G)
    (hne : G.txs.Nonempty) : (cStar G ck).Nonempty :=
  let ⟨t, ht, hmax⟩ := exists_maxFeerateChunk G ck hne
  ⟨t, (mem_cStar_iff ck t).mpr ⟨ht, hmax⟩⟩

/-- Under the no-merge condition, `cStar G ck` is topologically valid in `G` -/
theorem noMerge_cStar_topValid {G : TxGraph α} (ck : Chunking G)
    (hNM : NoMerge ck) : TopValid G (cStar G ck) := by
  intro p c hdep hc
  rw [mem_cStar_iff] at hc ⊢
  obtain ⟨hcG, hcMax⟩ := hc
  -- hcMax : IsMaxFeerateChunk G ck (ck.chunk c)
  -- hcMax.2 : ∀ u ∈ G.txs, SetFeerateLE G (ck.chunk u) (ck.chunk c)
  have hpG : p ∈ G.txs := (G.dep_mem p c hdep).1
  refine ⟨hpG, ⟨p, hpG, rfl⟩, fun u hu => ?_⟩
  -- goal: SetFeerateLE G (ck.chunk u) (ck.chunk p)
  by_cases heq : ck.chunk p = ck.chunk c
  · -- Same chunk: trivially, p shares the max feerate with c
    rw [heq]; exact hcMax.2 u hu
  · -- Different chunks: NoMerge gives feerate(chunk c) ≤ feerate(chunk p),
    -- and chunk c achieves f*, so chunk p does too.
    exact setFeerateLE_trans (Finset.nonempty_iff_ne_empty.mp ⟨c, ck.mem_self c hcG⟩)
      (hcMax.2 u hu) (hNM p c hdep heq)

/-- Under chunk-optimality and no-merge, `cStar G ck` is the
    highest-feerate topologically-valid subset of `G`. -/
theorem allChunksOptimal_cStar_isMax {G : TxGraph α} (ck : Chunking G)
   (hOpt : AllChunksOptimal G ck) :
    ∀ S : Finset α, S ⊆ G.txs → TopValid G S →
      SetFeerateLE G S (cStar G ck) := by
    -- Proof sketch:
    -- Suppose TV set S has feerate(S) > feerate(cStar).
    -- Let S_i = S ∩ chunk_i. By topValidRestricted_of_topValid_inter,
    -- each S_i is TopValidRestricted to chunk_i.
    -- By earlier lemmas, some S_j has feerate(S_j) > feerate(cStar) ≥ feerate(C_j).
    -- S_j ⊊ C_j is non-empty and TopValidRestricted, so AllChunksOptimal gives
    -- feerate(S_j) ≤ feerate(C_j).  Contradiction.
    intro S hS htv
    by_contra hnle
    have hi : ∀ i, TopValidRestricted G (S ∩ ck.chunk i) (ck.chunk i) :=
      fun i => topValidRestricted_of_topValid_inter G S (ck.chunk i) htv
    -- Decompose S as biUnion of (S ∩ chunk i) over all i ∈ G.txs
    have hSEqBiUnion : S = G.txs.biUnion (fun i => S ∩ ck.chunk i) := by
      ext t; simp only [Finset.mem_biUnion, Finset.mem_inter]
      exact ⟨fun htS => ⟨t, hS htS, htS, ck.mem_self t (hS htS)⟩,
             fun ⟨_, _, htS, _⟩ => htS⟩
    -- By exists_gt_of_biUnion_gt', some piece S ∩ chunk j has feerate > cStar
    rw [hSEqBiUnion] at hnle
    obtain ⟨j, hjmemtxs, hCgt⟩ := exists_gt_of_biUnion_gt' G hnle (fun i hi j hj =>
      (ck.disj_or_eq i j hi hj).imp
        (fun hd => hd.mono Finset.inter_subset_right Finset.inter_subset_right)
        (congrArg (S ∩ ·)))
    -- First establish chunk j ≤ cStar (needed for both cases below)
    have ccc : SetFeerateLE G (ck.chunk j) (cStar G ck) := by
      rw [cStar_eq_biUnion_image ck, Finset.image_biUnion (t := id)]
      apply feerateLE_biUnion_of_all_ge'
      · intro s hs; exact (cStar_chunk_isMax ck hs).2 j hjmemtxs
      · intro s hs t ht; exact ck.disj_or_eq s t (cStar_sub_txs ck hs) (cStar_sub_txs ck ht)
    have hchunkj : ck.chunk j ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨j, ck.mem_self j hjmemtxs⟩
    -- If S ∩ chunk j = chunk j, contradiction directly with ccc
    by_cases hSjEq : S ∩ ck.chunk j = ck.chunk j
    · rw [hSjEq] at hCgt; exact absurd ccc hCgt
    · -- S ∩ chunk j ⊊ chunk j: apply ChunkOptimal
      have hSjNe : S ∩ ck.chunk j ≠ ∅ := by
        intro h; rw [h] at hCgt
        exact hCgt (by simp [SetFeerateLE, totalFee, totalSize])
      have bbb := hOpt j hjmemtxs (S ∩ ck.chunk j) Finset.inter_subset_right hSjNe hSjEq (hi j)
      exact absurd (setFeerateLE_trans hchunkj bbb ccc) hCgt

/-- The chunk of any transaction in `G.txs \ cStar` intersected with `G.txs \ cStar`
    is just the chunk itself (since the chunk is entirely contained in `G.txs \ cStar`). -/
lemma chunk_inter_sdiff_cStar_eq {G : TxGraph α} (ck : Chunking G) {t : α}
    (ht : t ∈ G.txs \ cStar G ck) :
    ck.chunk t ∩ (G.txs \ cStar G ck) = ck.chunk t :=
  Finset.inter_eq_left.mpr (chunk_sub_sdiff_cStar ck ht)

/-- Restricting to `G.txs \ cStar` preserves the no-merge condition. -/
theorem restrict_noMerge {G : TxGraph α} (ck : Chunking G)
    (hNM : NoMerge ck) :
    let S  := G.txs \ cStar G ck
    let hS : S ⊆ G.txs := Finset.sdiff_subset
    NoMerge (ck.restrictTo S hS (fun _ _ htS => chunk_sub_sdiff_cStar ck htS)) := by
  -- Unfold: the restricted dep is (G.dep p c ∧ p ∈ S ∧ c ∈ S),
  -- and restrictTo chunks are (ck.chunk t ∩ S).  Since S = G.txs \ cStar is
  -- chunk-closed (chunk_sub_sdiff_cStar), each chunk ∩ S = chunk for p,c ∈ S.
  show ∀ p c,
    (G.dep p c ∧ p ∈ G.txs \ cStar G ck ∧ c ∈ G.txs \ cStar G ck) →
    (ck.chunk p ∩ (G.txs \ cStar G ck) ≠ ck.chunk c ∩ (G.txs \ cStar G ck)) →
    SetFeerateLE G
      (ck.chunk c ∩ (G.txs \ cStar G ck))
      (ck.chunk p ∩ (G.txs \ cStar G ck))
  intro p c ⟨hdepG, hpS, hcS⟩ hne
  -- Both chunks are subsets of S, so intersection with S is trivial
  rw [chunk_inter_sdiff_cStar_eq ck hpS, chunk_inter_sdiff_cStar_eq ck hcS] at hne ⊢
  exact hNM p c hdepG hne

/-- Restricting to `G.txs \ cStar` preserves chunk-optimality. -/
theorem restrict_allChunksOptimal {G : TxGraph α} (ck : Chunking G)
    (hOpt : AllChunksOptimal G ck) :
    let S  := G.txs \ cStar G ck
    let hS : S ⊆ G.txs := Finset.sdiff_subset
    AllChunksOptimal (G.restrict S)
      (ck.restrictTo S hS (fun _ _ htS => chunk_sub_sdiff_cStar ck htS)) := by
  -- Unfold AllChunksOptimal: for each t ∈ S, ChunkOptimal (G.restrict S hS) (ck.chunk t ∩ S)
  show ∀ t ∈ G.txs \ cStar G ck,
    ChunkOptimal (G.restrict (G.txs \ cStar G ck))
      (ck.chunk t ∩ (G.txs \ cStar G ck))
  intro t htS
  have hChS : ck.chunk t ⊆ G.txs \ cStar G ck := chunk_sub_sdiff_cStar ck htS
  -- Simplify the restricted chunk to ck.chunk t
  rw [chunk_inter_sdiff_cStar_eq ck htS]
  -- Unfold ChunkOptimal: for each T ⊊ ck.chunk t with TopValidRestricted, get SetFeerateLE
  intro T hTsub hTne hTne' hTVR
  -- Lift TopValidRestricted from the restricted graph to G:
  -- any edge (p,c) with p,c ∈ ck.chunk t ⊆ S already has p,c ∈ S, so the
  -- extra membership conditions in (G.restrict S hS).dep are automatically satisfied.
  have hTVR_G : TopValidRestricted G T (ck.chunk t) :=
    fun p c hdep hpC hcC hcT =>
      hTVR p c ⟨hdep, hChS hpC, hChS hcC⟩ hpC hcC hcT
  -- Apply chunk-optimality for G (SetFeerateLE G = SetFeerateLE (G.restrict S hS) by def)
  exact hOpt t (Finset.sdiff_subset htS) T hTsub hTne hTne' hTVR_G

end TxGraph
