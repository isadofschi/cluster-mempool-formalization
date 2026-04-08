import ClusterMempool.Chunking
import ClusterMempool.Linearization

/-!
# Cluster Mempool: Optimality

Defines optimal linearizations and proves that a chunking satisfying the no-merge and
chunk-optimality conditions, produces an optimal linearization.

## Definitions
* `IsOptimalFirstChunk G C`         — `C` is the highest-feerate TV subset of `G`
* `IsOptimalLinearizationInductive G L` — inductive criterion: first chunk is optimal,
                                          rest is optimal on the residual (§2.1.6 induction)
* `chunkingToLinearization G ck`    — the linearization associated with a chunking

## Main result of this file
* `optimal_of_no_merge_and_all_chunks_optimal`  — If a chunking `ck` satisfies no-merge
  and chunk-optimality conditions, the linearization associated with `ck` satisfies
  `IsOptimalLinearizationInductive`.
-/

open scoped Classical

namespace TxGraph

variable {α : Type*} [DecidableEq α]

/-! ## Optimal first chunk -/

/-- `C` is an **optimal first chunk** of `G`: it is a non-empty subset of `G.txs`,
    topologically valid in `G`, with the highest feerate among all such subsets. -/
structure IsOptimalFirstChunk (G : TxGraph α) (C : Finset α) : Prop where
  subset      : C ⊆ G.txs
  nonempty    : C ≠ ∅
  topValid    : TopValid G C
  feerate_max : ∀ S : Finset α, S ⊆ G.txs → S ≠ ∅ → TopValid G S → SetFeerateLE G S C

/-! ## Linearization and optimal linearization -/

/-- The **inductive optimality criterion** for a linearization `L` of `G`:
    `L` splits as `head ++ tail` where
    * `head` is a valid linearization of an optimal first chunk `C` of `G`, and
    * `tail` satisfies the criterion inductively on the residual `G[G.txs \ C]`.
    Base case: the empty list is the unique optimal linearization of the empty graph.

    This is the recursive characterization; the primary definition of optimality
    is the feerate-diagram criterion `IsOptimalLinearization` in `FeerateDiagram.lean`,
    which is proved equivalent via `isOptimalLinearizationDiag_iff`. -/
inductive IsOptimalLinearizationInductive : TxGraph α → List α → Prop
  | empty : ∀ (G : TxGraph α), G.txs = ∅ → IsOptimalLinearizationInductive G []
  | step  : ∀ (G : TxGraph α) (C : Finset α) (head tail : List α),
              IsOptimalFirstChunk G C →
              IsLinearization (G.restrict C) head →
              IsOptimalLinearizationInductive
                (G.restrict (G.txs \ C)) tail →
              IsOptimalLinearizationInductive G (head ++ tail)

/-! ## Assembly: cStar is an optimal first chunk -/

/-- Under NoMerge and AllChunksOptimal, `cStar G ck` is an optimal first chunk. -/
theorem cStar_isOptimalFirstChunk {G : TxGraph α} (ck : Chunking G)
    (hNM : NoMerge ck) (hOpt : AllChunksOptimal G ck)
    (hne : G.txs.Nonempty) :
    IsOptimalFirstChunk G (cStar G ck) :=
  ⟨cStar_sub_txs ck,
   (cStar_nonempty G ck hne).ne_empty,
   noMerge_cStar_topValid ck hNM,
   fun S hS _ htv => allChunksOptimal_cStar_isMax ck hOpt S hS htv⟩

/-- Removing cStar strictly decreases |txs|. -/
theorem card_sdiff_cStar_lt {G : TxGraph α} (ck : Chunking G)
    (hne : G.txs.Nonempty) : (G.txs \ cStar G ck).card < G.txs.card :=
  Finset.card_lt_card (Finset.sdiff_ssubset (cStar_sub_txs ck) (cStar_nonempty G ck hne))

/-! ## The linearization associated with a chunking -/

/-- The linearization associated with a chunking: topologically sort `cStar`
    (the union of max-feerate chunks), then recurse on the residual graph. -/
noncomputable def chunkingToLinearization {G : TxGraph α} (ck : Chunking G) : List α :=
  if _h : G.txs.Nonempty then
    let S := G.txs \ cStar G ck
    let head := (linearizationExists (G.restrict (cStar G ck))).choose
    let ck_res := ck.restrictTo S Finset.sdiff_subset
      (fun _ _ htS => chunk_sub_sdiff_cStar ck htS)
    head ++ chunkingToLinearization ck_res
  else []
termination_by G.txs.card
decreasing_by exact card_sdiff_cStar_lt ck _h

/-- **
    If a chunking `ck` satisfies no-merge and chunk-optimality conditions,
    the linearization associated with `ck` satisfies `IsOptimalLinearizationInductive`.

    *Proof* (by strong induction on `|G.txs|`):
    * **Base**: If `G.txs = ∅`, the output is `[]`, which is trivially optimal.
    * **Step**: `cStar G ck` is an optimal first chunk (by L1+L2).
      The residual `G[G.txs \ cStar]` inherits both conditions (L3+L4),
      so the IH shows its linearization satisfies the inductive criterion.
      A topological sort of `cStar` provides the head.
      Concatenation gives a linearization satisfying the inductive criterion for `G`. -/
theorem optimal_of_no_merge_and_all_chunks_optimal {G : TxGraph α} (ck : Chunking G)
    (hNM  : NoMerge ck) (hOpt : AllChunksOptimal G ck) :
    IsOptimalLinearizationInductive G (chunkingToLinearization ck) := by
  -- Strong induction on |G.txs|
  have : ∀ (n : ℕ) (G' : TxGraph α) (ck' : Chunking G'),
      G'.txs.card = n → NoMerge ck' → AllChunksOptimal G' ck' →
      IsOptimalLinearizationInductive G' (chunkingToLinearization ck') := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro G' ck' hcard hNM' hOpt'
      unfold chunkingToLinearization
      by_cases hne : G'.txs.Nonempty
      · -- Step case: G'.txs ≠ ∅
        simp only [dif_pos hne]
        have hOFC := cStar_isOptimalFirstChunk ck' hNM' hOpt' hne
        let S := G'.txs \ cStar G' ck'
        let ck_res := ck'.restrictTo S Finset.sdiff_subset
          (fun _ _ htS => chunk_sub_sdiff_cStar ck' htS)
        have hlt : S.card < n := hcard ▸ card_sdiff_cStar_lt ck' hne
        have hhead := (linearizationExists (G'.restrict (cStar G' ck'))).choose_spec
        have htail := ih S.card hlt (G'.restrict S) ck_res rfl
          (restrict_noMerge ck' hNM') (restrict_allChunksOptimal ck' hOpt')
        exact .step _ _ _ _ hOFC hhead htail
      · -- Base case: G'.txs = ∅
        simp only [dif_neg hne]
        exact .empty _ (Finset.not_nonempty_iff_eq_empty.mp hne)
  exact this G.txs.card G ck rfl hNM hOpt

end TxGraph
