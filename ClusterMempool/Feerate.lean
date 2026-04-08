import ClusterMempool.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Cluster Mempool: Feerate Lemmas

Lemmas about set-feerate comparisons (`SetFeerateLE`), including weighted-average
inequalities for binary unions and `biUnion` families.

## Main lemmas
* `feerateLE_union_of_le` — mixing in a lower-feerate set cannot exceed the higher
* `feerateLE_union_of_both_ge` — weighted average of values all ≥ threshold is ≥ threshold
* `feerateLE_of_complement_ge` — complement argument: if one half is above average, the other is below
* `feerateLE_biUnion_of_all_ge'` — feerate bound for pairwise disjoint-or-equal `biUnion` families
* `exists_gt_of_biUnion_gt'` — contrapositive: if `biUnion` feerate exceeds threshold,
  some element does, for a pairwise disjoint-or-equal family
* `setFeerateLE_trans` — transitivity of feerate comparison (when middle set is nonempty)
-/

namespace TxGraph

variable {α : Type*} [DecidableEq α]

/-! ## Feerate lemmas -/

/-! ### Basic aggregates -/

/-- Restricting a graph to `S` does not change `totalFee` on any set `T`. -/
@[simp] lemma totalFee_restrict (G : TxGraph α) (S T : Finset α) :
    (G.restrict S).totalFee T = G.totalFee T := rfl

/-- Restricting a graph to `S` does not change `totalSize` on any set `T`. -/
@[simp] lemma totalSize_restrict (G : TxGraph α) (S T : Finset α) :
    (G.restrict S).totalSize T = G.totalSize T := rfl

/-- A non-empty sub-set of `G.txs` has positive total size. -/
theorem totalSize_pos (G : TxGraph α) (S : Finset α) (hne : S ≠ ∅) : 0 < G.totalSize S :=
  Finset.sum_pos (fun t _ => G.size_pos t) (Finset.nonempty_iff_ne_empty.mpr hne)

/-! ### Binary union inequalities -/

/-- If `feerate(A) ≤ feerate(B)` and `A`, `B` are disjoint, then
    `feerate(A ∪ B) ≤ feerate(B)`.
    (Weighted-average: mixing in a lower-feerate set cannot exceed the higher.) -/
theorem feerateLE_union_of_le (G : TxGraph α) {A B : Finset α}
    (hle : SetFeerateLE G A B) (hd : Disjoint A B) :
    SetFeerateLE G (A ∪ B) B := by
  simp only [SetFeerateLE, totalFee, totalSize, Finset.sum_union hd] at *
  linarith

/-- If `feerate(C) ≤ feerate(A)` and `feerate(C) ≤ feerate(B)` and `A ⊓ B = ∅`,
    then `feerate(C) ≤ feerate(A ∪ B)`.
    (A weighted average of values all ≥ threshold is itself ≥ threshold.) -/
theorem feerateLE_union_of_both_ge (G : TxGraph α) {A B C : Finset α}
    (hA : SetFeerateLE G C A) (hB : SetFeerateLE G C B) (hd : Disjoint A B) :
    SetFeerateLE G C (A ∪ B) := by
  simp only [SetFeerateLE, totalFee, totalSize, Finset.sum_union hd] at *
  linarith

/-- If `feerate(A) ≤ feerate(C)` and `feerate(B) ≤ feerate(C)` and `A ⊓ B = ∅`,
    then `feerate(A ∪ B) ≤ feerate(C)`. (Symmetric to A3.) -/
private theorem feerateLE_union_of_both_le (G : TxGraph α) {A B C : Finset α}
    (hA : SetFeerateLE G A C) (hB : SetFeerateLE G B C) (hd : Disjoint A B) :
    SetFeerateLE G (A ∪ B) C := by
  simp only [SetFeerateLE, totalFee, totalSize, Finset.sum_union hd] at *
  linarith

/-- If `feerate(A ∪ B) > feerate(C)`, then `feerate(A) > feerate(C)`
    or `feerate(B) > feerate(C)`. -/
theorem exists_gt_of_union_gt (G : TxGraph α) {A B C : Finset α}
    (hgt : ¬ SetFeerateLE G (A ∪ B) C) (hd : Disjoint A B) :
    ¬ SetFeerateLE G A C ∨ ¬ SetFeerateLE G B C := by
  by_contra h; push_neg at h
  exact hgt (feerateLE_union_of_both_le G h.1 h.2 hd)

/-- If `S ∪ T = C` (disjoint), `feerate(T) ≥ feerate(C)`, then
    `feerate(S) ≤ feerate(C)`.
    (If one half is above average, the other half is below.) -/
theorem feerateLE_of_complement_ge (G : TxGraph α) {S T C : Finset α}
    (hST : S ∪ T = C) (hd : Disjoint S T)
    (hge : SetFeerateLE G C T) : SetFeerateLE G S C := by
  rw [← hST] at hge ⊢
  simp only [SetFeerateLE, totalFee, totalSize, Finset.sum_union hd] at *
  linarith

/-! ### Iterated union (biUnion) inequalities -/

/-- Abstract helper: if `P ∅` holds and `P` is closed under disjoint binary unions,
    then `P (I.biUnion f)` for any pairwise-disjoint family.
    Used to derive both `feerateLE_biUnion_le` and `feerateLE_biUnion_of_all_ge`
    without duplicating the induction. -/
private theorem biUnion_pred_of_all {P : Finset α → Prop}
    (Pempty : P ∅)
    (Pstep : ∀ A B : Finset α, P A → P B → Disjoint A B → P (A ∪ B))
    {β : Type*} [DecidableEq β] {I : Finset β} {f : β → Finset α}
    (hall : ∀ i ∈ I, P (f i))
    (hpd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) :
    P (I.biUnion f) := by
  induction I using Finset.induction with
  | empty => simpa using Pempty
  | insert elem rest hnotin IH =>
    rw [Finset.biUnion_insert]
    apply Pstep
    · exact hall _ (Finset.mem_insert_self _ _)
    · apply IH
      · intro i hi; exact hall i (Finset.mem_insert_of_mem hi)
      · intro i hi j hj hij
        exact hpd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    · rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hpd _ (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi hnotin).symm

/-- Generalization: if feerate(f i) ≤ feerate(C) for all i ∈ I,
    and the f i are pairwise disjoint, then feerate(⋃ f i) ≤ feerate(C). -/
private theorem feerateLE_biUnion_le (G : TxGraph α) {C : Finset α}
    {β : Type*} [DecidableEq β] {I : Finset β} {f : β → Finset α}
    (hle : ∀ i ∈ I, SetFeerateLE G (f i) C)
    (hpd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) :
    SetFeerateLE G (I.biUnion f) C :=
  biUnion_pred_of_all (by simp [SetFeerateLE, totalFee, totalSize])
    (fun A B (hA : SetFeerateLE G A C) (hB : SetFeerateLE G B C) hd =>
      feerateLE_union_of_both_le G hA hB hd) hle hpd

/-- Contrapositive of the above: if feerate(⋃ f i) > feerate(C),
    then some f j has feerate(f j) > feerate(C). -/
theorem exists_gt_of_biUnion_gt (G : TxGraph α) {C : Finset α}
    {β : Type*} [DecidableEq β] {I : Finset β}
    {f : β → Finset α}
    (hgt : ¬ SetFeerateLE G (I.biUnion f) C)
    (hpd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) :
    ∃ j ∈ I, ¬ SetFeerateLE G (f j) C := by
  by_contra h
  push_neg at h
  exact hgt (feerateLE_biUnion_le G h hpd)

/-- Generalization of feerateLE_biUnion_le to biUnion: if feerate(C) ≤ feerate(f i) for all i ∈ I,
    and the f i are pairwise disjoint, then feerate(C) ≤ feerate(⋃ f i). -/
theorem feerateLE_biUnion_of_all_ge (G : TxGraph α) {C : Finset α}
    {β : Type*} [DecidableEq β] {I : Finset β} {f : β → Finset α}
    (hle : ∀ i ∈ I, SetFeerateLE G C (f i))
    (hpd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) :
    SetFeerateLE G C (I.biUnion f) :=
  biUnion_pred_of_all (by simp [SetFeerateLE, totalFee, totalSize])
    (fun A B hA hB hd => feerateLE_union_of_both_ge G hA hB hd) hle hpd

/-- Variant of `feerateLE_biUnion_of_all_ge` where the sets `f i` need only be
    pairwise disjoint-or-equal (i.e. they form a partition-like family).
    We reduce to the strictly-disjoint version by passing to the image
    `J = I.image f` and observing that `I.biUnion f = J.biUnion id`. -/
theorem feerateLE_biUnion_of_all_ge' (G : TxGraph α) {C : Finset α}
    {β : Type*} [DecidableEq β] {I : Finset β}
    {f : β → Finset α}
    (hle : ∀ i ∈ I, SetFeerateLE G C (f i))
    (hpd : ∀ i ∈ I, ∀ j ∈ I, Disjoint (f i) (f j) ∨ f i = f j) :
    SetFeerateLE G C (I.biUnion f) := by
  -- Rewrite biUnion over I as biUnion over the image J = I.image f
  rw [show I.biUnion f = (I.image f).biUnion id from Finset.image_biUnion (t := id).symm]
  apply feerateLE_biUnion_of_all_ge G
  · -- Each S ∈ J has feerate ≥ C: pick any preimage i
    intro S hS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
    exact hle i hi
  · -- Elements of J = I.image f are pairwise disjoint
    intro S hS T hT hST
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hT
    exact (hpd i hi j hj).resolve_right (fun h => hST (by simp [h]))

/-- Contrapositive of `feerateLE_biUnion_of_all_ge'`: if `feerate(⋃ f i) > feerate(C)`,
    then some `f j` has `feerate(f j) > feerate(C)`, for a pairwise disjoint-or-equal family. -/
theorem exists_gt_of_biUnion_gt' (G : TxGraph α) {C : Finset α}
    {β : Type*} [DecidableEq β] {I : Finset β}
    {f : β → Finset α}
    (hgt : ¬ SetFeerateLE G (I.biUnion f) C)
    (hpd : ∀ i ∈ I, ∀ j ∈ I, Disjoint (f i) (f j) ∨ f i = f j) :
    ∃ j ∈ I, ¬ SetFeerateLE G (f j) C := by
  -- Rewrite biUnion over I as biUnion over the image J = I.image f
  rw [show I.biUnion f = (I.image f).biUnion id from Finset.image_biUnion (t := id).symm] at hgt
  obtain ⟨S, hSmem, hSgt⟩ := exists_gt_of_biUnion_gt G hgt (fun S hS T hT hne => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hT
    exact (hpd i hi j hj).resolve_right (fun h => hne (by simp [h])))
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hSmem
  exact ⟨j, hj, by simpa [id] using hSgt⟩

/-! ### Order properties -/

/-- SetFeerateLE is total: for any two sets, one has feerate ≤ the other. -/
theorem setFeerateLE_total (G : TxGraph α) (A B : Finset α) :
    SetFeerateLE G A B ∨ SetFeerateLE G B A :=
  le_total _ _

/-- Feerate comparison is transitive when `B` is non-empty.
    If `feerate(A) ≤ feerate(B)` and `feerate(B) ≤ feerate(C)` then `feerate(A) ≤ feerate(C)`. -/
theorem setFeerateLE_trans {G : TxGraph α} {A B C : Finset α}
    (hBne : B ≠ ∅) (hAB : SetFeerateLE G A B) (hBC : SetFeerateLE G B C) :
    SetFeerateLE G A C := by
  simp only [SetFeerateLE, totalFee, totalSize] at *
  have hsB : 0 < ∑ t ∈ B, G.size t := totalSize_pos G B hBne
  have key :
      (∑ t ∈ A, G.fee t) * (∑ t ∈ C, G.size t) * (∑ t ∈ B, G.size t) ≤
      (∑ t ∈ C, G.fee t) * (∑ t ∈ A, G.size t) * (∑ t ∈ B, G.size t) := by
    nlinarith [mul_le_mul_of_nonneg_right hAB (Nat.zero_le (∑ t ∈ C, G.size t)),
               mul_le_mul_of_nonneg_right hBC (Nat.zero_le (∑ t ∈ A, G.size t))]
  exact le_of_mul_le_mul_right key hsB
