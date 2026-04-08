import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Tauto

/-!
# Cluster Mempool: General-Purpose List and Finset Utilities

Pure lemmas about `List.take`, `Finset`, and `List.idxOf`/`List.filter` with no
cluster-mempool content.

## Main lemmas
* `take_toFinset_subset` — `(L.take j).toFinset ⊆ (L.take k).toFinset` when `j ≤ k`
* `take_toFinset_sub` — `(L.take k).toFinset ⊆ L.toFinset` (unconditional)
* `take_toFinset_nonempty` — `(L.take k).toFinset` is nonempty when `0 < k ≤ L.length`
* `take_filter_prefix` — `(L.take k).filter p <+: L.filter p`
* `idxOf_filter_le_idxOf_filter` — filtering preserves relative index order
-/

variable {α : Type*} [DecidableEq α]

/-- Elements in `L.take j` are also in `L.take k` when `j ≤ k`. -/
lemma take_toFinset_subset (L : List α) {j k : ℕ} (hjk : j ≤ k) :
    (L.take j).toFinset ⊆ (L.take k).toFinset := by
  intro x hx
  simp only [List.mem_toFinset] at hx ⊢
  have hpre : L.take j <+: L.take k := by
    have heq : (L.take k).take j = L.take j := by
      rw [List.take_take, Nat.min_eq_left hjk]
    rw [← heq]; exact List.take_prefix j (L.take k)
  exact hpre.sublist.subset hx

/-- `(L.take k).toFinset ⊆ L.toFinset` for any `k` (elements of a prefix belong to the whole list). -/
lemma take_toFinset_sub (L : List α) (k : ℕ) : (L.take k).toFinset ⊆ L.toFinset :=
  fun _ h => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h))

/-- `(L.take k).toFinset` is nonempty when `0 < k ≤ L.length`. -/
lemma take_toFinset_nonempty (L : List α) {k : ℕ}
    (hk : 0 < k) (hkl : k ≤ L.length) : (L.take k).toFinset.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, List.toFinset_eq_empty_iff]
  intro h
  have : (L.take k).length = 0 := by simp [h]
  rw [List.length_take, Nat.min_eq_left hkl] at this
  omega

omit [DecidableEq α] in
/-- Filtering a prefix yields a prefix of the filtered whole list.
    `(L.take k).filter p <+: L.filter p` for any predicate `p` and index `k`. -/
lemma take_filter_prefix (p : α → Bool) (L : List α) (k : ℕ) :
    (L.take k).filter p <+: L.filter p := by
  conv_rhs => rw [← List.take_append_drop k L, List.filter_append]
  exact List.prefix_append _ _

omit [DecidableEq α] in
/-- Filtering preserves relative index order: if `x, y ∈ L.filter p` and `x` comes before
    `y` in `L`, then `x` comes before `y` in `L.filter p`. -/
theorem idxOf_filter_le_idxOf_filter
    [BEq α] [LawfulBEq α]
    (p : α → Bool) {L : List α} {x y : α}
    (hx : x ∈ L.filter p) (hy : y ∈ L.filter p)
    (hxy : L.idxOf x ≤ L.idxOf y) :
    (L.filter p).idxOf x ≤ (L.filter p).idxOf y := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    by_cases hpa : p a
    · rw [List.filter_cons_of_pos hpa] at hx hy ⊢
      rcases eq_or_ne x a with rfl | hxa
      · simp
      · rcases eq_or_ne y a with rfl | hya
        · simp [List.idxOf_cons_ne L (Ne.symm hxa)] at hxy
        · simp only [List.idxOf_cons_ne _ (Ne.symm hxa),
            List.idxOf_cons_ne _ (Ne.symm hya)] at hxy ⊢
          exact Nat.succ_le_succ (ih ((List.mem_cons.mp hx).resolve_left hxa)
            ((List.mem_cons.mp hy).resolve_left hya) (by omega))
    · rw [List.filter_cons_of_neg hpa] at hx hy ⊢
      have hxa : a ≠ x := fun h => by subst h; simp [hpa] at hx
      have hya : a ≠ y := fun h => by subst h; simp [hpa] at hy
      simp only [List.idxOf_cons_ne L hxa, List.idxOf_cons_ne L hya] at hxy
      exact ih hx hy (by omega)
