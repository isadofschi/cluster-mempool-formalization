import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Linear

import ClusterMempool.Basic
import ClusterMempool.ListUtils

/-!
# Cluster Mempool: Linearization

Definition of linearization (i.e. a topological sorting of G.txs)
and proof that linearizations exist.

-/

variable {α : Type*} [DecidableEq α]

/-- `L` is a **linearization** of `G`: a Nodup list covering exactly `G.txs`
    in which every parent precedes every child. -/
structure IsLinearization (G : TxGraph α) (L : List α) : Prop where
  coverage : L.toFinset = G.txs
  nodup    : L.Nodup
  order    : ∀ p c, G.dep p c → L.idxOf p < L.idxOf c

namespace TxGraph

/-- Any prefix of a linearization is `TopValid` in the original graph. -/
lemma topValid_take {G : TxGraph α} {L : List α} (hL : IsLinearization G L) (k : ℕ) :
    TopValid G (L.take k).toFinset := by
  intro p c hdep hcS
  simp only [List.mem_toFinset] at hcS ⊢
  have hcL : c ∈ L := List.mem_of_mem_take hcS
  have hcidx : L.idxOf c < k := (List.mem_take_iff_idxOf_lt hcL).mp hcS
  have hpL : p ∈ L := by rw [← List.mem_toFinset, hL.coverage]; exact (G.dep_mem p c hdep).1
  exact (List.mem_take_iff_idxOf_lt hpL).mpr (Nat.lt_trans (hL.order p c hdep) hcidx)

/-- The k-th prefix of a valid linearization is a linearization of the restricted graph. -/
lemma isLinearization_take {G : TxGraph α} {L : List α} (hL : IsLinearization G L)
    (k : ℕ) : IsLinearization (G.restrict (L.take k).toFinset) (L.take k) := by
  refine ⟨rfl, hL.nodup.take, ?_⟩
  intro p c ⟨hdep, hpC, hcC⟩
  simp only [List.mem_toFinset] at hpC hcC
  have idx_eq : ∀ t, t ∈ L.take k → (L.take k).idxOf t = L.idxOf t :=
    fun t ht => (List.take_append_drop k L ▸ List.idxOf_append_of_mem ht).symm
  rw [idx_eq p hpC, idx_eq c hcC]; exact hL.order p c hdep

/-- `IsLinearization` is preserved by concatenation when `head` covers `C` and
    `tail` covers `G.txs \ C`. -/
theorem isLinearization_append {G : TxGraph α}
    (C : Finset α) (head tail : List α)
    (hC : C ⊆ G.txs)
    (hhead : IsLinearization (G.restrict C) head)
    (htail : IsLinearization (G.restrict (G.txs \ C)) tail)
    (hTV  : TopValid G C) :
    IsLinearization G (head ++ tail) := by
  obtain ⟨hhead_fin, hhead_nodup, hhead_dep⟩ := hhead
  obtain ⟨htail_fin, htail_nodup, htail_dep⟩ := htail
  change head.toFinset = C at hhead_fin
  change tail.toFinset = G.txs \ C at htail_fin
  have mem_head : ∀ x, x ∈ head ↔ x ∈ C := fun x => by
    rw [← List.mem_toFinset, hhead_fin]
  have mem_tail : ∀ x, x ∈ tail ↔ x ∈ G.txs \ C := fun x => by
    rw [← List.mem_toFinset, htail_fin]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.toFinset_append, hhead_fin, htail_fin]
    exact Finset.union_sdiff_of_subset hC
  · apply List.Nodup.append hhead_nodup htail_nodup
    intro x hx ht
    exact (Finset.mem_sdiff.mp ((mem_tail x).mp ht)).2 ((mem_head x).mp hx)
  · intro p c hdep
    have hpmem : p ∈ G.txs := (G.dep_mem p c hdep).1
    have hcmem : c ∈ G.txs := (G.dep_mem p c hdep).2
    by_cases hcC : c ∈ C
    · have hpC : p ∈ C := hTV p c hdep hcC
      have hpin : p ∈ head := (mem_head p).mpr hpC
      have hcin : c ∈ head := (mem_head c).mpr hcC
      have hrdep : (G.restrict C).dep p c := ⟨hdep, hpC, hcC⟩
      rw [List.idxOf_append_of_mem hpin, List.idxOf_append_of_mem hcin]
      exact hhead_dep p c hrdep
    · by_cases hpC : p ∈ C
      · have hpin : p ∈ head := (mem_head p).mpr hpC
        have hcnh : c ∉ head := fun h => hcC ((mem_head c).mp h)
        rw [List.idxOf_append_of_mem hpin, List.idxOf_append_of_notMem hcnh]
        have := List.idxOf_lt_length_of_mem hpin
        omega
      · have hpD : p ∈ G.txs \ C := Finset.mem_sdiff.mpr ⟨hpmem, hpC⟩
        have hcD : c ∈ G.txs \ C := Finset.mem_sdiff.mpr ⟨hcmem, hcC⟩
        have hpnh : p ∉ head := fun h => hpC ((mem_head p).mp h)
        have hcnh : c ∉ head := fun h => hcC ((mem_head c).mp h)
        have hrdep : (G.restrict (G.txs \ C)).dep p c := ⟨hdep, hpD, hcD⟩
        rw [List.idxOf_append_of_notMem hpnh, List.idxOf_append_of_notMem hcnh]
        have := htail_dep p c hrdep
        omega

/-- The suffix `L.drop k` of a valid linearization is a valid linearization of
    the graph restricted to the complement of the first-k prefix. -/
lemma isLinearization_drop {G : TxGraph α} {L : List α}
    (hL : IsLinearization G L) (k : ℕ) :
    IsLinearization (G.restrict (G.txs \ (L.take k).toFinset)) (L.drop k) := by
  refine ⟨?_, hL.nodup.drop, ?_⟩
  · -- Coverage: (L.drop k).toFinset = G.txs \ (L.take k).toFinset
    show (L.drop k).toFinset = G.txs \ (L.take k).toFinset
    ext t
    simp only [Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · intro ht
      exact ⟨by rw [← hL.coverage, List.mem_toFinset]; exact List.mem_of_mem_drop ht,
             fun htake => absurd rfl
               ((List.nodup_append.mp ((List.take_append_drop k L).symm ▸ hL.nodup)).2.2
                t htake t ht)⟩
    · intro ⟨htG, htNotTake⟩
      rw [← hL.coverage, List.mem_toFinset] at htG
      rcases List.mem_append.mp ((List.take_append_drop k L).symm ▸ htG) with h | h
      · exact absurd h htNotTake
      · exact h
  · -- Topological order in G.restrict (G.txs \ (L.take k).toFinset)
    intro p c ⟨hdep, hpD, hcD⟩
    have hpL : p ∈ L := by rw [← List.mem_toFinset, hL.coverage]; exact Finset.sdiff_subset hpD
    have hcL : c ∈ L := by rw [← List.mem_toFinset, hL.coverage]; exact Finset.sdiff_subset hcD
    have hpNotTake : p ∉ L.take k := fun h =>
      (Finset.mem_sdiff.mp hpD).2 (List.mem_toFinset.mpr h)
    have hcNotTake : c ∉ L.take k := fun h =>
      (Finset.mem_sdiff.mp hcD).2 (List.mem_toFinset.mpr h)
    have horder : L.idxOf p < L.idxOf c := hL.order p c hdep
    -- Derive k ≤ L.length from p ∈ L.drop k (which is nonempty)
    have hpDrop : p ∈ L.drop k := by
      rcases List.mem_append.mp (List.take_append_drop k L ▸ hpL) with h | h
      · exact absurd h hpNotTake
      · exact h
    have hklen : k ≤ L.length := by
      have hpos := List.length_pos_of_mem hpDrop
      rw [List.length_drop] at hpos
      omega
    -- (L.drop k).idxOf t = L.idxOf t - k for t ∉ L.take k
    have idxOf_drop : ∀ t, t ∉ L.take k → (L.drop k).idxOf t = L.idxOf t - k :=
      fun t ht => by
        have h : (L.take k ++ L.drop k).idxOf t =
            (L.take k).length + (L.drop k).idxOf t :=
          List.idxOf_append_of_notMem ht
        rw [List.take_append_drop, List.length_take, Nat.min_eq_left hklen] at h
        omega
    -- L.idxOf p ≥ k (since p ∉ L.take k)
    have hpidx : k ≤ L.idxOf p := by
      by_contra h; push_neg at h
      exact hpNotTake ((List.mem_take_iff_idxOf_lt hpL).mpr h)
    rw [idxOf_drop p hpNotTake, idxOf_drop c hcNotTake]; omega

/-- Filtering a linearization to `G.txs \ C` yields a linearization of
    `G.restrict (G.txs \ C)`. -/
lemma isLinearization_filter_sdiff {G : TxGraph α} {L : List α}
    (hL : IsLinearization G L) (C : Finset α) :
    IsLinearization (G.restrict (G.txs \ C))
      (L.filter (fun t => decide (t ∈ G.txs \ C))) := by
  set M := L.filter (fun t => decide (t ∈ G.txs \ C))
  refine ⟨?_, hL.nodup.filter _, ?_⟩
  · -- Coverage: M.toFinset = G.txs \ C
    show M.toFinset = G.txs \ C
    simp only [M, List.toFinset_filter, decide_eq_true_eq, hL.coverage]
    ext t; simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.1, h⟩⟩
  · -- Topological order: if (G.restrict (G.txs \ C)).dep p c then M.idxOf p < M.idxOf c
    intro p c ⟨hdep, hpD, hcD⟩
    have hpL : p ∈ L := by rw [← List.mem_toFinset, hL.coverage]; exact Finset.sdiff_subset hpD
    have hcL : c ∈ L := by rw [← List.mem_toFinset, hL.coverage]; exact Finset.sdiff_subset hcD
    have hpM : p ∈ M := List.mem_filter.mpr ⟨hpL, by simp [hpD]⟩
    have hcM : c ∈ M := List.mem_filter.mpr ⟨hcL, by simp [hcD]⟩
    have horder : L.idxOf p < L.idxOf c := hL.order p c hdep
    -- idxOf_filter_le_idxOf_filter preserves relative order
    have idxOfLe : M.idxOf p ≤ M.idxOf c :=
      idxOf_filter_le_idxOf_filter (fun t => decide (t ∈ G.txs \ C)) hpM hcM (le_of_lt horder)
    -- p ≠ c, so their M-indices differ
    have hpc : p ≠ c := fun h => by subst h; exact Nat.lt_irrefl _ horder
    have hne : M.idxOf p ≠ M.idxOf c := fun heq => hpc
      ((List.idxOf_get (List.idxOf_lt_length_of_mem hpM)).symm.trans
       ((congr_arg M.get (Fin.ext heq)).trans
        (List.idxOf_get (List.idxOf_lt_length_of_mem hcM))))
    omega

/-- A nonempty graph's linearization is nonempty. -/
lemma linearization_length_pos {G : TxGraph α} {L : List α}
    (hL : IsLinearization G L) (hne : G.txs.Nonempty) : 0 < L.length := by
  obtain ⟨t, ht⟩ := hne
  rw [← hL.coverage] at ht
  exact List.length_pos_of_mem (List.mem_toFinset.mp ht)

open scoped Classical in
/-- Reachability closure, made reflexive by adding equality. -/
private def reaches (G : TxGraph α) (a b : α) : Prop :=
  Relation.ReflTransGen G.dep a b

open scoped Classical in
private instance instIsPartialOrderReaches (G : TxGraph α) : IsPartialOrder α (G.reaches) where
  refl a := Relation.ReflTransGen.refl
  trans _ _ _ hab hbc := hab.trans hbc
  antisymm := by
    intro a b hab hba
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with rfl | hab
    · rfl
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hba with rfl | hba
    · rfl
    exact absurd (hab.trans hba) (G.acyclic a)

open scoped Classical in
theorem linearizationExists (G : TxGraph α) : ∃ L, IsLinearization G L := by
  let r : α → α → Prop := G.reaches
  obtain ⟨s, hs_lin, hrs⟩ := extend_partialOrder r
  letI : IsLinearOrder α s := hs_lin
  let L := G.txs.sort s
  refine ⟨L, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · -- the sorted list contains exactly the vertices
    simp only [L, (Finset.sort_toFinset (s := G.txs) (r := s))]
  · -- no duplicates
    simp only [L, (Finset.sort_nodup (s := G.txs) (r := s))]
  · -- every parent precedes every child
    intro p c hpc
    have hspc : s p c := hrs p c (Relation.ReflTransGen.single hpc)
    have hp_mem : p ∈ L := by
      simpa [L] using ((Finset.mem_sort (s := G.txs) (r := s)).2 (G.dep_mem p c hpc).1)
    have hc_mem : c ∈ L := by
      simpa [L] using ((Finset.mem_sort (s := G.txs) (r := s)).2 (G.dep_mem p c hpc).2)
    have hpair : List.Pairwise s L := by
      simp only [L, (Finset.pairwise_sort (s := G.txs) (r := s))]
    have hne : p ≠ c := by
      intro h
      have : Relation.TransGen G.dep p p := by
        simpa [h] using Relation.TransGen.single hpc
      exact G.acyclic p this
    -- If `c` came before `p`, pairwise-sortedness would give `s c p`.
    -- Together with `s p c` and antisymmetry of the linear order, that forces `p = c`,
    -- contradiction. Hence `p` must come before `c`.
    have hpl : L.idxOf p < L.length := List.idxOf_lt_length_of_mem hp_mem
    have hcl : L.idxOf c < L.length := List.idxOf_lt_length_of_mem hc_mem
    have hnot : ¬ L.idxOf c < L.idxOf p := by
      intro hcp
      have hrel := List.Pairwise.rel_get_of_lt hpair
        (a := ⟨L.idxOf c, hcl⟩) (b := ⟨L.idxOf p, hpl⟩) hcp
      rw [List.idxOf_get hcl, List.idxOf_get hpl] at hrel
      exact hne (antisymm hspc hrel)
    have hidx_ne : L.idxOf p ≠ L.idxOf c :=
      fun heq => hne (by rw [← List.idxOf_get hpl, ← List.idxOf_get hcl]; congr 1; exact Fin.ext heq)
    omega

end TxGraph
