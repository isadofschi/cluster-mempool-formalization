import ClusterMempool.FeerateDiagram
import ClusterMempool.Optimality
import ClusterMempool.ListUtils

/-!
# Cluster Mempool: Optimality via Feerate Diagrams

Connects the feerate diagram preorder with the inductive definition of optimal
linearizations from `Optimality.lean`.

## Main results
* `feerateDiag_append_suffix` — the diagram of `head ++ tail` on the suffix `[SC, T]`
  equals (up to a shift) the diagram of `tail` in the restricted graph
* `feerateDiag_le_restrict_diag_add_totalFee` — key bound for the backward direction
* `linDiagLE_of_optFstChunk_and_tail` — if `C` is an optimal first chunk and `tail`
  is diagram-optimal for the residual, then `head ++ tail` dominates every other linearization
* `isOptimalLinearizationDiag_iff` — diagram-based optimality (`IsOptimalLinearization`)
  is equivalent to inductive optimality (`IsOptimalLinearizationInductive`)
-/

open scoped Classical

namespace TxGraph

variable {α : Type*} [DecidableEq α]

/-- Any non-empty prefix of a linearization of `G.restrict (G.txs \ C)` has
    feerate at most that of the optimal first chunk `C`. -/
private lemma prefixFeerate_le_optFstChunk {G : TxGraph α} (C : Finset α)
    (hOFC : IsOptimalFirstChunk G C) {D : List α}
    (hD : IsLinearization (G.restrict (G.txs \ C)) D) (j : ℕ) :
    (G.restrict (G.txs \ C)).prefixFee D j * G.totalSize C ≤
      G.totalFee C * (G.restrict (G.txs \ C)).prefixSize D j := by
  set Tj := (D.take j).toFinset
  have hTj_sub_D : Tj ⊆ G.txs \ C := (take_toFinset_sub D j).trans hD.coverage.le
  have hTj_TV_restr : TopValid (G.restrict (G.txs \ C)) Tj := topValid_take hD j
  have hdisj_TC : Disjoint Tj C :=
    disjoint_sdiff_self_left.mono_left hTj_sub_D
  have hSC_TV : TopValid G (Tj ∪ C) := by
    intro p c hdep hcSC
    rcases Finset.mem_union.mp hcSC with hcTj | hcC
    · have hcD' : c ∈ G.txs \ C := hTj_sub_D hcTj
      by_cases hpC : p ∈ C
      · exact Finset.mem_union.mpr (Or.inr hpC)
      · have hpG : p ∈ G.txs := (G.dep_mem p c hdep).1
        have hpD : p ∈ G.txs \ C := Finset.mem_sdiff.mpr ⟨hpG, hpC⟩
        have hdep_r : dep (G.restrict (G.txs \ C)) p c := ⟨hdep, hpD, hcD'⟩
        exact Finset.mem_union.mpr (Or.inl (hTj_TV_restr p c hdep_r hcTj))
    · exact Finset.mem_union.mpr (Or.inr (hOFC.topValid p c hdep hcC))
  have hSC_sub : Tj ∪ C ⊆ G.txs :=
    Finset.union_subset (Finset.Subset.trans hTj_sub_D Finset.sdiff_subset) hOFC.subset
  have hSC_ne : Tj ∪ C ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp (Finset.union_nonempty.mpr
      (Or.inr (Finset.nonempty_iff_ne_empty.mpr hOFC.nonempty)))
  have hfr_SC := hOFC.feerate_max _ hSC_sub hSC_ne hSC_TV
  simp only [SetFeerateLE, totalFee, totalSize, Finset.sum_union hdisj_TC] at hfr_SC
  change G.totalFee Tj * G.totalSize C ≤ G.totalFee C * G.totalSize Tj
  simp only [totalFee, totalSize]
  linarith

/-- Any non-empty prefix of a linearization of `G.restrict C` has
    feerate at most that of the optimal first chunk `C`. -/
private lemma prefixFeerate_le_optFstChunk_restrict {G : TxGraph α} (C : Finset α)
    (hOFC : IsOptimalFirstChunk G C)
    {head : List α} (hhead : IsLinearization (G.restrict C) head)
    {k : ℕ} (hk : 0 < k) (hkl : k ≤ head.length) :
    G.prefixFee head k * G.totalSize C ≤ G.totalFee C * G.prefixSize head k := by
  have hHk_sub : (head.take k).toFinset ⊆ C := (take_toFinset_sub head k).trans hhead.coverage.le
  have hHk_ne := (take_toFinset_nonempty head hk hkl).ne_empty
  have hHk_TV : TopValid G (head.take k).toFinset := by
    intro p c hdep hcHk
    have hcC := hHk_sub hcHk
    exact topValid_take hhead k p c ⟨hdep, hOFC.topValid p c hdep hcC, hcC⟩ hcHk
  exact hOFC.feerate_max _ (Finset.Subset.trans hHk_sub hOFC.subset) hHk_ne hHk_TV

/-- The feerate diagram of `head ++ tail` on the suffix
    `[totalSize(C), totalSize(G)]` equals (up to a shift) the feerate diagram
    of `tail` on `G.restrict (G.txs \ C)`.

    Formally: for `x ∈ [0, totalSize(G \ C)]`,
      `diag_{head++tail}(totalSize(C) + x) - totalFee(C) =
       diag_tail(x)`
    where `diag_tail` is the feerate diagram of `tail` in `G.restrict (G.txs \ C)`. -/
theorem feerateDiag_append_suffix {G : TxGraph α}
    (C : Finset α) (head tail : List α)
    (hOFC  : IsOptimalFirstChunk G C)
    (hhead : IsLinearization (G.restrict C) head)
    (htail : IsLinearization (G.restrict (G.txs \ C)) tail)
    (x : ℝ) (hx0 : 0 ≤ x)
    (hxT : x ≤ ((G.restrict (G.txs \ C)).totalSize (G.restrict (G.txs \ C)).txs : ℝ)) :
    G.feerateDiag (head ++ tail)
        ((G.restrict C).totalSize (G.restrict C).txs + x) -
      (G.restrict C).totalFee (G.restrict C).txs =
    (G.restrict (G.txs \ C)).feerateDiag tail x := by
  -- Abbreviations for the shift constants
  set SC := (G.restrict C).totalSize (G.restrict C).txs
  set FC := (G.restrict C).totalFee (G.restrict C).txs
  -- Structural lemmas: prefix points of head++tail at index head.length+j
  -- equal SC + prefix point of tail at j (in G.restrict D).
  -- Helper: disjointness of head.toFinset and (tail.take j).toFinset
  have hdisj : ∀ j : ℕ, Disjoint head.toFinset (tail.take j).toFinset := fun j =>
    disjoint_sdiff_self_right.mono hhead.coverage.le
      ((take_toFinset_sub tail j).trans htail.coverage.le)
  -- Helper: take of head++tail at head.length+j gives head.toFinset ∪ (tail.take j).toFinset
  have htake_fs : ∀ j : ℕ, ((head ++ tail).take (head.length + j)).toFinset =
      head.toFinset ∪ (tail.take j).toFinset := fun j => by
    rw [show (head ++ tail).take (head.length + j) = head ++ tail.take j from by
      simp [List.take_add]]
    simp only [List.toFinset_append]
  have hsize_shift : ∀ j : ℕ, j ≤ tail.length →
      G.prefixSize (head ++ tail) (head.length + j) =
        SC + (G.restrict (G.txs \ C)).prefixSize tail j := by
    intro j _hj
    simp only [prefixSize, htake_fs j]
    rw [show G.totalSize (head.toFinset ∪ (tail.take j).toFinset) =
        G.totalSize head.toFinset + G.totalSize (tail.take j).toFinset from by
      simp only [totalSize]; exact Finset.sum_union (hdisj j)]
    congr 1
    show G.totalSize head.toFinset = SC
    rw [hhead.coverage]; rfl
  have hfee_shift : ∀ j : ℕ, j ≤ tail.length →
      G.prefixFee (head ++ tail) (head.length + j) =
        FC + (G.restrict (G.txs \ C)).prefixFee tail j := by
    intro j _hj
    simp only [prefixFee, htake_fs j]
    rw [show G.totalFee (head.toFinset ∪ (tail.take j).toFinset) =
        G.totalFee head.toFinset + G.totalFee (tail.take j).toFinset from by
      simp only [totalFee]; exact Finset.sum_union (hdisj j)]
    congr 1
    show G.totalFee head.toFinset = FC
    rw [hhead.coverage]; rfl
  -- The defining set for (G.restrict D).feerateDiag tail x is bounded below.
  have hxT' : x ≤ ((G.restrict (G.txs \ C)).prefixSize tail tail.length : ℝ) := by
    simp only [prefixSize, List.take_length, htail.coverage]; exact hxT
  have hBbdd := feerateDiag_bddBelow (G.restrict (G.txs \ C)) tail hx0 hxT'
  -- ≥ direction: diag(head++tail)(SC+x) - FC ≥ diag_tail(x)
  -- i.e., diag_tail(x) + FC ≤ diag(head++tail)(SC+x)
  -- Strategy: for any (b,a) dominating head++tail, (b, a+b·SC-FC) dominates tail.
  have hge : (G.restrict (G.txs \ C)).feerateDiag tail x + (FC : ℝ) ≤
      G.feerateDiag (head ++ tail) ((SC : ℝ) + x) := by
    -- Unfold both diagrams to their sInf sets.
    show sInf ((G.restrict (G.txs \ C)).feerateDiagSet tail x) + (FC : ℝ) ≤
      sInf (G.feerateDiagSet (head ++ tail) ((SC : ℝ) + x))
    apply le_csInf
    · exact feerateDiag_set_nonempty G (head ++ tail) ((SC : ℝ) + x)
    · rintro yA ⟨a, b, hdom_A, rfl⟩
      -- yA = b*(SC+x)+a; show sInf B + FC ≤ b*(SC+x)+a
      -- Key: (b, a+b·SC-FC) dominates tail, so b·x+(a+b·SC-FC) ∈ B, hence ≥ sInf B.
      have hmem_B : b * x + (a + b * (SC : ℝ) - (FC : ℝ)) ∈
          (G.restrict (G.txs \ C)).feerateDiagSet tail x := by
        refine ⟨a + b * (SC : ℝ) - (FC : ℝ), b, ?_, rfl⟩
        intro j hj
        have hkle : head.length + j ≤ (head ++ tail).length := by
          simp only [List.length_append]; omega
        have hk := hdom_A (head.length + j) hkle
        rw [hsize_shift j hj, hfee_shift j hj] at hk
        push_cast at hk ⊢
        linarith
      linarith [csInf_le hBbdd hmem_B]
  -- Prefix of head++tail at k ≤ head.length equals prefix of head at k
  have hsize_head : ∀ k : ℕ, k ≤ head.length →
      G.prefixSize (head ++ tail) k = G.prefixSize head k := by
    intro k hk
    simp only [prefixSize, List.take_append_of_le_length hk]
  have hfee_head : ∀ k : ℕ, k ≤ head.length →
      G.prefixFee (head ++ tail) k = G.prefixFee head k := by
    intro k hk
    simp only [prefixFee, List.take_append_of_le_length hk]
  -- ≤ direction: diag(head++tail)(SC+x) ≤ diag_tail(x) + FC
  -- Strategy: for b ≤ FC/SC, lift (b,c) dom tail to (b, c+FC-b·SC) dom head++tail.
  --            for b > FC/SC, use (FC/SC, 0) which dominates head++tail.
  have hle : G.feerateDiag (head ++ tail) ((SC : ℝ) + x) ≤
      (G.restrict (G.txs \ C)).feerateDiag tail x + (FC : ℝ) := by
    -- SC > 0
    have hSCpos_r : (0 : ℝ) < (SC : ℝ) := by exact_mod_cast totalSize_pos G C hOFC.nonempty
    -- For j ≤ tail.length: prefixFee_D(tail,j)*SC ≤ FC*prefixSize_D(tail,j)
    have hfr_tail : ∀ j : ℕ, j ≤ tail.length →
        (G.restrict (G.txs \ C)).prefixFee tail j * SC ≤
          FC * (G.restrict (G.txs \ C)).prefixSize tail j :=
      fun _ _ => prefixFeerate_le_optFstChunk C hOFC htail _
    -- For k ≤ head.length: prefixFee(head,k)*SC ≤ FC*prefixSize(head,k)
    have hfr_head : ∀ k : ℕ, k ≤ head.length →
        G.prefixFee head k * SC ≤ FC * G.prefixSize head k := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [prefixSize_zero, prefixFee_zero]
      · exact prefixFeerate_le_optFstChunk_restrict C hOFC hhead hkpos hk
    -- (FC/SC, 0) dominates all head++tail prefix points
    have hdom_frac : ∀ k : ℕ, k ≤ (head ++ tail).length →
        (FC : ℝ) / (SC : ℝ) * (G.prefixSize (head ++ tail) k : ℝ) + 0 ≥
        (G.prefixFee (head ++ tail) k : ℝ) := by
      intro k hk
      simp only [add_zero]
      by_cases hkh : k ≤ head.length
      · -- k ≤ head.length: use hfr_head
        rw [hsize_head k hkh, hfee_head k hkh, ge_iff_le, div_mul_eq_mul_div,
            le_div_iff₀ hSCpos_r]
        exact_mod_cast hfr_head k hkh
      · -- k = head.length + j
        obtain ⟨j, rfl⟩ : ∃ j, k = head.length + j := ⟨k - head.length, by omega⟩
        have hj : j ≤ tail.length := by simp only [List.length_append] at hk; omega
        rw [hsize_shift j hj, hfee_shift j hj, ge_iff_le, ← sub_nonneg]
        push_cast
        rw [show (FC : ℝ) / SC * (SC + (G.restrict (G.txs \ C)).prefixSize tail j) -
                ((FC : ℝ) + (G.restrict (G.txs \ C)).prefixFee tail j) =
                ((FC : ℝ) * (G.restrict (G.txs \ C)).prefixSize tail j -
                 (G.restrict (G.txs \ C)).prefixFee tail j * SC) / SC by field_simp; ring]
        exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hfr_tail j hj)) hSCpos_r.le
    -- BddBelow for head++tail defining set
    have hfull_size : G.prefixSize (head ++ tail) (head ++ tail).length =
        SC + (G.restrict (G.txs \ C)).prefixSize tail tail.length := by
      rw [List.length_append]; exact hsize_shift tail.length le_rfl
    have hAbdd :=
      feerateDiag_bddBelow (x := (SC : ℝ) + x) G (head ++ tail)
        (add_nonneg (Nat.cast_nonneg _) hx0)
        (by
          have h : (G.prefixSize (head ++ tail) (head ++ tail).length : ℝ) =
              (SC : ℝ) + ((G.restrict (G.txs \ C)).prefixSize tail tail.length : ℝ) :=
            by exact_mod_cast hfull_size
          linarith)
    -- Main: sInf A ≤ sInf B + FC, using le_csInf on B
    show sInf (G.feerateDiagSet (head ++ tail) ((SC : ℝ) + x)) ≤
      sInf ((G.restrict (G.txs \ C)).feerateDiagSet tail x) + (FC : ℝ)
    rw [← sub_le_iff_le_add]
    apply le_csInf
    · exact feerateDiag_set_nonempty (G.restrict (G.txs \ C)) tail x
    · rintro yB ⟨c, b, hdom_B, rfl⟩
      -- yB = b*x+c; show sInf A - FC ≤ b*x+c, equiv. sInf A ≤ b*x+c+FC
      rw [sub_le_iff_le_add]
      have hc := dominator_intercept_nonneg hdom_B
      by_cases hb : b ≤ (FC : ℝ) / (SC : ℝ)
      · -- Case b ≤ FC/SC: element (b, c+FC-b·SC) ∈ A with value b*x+c+FC
        have hbSC : b * (SC : ℝ) ≤ (FC : ℝ) := by rwa [le_div_iff₀ hSCpos_r] at hb
        have hdom_k : ∀ k : ℕ, k ≤ (head ++ tail).length →
            b * (G.prefixSize (head ++ tail) k : ℝ) + (c + (FC : ℝ) - b * (SC : ℝ)) ≥
            (G.prefixFee (head ++ tail) k : ℝ) := by
          intro k hk
          by_cases hkh : k ≤ head.length
          · -- k ≤ head.length: use hfr_head
            rw [hsize_head k hkh, hfee_head k hkh]
            have hfr := hfr_head k hkh
            have hsk_le : G.prefixSize head k ≤ SC :=
              calc G.prefixSize head k
                  ≤ G.prefixSize head head.length := prefixSize_mono G head hkh
                _ = SC := by simp only [prefixSize, List.take_length, hhead.coverage]; rfl
            have hfr_r : (G.prefixFee head k : ℝ) * (SC : ℝ) ≤
                (FC : ℝ) * (G.prefixSize head k : ℝ) := by exact_mod_cast hfr
            have hsk_le_r : (G.prefixSize head k : ℝ) ≤ (SC : ℝ) := by exact_mod_cast hsk_le
            push_cast at hfr ⊢
            nlinarith [mul_nonneg
                         (show (0:ℝ) ≤ (SC : ℝ) - (G.prefixSize head k : ℝ) by linarith)
                         (show (0:ℝ) ≤ (FC : ℝ) - b * (SC : ℝ) by linarith),
                       mul_nonneg hc hSCpos_r.le,
                       hfr_r, hSCpos_r.le]
          · -- k = head.length + j
            obtain ⟨j, rfl⟩ : ∃ j, k = head.length + j := ⟨k - head.length, by omega⟩
            have hj : j ≤ tail.length := by simp only [List.length_append] at hk; omega
            rw [hsize_shift j hj, hfee_shift j hj]
            have hdom_j := hdom_B j hj
            push_cast at hdom_j ⊢; linarith
        have hmem : b * x + c + (FC : ℝ) ∈
            G.feerateDiagSet (head ++ tail) ((SC : ℝ) + x) :=
          ⟨c + (FC : ℝ) - b * (SC : ℝ), b, hdom_k, by ring⟩
        linarith [csInf_le hAbdd hmem]
      · -- Case b > FC/SC: element (FC/SC, 0) ∈ A with value (FC/SC)*(SC+x)
        push_neg at hb
        have hmem_A : (FC : ℝ) / (SC : ℝ) * ((SC : ℝ) + x) + 0 ∈
            G.feerateDiagSet (head ++ tail) ((SC : ℝ) + x) :=
          ⟨0, (FC : ℝ) / (SC : ℝ), hdom_frac, by ring⟩
        have hval : (FC : ℝ) / (SC : ℝ) * ((SC : ℝ) + x) + 0 ≤ b * x + c + (FC : ℝ) := by
          -- FC + (FC/SC)*x ≤ b*x + c + FC since b > FC/SC and x ≥ 0, c ≥ 0
          have hFCdivSC : (FC : ℝ) / (SC : ℝ) * (SC : ℝ) = (FC : ℝ) := by
            field_simp
          nlinarith [mul_le_mul_of_nonneg_right hb.le hx0]
        linarith [csInf_le hAbdd hmem_A]
  linarith

/-- Sub-claim for `feerateDiag_le_restrict_diag_add_totalFee`: if slope `b ≤ FC/SC`
    and `(b, c)` dominates all `M`-prefix points, then the shifted affine
    `(b, FC - b*SC + c)` dominates all `L'`-prefix points. -/
private lemma dom_lifted_of_optFstChunk {G : TxGraph α} (C : Finset α)
    (hOFC : IsOptimalFirstChunk G C)
    {L' : List α} (hL' : IsLinearization G L')
    {M : List α} (hM_def : M = L'.filter (fun t => t ∈ G.txs \ C))
    (b c : ℝ)
    (hb_le : b ≤ (G.totalFee C : ℝ) / (G.totalSize C : ℝ))
    (hdom_M : ∀ j : ℕ, j ≤ M.length →
      b * ((G.restrict (G.txs \ C)).prefixSize M j : ℝ) + c ≥
      ((G.restrict (G.txs \ C)).prefixFee M j : ℝ))
    (k : ℕ) (_hk : k ≤ L'.length) :
    b * (G.prefixSize L' k : ℝ) +
      ((G.totalFee C : ℝ) - b * (G.totalSize C : ℝ) + c) ≥
      (G.prefixFee L' k : ℝ) := by
  have hSCpos_r : (0 : ℝ) < (G.totalSize C : ℝ) := by
    exact_mod_cast totalSize_pos G C hOFC.nonempty
  -- Split L'.take k into C-part (Ck) and (G\C)-part (Dk)
  set Ck := (L'.take k).filter (fun t => t ∈ C)
  set Dk := (L'.take k).filter (fun t => t ∈ G.txs \ C)
  set j_k := Dk.length
  -- Shared decomposition: (L'.take k).toFinset = Ck.toFinset ∪ Dk.toFinset (disjoint)
  have hCk_fs : Ck.toFinset = (L'.take k).toFinset.filter (· ∈ C) := by
    simp only [Ck, List.toFinset_filter, decide_eq_true_eq]
  have hDk_fs : Dk.toFinset = (L'.take k).toFinset.filter (· ∈ G.txs \ C) := by
    simp only [Dk, List.toFinset_filter, decide_eq_true_eq]
  have hmem : ∀ t, t ∈ (L'.take k).toFinset → t ∈ G.txs :=
    fun t ht => (take_toFinset_sub L' k).trans hL'.coverage.le ht
  have hunion : (L'.take k).toFinset = Ck.toFinset ∪ Dk.toFinset := by
    rw [hCk_fs, hDk_fs]; ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ht => (Classical.em (t ∈ C)).imp (⟨ht, ·⟩) (⟨ht, hmem t ht, ·⟩),
           fun h => h.elim (·.1) (·.1)⟩
  have hdisj : Disjoint Ck.toFinset Dk.toFinset := by
    rw [hCk_fs, hDk_fs]
    exact Finset.disjoint_filter.2 fun _ _ hxC hxD => (Finset.mem_sdiff.mp hxD).2 hxC
  -- Size/fee decompose: S_k = |Ck| + |Dk|, F_k = fee(Ck) + fee(Dk)
  have hSk : G.prefixSize L' k = G.totalSize Ck.toFinset + G.totalSize Dk.toFinset := by
    simp only [prefixSize, totalSize]; conv_lhs => rw [hunion]; rw [Finset.sum_union hdisj]
  have hFk : G.prefixFee L' k = G.totalFee Ck.toFinset + G.totalFee Dk.toFinset := by
    simp only [prefixFee, totalFee]; conv_lhs => rw [hunion]; rw [Finset.sum_union hdisj]
  -- Dk = M.take j_k: filtering L'.take k to G\C yields a prefix of M
  have hDk_eq : Dk = M.take j_k :=
    List.prefix_iff_eq_take.mp (hM_def.symm ▸ take_filter_prefix _ L' k)
  -- j_k ≤ M.length
  have hj_le : j_k ≤ M.length := by
    show Dk.length ≤ M.length
    rw [hDk_eq]
    exact (List.take_sublist j_k M).length_le
  -- Dk's size and fee equal M's prefix at j_k
  have hSD : (G.totalSize Dk.toFinset : ℝ) =
      ((G.restrict (G.txs \ C)).prefixSize M j_k : ℝ) := by
    norm_cast
    simp only [prefixSize]
    rw [← hDk_eq, totalSize_restrict]
  have hFD : (G.totalFee Dk.toFinset : ℝ) =
      ((G.restrict (G.txs \ C)).prefixFee M j_k : ℝ) := by
    norm_cast
    simp only [prefixFee]
    rw [← hDk_eq, totalFee_restrict]
  -- M-domination at j_k: b * SD + c ≥ FD
  have hMdom : b * (G.totalSize Dk.toFinset : ℝ) + c ≥ (G.totalFee Dk.toFinset : ℝ) := by
    have h := hdom_M j_k hj_le; rw [← hSD, ← hFD] at h; linarith
  -- Ck ⊆ C, so size(Ck) ≤ size(C)
  have hCk_sub_C : Ck.toFinset ⊆ C := fun t ht => by
    simp only [Ck, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ht; exact ht.2
  have hSCk_le : G.totalSize Ck.toFinset ≤ G.totalSize C :=
    Finset.sum_le_sum_of_subset hCk_sub_C
  -- IsOptimalFirstChunk: feerate(Ck) ≤ feerate(C), i.e., fee(Ck)*SC ≤ FC*size(Ck)
  have hfr : G.totalFee Ck.toFinset * G.totalSize C ≤
             G.totalFee C * G.totalSize Ck.toFinset := by
    -- If Ck is empty, both sides are 0.
    rcases Finset.eq_empty_or_nonempty Ck.toFinset with hCk_empty | hCk_ne
    · simp [totalFee, totalSize, hCk_empty]
    · -- Ck.toFinset ⊆ G.txs  (each element passed the ∈ C filter, and C ⊆ G.txs)
      have hCk_sub : Ck.toFinset ⊆ G.txs := hCk_sub_C.trans hOFC.subset
      -- TopValid G Ck.toFinset: dep p c, c ∈ Ck → p ∈ Ck
      -- (p ∈ C by hOFC TopValid; p ∈ L'.take k because idx p < idx c < k)
      have hCk_TV : TopValid G Ck.toFinset := by
        intro p c hdep hcCk
        simp only [Ck, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hcCk ⊢
        exact ⟨List.mem_toFinset.mp (topValid_take hL' k p c hdep (List.mem_toFinset.mpr hcCk.1)),
               hOFC.topValid p c hdep hcCk.2⟩
      -- Apply the feerate optimality field of IsOptimalFirstChunk
      exact hOFC.feerate_max Ck.toFinset hCk_sub hCk_ne.ne_empty hCk_TV
  -- FC - b*(SC - SC_k) ≥ FC_k  (from b ≤ FC/SC and the feerate bound)
  have hCpart : (G.totalFee C : ℝ) -
      b * ((G.totalSize C : ℝ) - (G.totalSize Ck.toFinset : ℝ)) ≥
      (G.totalFee Ck.toFinset : ℝ) := by
    have hfr_r : (G.totalFee Ck.toFinset : ℝ) * (G.totalSize C : ℝ) ≤
        (G.totalFee C : ℝ) * (G.totalSize Ck.toFinset : ℝ) := by exact_mod_cast hfr
    have hle_r : (G.totalSize Ck.toFinset : ℝ) ≤ (G.totalSize C : ℝ) := by exact_mod_cast hSCk_le
    have hbSC : b * (G.totalSize C : ℝ) ≤ (G.totalFee C : ℝ) := (le_div_iff₀ hSCpos_r).mp hb_le
    -- Key: SC*(FC - b*(SC - SC_k) - FC_k) = (SC - SC_k)*(FC - b*SC) + (FC*SC_k - FC_k*SC) ≥ 0
    nlinarith [mul_nonneg
      (by linarith : (0:ℝ) ≤ (G.totalSize C : ℝ) - (G.totalSize Ck.toFinset : ℝ))
      (by linarith : (0:ℝ) ≤ (G.totalFee C : ℝ) - b * (G.totalSize C : ℝ)),
      hSCpos_r.le]
  -- Combine: b*S_k + (FC - b*SC + c) = b*SD_k + c + FC - b*(SC - SC_k) ≥ FD_k + FC_k
  rw [hSk, hFk]; push_cast; linarith

/-! ### The main step for the backward direction -/

/-- **Key bound for the suffix case**: if `C` is an optimal first chunk of `G`,
    `L'` linearizes `G`, and `M` is the sub-list of `L'` restricted to `G.txs \ C`
    (elements in `G.txs \ C`, order-preserved), then for `y ∈ [0, totalSize(G \ C)]`:

      `feerateDiag_{L'}(SC + y)  ≤  feerateDiag_M(y) + FC`

    where `SC = totalSize C` and `FC = totalFee C`.

    Proof sketch: for any affine `b_M * t + a_M` dominating all prefix points of `M`,
    the shifted affine `b_M * (t - SC) + FC + a_M` dominates all prefix points of `L'`
    (using `IsOptimalFirstChunk` to bound `b_M ≤ FC/SC`), so it lies in the defining
    set of `feerateDiag L' (SC + y)`.  Taking infima gives the result. -/
lemma feerateDiag_le_restrict_diag_add_totalFee
    {G : TxGraph α} (C : Finset α)
    (hOFC  : IsOptimalFirstChunk G C)
    (L' : List α) (hL' : IsLinearization G L')
    (M : List α)
    (hM_def : M = L'.filter (fun t => t ∈ G.txs \ C))
    (hM_lin : IsLinearization (G.restrict (G.txs \ C)) M)
    (y : ℝ) (hy0 : 0 ≤ y)
    (hyT : y ≤ ((G.restrict (G.txs \ C)).totalSize (G.restrict (G.txs \ C)).txs : ℝ)) :
    G.feerateDiag L' ((G.totalSize C : ℝ) + y) ≤
      (G.restrict (G.txs \ C)).feerateDiag M y + (G.totalFee C : ℝ) := by
  -- SC > 0: C nonempty and all sizes positive
  have hSCpos_r : (0 : ℝ) < (G.totalSize C : ℝ) := by exact_mod_cast totalSize_pos G C hOFC.nonempty
  -- Key sub-claim: see dom_lifted_of_optFstChunk
  have hdom_lifted := dom_lifted_of_optFstChunk C hOFC hL' hM_def
  -- Main proof: sInf A_L' ≤ sInf A_M + FC.
  -- For each z = b*y+a ∈ A_M: if b ≤ FC/SC use hdom_lifted; if b > FC/SC use the
  -- base element (FC/SC)*y + FC ∈ A_L' plus b*y+a ≥ (FC/SC)*y (since a ≥ 0).
  simp only [feerateDiag]
  -- BddBelow for A_L' (value ≥ 0 at SC+y)
  have hbdd_L' :=
    feerateDiag_bddBelow (x := (G.totalSize C : ℝ) + y) G L'
      (add_nonneg (Nat.cast_nonneg _) hy0)
      (by
        rw [prefixSize_length G hL']
        have : (G.totalSize (G.txs \ C) : ℝ) + (G.totalSize C : ℝ) =
            (G.totalSize G.txs : ℝ) := by exact_mod_cast Finset.sum_sdiff hOFC.subset
        linarith [show y ≤ (G.totalSize (G.txs \ C) : ℝ) from hyT])
  -- Base domination: slope FC/SC with intercept 0 dominates all M-prefix points.
  have hdom_base : ∀ j : ℕ, j ≤ M.length →
      (G.totalFee C : ℝ) / (G.totalSize C : ℝ) *
        ((G.restrict (G.txs \ C)).prefixSize M j : ℝ) + 0 ≥
      ((G.restrict (G.txs \ C)).prefixFee M j : ℝ) := fun j _ => by
    have hfr := prefixFeerate_le_optFstChunk C hOFC hM_lin j
    rw [ge_iff_le, add_zero, div_mul_eq_mul_div]
    exact (le_div_iff₀ hSCpos_r).mpr (by exact_mod_cast hfr)
  -- Base element: (FC/SC)*y + FC ∈ A_L' (apply hdom_lifted to hdom_base)
  have hbase_mem : (G.totalFee C : ℝ) / (G.totalSize C : ℝ) * y + (G.totalFee C : ℝ) ∈
      G.feerateDiagSet L' ((G.totalSize C : ℝ) + y) :=
    ⟨(G.totalFee C : ℝ) - (G.totalFee C : ℝ) / (G.totalSize C : ℝ) * (G.totalSize C : ℝ) + 0,
     (G.totalFee C : ℝ) / (G.totalSize C : ℝ),
     hdom_lifted _ 0 (le_refl _) hdom_base,
     by field_simp [ne_of_gt hSCpos_r]; ring⟩
  -- sInf A_L' - FC ≤ sInf A_M  ↔  sInf A_L' ≤ sInf A_M + FC
  rw [← sub_le_iff_le_add]
  apply le_csInf (feerateDiag_set_nonempty (G.restrict (G.txs \ C)) M y)
  rintro z ⟨a, b, hdom_M_ab, rfl⟩
  -- Goal: sInf A_L' - FC ≤ b * y + a
  have ha := dominator_intercept_nonneg hdom_M_ab
  by_cases hb_le : b ≤ (G.totalFee C : ℝ) / (G.totalSize C : ℝ)
  · -- b ≤ FC/SC: b*y + a + FC ∈ A_L' by hdom_lifted
    have hmem : b * y + a + (G.totalFee C : ℝ) ∈
        G.feerateDiagSet L' ((G.totalSize C : ℝ) + y) :=
      ⟨(G.totalFee C : ℝ) - b * (G.totalSize C : ℝ) + a, b,
       hdom_lifted b a hb_le hdom_M_ab, by ring⟩
    linarith [csInf_le hbdd_L' hmem]
  · -- b > FC/SC: b*y + a ≥ (FC/SC)*y (since a ≥ 0), so base element suffices
    push_neg at hb_le
    linarith [csInf_le hbdd_L' hbase_mem,
              mul_le_mul_of_nonneg_right (le_of_lt hb_le) hy0]

/-- In a nonempty linearization, there exists a prefix index achieving the maximum feerate
    among all non-empty prefixes. -/
private lemma exists_maxFeerate_prefix {G : TxGraph α} (L : List α)
    (hLpos : 0 < L.length) :
    ∃ k, 0 < k ∧ k ≤ L.length ∧
    ∀ j, 0 < j → j ≤ L.length → SetFeerateLE G (L.take j).toFinset (L.take k).toFinset := by
  have hIcc_ne : (Finset.Icc 1 L.length).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hLpos⟩⟩
  obtain ⟨k, hkS, hkmax_r⟩ := Finset.exists_max_image (Finset.Icc 1 L.length)
    (fun j => (G.prefixFee L j : ℝ) / (G.prefixSize L j : ℝ)) hIcc_ne
  rw [Finset.mem_Icc] at hkS
  refine ⟨k, hkS.1, hkS.2, ?_⟩
  intro j hjpos hjlen
  have hPSj_r : (0 : ℝ) < (G.prefixSize L j : ℝ) := by exact_mod_cast prefixSize_pos G L hjpos hjlen
  have hPSk_r : (0 : ℝ) < (G.prefixSize L k : ℝ) := by exact_mod_cast prefixSize_pos G L (by omega) hkS.2
  have hcross : (G.prefixFee L j : ℝ) * (G.prefixSize L k : ℝ) ≤
                (G.prefixFee L k : ℝ) * (G.prefixSize L j : ℝ) :=
    (div_le_div_iff₀ hPSj_r hPSk_r).mp
      (hkmax_r j (Finset.mem_Icc.mpr ⟨hjpos, hjlen⟩))
  exact_mod_cast hcross

/-- **Key step**: if `C` is an optimal first chunk of `G`, `head` linearizes
    `G.restrict C`, and `tail` is diagram-optimal for `G.restrict (G.txs \ C)`,
    then for any linearization `L'` of `G`:
      `LinDiagLE G L' (head ++ tail)`.

    Proof outline (by comparing the diagram at every x):
    - For `x ∈ [0, totalSize C]`:
        `diag_{L'}(x) ≤ x * feerate(first_chunk L') ≤ x * feerate(C)`
                       `≤ diag_{head++tail}(x)`
      The first inequality is `feerateDiag_le_firstChunk_line`; the second uses
      `IsOptimalFirstChunk`; the third is `feerateDiag_ge_chord`.
    - For `x ∈ [totalSize C, totalSize G]`:
        Apply the IH (tail is diagram-optimal) after shifting by `totalSize C`
        and using `feerateDiag_append_suffix`. -/
theorem linDiagLE_of_optFstChunk_and_tail
    {G : TxGraph α} (C : Finset α) (head tail : List α)
    (hOFC  : IsOptimalFirstChunk G C)
    (hhead : IsLinearization (G.restrict C) head)
    (htail : IsOptimalLinearization (G.restrict (G.txs \ C)) tail)
    (L' : List α) (hL' : IsLinearization G L') :
    LinDiagLE G L' (head ++ tail) := by
  intro x hx0 hxT
  -- SC > 0: C is nonempty (hOFC.nonempty) and all transaction sizes are positive
  have hSCpos_r : (0 : ℝ) < (G.totalSize C : ℝ) := by exact_mod_cast totalSize_pos G C hOFC.nonempty
  -- head.toFinset = C  (since (G.restrict C).txs = C definitionally)
  have hhead_C : head.toFinset = C := hhead.coverage
  -- (head ++ tail).take head.length = head
  have h_take : (head ++ tail).take head.length = head := by simp
  -- prefixSize and prefixFee of (head ++ tail) at index head.length equal SC and FC
  have hprefSize : G.prefixSize (head ++ tail) head.length = G.totalSize C := by
    simp only [prefixSize, h_take, hhead_C]
  have hprefFee : G.prefixFee (head ++ tail) head.length = G.totalFee C := by
    simp only [prefixFee, h_take, hhead_C]
  -- x ≤ prefixSize L' L'.length  (needed as domain bound for feerateDiag_le_firstChunk_line)
  have hxT_sc : x ≤ (G.prefixSize L' L'.length : ℝ) := by
    rw [prefixSize_length G hL']; exact hxT
  -- Split the domain at totalSize(C).
  by_cases hxC : x ≤ ((G.restrict C).totalSize (G.restrict C).txs : ℝ)
  · /- Case 1: x ≤ totalSize C.
       Strategy: show diag_{L'}(x) * SC ≤ x * FC ≤ diag_{head++tail}(x) * SC,
       then divide by SC > 0. -/
    -- hxC : x ≤ SC  (definitionally, (G.restrict C).totalSize = G.totalSize on C)
    have hxC' : x ≤ (G.totalSize C : ℝ) := hxC
    -- Lower bound on diag_{head++tail}(x) via chord lemma at prefix index head.length
    have hchord : x * (G.totalFee C : ℝ) ≤
                  G.feerateDiag (head ++ tail) x * (G.totalSize C : ℝ) := by
      have h := feerateDiag_ge_chord G (head ++ tail)
        (by simp : head.length ≤ (head ++ tail).length)
        x hx0 (by rw [hprefSize]; exact hxC')
      rw [hprefSize, hprefFee] at h; linarith
    -- Find the argmax-feerate prefix k of L' with k > 0
    have hGne : G.txs.Nonempty :=
      (Finset.nonempty_iff_ne_empty.mpr hOFC.nonempty).mono hOFC.subset
    obtain ⟨k, hkpos, hklen, hmax⟩ :=
      exists_maxFeerate_prefix L' (linearization_length_pos hL' hGne)
    -- Upper bound on diag_{L'}(x): feerateDiag_le_firstChunk_line
    have h_upper : G.feerateDiag L' x * (G.prefixSize L' k : ℝ) ≤
                   x * (G.prefixFee L' k : ℝ) :=
      feerateDiag_le_firstChunk_line G L' hmax x hx0 hxT_sc
    -- (L'.take k).toFinset ⊆ G.txs
    have hpfSub : (L'.take k).toFinset ⊆ G.txs := (take_toFinset_sub L' k).trans hL'.coverage.le
    -- (L'.take k).toFinset ≠ ∅  (k > 0 and k ≤ L'.length)
    have hpfNe := (take_toFinset_nonempty L' hkpos hklen).ne_empty
    -- (L'.take k).toFinset is TopValid in G
    have hpfTV : TopValid G (L'.take k).toFinset := topValid_take hL' k
    -- By IsOptimalFirstChunk: feerate(L'.take k) ≤ feerate(C) (in ℝ)
    have hfr_r : (G.prefixFee L' k : ℝ) * (G.totalSize C : ℝ) ≤
                 (G.totalFee C : ℝ) * (G.prefixSize L' k : ℝ) :=
      by exact_mod_cast hOFC.feerate_max _ hpfSub hpfNe hpfTV
    have hPSpos_r : (0 : ℝ) < (G.prefixSize L' k : ℝ) :=
      by exact_mod_cast prefixSize_pos G L' hkpos hklen
    -- Cancel PS to get diag * SC ≤ x * FC, then chain with hchord and cancel SC
    have hchain2 : G.feerateDiag L' x * (G.totalSize C : ℝ) ≤ x * (G.totalFee C : ℝ) := by
      have key : G.feerateDiag L' x * (G.totalSize C : ℝ) * (G.prefixSize L' k : ℝ) ≤
                 x * (G.totalFee C : ℝ) * (G.prefixSize L' k : ℝ) :=
        by nlinarith [mul_le_mul_of_nonneg_right h_upper (Nat.cast_nonneg (G.totalSize C)),
                      mul_le_mul_of_nonneg_left hfr_r hx0]
      have h := mul_le_mul_of_nonneg_right key (inv_pos.mpr hPSpos_r).le
      rwa [mul_inv_cancel_right₀ (ne_of_gt hPSpos_r), mul_inv_cancel_right₀ (ne_of_gt hPSpos_r)] at h
    have h := mul_le_mul_of_nonneg_right (hchain2.trans hchord) (inv_pos.mpr hSCpos_r).le
    rwa [mul_inv_cancel_right₀ (ne_of_gt hSCpos_r), mul_inv_cancel_right₀ (ne_of_gt hSCpos_r)] at h
  · -- Case 2: x > totalSize C.  Apply the suffix diagram lemma + IH on G \ C.
    push_neg at hxC
    have hSC_eq : ((G.restrict C).totalSize (G.restrict C).txs : ℝ) = (G.totalSize C : ℝ) := by norm_cast
    have hFC_eq : ((G.restrict C).totalFee (G.restrict C).txs : ℝ) = (G.totalFee C : ℝ) := by norm_cast
    -- Set y = x - totalSize C ≥ 0
    set y : ℝ := x - (G.totalSize C : ℝ) with hy_def
    have hy0 : 0 ≤ y := by linarith
    -- y ≤ totalSize (G \ C): from hxT and the size decomposition
    have hdecomp : G.totalSize (G.txs \ C) + G.totalSize C = G.totalSize G.txs :=
      Finset.sum_sdiff hOFC.subset
    have hyT : y ≤ ((G.restrict (G.txs \ C)).totalSize (G.restrict (G.txs \ C)).txs : ℝ) := by
      show y ≤ (G.totalSize (G.txs \ C) : ℝ)
      have h1 : (G.totalSize (G.txs \ C) : ℝ) + (G.totalSize C : ℝ) = (G.totalSize G.txs : ℝ) :=
        by exact_mod_cast hdecomp
      linarith
    -- x = totalSize C + y
    have hx_eq : x = (G.totalSize C : ℝ) + y := by linarith
    -- RHS: head ++ tail diagram at x = tail diagram at y + totalFee C
    -- (by feerateDiag_append_suffix, applied at y)
    have hHT_eq : G.feerateDiag (head ++ tail) x =
        (G.restrict (G.txs \ C)).feerateDiag tail y + (G.totalFee C : ℝ) := by
      have h := feerateDiag_append_suffix C head tail hOFC hhead htail.1 y hy0 hyT
      rw [show ((G.restrict C).totalSize (G.restrict C).txs : ℝ) + y = x by linarith] at h
      linarith [hFC_eq]
    -- LHS: L' diagram at x ≤ tail diagram at y + totalFee C
    -- Strategy: filter L' to G\C to get M (a linearization of G.restrict (G.txs \ C)),
    --   then use feerateDiag_append_suffix for head ++ M, plus the IH.
    have hL'_le : G.feerateDiag L' x ≤
        (G.restrict (G.txs \ C)).feerateDiag tail y + (G.totalFee C : ℝ) := by
      -- Define M = elements of L' that are in G.txs \ C, in their L'-order
      let M := L'.filter (fun t => t ∈ G.txs \ C)
      -- M is a valid linearization of G.restrict (G.txs \ C)
      have hM_lin : IsLinearization (G.restrict (G.txs \ C)) M :=
        isLinearization_filter_sdiff hL' C
      -- Key bound: G.feerateDiag L' x ≤ diag_M(y) + FC.
      have hL'_bound : G.feerateDiag L' x ≤
          (G.restrict (G.txs \ C)).feerateDiag M y + (G.totalFee C : ℝ) := by
        rw [hx_eq]
        exact feerateDiag_le_restrict_diag_add_totalFee C hOFC L' hL' M rfl hM_lin y hy0 hyT
      linarith [hL'_bound, htail.2 M hM_lin y hy0 hyT, hHT_eq]
    linarith

/-- If `L` is diagram-optimal and `k` is the argmax-feerate prefix index,
    then `(L.take k).toFinset` is an optimal first chunk of `G`. -/
private lemma diagOptimal_argmax_isOptFstChunk {G : TxGraph α}
    {L : List α} (hlin : IsLinearization G L)
    (hmax : ∀ L' : List α, IsLinearization G L' → LinDiagLE G L' L)
    {k : ℕ} (hkpos : 0 < k) (hklen : k ≤ L.length)
    (hkmax_set : ∀ j, 0 < j → j ≤ L.length →
        SetFeerateLE G (L.take j).toFinset (L.take k).toFinset) :
    IsOptimalFirstChunk G (L.take k).toFinset := by
  set C := (L.take k).toFinset
  have hCne : C.Nonempty := take_toFinset_nonempty L hkpos hklen
  have hCsub : C ⊆ G.txs := (take_toFinset_sub L k).trans hlin.coverage.le
  have hpSk_eq : G.prefixSize L k = G.totalSize C := rfl
  have hpFk_eq : G.prefixFee L k = G.totalFee C := rfl
  have hCTV : TopValid G C := topValid_take hlin k
  refine ⟨hCsub, hCne.ne_empty, hCTV, fun S hSsub hSne hSTV => ?_⟩
  have hSne' : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
  have hSpos_r : (0 : ℝ) < (G.totalSize S : ℝ) :=
    Nat.cast_pos.mpr (totalSize_pos G S hSne'.ne_empty)
  -- Construct L' = (topo sort of S) ++ (topo sort of G.txs \ S).
  obtain ⟨head_S, hhead_S⟩ := linearizationExists (G.restrict S)
  obtain ⟨tail_D, htail_D⟩ := linearizationExists (G.restrict (G.txs \ S))
  have hL'_lin : IsLinearization G (head_S ++ tail_D) :=
    isLinearization_append S head_S tail_D hSsub hhead_S htail_D hSTV
  -- prefixSize/prefixFee of L' at head_S.length equal G.totalSize/totalFee S.
  -- Note: (G.restrict S).txs = S definitionally, so hhead_S.coverage : head_S.toFinset = S.
  have htake_eq : (head_S ++ tail_D).take head_S.length = head_S := by simp
  have hpS' : G.prefixSize (head_S ++ tail_D) head_S.length = G.totalSize S := by
    simp only [prefixSize, htake_eq, hhead_S.coverage, restrict_txs]
  have hpF' : G.prefixFee (head_S ++ tail_D) head_S.length = G.totalFee S := by
    simp only [prefixFee, htake_eq, hhead_S.coverage, restrict_txs]
  have hlen' : head_S.length ≤ (head_S ++ tail_D).length := by simp
  -- At x = totalSize S: diag_{L'} ≤ diag_L (diagram optimality of L).
  have hx0 : (0 : ℝ) ≤ (G.totalSize S : ℝ) := Nat.cast_nonneg _
  have hxT : (G.totalSize S : ℝ) ≤ (G.totalSize G.txs : ℝ) :=
    by exact_mod_cast Finset.sum_le_sum_of_subset hSsub
  have hdiag_le : G.feerateDiag (head_S ++ tail_D) (G.totalSize S : ℝ) ≤
      G.feerateDiag L (G.totalSize S : ℝ) :=
    hmax (head_S ++ tail_D) hL'_lin _ hx0 hxT
  -- feerateDiag_ge_chord for L' at x = totalSize S:
  --   diag_{L'}(totalSize S) * totalSize S ≥ totalSize S * totalFee S.
  have h_chord : G.feerateDiag (head_S ++ tail_D) (G.totalSize S : ℝ) *
      (G.prefixSize (head_S ++ tail_D) head_S.length : ℝ) ≥
      (G.totalSize S : ℝ) * (G.prefixFee (head_S ++ tail_D) head_S.length : ℝ) :=
    feerateDiag_ge_chord G (head_S ++ tail_D) hlen'
      (G.totalSize S : ℝ) hx0 (by rw [hpS'])
  rw [hpS', hpF'] at h_chord
  -- Divide by totalSize S > 0: diag_{L'}(totalSize S) ≥ totalFee S.
  have h_diag'_lb : (G.totalFee S : ℝ) ≤
      G.feerateDiag (head_S ++ tail_D) (G.totalSize S : ℝ) := by
    by_contra hlt; push_neg at hlt
    nlinarith [mul_pos (show (0:ℝ) < G.totalFee S -
        G.feerateDiag (head_S ++ tail_D) (G.totalSize S : ℝ) from by linarith) hSpos_r]
  -- feerateDiag_le_firstChunk_line for L:
  --   diag_L(totalSize S) * totalSize C ≤ totalSize S * totalFee C.
  have hxL : (G.totalSize S : ℝ) ≤ (G.prefixSize L L.length : ℝ) := by
    rw [prefixSize_length G hlin]; exact hxT
  have h_upper : G.feerateDiag L (G.totalSize S : ℝ) * (G.prefixSize L k : ℝ) ≤
      (G.totalSize S : ℝ) * (G.prefixFee L k : ℝ) :=
    feerateDiag_le_firstChunk_line G L hkmax_set _ hx0 hxL
  -- Combine: totalFee S * totalSize C ≤ totalSize S * totalFee C.
  have h_feerate : (G.totalFee S : ℝ) * (G.totalSize C : ℝ) ≤
      (G.totalFee C : ℝ) * (G.totalSize S : ℝ) :=
    calc (G.totalFee S : ℝ) * (G.totalSize C : ℝ)
        ≤ G.feerateDiag L (G.totalSize S : ℝ) * (G.totalSize C : ℝ) :=
            mul_le_mul_of_nonneg_right (h_diag'_lb.trans hdiag_le) (Nat.cast_nonneg _)
      _ ≤ (G.totalSize S : ℝ) * (G.prefixFee L k : ℝ) := hpSk_eq ▸ h_upper
      _ = (G.totalFee C : ℝ) * (G.totalSize S : ℝ) := by rw [hpFk_eq]; ring
  exact_mod_cast h_feerate

/-! ## Equivalence with the inductive definition -/

/-- **Key forward direction (nonempty case)**: if `G.txs` is nonempty, `L` is a valid
    linearization of `G`, and every other linearization's diagram is ≤ `L`'s, then `L`
    is inductively optimal.

    The hypothesis `ih` is the strong-induction hypothesis: the same conclusion holds for
    all strictly smaller graphs (by `G'.txs.card < G.txs.card`). -/
lemma isOptimalLinearization_of_diagOptimal_nonempty
    {G : TxGraph α} (L : List α)
    (hne  : G.txs.Nonempty)
    (hlin : IsLinearization G L)
    (hmax : ∀ L' : List α, IsLinearization G L' → LinDiagLE G L' L)
    (ih   : ∀ (G' : TxGraph α) (L' : List α),
              G'.txs.card < G.txs.card →
              IsLinearization G' L' →
              (∀ L'' : List α, IsLinearization G' L'' → LinDiagLE G' L'' L') →
              IsOptimalLinearizationInductive G' L') :
    IsOptimalLinearizationInductive G L := by
  -- Steps 1-2: L is nonempty; find k = argmax prefix feerate.
  obtain ⟨k, hkpos, hklen, hkmax_set⟩ :=
    exists_maxFeerate_prefix L (linearization_length_pos hlin hne)
  -- Step 3: Define the optimal first chunk C aligned with L.
  let C := (L.take k).toFinset
  -- L = L.take k ++ L.drop k.
  have hL_split : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
  -- C is nonempty (k ≥ 1 implies L.take k is nonempty).
  have hCne : C.Nonempty := take_toFinset_nonempty L hkpos hklen
  -- C ⊆ G.txs (elements of L are all in G.txs by hlin.coverage).
  have hCsub : C ⊆ G.txs := (take_toFinset_sub L k).trans hlin.coverage.le
  -- Step 4: C is an optimal first chunk (see diagOptimal_argmax_isOptFstChunk).
  have hOFC := diagOptimal_argmax_isOptFstChunk hlin hmax hkpos hklen hkmax_set
  -- Step 5: L.take k is a valid linearization of G.restrict C.
  have hhead_lin : IsLinearization (G.restrict C) (L.take k) := isLinearization_take hlin k
  -- Step 6: L.drop k is a valid linearization of G.restrict (G.txs \ C).
  have htail_lin : IsLinearization (G.restrict (G.txs \ C)) (L.drop k) :=
    isLinearization_drop hlin k
  -- Step 7: Strict cardinality decrease for the residual graph.
  have hcard : (G.restrict (G.txs \ C)).txs.card < G.txs.card :=
    Finset.card_lt_card (Finset.sdiff_ssubset hCsub hCne)
  -- Step 8: L.drop k is diagram-optimal for G.restrict (G.txs \ C).
  --   Given M linearizing G.restrict (G.txs \ C):
  --   (a) L.take k ++ M linearizes G.
  --   (b) By hmax: diag_{L.take k ++ M} ≤ diag_L pointwise.
  --   (c) feerateDiag_append_suffix: diag_{L.take k ++ M}(SC + y) - FC = diag_M(y).
  --   (d) feerateDiag_append_suffix + hL_split: diag_L(SC + y) - FC = diag_{L.drop k}(y).
  --   (e) Subtracting FC: diag_M(y) ≤ diag_{L.drop k}(y).
  have htail_max : ∀ M : List α, IsLinearization (G.restrict (G.txs \ C)) M →
      LinDiagLE (G.restrict (G.txs \ C)) M (L.drop k) := by
    intro M hM y hy0 hyT
    -- (a) L.take k ++ M linearizes G.
    have hLM_lin : IsLinearization G (L.take k ++ M) :=
      isLinearization_append C (L.take k) M hOFC.subset hhead_lin hM hOFC.topValid
    -- (b) diag_{L.take k ++ M} ≤ diag_L.
    have hLM_le_L : LinDiagLE G (L.take k ++ M) L := hmax (L.take k ++ M) hLM_lin
    have hx_lb : (0 : ℝ) ≤ (G.restrict C).totalSize (G.restrict C).txs + y :=
      add_nonneg (Nat.cast_nonneg _) hy0
    have hx_ub : ((G.restrict C).totalSize (G.restrict C).txs : ℝ) + y ≤
        (G.totalSize G.txs : ℝ) := by
      have hdecomp : (G.totalSize (G.txs \ C) : ℝ) + (G.totalSize C : ℝ) =
          (G.totalSize G.txs : ℝ) := by exact_mod_cast Finset.sum_sdiff hOFC.subset
      linarith [show ((G.restrict C).totalSize (G.restrict C).txs : ℝ) = (G.totalSize C : ℝ)
                  from by exact_mod_cast totalSize_restrict G C C,
                show y ≤ (G.totalSize (G.txs \ C) : ℝ) from hyT]
    have hle : G.feerateDiag (L.take k ++ M)
          ((G.restrict C).totalSize (G.restrict C).txs + y) ≤
        G.feerateDiag L ((G.restrict C).totalSize (G.restrict C).txs + y) :=
      hLM_le_L _ hx_lb hx_ub
    -- (c) diag_{L.take k ++ M}(SC + y) - FC = diag_M(y).
    have hM_eq : G.feerateDiag (L.take k ++ M)
          ((G.restrict C).totalSize (G.restrict C).txs + y) -
        (G.restrict C).totalFee (G.restrict C).txs =
        (G.restrict (G.txs \ C)).feerateDiag M y :=
      feerateDiag_append_suffix C (L.take k) M hOFC hhead_lin hM y hy0 hyT
    -- (d) diag_L(SC + y) - FC = diag_{L.drop k}(y).
    have htail_eq : G.feerateDiag L
          ((G.restrict C).totalSize (G.restrict C).txs + y) -
        (G.restrict C).totalFee (G.restrict C).txs =
        (G.restrict (G.txs \ C)).feerateDiag (L.drop k) y := by
      have h := feerateDiag_append_suffix C (L.take k) (L.drop k)
        hOFC hhead_lin htail_lin y hy0 hyT
      rw [← hL_split] at h
      exact h
    -- (e) diag_M(y) ≤ diag_{L.drop k}(y).
    linarith
  -- Step 9: Apply the induction hypothesis: L.drop k is inductively optimal.
  have htail_opt : IsOptimalLinearizationInductive (G.restrict (G.txs \ C)) (L.drop k) :=
    ih (G.restrict (G.txs \ C)) (L.drop k) hcard htail_lin htail_max
  -- Step 10: Conclude using the step constructor.
  rw [hL_split]
  exact IsOptimalLinearizationInductive.step G C (L.take k) (L.drop k) hOFC hhead_lin htail_opt

/-- The diagram-based optimality criterion `IsOptimalLinearization` (from `FeerateDiagram.lean`)
    is equivalent to the inductive criterion `IsOptimalLinearizationInductive`
    (from `Optimality.lean`). -/
theorem isOptimalLinearizationDiag_iff {G : TxGraph α} (L : List α) :
    IsOptimalLinearization G L ↔ IsOptimalLinearizationInductive G L := by
  constructor
  · -- ← Forward: diagram-optimal ⟹ inductively-optimal
    -- By strong induction on |G.txs|.
    intro ⟨hlin, hmax⟩
    -- Reduce to a statement universally quantified over n.
    suffices ∀ (n : ℕ) (G : TxGraph α) (L : List α),
        G.txs.card = n →
        IsLinearization G L →
        (∀ L', IsLinearization G L' → LinDiagLE G L' L) →
        IsOptimalLinearizationInductive G L by
      exact this G.txs.card G L rfl hlin hmax
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro G L hcard hlin hmax
      by_cases hne : G.txs.Nonempty
      · exact isOptimalLinearization_of_diagOptimal_nonempty L hne hlin hmax
          (fun G' L' hlt hlin' hmax' =>
            ih G'.txs.card (hcard ▸ hlt) G' L' rfl hlin' hmax')
      · -- Empty graph: G.txs = ∅, so L = [] by IsLinearization.
        have htxs : G.txs = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hL_eq : L = [] := by rw [← List.toFinset_eq_empty_iff]; exact hlin.coverage.trans htxs
        subst hL_eq; exact .empty G htxs
  · -- → Backward: inductively-optimal ⟹ diagram-optimal
    intro hopt
    induction hopt with
    | empty G htxs =>
      -- G is empty; L = [].
      refine ⟨?_, ?_⟩
      · -- IsLinearization G []
        refine ⟨?_, List.nodup_nil, ?_⟩
        · simp [htxs]
        · intro p c hdep
          exact absurd (G.dep_mem p c hdep).1 (by simp [htxs])
      · -- Any other linearization of G also has the zero diagram.
        intro L' hL'
        have hL'_eq : L' = [] := by rw [← List.toFinset_eq_empty_iff]; exact hL'.coverage.trans htxs
        subst hL'_eq; exact linDiagLE_refl G []
    | step G C head tail hOFC hhead htail ih =>
      -- ih : IsOptimalLinearization (G.restrict (G.txs \ C)) tail
      refine ⟨?_, ?_⟩
      · -- IsLinearization G (head ++ tail)
        exact isLinearization_append C head tail hOFC.subset hhead ih.1 hOFC.topValid
      · -- ∀ L', LinDiagLE G L' (head ++ tail)
        intro L' hL'
        exact linDiagLE_of_optFstChunk_and_tail C head tail hOFC hhead ih L' hL'

end TxGraph
