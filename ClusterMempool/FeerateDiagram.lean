import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import ClusterMempool.Linearization
import ClusterMempool.ListUtils


/-!
# Cluster Mempool: Feerate Diagram

The **feerate diagram** of a linearization `L` for graph `G` is the minimal concave
function `diag : ℝ → ℝ` satisfying

  `diag (prefixSize G L k) ≥ prefixFee G L k`  for all `k = 0, …, L.length`.

Equivalently, it is the **upper concave envelope** (concave hull) of the prefix
points `{ (prefixSize G L k, prefixFee G L k) | k = 0, …, L.length }`.

Comparing diagrams pointwise defines a **preorder** on linearizations of the same
graph:

  `L₁ ≲ L₂  ↔  ∀ x ∈ [0, totalSize G], diag_{L₁}(x) ≤ diag_{L₂}(x)`.

An **optimal linearization** is a *greatest element* of this preorder: its diagram
is pointwise ≥ every other linearization's diagram.

## Definitions
* `prefixSize G L k`               — cumulative size of the first `k` transactions
* `prefixFee G L k`                — cumulative fee of the first `k` transactions
* `feerateDiag G L`                — the feerate diagram of `L`
* `LinDiagLE G L₁ L₂`             — "`L₁`'s diagram is ≤ `L₂`'s" (the preorder)
* `LinDiagEq G L₁ L₂`             — diagram equivalence
* `IsOptimalLinearization G L`     — `L` is optimal in the diagram preorder (the primary definition)

## Notes
* `take_toFinset_subset` and `take_toFinset_nonempty` (used here via `ListUtils.lean`) are
  general `List.take`/`Finset` lemmas that live in `ClusterMempool.ListUtils`.

## Main result
* `isOptimalLinearizationDiag_iff` is proved in `OptimalityDiagram.lean`.
-/

open scoped Classical

namespace TxGraph

variable {α : Type*} [DecidableEq α]

/-! ## Prefix points of a linearization -/

/-- Cumulative size of the first `k` transactions in linearization `L`.
    This is the x-coordinate of the k-th prefix point of the feerate diagram. -/
def prefixSize (G : TxGraph α) (L : List α) (k : ℕ) : ℕ :=
  G.totalSize (L.take k).toFinset

/-- Cumulative fee of the first `k` transactions in linearization `L`.
    This is the y-coordinate of the k-th prefix point of the feerate diagram. -/
def prefixFee (G : TxGraph α) (L : List α) (k : ℕ) : ℕ :=
  G.totalFee (L.take k).toFinset

@[simp]
theorem prefixSize_zero (G : TxGraph α) (L : List α) : G.prefixSize L 0 = 0 := by
  simp only [prefixSize, totalSize, List.take_zero, List.toFinset_nil, Finset.sum_empty]

@[simp]
theorem prefixFee_zero (G : TxGraph α) (L : List α) : G.prefixFee L 0 = 0 := by
  simp only [prefixFee, totalFee, List.take_zero, List.toFinset_nil, Finset.sum_empty]

/-- For a valid linearization, the last prefix covers exactly `G.txs`. -/
theorem prefixSize_length (G : TxGraph α) {L : List α} (hL : IsLinearization G L) :
    G.prefixSize L L.length = G.totalSize G.txs := by
  simp only [prefixSize, totalSize, List.take_length, hL.coverage]

theorem prefixFee_length (G : TxGraph α) {L : List α} (hL : IsLinearization G L) :
    G.prefixFee L L.length = G.totalFee G.txs := by
  simp only [prefixFee, totalFee, List.take_length, hL.coverage]

/-- The k-th prefix has positive size when `0 < k ≤ L.length`. -/
lemma prefixSize_pos (G : TxGraph α) (L : List α) {k : ℕ}
    (hk : 0 < k) (hkl : k ≤ L.length) : 0 < G.prefixSize L k :=
  Finset.sum_pos (fun t _ => G.size_pos t) (take_toFinset_nonempty L hk hkl)

/-- Prefix sizes are monotonically non-decreasing (each transaction has positive size). -/
theorem prefixSize_mono (G : TxGraph α) (L : List α) {j k : ℕ} (hjk : j ≤ k) :
    G.prefixSize L j ≤ G.prefixSize L k := by
  simp only [prefixSize, totalSize]
  exact Finset.sum_le_sum_of_subset (take_toFinset_subset L hjk)

theorem prefixFee_mono (G : TxGraph α) (L : List α) {j k : ℕ} (hjk : j ≤ k) :
    G.prefixFee L j ≤ G.prefixFee L k := by
  simp only [prefixFee, totalFee]
  exact Finset.sum_le_sum_of_subset (take_toFinset_subset L hjk)

/-! ## Feerate diagram -/

/-- The defining set of the feerate diagram: all values of affine functions
    `t ↦ b * t + a` that dominate every prefix point, evaluated at `x`. -/
abbrev feerateDiagSet (G : TxGraph α) (L : List α) (x : ℝ) : Set ℝ :=
  { y : ℝ | ∃ a b : ℝ,
    (∀ k : ℕ, k ≤ L.length →
      b * (G.prefixSize L k : ℝ) + a ≥ (G.prefixFee L k : ℝ)) ∧
    b * x + a = y }

/-- The **feerate diagram** of linearization `L` evaluated at position `x`.

    Defined as the upper concave envelope of the `L.length + 1` prefix points
    `(prefixSize G L k, prefixFee G L k)` for `k = 0, …, L.length`.

    Formally: the infimum over all affine functions `t ↦ b * t + a` that
    dominate every prefix point, evaluated at `x`.  This equals the value of
    the minimal concave function satisfying the prefix-point lower bounds. -/
noncomputable def feerateDiag (G : TxGraph α) (L : List α) (x : ℝ) : ℝ :=
  sInf (G.feerateDiagSet L x)

/-! ### Basic properties -/

/-- The set used in the definition of `feerateDiag` is always nonempty:
    the constant affine function `a = totalFee(G.txs), b = 0` dominates
    every prefix point (cumulative fees never exceed `totalFee`). -/
theorem feerateDiag_dominating_set_nonempty (G : TxGraph α) (L : List α) (x : ℝ) :
    (∃ y : ℝ, ∃ a b : ℝ,
      (∀ k : ℕ, k ≤ L.length →
        b * (G.prefixSize L k : ℝ) + a ≥ (G.prefixFee L k : ℝ)) ∧
      b * x + a = y) := by
  exact ⟨_, G.prefixFee L L.length, 0, fun k hk => by
    simp only [zero_mul, zero_add, ge_iff_le]; exact_mod_cast prefixFee_mono G L hk, rfl⟩

/-- The defining set of `feerateDiag G L x` is always nonempty. -/
theorem feerateDiag_set_nonempty (G : TxGraph α) (L : List α) (x : ℝ) :
    (G.feerateDiagSet L x).Nonempty := by
  obtain ⟨y, a, b, hdom, rfl⟩ := feerateDiag_dominating_set_nonempty G L x
  exact ⟨_, a, b, hdom, rfl⟩

/-- Any dominator pair `(b, a)` for the prefix points has non-negative intercept `a`. -/
lemma dominator_intercept_nonneg {G : TxGraph α} {L : List α} {a b : ℝ}
    (hdom : ∀ k, k ≤ L.length → b * (G.prefixSize L k : ℝ) + a ≥ (G.prefixFee L k : ℝ)) :
    0 ≤ a := by
  have h := hdom 0 (Nat.zero_le _)
  simp only [prefixSize_zero, prefixFee_zero, Nat.cast_zero, mul_zero, zero_add, ge_iff_le] at h
  linarith

/-- The defining set of `feerateDiag G L` at any `x ∈ [0, prefixSize L L.length]`
    is bounded below by `0`.  The two key constraints are k = 0 (giving `a ≥ 0`)
    and k = L.length (giving `b * T + a ≥ 0`); together they bound `b * x + a`
    below regardless of the sign of `b`. -/
theorem feerateDiag_bddBelow (G : TxGraph α) (L : List α) {x : ℝ}
    (hx0 : 0 ≤ x) (hxT : x ≤ (G.prefixSize L L.length : ℝ)) :
    BddBelow (G.feerateDiagSet L x) := by
  refine ⟨0, fun y hy => ?_⟩
  obtain ⟨a, b, hdom, rfl⟩ := hy
  have ha := dominator_intercept_nonneg hdom
  have hbn : 0 ≤ b * (G.prefixSize L L.length : ℝ) + a :=
    le_trans (Nat.cast_nonneg _) (hdom L.length le_rfl)
  by_cases hb : 0 ≤ b
  · linarith [mul_nonneg hb hx0]
  · push_neg at hb
    linarith [mul_le_mul_of_nonpos_left hxT hb.le]

/-- The feerate diagram of a linearization dominates every prefix point:
    `diag (prefixSize G L k) ≥ prefixFee G L k`.
    Proof: every affine dominator satisfies the k-th constraint, so the infimum
    (= the diagram value) is bounded below by `prefixFee G L k`. -/
theorem feerateDiag_ge_prefixFee (G : TxGraph α) (L : List α)
    {k : ℕ} (hk : k ≤ L.length) :
    G.feerateDiag L (G.prefixSize L k) ≥ (G.prefixFee L k : ℝ) := by
  simp only [feerateDiag, ge_iff_le]
  apply le_csInf (feerateDiag_set_nonempty G L _)
  rintro y ⟨a, b, hdom, rfl⟩
  exact hdom k hk

/-- The feerate diagram at `x = 0` equals `0`
    (the diagram starts at the origin). -/
theorem feerateDiag_zero (G : TxGraph α) (L : List α) :
    G.feerateDiag L 0 = 0 := by
  apply le_antisymm
  · -- diag L 0 ≤ 0: the affine function (b = prefixFee L L.length, a = 0)
    --   evaluates to 0 at x = 0 and dominates every prefix point.
    simp only [feerateDiag]
    apply csInf_le (feerateDiag_bddBelow G L le_rfl (Nat.cast_nonneg _))
    refine ⟨0, (G.prefixFee L L.length : ℝ), ?_, by ring⟩
    intro k hk
    simp only [add_zero, ge_iff_le]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [prefixSize_zero, prefixFee_zero]
    · -- k > 0: prefixSize ≥ 1, so b * prefixSize ≥ b ≥ prefixFee L k
      have hps_pos : 1 ≤ G.prefixSize L k := prefixSize_pos G L hkpos hk
      have hpf_mono : (G.prefixFee L k : ℝ) ≤ (G.prefixFee L L.length : ℝ) :=
        by exact_mod_cast prefixFee_mono G L hk
      exact hpf_mono.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hps_pos))
  · -- diag L 0 ≥ 0: directly from feerateDiag_ge_prefixFee at k = 0
    have h := feerateDiag_ge_prefixFee G L (Nat.zero_le _)
    simp only [prefixSize_zero, prefixFee_zero, Nat.cast_zero] at h
    exact h

/-- The feerate diagram at `x = totalSize G.txs` equals `totalFee G.txs`
    for a valid linearization (the diagram ends at the total fee). -/
theorem feerateDiag_totalSize (G : TxGraph α) {L : List α}
    (hL : IsLinearization G L) :
    G.feerateDiag L (G.totalSize G.txs) = G.totalFee G.txs := by
  apply le_antisymm
  · -- diag L totalSize ≤ totalFee: the constant function (b = 0, a = totalFee)
    --   evaluates to totalFee and dominates every prefix point.
    simp only [feerateDiag]
    apply csInf_le (feerateDiag_bddBelow G L (Nat.cast_nonneg _)
      (by exact_mod_cast (prefixSize_length G hL).symm.le))
    refine ⟨(G.totalFee G.txs : ℝ), 0, ?_, by ring⟩
    intro k hk
    simp only [zero_mul, zero_add]
    exact_mod_cast prefixFee_length G hL ▸ prefixFee_mono G L hk
  · -- diag L totalSize ≥ totalFee: from feerateDiag_ge_prefixFee at k = L.length
    have h := feerateDiag_ge_prefixFee G L le_rfl
    simp only [prefixSize_length G hL, prefixFee_length G hL] at h
    exact h

/-- The feerate diagram is concave on `[0, totalSize G.txs]`.

    The proof uses the fact that `feerateDiag G L x` is the infimum of affine functions
    `t ↦ b*t + a` over all dominating pairs `(a, b)`, and the pointwise infimum of a
    family of affine (hence concave) functions is concave.

    Requires `IsLinearization G L` to ensure BddBelow for the defining set: without it,
    the defining set at `x > prefixSize L L.length` is unbounded below. -/
theorem feerateDiag_concaveOn (G : TxGraph α) (L : List α) (hL : IsLinearization G L) :
    ConcaveOn ℝ (Set.Icc 0 (G.totalSize G.txs : ℝ)) (G.feerateDiag L) := by
  refine ⟨convex_Icc 0 _, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  simp only [Set.mem_Icc] at hx hy
  simp only [smul_eq_mul, feerateDiag]
  -- S(z) = { w | ∃ a b, (∀ k ≤ L.length, b*sk+a ≥ fk) ∧ b*z+a = w }
  -- BddBelow S(z) for z ∈ [0, G.totalSize G.txs]:
  --   from k=0: a ≥ 0; from k=L.length + prefixSize_length: b*T+a ≥ 0.
  --   If b ≥ 0: b*z+a ≥ 0.  If b < 0: b*z+a ≥ b*T+a ≥ 0 (since z ≤ T and b < 0).
  have hbdd : ∀ z : ℝ, 0 ≤ z → z ≤ (G.totalSize G.txs : ℝ) →
      BddBelow (G.feerateDiagSet L z) := fun z hz hzT =>
    feerateDiag_bddBelow G L hz
      (hzT.trans_eq (by exact_mod_cast (prefixSize_length G hL).symm))
  -- Main: every element of S(α*x+β*y) is ≥ α * sInf S(x) + β * sInf S(y)
  apply le_csInf (feerateDiag_set_nonempty G L (α * x + β * y))
  rintro w ⟨a, b, hdom, rfl⟩
  -- b*(α*x+β*y)+a = α*(b*x+a) + β*(b*y+a)
  -- both b*x+a ∈ S(x) and b*y+a ∈ S(y), so sInf S(x) ≤ b*x+a and sInf S(y) ≤ b*y+a
  have hmx : b * x + a ∈ G.feerateDiagSet L x := ⟨a, b, hdom, rfl⟩
  have hmy : b * y + a ∈ G.feerateDiagSet L y := ⟨a, b, hdom, rfl⟩
  have h1 : α * sInf (G.feerateDiagSet L x) ≤ α * (b * x + a) :=
    mul_le_mul_of_nonneg_left (csInf_le (hbdd x hx.1 hx.2) hmx) hα
  have h2 : β * sInf (G.feerateDiagSet L y) ≤ β * (b * y + a) :=
    mul_le_mul_of_nonneg_left (csInf_le (hbdd y hy.1 hy.2) hmy) hβ
  -- b*(α*x+β*y)+a = α*(b*x+a)+β*(b*y+a) uses α+β=1 (not provable by ring alone)
  linarith [show b * (α * x + β * y) + a = α * (b * x + a) + β * (b * y + a)
    from by linear_combination -a * hαβ]

/-! ## Preorder on linearizations -/

/-- "`L₁`'s feerate diagram is pointwise at most `L₂`'s on `[0, totalSize G]`."
    Equivalently, `L₂` is **at least as good** as `L₁`. -/
def LinDiagLE (G : TxGraph α) (L₁ L₂ : List α) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ (G.totalSize G.txs : ℝ) →
    G.feerateDiag L₁ x ≤ G.feerateDiag L₂ x

/-- Two linearizations are **diagram-equivalent** when their feerate diagrams
    coincide on `[0, totalSize G]`. -/
def LinDiagEq (G : TxGraph α) (L₁ L₂ : List α) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ (G.totalSize G.txs : ℝ) →
    G.feerateDiag L₁ x = G.feerateDiag L₂ x

theorem linDiagEq_iff_le_le (G : TxGraph α) (L₁ L₂ : List α) :
    LinDiagEq G L₁ L₂ ↔ LinDiagLE G L₁ L₂ ∧ LinDiagLE G L₂ L₁ :=
  ⟨fun h => ⟨fun x h₀ hT => le_of_eq (h x h₀ hT),
              fun x h₀ hT => ge_of_eq (h x h₀ hT)⟩,
   fun ⟨h₁, h₂⟩ x h₀ hT => le_antisymm (h₁ x h₀ hT) (h₂ x h₀ hT)⟩

/-! ### `LinDiagLE` is a preorder -/

theorem linDiagLE_refl (G : TxGraph α) (L : List α) : LinDiagLE G L L :=
  fun _ _ _ => le_refl _

theorem linDiagLE_trans (G : TxGraph α) {L₁ L₂ L₃ : List α}
    (h₁₂ : LinDiagLE G L₁ L₂) (h₂₃ : LinDiagLE G L₂ L₃) :
    LinDiagLE G L₁ L₃ :=
  fun x hx₀ hxT => le_trans (h₁₂ x hx₀ hxT) (h₂₃ x hx₀ hxT)

/-- `LinDiagLE` induces a preorder on the subtype of linearizations of `G`. -/
instance linearizationPreorder (G : TxGraph α) :
    Preorder { L : List α // IsLinearization G L } where
  le       := fun ⟨L₁, _⟩ ⟨L₂, _⟩ => LinDiagLE G L₁ L₂
  le_refl  := fun ⟨L, _⟩         => linDiagLE_refl G L
  le_trans := fun ⟨L₁, _⟩ ⟨L₂, _⟩ ⟨L₃, _⟩ h₁₂ h₂₃ => linDiagLE_trans G h₁₂ h₂₃

/-! ## Optimal linearization — diagram-based definition -/

/-- `L` is an **optimal linearization** of `G`: `L` is a valid linearization whose
    feerate diagram is pointwise ≥ the feerate diagram of every other linearization of `G`.

    This is the primary definition of optimality, via the diagram preorder.
    In other words, `L` is a *greatest element* of `LinDiagLE G` on linearizations of `G`.
    The equivalent inductive characterization is `IsOptimalLinearizationInductive`
    in `Optimality.lean`, proved equivalent via `isOptimalLinearizationDiag_iff`. -/
def IsOptimalLinearization (G : TxGraph α) (L : List α) : Prop :=
  IsLinearization G L ∧
  ∀ L' : List α, IsLinearization G L' → LinDiagLE G L' L

/-! ## Auxiliary lemmas for the equivalence -/

/-! ### Diagram upper bound via first-chunk feerate -/

/-- The feerate diagram of any linearization is bounded above by the line through
    the origin with slope equal to the globally maximum prefix feerate.

    If `k` achieves the maximum feerate among **all** non-empty prefixes
    (`hmax : ∀ j > 0, feerate(prefix j) ≤ feerate(prefix k)`), then for all
    `x ∈ [0, prefixSize L.length]`:
      `diag_L(x) * prefixSize(k)  ≤  x * prefixFee(k)`.

    Proof: the specific affine function `t ↦ (prefixFee k / prefixSize k) * t`
    dominates every prefix point (by `hmax`), so it is in the defining set of
    `feerateDiag`.  Hence `feerateDiag L x ≤ x * prefixFee(k) / prefixSize(k)`,
    giving the cross-multiplied bound after multiplying by `prefixSize(k)`. -/
theorem feerateDiag_le_firstChunk_line (G : TxGraph α) (L : List α)
    {k : ℕ}
    -- k achieves the globally maximum feerate among all non-empty prefixes
    (hmax : ∀ j, 0 < j → j ≤ L.length →
      SetFeerateLE G ((L.take j).toFinset) ((L.take k).toFinset))
    (x : ℝ) (hx : 0 ≤ x)
    -- x lies within the domain of the diagram
    (hxL : x ≤ (G.prefixSize L L.length : ℝ)) :
    G.feerateDiag L x * (G.prefixSize L k : ℝ) ≤ x * (G.prefixFee L k : ℝ) := by
  -- Handle the degenerate case prefixSize k = 0 first.
  rcases Nat.eq_zero_or_pos (G.prefixSize L k) with hS0 | hSpos
  · simp only [Nat.cast_eq_zero.mpr hS0, mul_zero]
    exact mul_nonneg hx (Nat.cast_nonneg _)
  · -- S > 0.  Let S := prefixSize k, F := prefixFee k.
    have hSpos_r : (0 : ℝ) < (G.prefixSize L k : ℝ) := Nat.cast_pos.mpr hSpos
    -- Abbreviate the defining set of feerateDiag.
    set A := G.feerateDiagSet L x
    -- feerateDiag G L x is definitionally sInf A.
    show sInf A * (G.prefixSize L k : ℝ) ≤ x * (G.prefixFee L k : ℝ)
    -- ① A is bounded below by 0 (using x ≤ totalSize).
    have hbdd : BddBelow A := feerateDiag_bddBelow G L hx hxL
    -- ② The value x * F / S belongs to A
    --    via the affine function t ↦ (F/S) * t (slope F/S, intercept 0).
    have hmem : x * (G.prefixFee L k : ℝ) / (G.prefixSize L k : ℝ) ∈ A := by
      refine ⟨0, (G.prefixFee L k : ℝ) / (G.prefixSize L k : ℝ), ?_, by ring⟩
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · -- j = 0: (F/S) * 0 + 0 = 0 ≥ 0 = prefixFee 0.
        simp only [prefixSize_zero, prefixFee_zero, Nat.cast_zero, mul_zero, zero_add,
          ge_iff_le, le_refl]
      · -- j > 0: need (F/S) * prefixSize j ≥ prefixFee j.
        --   Rewrite as prefixFee j * S ≤ F * prefixSize j (after × S > 0).
        --   This is exactly hmax j.
        rw [add_zero, ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hSpos_r]
        -- Goal: prefixFee j * S ≤ F * prefixSize j  (in ℝ)
        have hmax_j : G.prefixFee L j * G.prefixSize L k ≤
                      G.prefixFee L k * G.prefixSize L j := hmax j hjpos hj
        exact_mod_cast hmax_j
    -- ③ Apply csInf_le; conclude sInf A * S ≤ x * F via le_div_iff₀.
    exact (le_div_iff₀ hSpos_r).mp (csInf_le hbdd hmem)

/-- Variant: the diagram is bounded below by the chord from the origin to
    any prefix point.  For a concave function through (0,0) and (s, f),
    every point in [0, s] lies above the chord:
      `diag_L(x) ≥ x * f / s` for `x ∈ [0, s]`. -/
theorem feerateDiag_ge_chord (G : TxGraph α) (L : List α)
       {k : ℕ} (hkl : k ≤ L.length)
       (x : ℝ) (hx0 : 0 ≤ x) (hxk : x ≤ (G.prefixSize L k : ℝ)) :
       G.feerateDiag L x * (G.prefixSize L k : ℝ) ≥
         x * (G.prefixFee L k : ℝ) := by
     rcases Nat.eq_zero_or_pos (G.prefixSize L k) with hS0 | hSpos
     · -- S = 0: x must be 0 (from hxk and hx0); goal reduces to 0 ≥ 0.
       have hS0_r : (G.prefixSize L k : ℝ) = 0 := by exact_mod_cast hS0
       have hx_eq : x = 0 := le_antisymm (hxk.trans_eq hS0_r) hx0
       simp only [hS0_r, hx_eq, mul_zero, zero_mul, ge_iff_le, le_refl]
     · have hSpos_r : (0 : ℝ) < (G.prefixSize L k : ℝ) := Nat.cast_pos.mpr hSpos
       -- Abbreviate the defining set of feerateDiag.
       set A := G.feerateDiagSet L x
       -- feerateDiag G L x is definitionally sInf A.
       show x * (G.prefixFee L k : ℝ) ≤ sInf A * (G.prefixSize L k : ℝ)
       -- ① A is nonempty: the constant function at prefixFee(L.length) dominates
       --   every prefix point (prefixFee is monotone in k).
       have hne : A.Nonempty := feerateDiag_set_nonempty G L x
       -- ② x * F / S is a lower bound for A.
       --   For any affine f(t) = b*t + a dominating all prefix points:
       --     f(0) = a ≥ 0  and  f(S) = b*S + a ≥ F,  so for x ∈ [0, S]:
       --     f(x)*S = (b*S + a)*x + a*(S - x) ≥ F*x + 0 = F*x.
       have hlb : ∀ y ∈ A, x * (G.prefixFee L k : ℝ) / (G.prefixSize L k : ℝ) ≤ y := by
         rintro y ⟨a, b, hdom, rfl⟩
         have ha := dominator_intercept_nonneg hdom
         -- b * S + a ≥ F from the j = k constraint.
         have hk_dom : b * (G.prefixSize L k : ℝ) + a ≥ (G.prefixFee L k : ℝ) :=
           hdom k hkl
         rw [div_le_iff₀ hSpos_r]
         -- Goal: x * F ≤ (b * x + a) * S
         -- Identity: (b*x + a)*S = (b*S + a)*x + a*(S - x) ≥ F*x + 0 = F*x.
         nlinarith [mul_nonneg hx0
                     (show 0 ≤ b * (G.prefixSize L k : ℝ) + a - (G.prefixFee L k : ℝ)
                       from by linarith),
                    mul_nonneg ha
                     (show 0 ≤ (G.prefixSize L k : ℝ) - x from by linarith)]
       -- ③ Apply le_csInf then multiply both sides by S.
       calc x * (G.prefixFee L k : ℝ)
           = x * (G.prefixFee L k : ℝ) / (G.prefixSize L k : ℝ) * (G.prefixSize L k : ℝ) :=
             (div_mul_cancel₀ _ (ne_of_gt hSpos_r)).symm
         _ ≤ sInf A * (G.prefixSize L k : ℝ) :=
             mul_le_mul_of_nonneg_right (le_csInf hne hlb) (le_of_lt hSpos_r)

end TxGraph
