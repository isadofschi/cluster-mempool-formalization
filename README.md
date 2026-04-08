# Cluster Mempool: Spanning-forest Cluster Linearization Correctness

A complete Lean 4 formalization of Pieter Wuille's Spanning-forest Cluster Linearization algorithm [correctness proof](https://delvingbitcoin.org/t/spanning-forest-cluster-linearization/1419#p-4171-h-21-correctness-7).

## Main result

If the Spanning-forest Cluster Linearization algorithm terminates in a state where the spanning forest satisfies the no-merge and no-split conditions, then the output is an optimal linearization of the transaction graph:

```lean
theorem sfl_correctness {G : TxGraph α} (sf : SpanningForest G)
    (hNM : NoMerge (chunking_of_spanning_forest sf))
    (hNS : NoSplit sf) : IsOptimalLinearization G
    (chunkingToLinearization (chunking_of_spanning_forest sf))
```

The definitions needed to check the statement is correct appear below.

## Definitions

### Transactions and transaction graph

A transaction has a fee (satoshis), a size (vbytes), and a proof that the size is positive:

```lean
structure Tx where
  fee   : ℕ
  size  : ℕ
  hsize : 0 < size
```

A transaction graph is a finite DAG. `dep p c` means `p` is a parent of `c`, that is `c` depends on `p` and must come after it:

```lean
structure TxGraph (α : Type*) [DecidableEq α] where
  txs     : Finset α
  data    : α → Tx
  dep     : α → α → Prop
  dep_mem : ∀ p c, dep p c → p ∈ txs ∧ c ∈ txs
  acyclic : ∀ t : α, ¬ Relation.TransGen dep t t
```

### Feerate comparison

Division is avoided throughout by using cross-multiplication. The total fee and size of a set:

```lean
def totalFee  (G : TxGraph α) (S : Finset α) : ℕ := ∑ t ∈ S, G.fee t
def totalSize (G : TxGraph α) (S : Finset α) : ℕ := ∑ t ∈ S, G.size t
```

`SetFeerateLE G S T` encodes `fee(S)/size(S) ≤ fee(T)/size(T)`:

```lean
def SetFeerateLE (G : TxGraph α) (S T : Finset α) : Prop :=
  G.totalFee S * G.totalSize T ≤ G.totalFee T * G.totalSize S
```

### Linearizations

A **linearization** is a duplicate-free list covering exactly `G.txs`, with every parent preceding every child:

```lean
structure IsLinearization (G : TxGraph α) (L : List α) : Prop where
  coverage : L.toFinset = G.txs
  nodup    : L.Nodup
  order    : ∀ p c, G.dep p c → L.idxOf p < L.idxOf c
```

### Feerate diagram and optimality

The **feerate diagram** of a linearization is the upper concave envelope of its prefix fee-size points. The cumulative size and fee of the first `k` entries of `L` are:

```lean
def prefixSize (G : TxGraph α) (L : List α) (k : ℕ) : ℕ :=
  G.totalSize (L.take k).toFinset

def prefixFee (G : TxGraph α) (L : List α) (k : ℕ) : ℕ :=
  G.totalFee (L.take k).toFinset
```

The diagram at `x` is the infimum of all affine functions `t ↦ b*t + a` that dominate every prefix point:

```lean
noncomputable def feerateDiag (G : TxGraph α) (L : List α) (x : ℝ) : ℝ :=
  sInf { y : ℝ | ∃ a b : ℝ,
    (∀ k : ℕ, k ≤ L.length →
      b * (G.prefixSize L k : ℝ) + a ≥ (G.prefixFee L k : ℝ)) ∧
    b * x + a = y }
```

`L₂` has a better-or-equal diagram than `L₁` if it dominates pointwise on `[0, totalSize G]`:

```lean
def LinDiagLE (G : TxGraph α) (L₁ L₂ : List α) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ (G.totalSize G.txs : ℝ) →
    G.feerateDiag L₁ x ≤ G.feerateDiag L₂ x
```

`L` is an **optimal linearization** if it is a valid linearization with the best possible feerate diagram:

```lean
def IsOptimalLinearization (G : TxGraph α) (L : List α) : Prop :=
  IsLinearization G L ∧
  ∀ L' : List α, IsLinearization G L' → LinDiagLE G L' L
```

### Spanning forest

A **spanning forest** for `G` is a subset of dependency edges whose undirected closure has no cycles:

```lean
structure SpanningForest (G : TxGraph α) where
  active         : α → α → Prop
  active_sub_dep : ∀ p c, active p c → G.dep p c
  acyclic        : (SimpleGraph.fromRel active).IsAcyclic
```

The symmetric closure of active edges, and the path-connectivity it induces:

```lean
def SpanningForest.symActive (sf : SpanningForest G) (a b : α) : Prop :=
  sf.active a b ∨ sf.active b a

def SpanningForest.connected (sf : SpanningForest G) (a b : α) : Prop :=
  Relation.ReflTransGen sf.symActive a b
```

The **chunk** of `t` is its connected component in the undirected active-edge graph:

```lean
noncomputable def SpanningForest.chunk (sf : SpanningForest G) (t : α) : Finset α :=
  G.txs.filter (fun s => sf.connected t s)
```

For an active edge `(p, c)`, since the forest is acyclic, removing it disconnects the chunk into two parts. `symActiveExcl p c` is the symmetric active relation with the edge `(p,c)/(c,p)` excluded:

```lean
def SpanningForest.symActiveExcl (sf : SpanningForest G) (p c a b : α) : Prop :=
  sf.symActive a b ∧ ¬(a = p ∧ b = c) ∧ ¬(a = c ∧ b = p)
```

The **bottom component** consists of all chunk members reachable from `c` in the edge-deleted forest; the **top component** is the complement within the chunk:

```lean
noncomputable def SpanningForest.botComp (sf : SpanningForest G) (p c : α) : Finset α :=
  (sf.chunk p).filter (fun x => Relation.ReflTransGen (sf.symActiveExcl p c) c x)

noncomputable def SpanningForest.topComp (sf : SpanningForest G) (p c : α) : Finset α :=
  sf.chunk p \ sf.botComp p c
```

Note: `p ∈ topComp p c` and `c ∈ botComp p c`, and `topComp p c ∪ botComp p c = chunk p`.

### Chunking from a spanning forest

A **chunking** is a partition of `G.txs` represented as a function from transactions to their chunks:

```lean
structure Chunking (G : TxGraph α) where
  chunk      : α → Finset α
  mem_self   : ∀ t ∈ G.txs, t ∈ chunk t
  chunk_sub  : ∀ t ∈ G.txs, chunk t ⊆ G.txs
  disj_or_eq : ∀ s t, s ∈ G.txs → t ∈ G.txs →
                 Disjoint (chunk s) (chunk t) ∨ chunk s = chunk t
  out_txs    : ∀ t, t ∉ G.txs → chunk t = ∅
```

`chunking_of_spanning_forest G sf` is the chunking whose chunks are the connected components of `sf` (i.e., `chunk t = sf.chunk t`).

### No-merge condition

For every cross-chunk dependency edge, the child's chunk has feerate ≤ the parent's chunk:

```lean
def NoMerge {G : TxGraph α} (ck : Chunking G) : Prop :=
  ∀ p c, G.dep p c → ck.chunk p ≠ ck.chunk c →
    SetFeerateLE G (ck.chunk c) (ck.chunk p)
```

### No-split condition

For every active edge `(p, c)`, the top component has feerate ≤ the bottom component:

```lean
def NoSplit {G : TxGraph α} (sf : SpanningForest G) : Prop :=
  ∀ p c, sf.active p c → SetFeerateLE G (sf.topComp p c) (sf.botComp p c)
```

### Output linearization

`chunkingToLinearization G ck` builds a linearization recursively: at each step, collect the highest-feerate chunks into a set `cStar G ck` (the union of all chunks achieving the globally maximum feerate among all chunks of `ck`), prepend a topological ordering of those transactions, then recurse on the remaining transactions `G.txs \ cStar G ck`. The formal definition looks roughly like this:

```lean
noncomputable def chunkingToLinearization {G : TxGraph α} (ck : Chunking G) : List α :=
  if G.txs.Nonempty then
    (any linearization of G.restrict (cStar G ck))
    ++ chunkingToLinearization (...)
  else []
```

The recursion terminates because `|G.txs \ cStar G ck| < |G.txs|` when `G.txs` is non-empty.

## Building the project

### Prerequisites

- [Lean 4](https://lean-lang.org/lean4/doc/setup.html) (toolchain version in `lean-toolchain`)
- [Lake](https://github.com/leanprover/lean4/tree/master/src/lake) (ships with Lean)

### Building

```bash
lake update
lake exe cache get
lake build
```

The first build downloads Mathlib and its dependencies, which can be large. Subsequent builds are incremental.

## Credits

The formalization is based on:
- Pieter Wuille. Cluster mempool definitions & theory. https://delvingbitcoin.org/t/cluster-mempool-definitions-theory/202
- Pieter Wuille. Spanning-forest cluster linearization. https://delvingbitcoin.org/t/spanning-forest-cluster-linearization/1419/4.

The formal proof was developed with AI assistance: Claude extensively and ChatGPT only in `idxOf_filter_le_idxOf_filter`, `instIsPartialOrderReaches` and `linearizationExists`.
