import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Cluster Mempool: Basic Definitions

We formalize the core types for the spanning-forest cluster linearization
algorithm. Transactions form a directed acyclic graph (DAG): `dep p c` means
`p` is a **parent** of `c`, i.e. `c` depends on `p`.
-/

/-! ## Transactions -/

/-- A transaction carries a fee (in satoshis) and a size (in vbytes).
    Size is required to be strictly positive so that feerate is well-defined. -/
structure Tx where
  fee   : ℕ
  size  : ℕ
  hsize : 0 < size
  deriving Repr

/-! ## Feerate comparison

We avoid rational division by using cross-multiplication throughout:
`fee(t₁) / size(t₁) ≤ fee(t₂) / size(t₂)` iff
`fee(t₁) * size(t₂) ≤ fee(t₂) * size(t₁)`. -/

/-- `t₁` has feerate at most that of `t₂`. -/
def FeerateLE (t₁ t₂ : Tx) : Prop :=
  t₁.fee * t₂.size ≤ t₂.fee * t₁.size

/-- `t₁` has strictly lower feerate than `t₂`. -/
def FeerateLT (t₁ t₂ : Tx) : Prop :=
  t₁.fee * t₂.size < t₂.fee * t₁.size

/-! ## Transaction graph -/

/-- A transaction graph (cluster): a finite DAG whose vertices are
    transaction identifiers and whose edges encode dependencies.

    The type parameter `α` is the type of transaction identifiers.
    We require `DecidableEq α` so that `Finset` membership is decidable. -/
structure TxGraph (α : Type*) [DecidableEq α] where
  /-- The finite set of transactions in this cluster. -/
  txs     : Finset α
  /-- Fee and size data for each transaction identifier. -/
  data    : α → Tx
  /-- Dependency relation: `dep p c` means `p` is a parent of `c`. -/
  dep     : α → α → Prop
  /-- All dependency endpoints lie within the cluster. -/
  dep_mem : ∀ p c, dep p c → p ∈ txs ∧ c ∈ txs
  /-- The graph is acyclic: no transaction can reach itself. -/
  acyclic : ∀ t : α, ¬ Relation.TransGen dep t t

namespace TxGraph

variable {α : Type*} [DecidableEq α]

/-! ## Derived accessors -/

/-- Fee of a transaction. -/
def fee (G : TxGraph α) (t : α) : ℕ := (G.data t).fee

/-- Size of a transaction. -/
def size (G : TxGraph α) (t : α) : ℕ := (G.data t).size

/-- Every transaction has positive size. -/
theorem size_pos (G : TxGraph α) (t : α) : 0 < G.size t := (G.data t).hsize

/-! ## Aggregate feerate for sets

The feerate of a set `S` of transactions is `(∑ fee) / (∑ size)`.
For comparisons we again use cross-multiplication. -/

/-- Total fee of a set of transactions. -/
def totalFee (G : TxGraph α) (S : Finset α) : ℕ := ∑ t ∈ S, G.fee t

/-- Total size of a set of transactions. -/
def totalSize (G : TxGraph α) (S : Finset α) : ℕ := ∑ t ∈ S, G.size t

/-- `S` has aggregate feerate at most that of `T` (cross-multiplication form). -/
def SetFeerateLE (G : TxGraph α) (S T : Finset α) : Prop :=
  G.totalFee S * G.totalSize T ≤ G.totalFee T * G.totalSize S

/-! ## Topological validity -/

/-- A set `S` is **topologically valid** in `G` if it is closed under taking
    parents: whenever `c ∈ S` and `dep p c`, then `p ∈ S`. -/
def TopValid (G : TxGraph α) (S : Finset α) : Prop :=
  ∀ p c, G.dep p c → c ∈ S → p ∈ S

/-! ## Restricted subgraph -/

/-- Sub-graph of `G` induced by `S ⊆ G.txs`: same data and dependencies, restricted. -/
def restrict (G : TxGraph α) (S : Finset α) : TxGraph α where
  txs     := S
  data    := G.data
  dep p c := G.dep p c ∧ p ∈ S ∧ c ∈ S
  dep_mem := fun _ _ ⟨_, hp, hc⟩ => ⟨hp, hc⟩
  acyclic := fun t ht =>
    G.acyclic t (Relation.TransGen.mono (fun _ _ h => h.1) ht)

@[simp] lemma restrict_txs (G : TxGraph α) (S : Finset α) : (G.restrict S).txs = S := rfl

@[simp] lemma restrict_fee (G : TxGraph α) (S : Finset α) (t : α) :
    (G.restrict S).fee t = G.fee t := rfl

@[simp] lemma restrict_size (G : TxGraph α) (S : Finset α) (t : α) :
    (G.restrict S).size t = G.size t := rfl

end TxGraph
