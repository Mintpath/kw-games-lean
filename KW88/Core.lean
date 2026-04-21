/-
Copyright (c) 2026 Joe Gallagher / Mintpath LLC.
Released under MIT license as described in the file LICENSE.
Authors: Joe Gallagher
-/
import Mathlib

/-!
# KW88 Core

Core definitions and protocol constructions for the Karchmer-Wigderson development.

This module contains the reusable infrastructure for the formalization:

* boolean and monotone circuits,
* protocol trees and KW-validity notions,
* the rectangle API, and
* the circuit-to-protocol translations used by the main theorems.

The equivalence theorems themselves live in `KW88.KW`.
-/

set_option autoImplicit false

open scoped Classical

noncomputable section

/-- Bit vectors of length `n`, representing elements of `{0,1}ⁿ`. -/
abbrev BV (n : ℕ) := Fin n → Bool

namespace KW

-- ═══════════════════════════════════════════════════════════════════════════════
-- §1. Boolean Circuits
-- ═══════════════════════════════════════════════════════════════════════════════

/-! ### Boolean circuits in negation normal form

We model boolean circuits as trees (i.e., formulas) in *negation normal form*:
the only gates are AND and OR with fan-in 2, and negation appears only at the
inputs (as negative literals). Constants `⊤` and `⊥` are included for
completeness. This is without loss of generality by De Morgan's laws.

Since our inductive type is a tree (no sharing of sub-expressions), it
simultaneously represents *formulas* (fan-out 1 circuits). The minimum depth
over tree circuits equals the minimum depth over DAG circuits because any DAG
can be unfolded into a tree of the same depth. -/

/-- A boolean circuit over `n` variables in negation normal form.
    Leaves are positive literals, negative literals, or constants;
    internal nodes are AND or OR gates with fan-in 2. -/
inductive Circuit (n : ℕ) where
  /-- The constant `true` function. -/
  | constTrue : Circuit n
  /-- The constant `false` function. -/
  | constFalse : Circuit n
  /-- The positive literal `xᵢ`. -/
  | literal (i : Fin n) : Circuit n
  /-- The negative literal `¬xᵢ`. -/
  | negLiteral (i : Fin n) : Circuit n
  /-- AND gate: computes `left ∧ right`. -/
  | and (left right : Circuit n) : Circuit n
  /-- OR gate: computes `left ∨ right`. -/
  | or (left right : Circuit n) : Circuit n
  deriving Inhabited

variable {n : ℕ}

/-- Evaluate a circuit on an input `x ∈ {0,1}ⁿ`. -/
@[simp]
def Circuit.eval : Circuit n → BV n → Bool
  | .constTrue, _ => true
  | .constFalse, _ => false
  | .literal i, x => x i
  | .negLiteral i, x => !(x i)
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- The depth of a circuit: the length of the longest root-to-leaf path,
    counting only AND/OR gates. Leaves (literals and constants) have depth 0. -/
@[simp]
def Circuit.depth : Circuit n → ℕ
  | .constTrue | .constFalse | .literal _ | .negLiteral _ => 0
  | .and l r | .or l r => 1 + max l.depth r.depth

/-- The number of leaves (literal and constant occurrences) in a circuit.
    Since `Circuit` is a tree type, this equals the *formula size* when
    the circuit is viewed as a formula. -/
@[simp]
def Circuit.numLeaves : Circuit n → ℕ
  | .constTrue | .constFalse | .literal _ | .negLiteral _ => 1
  | .and l r | .or l r => l.numLeaves + r.numLeaves

/-- A circuit `c` *computes* a boolean function `f` if they agree on all inputs. -/
def Circuit.computes (c : Circuit n) (f : BV n → Bool) : Prop :=
  ∀ x : BV n, c.eval x = f x

/-
Every boolean function on `{0,1}ⁿ` can be computed by some circuit in
    negation normal form. (One may construct a DNF or decision-tree circuit.)
-/
theorem Circuit.exists_computes (f : BV n → Bool) :
    ∃ c : Circuit n, c.computes f := by
  have h_finite : ∃ s : Finset (Fin n → Bool), ∀ x : Fin n → Bool, x ∈ s ↔ f x = true := by
    exact ⟨Finset.univ.filter fun x => f x = true, fun x => by simp +decide⟩
  obtain ⟨s, hs⟩ := h_finite
  have h_conj : ∀ x ∈ s, ∃ c : KW.Circuit n, c.computes (fun y => y = x) := by
    intro x hx
    have h_conj : ∃ c : KW.Circuit n, c.computes (fun y => y = x) := by
      have h_conj_step : ∀ i : Fin n, ∃ c_i : KW.Circuit n, c_i.computes (fun y => y i = x i) := by
        intro i
        by_cases hi : x i
        · exact ⟨KW.Circuit.literal i, fun y => by aesop⟩
        · exact ⟨KW.Circuit.negLiteral i, fun y => by aesop⟩
      have h_conj_combined :
          ∀ s : Finset (Fin n), ∃ c : KW.Circuit n, c.computes (fun y => ∀ i ∈ s, y i = x i) := by
        intro s
        induction' s using Finset.induction with i s hi ih
        · exact ⟨KW.Circuit.constTrue, fun y => by simp +decide⟩
        · obtain ⟨c, hc⟩ := ih
          obtain ⟨c', hc'⟩ := h_conj_step i
          use KW.Circuit.and c c'
          simp_all +decide [KW.Circuit.computes]
          exact fun _ => Bool.and_comm _ _
      simpa [funext_iff] using h_conj_combined Finset.univ
    exact h_conj
  have h_or :
      ∀ s : Finset (Fin n → Bool),
        (∀ x ∈ s, ∃ c : KW.Circuit n, c.computes (fun y => y = x)) →
          ∃ c : KW.Circuit n, c.computes (fun y => y ∈ s) := by
    intro s hs
    induction' s using Finset.induction with x s ih
    · exact ⟨KW.Circuit.constFalse, by simp +decide [KW.Circuit.computes]⟩
    · rename_i h
      obtain ⟨c₁, hc₁⟩ := h fun y hy => hs y (Finset.mem_insert_of_mem hy)
      obtain ⟨c₂, hc₂⟩ := hs x (Finset.mem_insert_self x s)
      use KW.Circuit.or c₁ c₂
      intro y
      by_cases hy : y = x <;> simp_all +decide [KW.Circuit.computes]
  specialize h_or s h_conj
  aesop

/-- The *circuit depth* of a boolean function `f`: the minimum depth over
    all circuits computing `f`.
    Uses `sInf` on `ℕ` (which returns 0 for the empty set by convention,
    but `Circuit.exists_computes` ensures the set is always nonempty). -/
noncomputable def circuitDepth (f : BV n → Bool) : ℕ :=
  sInf {d : ℕ | ∃ c : Circuit n, c.computes f ∧ c.depth = d}

/-- The *formula size* of `f`: the minimum number of leaves over all tree
    circuits computing `f`. Since `Circuit` is a tree type, this captures
    the standard notion of formula size `L(f)`. -/
noncomputable def formulaSize (f : BV n → Bool) : ℕ :=
  sInf {s : ℕ | ∃ c : Circuit n, c.computes f ∧ c.numLeaves = s}

/-
Any circuit computing `f` witnesses an upper bound on `circuitDepth f`.
-/
theorem circuitDepth_le_of_computes {f : BV n → Bool} {c : Circuit n}
    (hc : c.computes f) : circuitDepth f ≤ c.depth := by
  exact Nat.sInf_le ⟨c, hc, rfl⟩

/-
Any circuit computing `f` witnesses an upper bound on `formulaSize f`.
-/
theorem formulaSize_le_of_computes {f : BV n → Bool} {c : Circuit n}
    (hc : c.computes f) : formulaSize f ≤ c.numLeaves := by
  exact Nat.sInf_le ⟨c, hc, rfl⟩

-- ═══════════════════════════════════════════════════════════════════════════════
-- §2. Monotone Circuits
-- ═══════════════════════════════════════════════════════════════════════════════

/-! ### Monotone boolean circuits

Monotone circuits use only AND and OR gates (no negation at all).
They can compute only monotone boolean functions. -/

/-- A *monotone* boolean circuit over `n` variables: AND and OR gates only,
    no negation. Leaves are positive variables or constants. -/
inductive MonoCircuit (n : ℕ) where
  /-- The constant `true` function. -/
  | constTrue : MonoCircuit n
  /-- The constant `false` function. -/
  | constFalse : MonoCircuit n
  /-- The variable `xᵢ`. -/
  | var (i : Fin n) : MonoCircuit n
  /-- AND gate. -/
  | and (left right : MonoCircuit n) : MonoCircuit n
  /-- OR gate. -/
  | or (left right : MonoCircuit n) : MonoCircuit n
  deriving Inhabited

/-- Evaluate a monotone circuit on input `x`. -/
@[simp]
def MonoCircuit.eval : MonoCircuit n → BV n → Bool
  | .constTrue, _ => true
  | .constFalse, _ => false
  | .var i, x => x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Depth of a monotone circuit. -/
@[simp]
def MonoCircuit.depth : MonoCircuit n → ℕ
  | .constTrue | .constFalse | .var _ => 0
  | .and l r | .or l r => 1 + max l.depth r.depth

/-- Number of leaves in a monotone circuit. -/
@[simp]
def MonoCircuit.numLeaves : MonoCircuit n → ℕ
  | .constTrue | .constFalse | .var _ => 1
  | .and l r | .or l r => l.numLeaves + r.numLeaves

/-- A monotone circuit computes a boolean function. -/
def MonoCircuit.computes (c : MonoCircuit n) (f : BV n → Bool) : Prop :=
  ∀ x : BV n, c.eval x = f x

/-- A boolean function is *monotone* if it preserves the pointwise order on
    bit vectors, where `false < true`. This uses `Monotone` from Mathlib
    with the `Pi` partial order on `Fin n → Bool`. -/
def IsMonotone (f : BV n → Bool) : Prop := Monotone f

/-
Every monotone circuit computes a monotone function.
-/
theorem MonoCircuit.eval_monotone (c : MonoCircuit n) :
    IsMonotone (c.eval : BV n → Bool) := by
  induction' c with c ih
  · exact fun _ _ _ => by simp +decide
  · exact fun _ _ _ => le_rfl
  · exact fun x y hxy => hxy c
  · intro x y hxy
    rename_i h₁ h₂
    apply_rules [Bool.and_eq_true_iff.mpr]
    exact funext fun _ => by
      have := h₁ hxy
      have := h₂ hxy
      aesop
  · unfold IsMonotone at *
    intro x y h
    simp +decide [*, Bool.or]
    rename_i a b ha hb
    cases h' : a.eval x <;> cases h'' : a.eval y <;> simp_all +decide [Monotone]
    exact absurd (ha ‹_›) (by simp +decide [h', h''])

/-- The *monotone circuit depth* of `f`: minimum depth over monotone circuits
    computing `f`. Only meaningful for monotone functions; equals 0 (= `sInf ∅`)
    if no monotone circuit computes `f`. -/
noncomputable def monoCircuitDepth (f : BV n → Bool) : ℕ :=
  sInf {d : ℕ | ∃ c : MonoCircuit n, c.computes f ∧ c.depth = d}

/-! ### Minterms and maxterms -/

/-- The set of *minterms* of `f`: the minimal elements of `f⁻¹(true)` under the
    componentwise partial order on `{0,1}ⁿ`.
    A minterm is a "smallest" input that makes `f` output `true`. -/
def minterms (f : BV n → Bool) : Set (BV n) :=
  {x : BV n | Minimal (· ∈ {z | f z = true}) x}

/-- The set of *maxterms* of `f`: the maximal elements of `f⁻¹(false)` under
    the componentwise partial order on `{0,1}ⁿ`.
    A maxterm is a "largest" input that makes `f` output `false`. -/
def maxterms (f : BV n → Bool) : Set (BV n) :=
  {x : BV n | Maximal (· ∈ {z | f z = false}) x}

/-- Minterms belong to `f⁻¹(true)`. -/
theorem minterms_subset_preimage1 (f : BV n → Bool) :
    minterms f ⊆ {x | f x = true} := by
  intro x hx
  exact hx.1

/-- Maxterms belong to `f⁻¹(false)`. -/
theorem maxterms_subset_preimage0 (f : BV n → Bool) :
    maxterms f ⊆ {x | f x = false} := by
  intro x hx
  exact hx.1

-- ═══════════════════════════════════════════════════════════════════════════════
-- §3. Protocol Trees
-- ═══════════════════════════════════════════════════════════════════════════════

/-! ### Protocol trees for two-party communication

A protocol tree models a *deterministic two-party communication protocol*.
At each internal node, one player evaluates a boolean function of their own
input and sends the resulting bit. Based on the bit, both players proceed to
the corresponding child node. At a leaf, both players produce the output value.

- `α` is the type of Player I's input,
- `β` is the type of Player II's input,
- `γ` is the output type. -/

/-- A binary protocol tree for two-party communication.
    At a `queryI` node, Player I sends one bit (computed from their input).
    At a `queryII` node, Player II sends one bit.
    At a `leaf`, the protocol terminates with the given output. -/
inductive ProtocolTree (α : Type) (β : Type) (γ : Type) where
  /-- Leaf: the protocol terminates, outputting a value of type `γ`. -/
  | leaf (output : γ) : ProtocolTree α β γ
  /-- Player I evaluates `query` on their input and sends the result.
      If `false`, proceed to `onFalse`; if `true`, proceed to `onTrue`. -/
  | queryI (query : α → Bool) (onFalse onTrue : ProtocolTree α β γ) :
      ProtocolTree α β γ
  /-- Player II evaluates `query` on their input and sends the result.
      If `false`, proceed to `onFalse`; if `true`, proceed to `onTrue`. -/
  | queryII (query : β → Bool) (onFalse onTrue : ProtocolTree α β γ) :
      ProtocolTree α β γ

variable {α β γ : Type}

/-- Evaluate a protocol tree on inputs `(x, y)`, producing the output at
    the leaf that is reached. -/
@[simp]
def ProtocolTree.eval : ProtocolTree α β γ → α → β → γ
  | .leaf o, _, _ => o
  | .queryI q l r, x, y => if q x then r.eval x y else l.eval x y
  | .queryII q l r, x, y => if q y then r.eval x y else l.eval x y

/-- The depth (height) of a protocol tree. This equals the worst-case number
    of bits communicated during the protocol. -/
@[simp]
def ProtocolTree.depth : ProtocolTree α β γ → ℕ
  | .leaf _ => 0
  | .queryI _ l r | .queryII _ l r => 1 + max l.depth r.depth

/-- The number of leaves in a protocol tree. -/
@[simp]
def ProtocolTree.numLeaves : ProtocolTree α β γ → ℕ
  | .leaf _ => 1
  | .queryI _ l r | .queryII _ l r => l.numLeaves + r.numLeaves

/-- The *path* taken through a protocol tree by inputs `(x, y)`, recorded
    as a list of booleans (the bits communicated). Used to state the
    rectangle property. -/
@[simp]
def ProtocolTree.path : ProtocolTree α β γ → α → β → List Bool
  | .leaf _, _, _ => []
  | .queryI q l r, x, y =>
      q x :: (if q x then r.path x y else l.path x y)
  | .queryII q l r, x, y =>
      q y :: (if q y then r.path x y else l.path x y)

-- ═══════════════════════════════════════════════════════════════════════════════
-- §4. The Karchmer–Wigderson Communication Game
-- ═══════════════════════════════════════════════════════════════════════════════

/-! ### The KW communication game

Given disjoint sets `B₁, B₀ ⊆ {0,1}ⁿ` (typically `B₁ ⊆ f⁻¹(1)` and
`B₀ ⊆ f⁻¹(0)` for a boolean function `f`), the **KW game** is:

- Player I receives `x ∈ B₁`,
- Player II receives `y ∈ B₀`,
- Goal: find a coordinate `i ∈ {1,…,n}` where `xᵢ ≠ yᵢ`.

Since `B₁ ∩ B₀ = ∅`, such a coordinate must exist. -/

/-- The preimage of `true` under `f`: the set of 1-inputs. -/
def preimage1 (f : BV n → Bool) : Set (BV n) := {x | f x = true}

/-- The preimage of `false` under `f`: the set of 0-inputs. -/
def preimage0 (f : BV n → Bool) : Set (BV n) := {x | f x = false}

/-- The set of coordinates where two bit vectors differ.
    This is the set of valid outputs in the KW game for the pair `(x, y)`. -/
def diffCoords (x y : BV n) : Set (Fin n) := {i | x i ≠ y i}

/-- A protocol tree is *valid* for the KW game on `(B₁, B₀)` if for every
    `x ∈ B₁` and `y ∈ B₀`, the output coordinate `i` satisfies `xᵢ ≠ yᵢ`. -/
def ProtocolTree.kwValid (t : ProtocolTree (BV n) (BV n) (Fin n))
    (B1 B0 : Set (BV n)) : Prop :=
  ∀ x ∈ B1, ∀ y ∈ B0, x (t.eval x y) ≠ y (t.eval x y)

/-- The *communication complexity* of the KW game on `(B₁, B₀)`:
    the minimum depth over all valid protocol trees.
    Returns 0 if no valid protocol exists (by `sInf ∅ = 0` on `ℕ`). -/
noncomputable def commComplexity (B1 B0 : Set (BV n)) : ℕ :=
  sInf {d : ℕ | ∃ t : ProtocolTree (BV n) (BV n) (Fin n),
    t.kwValid B1 B0 ∧ t.depth = d}

/-- The *protocol partition number* of the KW game on `(B₁, B₀)`:
    the minimum number of leaves over all valid protocol trees.

    This counts the number of *monochromatic rectangles* needed to partition
    the communication matrix `B₁ × B₀`.

    For formulas, interpreting a formula of size `L(f)` as a protocol tree
    (via `Circuit.toProtocol`) produces exactly `L(f)` leaves, giving
    `protPartNum ≤ L(f)`. -/
noncomputable def protPartNum (B1 B0 : Set (BV n)) : ℕ :=
  sInf {s : ℕ | ∃ t : ProtocolTree (BV n) (BV n) (Fin n),
    t.kwValid B1 B0 ∧ t.numLeaves = s}

/-- The *monotone* KW game has a stronger validity condition: the output
    coordinate `i` must satisfy `xᵢ = true` AND `yᵢ = false` (not just `xᵢ ≠ yᵢ`).
    This is the key difference from the general KW game and is essential for
    Theorem 2.2 (monotone version). -/
def ProtocolTree.kwValidMono (t : ProtocolTree (BV n) (BV n) (Fin n))
    (B1 B0 : Set (BV n)) : Prop :=
  ∀ x ∈ B1, ∀ y ∈ B0, x (t.eval x y) = true ∧ y (t.eval x y) = false

/-- The *monotone communication complexity* of the KW game on `(B₁, B₀)`:
    the minimum depth over all protocol trees satisfying the monotone
    validity condition `xᵢ = 1 ∧ yᵢ = 0`. -/
noncomputable def commComplexityMono (B1 B0 : Set (BV n)) : ℕ :=
  sInf {d : ℕ | ∃ t : ProtocolTree (BV n) (BV n) (Fin n),
    t.kwValidMono B1 B0 ∧ t.depth = d}

/-- Monotone validity implies general validity. -/
theorem ProtocolTree.kwValid_of_kwValidMono {t : ProtocolTree (BV n) (BV n) (Fin n)}
    {B1 B0 : Set (BV n)} (h : t.kwValidMono B1 B0) : t.kwValid B1 B0 := by
  intro x hx y hy
  obtain ⟨h1, h2⟩ := h x hx y hy
  simp [h1, h2]

/-- Weakening: a protocol valid for `(B₁', B₀')` is also valid for any
    `(B₁, B₀)` with `B₁ ⊆ B₁'` and `B₀ ⊆ B₀'`. -/
theorem ProtocolTree.kwValid_mono {t : ProtocolTree (BV n) (BV n) (Fin n)}
    {B1 B1' B0 B0' : Set (BV n)}
    (h1 : B1 ⊆ B1') (h0 : B0 ⊆ B0')
    (hvalid : t.kwValid B1' B0') : t.kwValid B1 B0 := by
  intro x hx y hy
  exact hvalid x (h1 hx) y (h0 hy)

/-- Weakening for monotone validity. -/
theorem ProtocolTree.kwValidMono_mono {t : ProtocolTree (BV n) (BV n) (Fin n)}
    {B1 B1' B0 B0' : Set (BV n)}
    (h1 : B1 ⊆ B1') (h0 : B0 ⊆ B0')
    (hvalid : t.kwValidMono B1' B0') : t.kwValidMono B1 B0 := by
  intro x hx y hy
  exact hvalid x (h1 hx) y (h0 hy)

/-
Communication complexity is anti-monotone in both arguments:
    restricting the input sets can only make the game easier.
    Requires that a valid protocol exists for the larger game `(B₁', B₀')`,
    which holds whenever `B₁' ∩ B₀' = ∅` and `n ≥ 1`.
-/
theorem commComplexity_anti {B1 B1' B0 B0' : Set (BV n)}
    (h1 : B1 ⊆ B1') (h0 : B0 ⊆ B0')
    (hexists : ∃ t : ProtocolTree (BV n) (BV n) (Fin n), t.kwValid B1' B0') :
    commComplexity B1 B0 ≤ commComplexity B1' B0' := by
  refine' le_csInf _ _
  · exact ⟨_, ⟨hexists.choose, hexists.choose_spec, rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact Nat.sInf_le ⟨t, ProtocolTree.kwValid_mono h1 h0 ht, rfl⟩

-- ═══════════════════════════════════════════════════════════════════════════════
-- §5. The Rectangle Property
-- ═══════════════════════════════════════════════════════════════════════════════

/-! ### The rectangle property of protocol trees

A fundamental structural property: at each `queryI` node, the branch taken
depends only on Player I's input `x`; at each `queryII` node, it depends only
on Player II's input `y`. Consequently, the set of input pairs `(x, y)`
reaching any given leaf forms a *combinatorial rectangle* `A × B`.

We state this as: if `(x₁, y₁)` and `(x₂, y₂)` follow the same path through
the protocol tree (i.e., they reach the same leaf), then so do `(x₁, y₂)` and
`(x₂, y₁)`. -/

/-
**Rectangle property of protocol trees.**
    If `(x₁, y₁)` and `(x₂, y₂)` follow the same path (reach the same leaf),
    then `(x₁, y₂)` also follows that path, and `(x₂, y₁)` also follows that
    path.

    This is because at `queryI` nodes the branch depends only on `x` and at
    `queryII` nodes it depends only on `y`.
-/
theorem ProtocolTree.rectangle (t : ProtocolTree α β γ)
    (x₁ x₂ : α) (y₁ y₂ : β)
    (h : t.path x₁ y₁ = t.path x₂ y₂) :
    t.path x₁ y₂ = t.path x₁ y₁ ∧ t.path x₂ y₁ = t.path x₂ y₂ := by
  induction' t with _ _ _ _ ih1 ih2
  · aesop
  · by_cases h₁ : ‹α → Bool› x₁ <;> by_cases h₂ : ‹α → Bool› x₂ <;>
      simp_all +decide [ProtocolTree.path]
  · cases h' : ‹β → Bool› y₁ <;> cases h'' : ‹β → Bool› y₂ <;>
      simp_all +decide [List.cons.injEq]

/-
If two input pairs follow the same path through a protocol tree,
    they produce the same output.
-/
theorem ProtocolTree.eval_eq_of_path_eq (t : ProtocolTree α β γ)
    (x₁ x₂ : α) (y₁ y₂ : β)
    (h : t.path x₁ y₁ = t.path x₂ y₂) :
    t.eval x₁ y₁ = t.eval x₂ y₂ := by
  induction t <;> simp_all +decide [List.cons.injEq]
  · grind
  · grind

/-- **Rectangle corollary for evaluation.**
    If `(x₁, y₁)` and `(x₂, y₂)` reach the same leaf, then `(x₁, y₂)` and
    `(x₂, y₁)` reach the same leaf and produce the same output. -/
theorem ProtocolTree.rectangle_eval (t : ProtocolTree α β γ)
    (x₁ x₂ : α) (y₁ y₂ : β)
    (h : t.path x₁ y₁ = t.path x₂ y₂) :
    t.eval x₁ y₂ = t.eval x₁ y₁ ∧ t.eval x₂ y₁ = t.eval x₂ y₂ := by
  obtain ⟨h1, h2⟩ := t.rectangle x₁ x₂ y₁ y₂ h
  exact ⟨t.eval_eq_of_path_eq x₁ x₁ y₂ y₁ h1, t.eval_eq_of_path_eq x₂ x₂ y₁ y₂ h2⟩

/-- The leaves of a valid KW protocol tree partition the communication matrix
    `B₁ × B₀` into monochromatic rectangles: within each rectangle (set of
    inputs reaching the same leaf), the output coordinate `i` is fixed, and
    `xᵢ ≠ yᵢ` holds for all pairs in the rectangle. -/
theorem ProtocolTree.monochromatic_rectangles
    {f : BV n → Bool}
    (t : ProtocolTree (BV n) (BV n) (Fin n))
    (B1 B0 : Set (BV n))
    (hvalid : t.kwValid B1 B0)
    (x₁ x₂ : BV n) (y₁ y₂ : BV n)
    (hx₁ : x₁ ∈ B1) (hx₂ : x₂ ∈ B1)
    (hy₁ : y₁ ∈ B0) (hy₂ : y₂ ∈ B0)
    (hpath : t.path x₁ y₁ = t.path x₂ y₂) :
    t.eval x₁ y₁ = t.eval x₂ y₂ ∧
    t.eval x₁ y₂ = t.eval x₁ y₁ ∧
    t.eval x₂ y₁ = t.eval x₂ y₂ := by
  let _ := f
  let _ := hvalid
  let _ := hx₁
  let _ := hx₂
  let _ := hy₁
  let _ := hy₂
  exact ⟨t.eval_eq_of_path_eq x₁ x₂ y₁ y₂ hpath, t.rectangle_eval x₁ x₂ y₁ y₂ hpath⟩

-- ═══════════════════════════════════════════════════════════════════════════════
-- §6. Circuit ↔ Protocol Conversions
-- ═══════════════════════════════════════════════════════════════════════════════

/-! ### Converting circuits to protocol trees

Given a circuit `c` computing `f`, we construct a valid KW protocol tree of
the same depth and same number of leaves. The construction (from the proof of
Lemma 2.1) is:

- **Literal `xᵢ`**: output `i` immediately (depth 0).
- **Negative literal `¬xᵢ`**: output `i` immediately (depth 0).
- **AND `l ∧ r`**: Player II (who holds `y ∈ f⁻¹(0)`, so `(l ∧ r)(y) = 0`)
  sends whether `l(y)` is false. If `l(y) = false`, recurse on `l`; otherwise
  `r(y) = false`, recurse on `r`.
- **OR `l ∨ r`**: Player I (who holds `x ∈ f⁻¹(1)`, so `(l ∨ r)(x) = 1`)
  sends whether `l(x)` is true. If `l(x) = true`, recurse on `l`; otherwise
  `r(x) = true`, recurse on `r`. -/

/-- Convert a circuit to a protocol tree for the KW game.
    Requires `n ≥ 1` to ensure `Fin n` is nonempty (needed for constant
    circuits which must produce some output coordinate). -/
def Circuit.toProtocol (c : Circuit n) (hn : 0 < n) :
    ProtocolTree (BV n) (BV n) (Fin n) :=
  match c with
  | .constTrue => .leaf ⟨0, hn⟩
  | .constFalse => .leaf ⟨0, hn⟩
  | .literal i => .leaf i
  | .negLiteral i => .leaf i
  | .and l r =>
      .queryII (fun y => l.eval y) (l.toProtocol hn) (r.toProtocol hn)
  | .or l r =>
      .queryI (fun x => l.eval x) (r.toProtocol hn) (l.toProtocol hn)

/-- The protocol tree derived from a circuit has the same depth. -/
@[simp]
theorem Circuit.toProtocol_depth (c : Circuit n) (hn : 0 < n) :
    (c.toProtocol hn).depth = c.depth := by
  induction c with
  | constTrue | constFalse | literal _ | negLiteral _ =>
    simp [toProtocol, ProtocolTree.depth, depth]
  | and l r ihl ihr =>
    simp [toProtocol, ProtocolTree.depth, depth, ihl, ihr]
  | or l r ihl ihr =>
    simp [toProtocol, ProtocolTree.depth, depth, ihl, ihr, max_comm]

/-- The protocol tree derived from a circuit has the same number of leaves. -/
@[simp]
theorem Circuit.toProtocol_numLeaves (c : Circuit n) (hn : 0 < n) :
    (c.toProtocol hn).numLeaves = c.numLeaves := by
  induction c with
  | constTrue | constFalse | literal _ | negLiteral _ =>
    simp [toProtocol, ProtocolTree.numLeaves, numLeaves]
  | and l r ihl ihr =>
    simp [toProtocol, ProtocolTree.numLeaves, numLeaves, ihl, ihr]
  | or l r ihl ihr =>
    simp [toProtocol, ProtocolTree.numLeaves, numLeaves, ihl, ihr, add_comm]

/-
The protocol tree derived from a circuit computing `f` is valid for the
    KW game on any `(B₁, B₀)` with `B₁ ⊆ f⁻¹(1)` and `B₀ ⊆ f⁻¹(0)`.

    **Proof sketch (Lemma 2.1, inductive step):**
    For `c = AND l r`: `x ∈ B₁` implies `l(x) = 1 ∧ r(x) = 1`.
    `y ∈ B₀` implies `l(y) = 0 ∨ r(y) = 0`. Player II sends which subfunction
    is 0. In both branches, we recurse on a subfunction where one player's value
    is known, and the inductive hypothesis applies.

    For `c = OR l r`: symmetric, with Player I sending which subfunction is 1.
-/
  theorem Circuit.toProtocol_kwValid (c : Circuit n) (hn : 0 < n)
    (f : BV n → Bool) (B1 B0 : Set (BV n))
    (hc : c.computes f) (hB1 : B1 ⊆ preimage1 f) (hB0 : B0 ⊆ preimage0 f) :
    (c.toProtocol hn).kwValid B1 B0 := by
  induction' c with l r hl hr generalizing f B1 B0;
  all_goals (unfold preimage1 preimage0 at *; simp_all +decide [Set.subset_def]);
  all_goals (unfold ProtocolTree.kwValid; simp_all +decide [Circuit.computes])
  · have h_eval : ∀ x y : BV n, (Circuit.literal l).toProtocol hn = .leaf l := by
      aesop
    aesop
  · erw [show (negLiteral r |> Circuit.toProtocol) hn = .leaf r from rfl]
    aesop
  · intro x hx y hy
    specialize hB1 x hx
    specialize hB0 y hy
    simp_all +decide [← hc]
    rcases em (hl.eval y = true) with (h | h) <;> simp_all +decide
    · rename_i ih₁ ih₂
      specialize ih₂ (fun z => hr.eval z) {x} {y}
      simp_all +decide [ProtocolTree.kwValid]
      convert ih₂ using 1
      rw [show (hl.and hr).toProtocol hn =
          ProtocolTree.queryII (fun y => hl.eval y) (hl.toProtocol hn) (hr.toProtocol hn) from rfl]
      simp +decide [h]
    · rename_i ih₁ ih₂
      specialize ih₁ (fun x => hl.eval x) {x | hl.eval x = true} {y | hl.eval y = false}
      simp_all +decide
      rw [show (hl.and hr).toProtocol hn =
          .queryII (fun y => hl.eval y) (hl.toProtocol hn) (hr.toProtocol hn) from rfl]
      aesop
  · rename_i l r hl hr
    intros x hx y hy
    by_cases hlx : l.eval x = true
    · have hlx_false : l.eval y = false := by
        grind +ring
      generalize_proofs at *
      specialize hl (fun x => l.eval x) {x | l.eval x = true} {y | l.eval y = false}
        (by exact fun _ => rfl) (by aesop) (by aesop) x (by exact hlx) y (by exact hlx_false)
      rw [show (l.or r).toProtocol hn =
          .queryI (fun x => l.eval x) (r.toProtocol hn) (l.toProtocol hn) from rfl]
      aesop
    · specialize hr r.eval {x | r.eval x = true} {y | r.eval y = false}
      simp_all +decide
      specialize hr x (by specialize hc x; aesop) y (by grind +ring)
      convert hr using 1
      rw [show (l.or r).toProtocol hn =
          .queryI (fun x => l.eval x) (r.toProtocol hn) (l.toProtocol hn) from rfl]
      simp +decide [hlx]

/-! ### Converting monotone circuits to protocol trees -/

/-- Convert a monotone circuit to a protocol tree for the KW game.
    The construction is identical to `Circuit.toProtocol`:
    AND → Player II speaks, OR → Player I speaks. -/
def MonoCircuit.toProtocol (c : MonoCircuit n) (hn : 0 < n) :
    ProtocolTree (BV n) (BV n) (Fin n) :=
  match c with
  | .constTrue => .leaf ⟨0, hn⟩
  | .constFalse => .leaf ⟨0, hn⟩
  | .var i => .leaf i
  | .and l r =>
      .queryII (fun y => l.eval y) (l.toProtocol hn) (r.toProtocol hn)
  | .or l r =>
      .queryI (fun x => l.eval x) (r.toProtocol hn) (l.toProtocol hn)

/-- Depth is preserved by the monotone circuit → protocol conversion. -/
@[simp]
theorem MonoCircuit.toProtocol_depth (c : MonoCircuit n) (hn : 0 < n) :
    (c.toProtocol hn).depth = c.depth := by
  induction c with
  | constTrue | constFalse | var _ =>
    simp [toProtocol, ProtocolTree.depth, depth]
  | and l r ihl ihr =>
    simp [toProtocol, ProtocolTree.depth, depth, ihl, ihr]
  | or l r ihl ihr =>
    simp [toProtocol, ProtocolTree.depth, depth, ihl, ihr, max_comm]

/-- Leaf count is preserved by the monotone circuit → protocol conversion. -/
@[simp]
theorem MonoCircuit.toProtocol_numLeaves (c : MonoCircuit n) (hn : 0 < n) :
    (c.toProtocol hn).numLeaves = c.numLeaves := by
  induction c with
  | constTrue | constFalse | var _ =>
    simp [toProtocol, ProtocolTree.numLeaves, numLeaves]
  | and l r ihl ihr =>
    simp [toProtocol, ProtocolTree.numLeaves, numLeaves, ihl, ihr]
  | or l r ihl ihr =>
    simp [toProtocol, ProtocolTree.numLeaves, numLeaves, ihl, ihr, add_comm]

/-
The protocol tree from a monotone circuit satisfies the **monotone** KW
    validity: the output `i` satisfies `xᵢ = true ∧ yᵢ = false`. This is
    stronger than `kwValid` and follows because monotone circuits only use
    positive variables, so the distinguishing coordinate always has `xᵢ = 1`
    and `yᵢ = 0`.
-/
theorem MonoCircuit.toProtocol_kwValidMono_eval (c : MonoCircuit n) (hn : 0 < n) :
    (c.toProtocol hn).kwValidMono (preimage1 c.eval) (preimage0 c.eval) := by
  induction c with
  | constTrue =>
      intro x hx y hy
      simp [preimage0, MonoCircuit.eval] at hy
  | constFalse =>
      intro x hx y hy
      simp [preimage1, MonoCircuit.eval] at hx
  | var i =>
      intro x hx y hy
      simpa [MonoCircuit.toProtocol, ProtocolTree.eval, preimage1, preimage0, MonoCircuit.eval] using
        And.intro hx hy
  | and l r ihl ihr =>
      intro x hx y hy
      have hx_true : l.eval x = true ∧ r.eval x = true := by
        cases hxl : l.eval x <;> cases hxr : r.eval x <;>
          simp [preimage1, MonoCircuit.eval, hxl, hxr] at hx ⊢
      have hlx : l.eval x = true := hx_true.1
      have hrx : r.eval x = true := hx_true.2
      cases hyl : l.eval y with
      | false =>
          simpa [MonoCircuit.toProtocol, ProtocolTree.eval, hyl] using
            ihl x (by simpa [preimage1] using hlx) y (by simpa [preimage0] using hyl)
      | true =>
          have hry : r.eval y = false := by
            cases hry : r.eval y <;> simp [preimage0, MonoCircuit.eval, hyl, hry] at hy ⊢
          simpa [MonoCircuit.toProtocol, ProtocolTree.eval, hyl] using
            ihr x (by simpa [preimage1] using hrx) y (by simpa [preimage0] using hry)
  | or l r ihl ihr =>
      intro x hx y hy
      have hy_false : l.eval y = false ∧ r.eval y = false := by
        cases hyl : l.eval y <;> cases hry : r.eval y <;>
          simp [preimage0, MonoCircuit.eval, hyl, hry] at hy ⊢
      have hly : l.eval y = false := hy_false.1
      have hry : r.eval y = false := hy_false.2
      cases hlx : l.eval x with
      | true =>
          simpa [MonoCircuit.toProtocol, ProtocolTree.eval, hlx] using
            ihl x (by simpa [preimage1] using hlx) y (by simpa [preimage0] using hly)
      | false =>
          have hrx : r.eval x = true := by
            cases hxr : r.eval x <;> simp [preimage1, MonoCircuit.eval, hlx, hxr] at hx ⊢
          simpa [MonoCircuit.toProtocol, ProtocolTree.eval, hlx] using
            ihr x (by simpa [preimage1] using hrx) y (by simpa [preimage0] using hry)

theorem MonoCircuit.toProtocol_kwValidMono (c : MonoCircuit n) (hn : 0 < n)
    (f : BV n → Bool) (B1 B0 : Set (BV n))
    (hc : c.computes f) (hB1 : B1 ⊆ preimage1 f) (hB0 : B0 ⊆ preimage0 f) :
    (c.toProtocol hn).kwValidMono B1 B0 := by
  refine ProtocolTree.kwValidMono_mono ?_ ?_ (MonoCircuit.toProtocol_kwValidMono_eval c hn)
  · intro x hx
    change c.eval x = true
    exact (hc x).trans (hB1 hx)
  · intro y hy
    change c.eval y = false
    exact (hc y).trans (hB0 hy)

/-- The protocol tree from a monotone circuit computing `f` is valid for
    any `(B₁, B₀)` with `B₁ ⊆ f⁻¹(1)`, `B₀ ⊆ f⁻¹(0)`.
    In particular, it is valid for `(minterms f, maxterms f)`. -/
theorem MonoCircuit.toProtocol_kwValid (c : MonoCircuit n) (hn : 0 < n)
    (f : BV n → Bool) (B1 B0 : Set (BV n))
    (hc : c.computes f) (hB1 : B1 ⊆ preimage1 f) (hB0 : B0 ⊆ preimage0 f) :
    (c.toProtocol hn).kwValid B1 B0 := by
  exact ProtocolTree.kwValid_of_kwValidMono <|
    MonoCircuit.toProtocol_kwValidMono c hn f B1 B0 hc hB1 hB0

end KW
