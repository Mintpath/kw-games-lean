/-
Copyright (c) 2026 Joe Gallagher / Mintpath LLC.
Released under MIT license as described in the file LICENSE.
Authors: Joe Gallagher
-/
import KW88.Core

/-!
# Communication Complexity and Circuit Depth

Main equivalence theorems for the Karchmer-Wigderson communication game.

This module proves the theorem-level statements on top of the core API from
`KW88.Core`:

* `KW.commComplexity_le_circuitDepth`
* `KW.circuitDepth_le_commComplexity`
* `KW.circuitDepth_eq_commComplexity`
* `KW.commComplexityMono_le_monoCircuitDepth`
* `KW.monoCircuitDepth_le_commComplexityMono`
* `KW.monoCircuitDepth_eq_commComplexityMono`
* `KW.protPartNum_le_formulaSize`

The paper-number names are kept as aliases for cross-reference with the
original 1988 paper.
-/

set_option autoImplicit false

open scoped Classical

noncomputable section

namespace KW

variable {n : ℕ}

-- ═══════════════════════════════════════════════════════════════════════════════
-- §7. Main Theorems
-- ═══════════════════════════════════════════════════════════════════════════════

/-! ### Lemma 2.1: `C(B₁, B₀) ≤ d(f)`

For any boolean function `f` and any `B₁ ⊆ f⁻¹(1)`, `B₀ ⊆ f⁻¹(0)`,
the communication complexity of the KW game is at most the circuit depth.

**Proof:** Take any circuit `c` computing `f` with depth `d`. By
`Circuit.toProtocol`, we get a valid protocol tree of the same depth.
Taking the infimum over all such circuits gives the result. -/

theorem commComplexity_le_circuitDepth (f : BV n → Bool) (B1 B0 : Set (BV n))
    (hB1 : B1 ⊆ preimage1 f) (hB0 : B0 ⊆ preimage0 f)
    (hn : 0 < n) :
    commComplexity B1 B0 ≤ circuitDepth f := by
  refine' le_csInf _ _
  · exact ⟨_, ⟨Classical.choose (Circuit.exists_computes f),
      Classical.choose_spec (Circuit.exists_computes f), rfl⟩⟩
  · rintro _ ⟨c, hc, rfl⟩
    refine' le_trans _ (Circuit.toProtocol_depth c hn |> le_of_eq)
    exact Nat.sInf_le ⟨_, Circuit.toProtocol_kwValid c hn f B1 B0 hc hB1 hB0, rfl⟩

/-! ### Lemma 2.2: `d(f) ≤ C(f⁻¹(1), f⁻¹(0))`

The circuit depth is at most the communication complexity of the full KW game.

**Proof:** By induction on `C = C(f⁻¹(1), f⁻¹(0))`.

*Base case* (`C = 0`): The protocol tree is a leaf outputting some coordinate
`i`. For all `x ∈ f⁻¹(1)` and `y ∈ f⁻¹(0)`, we have `xᵢ ≠ yᵢ`. This means
either `f = xᵢ` or `f = ¬xᵢ`, both of depth 0.

*Inductive step:* The optimal protocol's root query splits one player's inputs.
If Player I queries first (splitting `f⁻¹(1)` into `A₀ ∪ A₁`), define
subfunctions `g₀, g₁` with `g₀⁻¹(1) = A₀`, `g₁⁻¹(1) = A₁`. By induction,
`d(g₀), d(g₁) ≤ C − 1`. Since `f = g₀ ∨ g₁`, we get
`d(f) ≤ 1 + max(d(g₀), d(g₁)) ≤ C`.
If Player II queries first, the argument is symmetric with AND. -/

theorem protocol_to_circuit (t : ProtocolTree (BV n) (BV n) (Fin n))
    (f : BV n → Bool)
    (hvalid : t.kwValid (preimage1 f) (preimage0 f)) :
    ∃ c : Circuit n, c.computes f ∧ c.depth ≤ t.depth := by
  have h_ind :
      ∀ (t : ProtocolTree (BV n) (BV n) (Fin n)) (B₁ B₀ : Set (BV n)),
        t.kwValid B₁ B₀ →
          ∃ c : Circuit n,
            (∀ x ∈ B₁, c.eval x = true) ∧
            (∀ y ∈ B₀, c.eval y = false) ∧
            c.depth ≤ t.depth := by
    intro t B₁ B₀ hvalid
    induction t generalizing B₁ B₀ with
    | leaf i =>
        by_cases hB1 : B₁.Nonempty
        · by_cases hB0 : B₀.Nonempty
          · obtain ⟨x, hx⟩ := hB1
            obtain ⟨y, hy⟩ := hB0
            have hxy : x i ≠ y i := hvalid x hx y hy
            by_cases hxi : x i = true
            · have hyi : y i = false := by
                cases hyi : y i with
                | false =>
                    rfl
                | true =>
                    have : False := hxy (by simp [hxi, hyi])
                    contradiction
              refine ⟨Circuit.literal i, ?_, ?_, by simp [Circuit.depth]⟩
              · intro z hz
                have hzi : z i ≠ y i := hvalid z hz y hy
                cases h : z i <;> simp [h, hyi] at hzi ⊢
              · intro z hz
                have hzi : x i ≠ z i := hvalid x hx z hz
                cases h : z i <;> simp [hxi, h] at hzi ⊢
            · have hxi' : x i = false := by
                cases h : x i <;> simp_all
              have hyi : y i = true := by
                cases hyi : y i with
                | false =>
                    have : False := hxy (by simp [hxi', hyi])
                    contradiction
                | true =>
                    rfl
              refine ⟨Circuit.negLiteral i, ?_, ?_, by simp [Circuit.depth]⟩
              · intro z hz
                have hzi : z i ≠ y i := hvalid z hz y hy
                cases h : z i <;> simp [h, hyi] at hzi ⊢
              · intro z hz
                have hzi : x i ≠ z i := hvalid x hx z hz
                cases h : z i <;> simp [hxi, h] at hzi ⊢
          · refine ⟨Circuit.constTrue, ?_, ?_, by simp [Circuit.depth]⟩
            · intro x hx
              simp [Circuit.eval]
            · intro y hy
              exact False.elim (hB0 ⟨y, hy⟩)
        · by_cases hB0 : B₀.Nonempty
          · refine ⟨Circuit.constFalse, ?_, ?_, by simp [Circuit.depth]⟩
            · intro x hx
              exact False.elim (hB1 ⟨x, hx⟩)
            · intro y hy
              simp [Circuit.eval]
          · refine ⟨Circuit.constTrue, ?_, ?_, by simp [Circuit.depth]⟩
            · intro x hx
              exact False.elim (hB1 ⟨x, hx⟩)
            · intro y hy
              exact False.elim (hB0 ⟨y, hy⟩)
    | queryI q l r ihl ihr =>
        let B₁₀ : Set (BV n) := B₁ ∩ {x | q x = false}
        let B₁₁ : Set (BV n) := B₁ ∩ {x | q x = true}
        have hvalid₀ : l.kwValid B₁₀ B₀ := by
          intro x hx y hy
          have hxB : x ∈ B₁ := hx.1
          have hq : q x = false := hx.2
          simpa [ProtocolTree.eval, hq] using hvalid x hxB y hy
        have hvalid₁ : r.kwValid B₁₁ B₀ := by
          intro x hx y hy
          have hxB : x ∈ B₁ := hx.1
          have hq : q x = true := hx.2
          simpa [ProtocolTree.eval, hq] using hvalid x hxB y hy
        obtain ⟨c₀, hc₀1, hc₀0, hc₀d⟩ := ihl B₁₀ B₀ hvalid₀
        obtain ⟨c₁, hc₁1, hc₁0, hc₁d⟩ := ihr B₁₁ B₀ hvalid₁
        refine ⟨Circuit.or c₀ c₁, ?_, ?_, ?_⟩
        · intro x hx
          by_cases hq : q x = false
          · have hx₀ : x ∈ B₁₀ := ⟨hx, hq⟩
            have hc : c₀.eval x = true := hc₀1 x hx₀
            simp [Circuit.eval, hc]
          · have hq' : q x = true := by
              cases h : q x <;> simp_all
            have hx₁ : x ∈ B₁₁ := ⟨hx, hq'⟩
            have hc : c₁.eval x = true := hc₁1 x hx₁
            simp [Circuit.eval, hc]
        · intro y hy
          have hc₀ : c₀.eval y = false := hc₀0 y hy
          have hc₁ : c₁.eval y = false := hc₁0 y hy
          simp [Circuit.eval, hc₀, hc₁]
        · simpa [Circuit.depth, ProtocolTree.depth] using
            Nat.succ_le_succ (max_le_max hc₀d hc₁d)
    | queryII q l r ihl ihr =>
        let B₀₀ : Set (BV n) := B₀ ∩ {y | q y = false}
        let B₀₁ : Set (BV n) := B₀ ∩ {y | q y = true}
        have hvalid₀ : l.kwValid B₁ B₀₀ := by
          intro x hx y hy
          have hyB : y ∈ B₀ := hy.1
          have hq : q y = false := hy.2
          simpa [ProtocolTree.eval, hq] using hvalid x hx y hyB
        have hvalid₁ : r.kwValid B₁ B₀₁ := by
          intro x hx y hy
          have hyB : y ∈ B₀ := hy.1
          have hq : q y = true := hy.2
          simpa [ProtocolTree.eval, hq] using hvalid x hx y hyB
        obtain ⟨c₀, hc₀1, hc₀0, hc₀d⟩ := ihl B₁ B₀₀ hvalid₀
        obtain ⟨c₁, hc₁1, hc₁0, hc₁d⟩ := ihr B₁ B₀₁ hvalid₁
        refine ⟨Circuit.and c₀ c₁, ?_, ?_, ?_⟩
        · intro x hx
          have hc₀ : c₀.eval x = true := hc₀1 x hx
          have hc₁ : c₁.eval x = true := hc₁1 x hx
          simp [Circuit.eval, hc₀, hc₁]
        · intro y hy
          by_cases hq : q y = false
          · have hy₀ : y ∈ B₀₀ := ⟨hy, hq⟩
            have hc : c₀.eval y = false := hc₀0 y hy₀
            simp [Circuit.eval, hc]
          · have hq' : q y = true := by
              cases h : q y <;> simp_all
            have hy₁ : y ∈ B₀₁ := ⟨hy, hq'⟩
            have hc : c₁.eval y = false := hc₁0 y hy₁
            simp [Circuit.eval, hc]
        · simpa [Circuit.depth, ProtocolTree.depth] using
            Nat.succ_le_succ (max_le_max hc₀d hc₁d)
  obtain ⟨c, hc⟩ := h_ind t (preimage1 f) (preimage0 f) hvalid
  refine ⟨c, ?_, hc.right.right⟩
  intro x
  cases hfx : f x with
  | false =>
      have hx0 : x ∈ preimage0 f := by
        simp [preimage0, hfx]
      have hcx : c.eval x = false := hc.2.1 x hx0
      simpa [hfx] using hcx
  | true =>
      have hx1 : x ∈ preimage1 f := by
        simp [preimage1, hfx]
      have hcx : c.eval x = true := hc.1 x hx1
      simpa [hfx] using hcx

theorem circuitDepth_le_commComplexity (f : BV n → Bool) (hn : 0 < n) :
    circuitDepth f ≤ commComplexity (preimage1 f) (preimage0 f) := by
  refine' le_csInf _ _
  · obtain ⟨c, hc⟩ := Circuit.exists_computes f
    exact ⟨_, ⟨c.toProtocol hn,
      Circuit.toProtocol_kwValid c hn f (preimage1 f) (preimage0 f) hc
        (by tauto) (by tauto),
      rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨c, hc⟩ := protocol_to_circuit t f ht
    exact le_trans (circuitDepth_le_of_computes hc.1) hc.2

/-! ### Theorem 2.1: `d(f) = C(f⁻¹(1), f⁻¹(0))`

The circuit depth of a boolean function equals the communication complexity
of the corresponding KW game. This is an immediate consequence of
Lemmas 2.1 and 2.2. -/

/-- **Theorem 2.1 (Karchmer-Wigderson, 1988).**
    The circuit depth of a boolean function equals the communication
    complexity of the KW game on `(f⁻¹(1), f⁻¹(0))`. -/
theorem circuitDepth_eq_commComplexity (f : BV n → Bool) (hn : 0 < n) :
    circuitDepth f = commComplexity (preimage1 f) (preimage0 f) :=
  le_antisymm (circuitDepth_le_commComplexity f hn)
    (commComplexity_le_circuitDepth f _ _ le_rfl le_rfl hn)

/-- Paper-number alias for `commComplexity_le_circuitDepth`. -/
theorem lemma_2_1 (f : BV n → Bool) (B1 B0 : Set (BV n))
    (hB1 : B1 ⊆ preimage1 f) (hB0 : B0 ⊆ preimage0 f) (hn : 0 < n) :
    commComplexity B1 B0 ≤ circuitDepth f :=
  commComplexity_le_circuitDepth f B1 B0 hB1 hB0 hn

/-- Paper-number alias for `circuitDepth_le_commComplexity`. -/
theorem lemma_2_2 (f : BV n → Bool) (hn : 0 < n) :
    circuitDepth f ≤ commComplexity (preimage1 f) (preimage0 f) :=
  circuitDepth_le_commComplexity f hn

/-- Paper-number alias for `circuitDepth_eq_commComplexity`. -/
theorem theorem_2_1 (f : BV n → Bool) (hn : 0 < n) :
    circuitDepth f = commComplexity (preimage1 f) (preimage0 f) :=
  circuitDepth_eq_commComplexity f hn

-- ═══════════════════════════════════════════════════════════════════════════════
-- §8. Monotone Version (Theorem 2.2)
-- ═══════════════════════════════════════════════════════════════════════════════

/-! ### Theorem 2.2: `d_m(f) = C(min(f), max(f))`

For a monotone function `f`, the monotone circuit depth equals the
communication complexity of the KW game on `(minterms(f), maxterms(f))`.

The proof is analogous to Theorem 2.1. The key additional observations are:

- **For Lemma 2.1 (monotone):** The protocol tree from a monotone circuit is
  valid for `(min(f), max(f))` because `min(f) ⊆ f⁻¹(1)` and
  `max(f) ⊆ f⁻¹(0)`.
- **For Lemma 2.2 (monotone):** When constructing the circuit from the
  protocol, the subfunctions inherit monotonicity because minterms and
  maxterms are preserved under the AND/OR decomposition:
  - If `y` is a maxterm of `f = l ∧ r` and `l(y) = 0`, then `y` is a maxterm
    of `l`.
  - If `x` is a minterm of `f = l ∨ r` and `l(x) = 1`, then `x` is a minterm
    of `l`. -/

theorem commComplexityMono_le_monoCircuitDepth (f : BV n → Bool)
    (hf : IsMonotone f) (hn : 0 < n) :
    commComplexityMono (minterms f) (maxterms f) ≤ monoCircuitDepth f := by
  have h_monoCircuitDepth :
      ∀ c : MonoCircuit n,
        c.computes f →
          (c.toProtocol hn).kwValidMono (minterms f) (maxterms f) := by
    intro c hc
    apply MonoCircuit.toProtocol_kwValidMono c hn f (minterms f) (maxterms f) hc
      (minterms_subset_preimage1 f) (maxterms_subset_preimage0 f)
  by_contra h_contra
  obtain ⟨c, hc⟩ :
      ∃ c : MonoCircuit n,
        c.computes f ∧ c.depth < commComplexityMono (minterms f) (maxterms f) := by
    contrapose! h_contra
    refine' le_csInf _ _
    · obtain ⟨c_mono, hc_mono⟩ : ∃ c_mono : MonoCircuit n, c_mono.computes f := by
        have h_monoCircuit :
            ∀ (f : BV n → Bool), IsMonotone f → ∃ c : MonoCircuit n, c.computes f := by
          intro f hf
          have h_monoCircuit :
              ∀ (f : BV n → Bool), IsMonotone f → ∃ c : MonoCircuit n, c.computes f := by
            intro f hf
            have h_minterms : ∃ S : Finset (BV n), f = fun x => ∃ y ∈ S, y ≤ x := by
              use Finset.univ.filter (fun x => f x = true)
              ext x
              simp
              by_cases hx : f x <;> simp +decide [hx]
              · exact ⟨x, hx, le_rfl⟩
              · exact fun y hy hxy => hx <| hf hxy hy
            obtain ⟨S, rfl⟩ := h_minterms
            have h_minterms : ∀ y ∈ S, ∃ c : MonoCircuit n, c.computes (fun x => y ≤ x) := by
              intro y hy
              have h_minterm : ∃ c : MonoCircuit n, c.computes (fun x => ∀ i, y i → x i) := by
                have h_minterm :
                    ∀ (s : Finset (Fin n)),
                      ∃ c : MonoCircuit n, c.computes (fun x => ∀ i ∈ s, x i) := by
                  intro s
                  induction' s using Finset.induction with i s hi ih
                  · exact ⟨MonoCircuit.constTrue, by simp +decide [MonoCircuit.computes]⟩
                  · obtain ⟨c, hc⟩ := ih
                    use MonoCircuit.and (MonoCircuit.var i) c
                    intro x
                    simp +decide
                    rw [hc]
                convert h_minterm (Finset.univ.filter fun i => y i = true) using 1
                simp +decide [Finset.mem_filter]
              simp +decide [Pi.le_def]
              congr! 3
            choose! c hc using h_minterms
            have h_or :
                ∀ (s : Finset (BV n)),
                  (∀ y ∈ s, ∃ c : MonoCircuit n, c.computes (fun x => y ≤ x)) →
                    ∃ c : MonoCircuit n, c.computes (fun x => ∃ y ∈ s, y ≤ x) := by
              intro s hs
              induction' s using Finset.induction with y s hy ih
              · exact ⟨MonoCircuit.constFalse, by simp +decide [MonoCircuit.computes]⟩
              · obtain ⟨c₁, hc₁⟩ := hs y (Finset.mem_insert_self _ _)
                obtain ⟨c₂, hc₂⟩ := ih fun z hz => hs z (Finset.mem_insert_of_mem hz)
                use MonoCircuit.or c₁ c₂
                intro x
                simp +decide
                rw [hc₁, hc₂]
            exact h_or S fun y hy => ⟨c y, hc y hy⟩
          exact h_monoCircuit f hf
        exact h_monoCircuit f hf
      exact ⟨_, ⟨c_mono, hc_mono, rfl⟩⟩
    · grind +splitIndPred
  have h_monoCircuitDepth : commComplexityMono (minterms f) (maxterms f) ≤ (c.toProtocol hn).depth := by
    exact Nat.sInf_le ⟨_, h_monoCircuitDepth c hc.1, rfl⟩
  linarith [MonoCircuit.toProtocol_depth c hn]

theorem exists_minterm_le {f : BV n → Bool} (hf : IsMonotone f)
    {x : BV n} (hx : f x = true) :
    ∃ m ∈ minterms f, m ≤ x := by
  let _ := hf
  obtain ⟨m, hm⟩ :
      ∃ m : Fin n → Bool,
        m ≤ x ∧ f m = true ∧ ∀ z : Fin n → Bool, z ≤ m → f z = true → z = m := by
    obtain ⟨m, hm⟩ :
        ∃ m ∈ {y : Fin n → Bool | y ≤ x ∧ f y = true},
          ∀ z ∈ {y : Fin n → Bool | y ≤ x ∧ f y = true}, ¬(z < m) := by
      have h_wf : WellFounded (fun z y : BV n => z < y) := by
        exact wellFounded_lt
      have := h_wf.has_min {y | y ≤ x ∧ f y = true} ⟨x, ⟨le_rfl, hx⟩⟩
      aesop
    use m
    simp_all +decide [lt_iff_le_and_ne]
    exact fun z hz hz' => hm.2 z (le_trans hz hm.1.1) hz' hz
  unfold minterms
  unfold Minimal
  aesop

theorem exists_maxterm_ge {f : BV n → Bool} (hf : IsMonotone f)
    {y : BV n} (hy : f y = false) :
    ∃ m ∈ maxterms f, y ≤ m := by
  let _ := hf
  obtain ⟨m, hm⟩ :
      ∃ m : BV n, f m = false ∧ y ≤ m ∧
        ∀ z : BV n, f z = false → y ≤ z → m ≤ z → m = z := by
    have h_finite : Set.Finite {z | f z = false ∧ y ≤ z} := by
      exact Set.toFinite _
    have := h_finite.toFinset.exists_maximal
    obtain ⟨m, hm⟩ := this ⟨y, h_finite.mem_toFinset.mpr ⟨hy, le_rfl⟩⟩
    exact ⟨m,
      by simpa using hm.1 |> fun h => h_finite.mem_toFinset.mp h |>.1,
      by simpa using hm.1 |> fun h => h_finite.mem_toFinset.mp h |>.2,
      fun z hz₁ hz₂ hz₃ =>
        hm.eq_of_le (by simpa using h_finite.mem_toFinset.mpr ⟨hz₁, hz₂⟩) hz₃⟩
  refine' ⟨m, _, hm.2.1⟩
  simp [maxterms]
  exact ⟨hm.1, fun z hz hz' => hm.2.2 z hz (hm.2.1.trans hz') hz' ▸ le_rfl⟩

theorem monotone_eq_of_agree_on_extrema {f g : BV n → Bool}
    (hf : IsMonotone f) (hg : IsMonotone g)
    (h1 : ∀ x ∈ minterms f, g x = true)
    (h0 : ∀ y ∈ maxterms f, g y = false) :
    g = f := by
  ext x
  by_cases hx : f x = Bool.true <;> simp_all +decide [IsMonotone]
  · obtain ⟨m, hm₁, hm₂⟩ := exists_minterm_le hf hx
    have := hg hm₂
    aesop
  · obtain ⟨m, hm₁, hm₂⟩ := exists_maxterm_ge hf hx
    exact le_antisymm (le_trans (hg hm₂) (by aesop)) (by aesop)

theorem mono_partial_circuit_of_kwValidMono
    (t : ProtocolTree (BV n) (BV n) (Fin n))
    (B1 B0 : Set (BV n))
    (hvalid : t.kwValidMono B1 B0) :
    ∃ c : MonoCircuit n,
      (∀ x ∈ B1, c.eval x = true) ∧
      (∀ y ∈ B0, c.eval y = false) ∧
      c.depth ≤ t.depth := by
  induction' t with t ih generalizing B1 B0
  · by_cases hB1 : B1 = ∅ <;> by_cases hB0 : B0 = ∅ <;>
      simp_all +decide [ProtocolTree.kwValidMono]
    · exact ⟨.constTrue, rfl⟩
    · exact ⟨.constFalse, by aesop⟩
    · exact ⟨.constTrue, fun x hx => rfl, rfl⟩
    · exact ⟨.var t,
        fun x hx =>
          hvalid x hx _ (Classical.choose_spec (Set.nonempty_iff_ne_empty.mpr hB0)) |>.1,
        fun y hy =>
          hvalid _ (Classical.choose_spec (Set.nonempty_iff_ne_empty.mpr hB1)) _ hy |>.2,
        rfl⟩
  · rename_i h₁ h₂ h₃ h₄
    obtain ⟨c₁, hc₁₁, hc₁₂, hc₁₃⟩ := h₄ {x ∈ B1 | ih x = true} B0 (by
      intro x hx y hy
      specialize hvalid x hx.1 y hy
      aesop)
    obtain ⟨c₂, hc₂₁, hc₂₂, hc₂₃⟩ := h₃ {x ∈ B1 | ih x = false} B0 (by
      intro x hx y hy
      specialize hvalid x hx.1 y hy
      aesop)
    use c₁.or c₂
    simp_all +decide [ProtocolTree.depth]
    grind
  · rename_i h₁ h₂ h₃
    obtain ⟨c₁, hc₁⟩ := h₂ B1 (B0 ∩ {y | ¬‹BV n → Bool› y}) (by
      intro x hx y hy
      specialize hvalid x hx y hy.1
      aesop)
    obtain ⟨c₂, hc₂⟩ := h₃ B1 (B0 ∩ {y | ‹BV n → Bool› y}) (by
      intro x hx y hy
      specialize hvalid x hx y hy.1
      aesop)
    use MonoCircuit.and c₁ c₂
    simp_all +decide
    grind

theorem protocol_to_mono_circuit (t : ProtocolTree (BV n) (BV n) (Fin n))
    (f : BV n → Bool) (hf : IsMonotone f)
    (hvalid : t.kwValidMono (minterms f) (maxterms f)) :
    ∃ c : MonoCircuit n, c.computes f ∧ c.depth ≤ t.depth := by
  obtain ⟨c, hc1, hc0, hcd⟩ := mono_partial_circuit_of_kwValidMono t _ _ hvalid
  exact ⟨c,
    fun x => by rw [← monotone_eq_of_agree_on_extrema hf (MonoCircuit.eval_monotone c) hc1 hc0],
    hcd⟩

theorem monoCircuitDepth_le_commComplexityMono (f : BV n → Bool)
    (hf : IsMonotone f) (hn : 0 < n) :
    monoCircuitDepth f ≤ commComplexityMono (minterms f) (maxterms f) := by
  unfold monoCircuitDepth commComplexityMono
  by_cases h :
      ∃ t : ProtocolTree (BV n) (BV n) (Fin n), t.kwValidMono (minterms f) (maxterms f)
  · obtain ⟨t, ht⟩ := h
    refine' le_csInf _ _
    · exact ⟨_, ⟨t, ht, rfl⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨c, hc₁, hc₂⟩ := protocol_to_mono_circuit t f hf ht
      exact le_trans (Nat.sInf_le ⟨c, hc₁, rfl⟩) hc₂
  · contrapose! h
    obtain ⟨c, hc⟩ : ∃ c : MonoCircuit n, c.computes f := by
      have := Nat.sInf_mem
        (show {d | ∃ c : MonoCircuit n, c.computes f ∧ c.depth = d}.Nonempty from by
          exact Set.nonempty_iff_ne_empty.mpr (by aesop_cat))
      exact ⟨this.choose, this.choose_spec.1⟩
    exact ⟨c.toProtocol hn,
      MonoCircuit.toProtocol_kwValidMono c hn f (minterms f) (maxterms f) hc
        (minterms_subset_preimage1 f) (maxterms_subset_preimage0 f)⟩

/-- **Theorem 2.2 (Karchmer-Wigderson, 1988, monotone version).**
    For a monotone boolean function, the monotone circuit depth equals the
    communication complexity of the KW game on (minterms, maxterms). -/
theorem monoCircuitDepth_eq_commComplexityMono (f : BV n → Bool)
    (hf : IsMonotone f) (hn : 0 < n) :
    monoCircuitDepth f = commComplexityMono (minterms f) (maxterms f) :=
  le_antisymm (monoCircuitDepth_le_commComplexityMono f hf hn)
    (commComplexityMono_le_monoCircuitDepth f hf hn)

/-- Paper-number alias for `commComplexityMono_le_monoCircuitDepth`. -/
theorem lemma_2_1_mono (f : BV n → Bool)
    (hf : IsMonotone f) (hn : 0 < n) :
    commComplexityMono (minterms f) (maxterms f) ≤ monoCircuitDepth f :=
  commComplexityMono_le_monoCircuitDepth f hf hn

/-- Paper-number alias for `monoCircuitDepth_le_commComplexityMono`. -/
theorem lemma_2_2_mono (f : BV n → Bool)
    (hf : IsMonotone f) (hn : 0 < n) :
    monoCircuitDepth f ≤ commComplexityMono (minterms f) (maxterms f) :=
  monoCircuitDepth_le_commComplexityMono f hf hn

/-- Paper-number alias for `monoCircuitDepth_eq_commComplexityMono`. -/
theorem theorem_2_2 (f : BV n → Bool)
    (hf : IsMonotone f) (hn : 0 < n) :
    monoCircuitDepth f = commComplexityMono (minterms f) (maxterms f) :=
  monoCircuitDepth_eq_commComplexityMono f hf hn

-- ═══════════════════════════════════════════════════════════════════════════════
-- §9. Protocol Partition Number and Formula Size
-- ═══════════════════════════════════════════════════════════════════════════════

/-! ### `pp(f) ≤ L(f)`

The protocol partition number is at most the formula size. This follows
because interpreting a formula (tree circuit) of size `L(f)` as a protocol
tree (via `Circuit.toProtocol`) produces exactly `L(f)` leaves. Since the
resulting protocol is valid, `pp(f) ≤ L(f)`.

This fact is a key ingredient used downstream for relating formula size to
communication complexity. -/

theorem commComplexity_le_of_valid {B1 B0 : Set (BV n)}
    {t : ProtocolTree (BV n) (BV n) (Fin n)}
    (hvalid : t.kwValid B1 B0) :
    commComplexity B1 B0 ≤ t.depth := by
  exact Nat.sInf_le ⟨t, hvalid, rfl⟩

theorem protPartNum_le_of_valid {B1 B0 : Set (BV n)}
    {t : ProtocolTree (BV n) (BV n) (Fin n)}
    (hvalid : t.kwValid B1 B0) :
    protPartNum B1 B0 ≤ t.numLeaves := by
  exact Nat.sInf_le ⟨t, hvalid, rfl⟩

theorem protPartNum_le_formulaSize (f : BV n → Bool) (hn : 0 < n) :
    protPartNum (preimage1 f) (preimage0 f) ≤ formulaSize f := by
  refine' le_csInf _ _
  · exact Exists.elim (KW.Circuit.exists_computes f) fun c hc => ⟨_, ⟨c, hc, rfl⟩⟩
  · rintro _ ⟨c, hc, rfl⟩
    convert protPartNum_le_of_valid
      (Circuit.toProtocol_kwValid c hn f (preimage1 f) (preimage0 f) hc
        (fun x hx => hx) (fun x hx => hx)) using 1
    exact Eq.symm (Circuit.toProtocol_numLeaves c hn)

end KW
