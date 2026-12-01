/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Diagonal cutoff scales from logarithmic limits

The cutoff scales of the summation lemma (Lemma 5.4) form an integer
sequence with `a_{j+1} ≥ 2 a_j` that dominates any prescribed local
scales. The decay of powers times logarithms comes from Mathlib's
exponential asymptotics, and the resulting schedule enforces every
requested finite collection of jet bounds.

## Main definitions

* `logPowerWeight`: the weight `C (1 + |log q|)^p q^r`.
* `gappedEnvelope`: a doubling integer sequence above prescribed scales with `G n (a n) ≤ a (n + 1)`
  for a prescribed gap function `G`.
* `doublingEnvelope`: the gapped envelope without gaps.

## Main results

* `tendsto_logPowerWeight`: the weight tends to zero as `q → 0` for `r > 0`.
* `exists_gapped_scales`: the cutoff schedule of Lemma 5.4 with a prescribed gap function.
* `exists_diagonal_scales`: the cutoff schedule of Lemma 5.4, the case without gaps.
* `weighted_tail_bound`: the scalar tail bound behind (5.35).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 5.4, Step 2: the scales `a_{j+1} ≥ 2a_j` chosen by (5.37) and the tail bound
  (5.35).
-/

public section

namespace NavierStokes.DiagonalScale

open Set Filter
open scoped Topology BigOperators

noncomputable section

/-- The weight `C (1 + |log q|)^p q^r`, which must be small at each correction stage. -/
def logPowerWeight (C p r q : ℝ) : ℝ :=
  C * (1 + |Real.log q|) ^ p * q ^ r

/-- Any positive real power beats any fixed real logarithmic power at zero. -/
private theorem tendsto_logPowerWeight (C p r : ℝ) (hr : 0 < r) :
    Tendsto (logPowerWeight C p r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hscale : Tendsto (fun q : ℝ ↦ 1 - Real.log q) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_le_atBot (1 - b))] with q hq
    linarith
  have hexp :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p r hr).comp hscale).const_mul
      (C * Real.exp r)
  simp only [mul_zero] at hexp
  apply hexp.congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
  have hidentity : Real.exp r * Real.exp (-r * (1 - Real.log q)) =
      Real.exp (Real.log q * r) := by cas
  dsimp only [Function.comp_apply, logPowerWeight]
  rw [abs_of_nonpos (Real.log_nonpos hq.1.le hq.2),
    Real.rpow_def_of_pos hq.1 r]
  rw [← hidentity]
  ring_nf

/-- If the logarithmic weight is at most `ε`, then `|C (1 + |log q|)^p q^(g-L)| ≤ ε q^(g/2 - L)`. -/
theorem absorb_logarithmic_weight (C p g L q ε : ℝ) (hq : 0 < q)
    (hsmall : |logPowerWeight C p (g / 2) q| ≤ ε) :
    |C * (1 + |Real.log q|) ^ p * q ^ (g - L)| ≤
      ε * q ^ (g / 2 - L) := by
  have hexp : g - L = g / 2 + (g / 2 - L) := by ring
  rw [hexp, Real.rpow_add hq, ← mul_assoc, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hq.le _)]
  exact mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hq.le _)

/-- A common integer scale controls an arbitrary finite family, uniformly on
the entire punctured interval through its reciprocal. -/
private theorem exists_integer_scale {ι : Type*} (s : Finset ι) (C p : ι → ℝ)
    (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ a : ℕ, 0 < a ∧
      ∀ i ∈ s, ∀ q : ℝ, 0 < q → q ≤ 1 / (a : ℝ) →
        |logPowerWeight (C i) (p i) r q| ≤ ε := by
  have hsmall : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      ∀ i ∈ s, |logPowerWeight (C i) (p i) r q| < ε := by
    apply (eventually_all_finset s).2
    intro i _
    have hlim := (tendsto_logPowerWeight (C i) (p i) r hr).abs
    simp only [abs_zero] at hlim
    exact hlim.eventually (gt_mem_nhds hε)
  rcases mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall with ⟨δ, hδ, hbound⟩
  change (0 : ℝ) < δ at hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  intro i hi q hq hqa
  have hrecip : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < δ := by grind
  exact (hbound ⟨hq, lt_of_le_of_lt hqa hrecip⟩ i hi).le

/-- A recursive integer sequence that dominates prescribed local scales, at least doubles on
every step and jumps over a prescribed gap function: `G n (a n) ≤ a (n + 1)`. -/
def gappedEnvelope (b : ℕ → ℕ) (G : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => max 1 (b 0)
  | n + 1 => max (max (b (n + 1)) (2 * gappedEnvelope b G n)) (G n (gappedEnvelope b G n))

/-- The gapped envelope dominates the prescribed scales. -/
theorem gappedEnvelope_ge (b : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (n : ℕ) :
    b n ≤ gappedEnvelope b G n := by
  cases n with
  | zero => exact le_max_right _ _
  | succ n => exact (le_max_left _ _).trans (le_max_left _ _)

/-- The gapped envelope at least doubles at each step. -/
theorem gappedEnvelope_growth (b : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (n : ℕ) :
    2 * gappedEnvelope b G n ≤ gappedEnvelope b G (n + 1) :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- The gapped envelope jumps over the gap function at each step. -/
theorem gappedEnvelope_gap (b : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (n : ℕ) :
    G n (gappedEnvelope b G n) ≤ gappedEnvelope b G (n + 1) :=
  le_max_right _ _

/-- The gapped envelope is positive. -/
theorem gappedEnvelope_pos (b : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (n : ℕ) :
    0 < gappedEnvelope b G n := by
  induction n with
  | zero => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  | succ n ih =>
      exact lt_of_lt_of_le (Nat.mul_pos (by norm_num) ih) (gappedEnvelope_growth b G n)

/-- The gapped envelope at `n` is at least `n + 1`. -/
private theorem gappedEnvelope_lower_bound (b : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (n : ℕ) :
    n + 1 ≤ gappedEnvelope b G n := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
      have hp := gappedEnvelope_pos b G n
      have hg := gappedEnvelope_growth b G n
      omega

/-- The gapped envelope is strictly increasing. -/
theorem gappedEnvelope_strictMono (b : ℕ → ℕ) (G : ℕ → ℕ → ℕ) :
    StrictMono (gappedEnvelope b G) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hp := gappedEnvelope_pos b G n
  have hg := gappedEnvelope_growth b G n
  omega

/-- For `q > 0`, eventually `1 / gappedEnvelope b G j < q`. -/
private theorem gappedEnvelope_reciprocal_eventually_small (b : ℕ → ℕ) (G : ℕ → ℕ → ℕ)
    (q : ℝ) (hq : 0 < q) :
    ∃ N : ℕ, ∀ j ≥ N, 1 / (gappedEnvelope b G j : ℝ) < q := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hq
  refine ⟨N, ?_⟩
  intro j hj
  have hn : (N : ℝ) + 1 ≤ (gappedEnvelope b G j : ℝ) := by
    exact_mod_cast (Nat.add_le_add_right hj 1).trans (gappedEnvelope_lower_bound b G j)
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hn) hN

/-- A recursive integer sequence dominating prescribed local scales and at
least doubling on every step. -/
def doublingEnvelope (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 1 (b 0)
  | n + 1 => max (b (n + 1)) (2 * doublingEnvelope b n)

/-- The doubling envelope is the gapped envelope with the gap function zero. -/
theorem doublingEnvelope_eq (b : ℕ → ℕ) :
    doublingEnvelope b = gappedEnvelope b fun _ _ ↦ 0 := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [doublingEnvelope, gappedEnvelope, ih, Nat.zero_le, max_eq_left]

/-- The doubling envelope dominates the prescribed scales. -/
theorem doublingEnvelope_ge (b : ℕ → ℕ) (n : ℕ) :
    b n ≤ doublingEnvelope b n := by
  rw [doublingEnvelope_eq]
  exact gappedEnvelope_ge b _ n

/-- The doubling envelope is positive. -/
theorem doublingEnvelope_pos (b : ℕ → ℕ) (n : ℕ) :
    0 < doublingEnvelope b n := by
  rw [doublingEnvelope_eq]
  exact gappedEnvelope_pos b _ n

/-- The numerical cutoff schedule of Lemma 5.4 with a prescribed gap function. Stage zero is
exempt from a positive decay exponent, as in the paper. Every positive stage enforces all jet
requirements `m ≤ j + 2`, with one schedule shared by all those requirements. The integer `B` is
an arbitrary lower bound on the initial scale, and `G` an arbitrary gap function: the schedule
has `G j (a j) ≤ a (j + 1)`, so each scale can be placed above any bound that depends on the
stage and on the scale before it. -/
theorem exists_gapped_scales (C p : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (hg : ∀ j, 1 ≤ j → 0 < g j) (B : ℕ) (G : ℕ → ℕ → ℕ) :
    ∃ a : ℕ → ℕ,
      B ≤ a 0 ∧
      (∀ j, 0 < a j) ∧
      (∀ j, 2 * a j ≤ a (j + 1)) ∧
      (∀ j, G j (a j) ≤ a (j + 1)) ∧
      StrictMono a ∧
      (∀ q : ℝ, 0 < q → ∃ N : ℕ, ∀ j ≥ N, 1 / (a j : ℝ) < q) ∧
      (∀ j, 1 ≤ j → ∀ m, m ≤ j + 2 → ∀ q : ℝ,
        0 < q → q ≤ 1 / (a j : ℝ) →
          |logPowerWeight (C j m) (p j m) (g j / 2) q| ≤ (1 / 2 : ℝ) ^ j) := by
  classical
  have hlocal : ∀ j : ℕ, ∃ b : ℕ, 0 < b ∧
      (j = 0 → B ≤ b) ∧
      (1 ≤ j → ∀ m, m ≤ j + 2 → ∀ q : ℝ,
        0 < q → q ≤ 1 / (b : ℝ) →
          |logPowerWeight (C j m) (p j m) (g j / 2) q| ≤ (1 / 2 : ℝ) ^ j) := by
    intro j
    by_cases hj : j = 0
    · refine ⟨max 1 B, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_, ?_⟩
      · intro _
        exact le_max_right _ _
      · intro hpos
        omega
    · have hjpos : 1 ≤ j := by omega
      obtain ⟨b, hb, hbound⟩ := exists_integer_scale (Finset.range (j + 3))
        (C j) (p j) (g j / 2) ((1 / 2 : ℝ) ^ j)
        (by linarith [hg j hjpos]) (by positivity)
      refine ⟨b, hb, ?_, ?_⟩
      · intro hzero
        exact False.elim (hj hzero)
      · intro _ m hm q hq hqb
        exact hbound m (Finset.mem_range.mpr (by omega)) q hq hqb
  choose b hbpos hbzero hbbound using hlocal
  refine ⟨gappedEnvelope b G, ?_, gappedEnvelope_pos b G, gappedEnvelope_growth b G,
    gappedEnvelope_gap b G, gappedEnvelope_strictMono b G,
    gappedEnvelope_reciprocal_eventually_small b G, ?_⟩
  · exact (hbzero 0 rfl).trans (gappedEnvelope_ge b G 0)
  · intro j hj m hm q hq hqa
    apply hbbound j hj m hm q hq
    apply hqa.trans
    apply one_div_le_one_div_of_le
    · exact_mod_cast hbpos j
    · exact_mod_cast gappedEnvelope_ge b G j

/-- The numerical cutoff schedule of Lemma 5.4. Stage zero is exempt from a
positive decay exponent, as in the paper. Every positive stage enforces all
jet requirements m ≤ j+2, with one schedule shared by all those requirements.
The optional integer B gives an arbitrary lower bound on the initial scale. -/
theorem exists_diagonal_scales (C p : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (hg : ∀ j, 1 ≤ j → 0 < g j) (B : ℕ) :
    ∃ a : ℕ → ℕ,
      B ≤ a 0 ∧
      (∀ j, 0 < a j) ∧
      (∀ j, 2 * a j ≤ a (j + 1)) ∧
      StrictMono a ∧
      (∀ q : ℝ, 0 < q → ∃ N : ℕ, ∀ j ≥ N, 1 / (a j : ℝ) < q) ∧
      (∀ j, 1 ≤ j → ∀ m, m ≤ j + 2 → ∀ q : ℝ,
        0 < q → q ≤ 1 / (a j : ℝ) →
          |logPowerWeight (C j m) (p j m) (g j / 2) q| ≤ (1 / 2 : ℝ) ^ j) := by
  obtain ⟨a, h0, hpos, hdouble, -, hmono, hsmall, hbound⟩ :=
    exists_gapped_scales C p g hg B fun _ _ ↦ 0
  exact ⟨a, h0, hpos, hdouble, hmono, hsmall, hbound⟩

/-- The dyadic tail sum `∑_n 2^(-(J+1+n)) A = 2^(-J) A`. -/
private theorem dyadic_tail_sum (J : ℕ) (A : ℝ) :
    (∑' n : ℕ, (1 / 2 : ℝ) ^ (J + 1 + n) * A) = (1 / 2 : ℝ) ^ J * A := by
  simp only [pow_add, pow_succ, mul_assoc, tsum_mul_left, tsum_mul_right, tsum_geometric_two]
  ring

/-- The scalar tail bound behind (5.35), valid uniformly for every
`0 < q ≤ 1`. The sum indexes the tail by `j = J + 1 + n`. -/
theorem weighted_tail_bound (g : ℕ → ℝ) (hg : Monotone g) (L q : ℝ)
    (hq : 0 < q) (hq1 : q ≤ 1) (J : ℕ) :
    Summable (fun n : ℕ ↦
      (1 / 2 : ℝ) ^ (J + 1 + n) * q ^ (g (J + 1 + n) / 2 - L)) ∧
    (∑' n : ℕ, (1 / 2 : ℝ) ^ (J + 1 + n) * q ^ (g (J + 1 + n) / 2 - L)) ≤
      (1 / 2 : ℝ) ^ J * q ^ (g (J + 1) / 2 - L) := by
  let A := q ^ (g (J + 1) / 2 - L)
  have hmajor : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (J + 1 + n) * A) := by
    simpa only [pow_add] using
      (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ (J + 1))).mul_right A
  have hnonneg : ∀ n : ℕ,
      0 ≤ (1 / 2 : ℝ) ^ (J + 1 + n) * q ^ (g (J + 1 + n) / 2 - L) := by
    intro n
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hq.le _)
  have hdom : ∀ n : ℕ,
      (1 / 2 : ℝ) ^ (J + 1 + n) * q ^ (g (J + 1 + n) / 2 - L) ≤
        (1 / 2 : ℝ) ^ (J + 1 + n) * A := by
    intro n
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_ge hq hq1
    have hgn := hg (Nat.le_add_right (J + 1) n)
    linarith
  have hsum := Summable.of_nonneg_of_le hnonneg hdom hmajor
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (J + 1 + n) * A :=
      Summable.tsum_le_tsum hdom hsum hmajor
    _ = (1 / 2 : ℝ) ^ J * A := dyadic_tail_sum J A

end

end NavierStokes.DiagonalScale
