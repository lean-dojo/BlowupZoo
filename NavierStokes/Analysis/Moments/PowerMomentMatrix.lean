/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Generalized-power evaluation matrices

Rolle induction proves uniqueness of an exponential sum at as many ordered
nodes as there are distinct real exponents. Taking logarithms gives the same
for generalized power sums, which yields the invertible moment matrices of
Lemma A.1 in the paper (the first assertion of Lemma 4.7).

## Main definitions

* `expSum`, `powerSum`: exponential and generalized power sums.
* `intervalMomentMatrix`, `bumpMomentMatrix`: the moment matrices.

## Main results

* `expSum_coefficients_zero`: an exponential sum vanishing at enough ordered
  nodes is zero.
* `intervalMomentMatrix_det_ne_zero`, `bumpMomentMatrix_det_ne_zero`: the
  moment matrices are nonsingular.

## Implementation notes

The paper writes `det B` by multilinearity as the integral of `det [x_i ^ α_j]` against the
product of the bumps, an integrand of one sign. We argue on the kernel instead and need no
sign: in `intervalMomentMatrix_det_ne_zero` a vanishing combination of the rows of `B` has a
zero in each interval, and `expSum_coefficients_zero` in the variable `log t` makes it zero.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma A.1 and the Rolle argument of its proof.
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace NavierStokes.PowerMomentMatrix

/-- A finite exponential sum with arbitrary real exponents. -/
def expSum {n : ℕ} (a c : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j, c j * Real.exp (a j * t)

/-- Differentiating an exponential sum multiplies each coefficient by its exponent. -/
private theorem expSum_hasDerivAt {n : ℕ} (a c : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (expSum a c) (expSum a (fun j ↦ c j * a j) t) t := by
  apply HasDerivAt.fun_sum
  intro j _
  convert! (((hasDerivAt_id t).const_mul (a j)).exp).const_mul (c j) using 1
  simp only [id_eq]
  ring

/-- Shifting all exponents multiplies the exponential sum by a nonzero factor. -/
private theorem expSum_shift {n : ℕ} (a c : Fin n → ℝ) (s t : ℝ) :
    expSum (fun j ↦ a j - s) c t = expSum a c t * Real.exp (-s * t) := by
  unfold expSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (a j - s) * t = a j * t + (-s * t) by ring, Real.exp_add]
  ring

/-- Consecutive equal values yield strictly ordered derivative zeros. -/
private theorem exists_ordered_derivative_zeros {n : ℕ} (f f' : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (hz : ∀ j, f (x j) = 0) :
    ∃ y : Fin n → ℝ, StrictMono y ∧
      (∀ j, x j.castSucc < y j ∧ y j < x j.succ) ∧ (∀ j, f' (y j) = 0) := by
  have hex : ∀ j : Fin n, ∃ t, t ∈ Set.Ioo (x j.castSucc) (x j.succ) ∧ f' t = 0 := by
    intro j
    apply exists_hasDerivAt_eq_zero (f := f) (f' := f') (hx j.castSucc_lt_succ)
    · exact (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt).continuousOn
    · rw [hz, hz]
    · intro t _
      exact hf t
  choose y hy hzero using hex
  refine ⟨y, ?_, hy, hzero⟩
  intro i j hij
  exact lt_trans (lt_of_lt_of_le (hy i).2 (hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)))
    (hy j).1

/--
An exponential sum with `n` distinct real exponents which vanishes at `n`
strictly ordered nodes has all coefficients zero. This is the full finite
Rolle induction, with no nonsingularity premise.
-/
theorem expSum_coefficients_zero :
    ∀ (n : ℕ) (a c x : Fin n → ℝ), Function.Injective a → StrictMono x →
      (∀ j, expSum a c (x j) = 0) → c = 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ ↦ funext fun j ↦ Fin.elim0 j
  | succ n ih =>
      intro a c x ha hx hz
      let a' : Fin n → ℝ := fun j ↦ a j.succ - a 0
      let d : Fin n → ℝ := fun j ↦ c j.succ * (a j.succ - a 0)
      let g : ℝ → ℝ := expSum (fun j ↦ a j - a 0) c
      have hgzero : ∀ j, g (x j) = 0 := by
        intro j
        dsimp [g]
        rw [expSum_shift, hz, zero_mul]
      have hgderiv : ∀ t, HasDerivAt g (expSum a' d t) t := by
        intro t
        convert! expSum_hasDerivAt (fun j ↦ a j - a 0) c t using 1
        simp [expSum, Fin.sum_univ_succ, a', d]
      obtain ⟨y, hy, _, hyzero⟩ := exists_ordered_derivative_zeros g (expSum a' d)
        hgderiv x hx hgzero
      have ha' : Function.Injective a' := fun i j hij ↦
        Fin.succ_inj.mp (ha (by simpa [a'] using hij))
      have hd : d = 0 := ih a' d y ha' hy hyzero
      have htail : ∀ j : Fin n, c j.succ = 0 := by
        intro j
        have hj := congrFun hd j
        change c j.succ * (a j.succ - a 0) = 0 at hj
        apply (mul_eq_zero.mp hj).resolve_right
        intro heq
        have hindex := ha (sub_eq_zero.mp heq)
        exact Fin.succ_ne_zero j hindex
      have hhead : c 0 = 0 := by
        have h := hz 0
        simpa [expSum, Fin.sum_univ_succ, htail, Real.exp_ne_zero] using h
      ext j
      exact Fin.cases hhead htail j

/-- A continuous function with zero integral against a positive finite measure
of nonzero mass on an interval has a zero in that interval. -/
private theorem exists_zero_of_setIntegral_eq_zero
    (μ : Measure ℝ) [IsFiniteMeasure μ] (l u : ℝ) (f : ℝ → ℝ)
    (hmass : μ (Set.Icc l u) ≠ 0) (hf : ContinuousOn f (Set.Icc l u))
    (hzero : ∫ t in Set.Icc l u, f t ∂μ = 0) :
    ∃ t ∈ Set.Icc l u, f t = 0 := by
  have hμ : μ.restrict (Set.Icc l u) ≠ 0 := fun h ↦ hmass (Measure.restrict_eq_zero.mp h)
  have hint : Integrable f (μ.restrict (Set.Icc l u)) := hf.integrableOn_Icc
  have hnull : (μ.restrict (Set.Icc l u)) (Set.Icc l u)ᶜ = 0 := by simp
  have havg : ⨍ t in Set.Icc l u, f t ∂μ = 0 := by
    rw [average_eq, hzero, smul_zero]
  obtain ⟨x, hx, hfx⟩ := exists_notMem_null_le_average hμ hint hnull
  obtain ⟨y, hy, hfy⟩ := exists_notMem_null_average_le hμ hint hnull
  have hx' : x ∈ Set.Icc l u := by simpa using hx
  have hy' : y ∈ Set.Icc l u := by simpa using hy
  rw [havg] at hfx hfy
  exact isPreconnected_Icc.intermediate_value hx' hy' hf ⟨hfx, hfy⟩

/-- A finite linear combination of arbitrary real powers. -/
private def powerSum {n : ℕ} (a c : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, c i * t ^ a i

/-- Columns integrate the real powers over separated intervals against finite
positive measures. Positivity is intrinsic in the type `Measure`. -/
def intervalMomentMatrix {n : ℕ} (a l u : Fin n → ℝ) (μ : Fin n → Measure ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ∫ t in Set.Icc (l j) (u j), t ^ a i ∂μ j

/--
The integrated generalized-power matrix is nonsingular for any finite positive
measures with nonzero mass on strictly separated compact positive intervals.
This proves the moment-matrix mechanism without assuming determinant sign or
invertibility. A zero linear combination of columns supplies one function zero
in each interval; the Rolle induction `expSum_coefficients_zero`, in the
variable `log t`, then forces all coefficients to vanish.
-/
theorem intervalMomentMatrix_det_ne_zero {n : ℕ} (a l u : Fin n → ℝ)
    (μ : Fin n → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    (ha : Function.Injective a) (hl : ∀ j, 0 < l j)
    (hsep : ∀ i j, i < j → u i < l j)
    (hmass : ∀ j, μ j (Set.Icc (l j) (u j)) ≠ 0) :
    (intervalMomentMatrix a l u μ).det ≠ 0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro c d hcd
  dsimp only at hcd
  have hzero : (intervalMomentMatrix a l u μ).vecMul (c - d) = 0 := by
    rw [Matrix.sub_vecMul, hcd, sub_self]
  have hroots : ∀ j, ∃ t ∈ Set.Icc (l j) (u j), powerSum a (c - d) t = 0 := by
    intro j
    have hc (i : Fin n) : ContinuousOn (fun t ↦ (c - d) i * t ^ a i) (Set.Icc (l j) (u j)) :=
      continuousOn_const.mul
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le (hl j) ht.1).ne')
    apply exists_zero_of_setIntegral_eq_zero (μ j) (l j) (u j) _ (hmass j)
      (continuousOn_finsetSum _ fun i _ ↦ hc i)
    rw [integral_finsetSum _ fun i _ ↦ (hc i).integrableOn_Icc]
    simp only [integral_const_mul]
    exact congrFun hzero j
  choose x hx hroot using hroots
  have hxmono : StrictMono x := by
    intro i j hij
    exact lt_of_le_of_lt (hx i).2 (lt_of_lt_of_le (hsep i j hij) (hx j).1)
  have hxpos : ∀ j, 0 < x j := fun j ↦ lt_of_lt_of_le (hl j) (hx j).1
  have hcoeff : c - d = 0 := by
    refine expSum_coefficients_zero n a (c - d) (fun j ↦ Real.log (x j)) ha
      (fun i j hij ↦ Real.log_lt_log (hxpos i) (hxmono hij)) fun j ↦ ?_
    rw [← hroot j]
    unfold expSum powerSum
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_def_of_pos (hxpos j), mul_comm (Real.log (x j))]
  exact sub_eq_zero.mp hcoeff

/-- The moment matrix `B_ij = ∫ t^{a_i} β_j(t) dt` of Lemma A.1, against bump profiles `β_j`. -/
@[expose] def bumpMomentMatrix {n : ℕ} (a : Fin n → ℝ) (β : Fin n → ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j ↦ ∫ t, t ^ a i * β j t

/--
Lemma A.1: the ordered bump moment matrix is nonsingular. The bump hypotheses
are stated using explicit separated compact intervals; continuity suffices, so
smoothness is unnecessary. All finite sizes and arbitrary distinct real
exponents are covered.
-/
theorem bumpMomentMatrix_det_ne_zero {n : ℕ} (a l u : Fin n → ℝ)
    (β : Fin n → ℝ → ℝ) (ha : Function.Injective a)
    (hl : ∀ j, 0 < l j) (hsep : ∀ i j, i < j → u i < l j)
    (hcont : ∀ j, Continuous (β j)) (hnonneg : ∀ j t, 0 ≤ β j t)
    (hnonzero : ∀ j, ∃ t, β j t ≠ 0)
    (hsupp : ∀ j, Function.support (β j) ⊆ Set.Icc (l j) (u j)) :
    (bumpMomentMatrix a β).det ≠ 0 := by
  have hcompact : ∀ j, HasCompactSupport (β j) := fun j ↦
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hsupp j)
  have hintegrable : ∀ j, Integrable (β j) := fun j ↦
    (hcont j).integrable_of_hasCompactSupport (hcompact j)
  have hout : ∀ j t, t ∉ Set.Icc (l j) (u j) → β j t = 0 := by
    intro j t ht
    by_contra h
    exact ht (hsupp j h)
  let μ : Fin n → Measure ℝ := fun j ↦ volume.withDensity (fun t ↦ ENNReal.ofReal (β j t))
  let : ∀ j, IsFiniteMeasure (μ j) := fun j ↦
    isFiniteMeasure_withDensity_ofReal (hintegrable j).2
  have hdensity : ∀ j (f : ℝ → ℝ),
      (∫ t in Set.Icc (l j) (u j), f t ∂μ j) =
        ∫ t in Set.Icc (l j) (u j), β j t * f t := by
    intro j f
    dsimp [μ]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      (hcont j).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun t ↦ ENNReal.ofReal_lt_top) f measurableSet_Icc]
    simp only [ENNReal.toReal_ofReal (hnonneg j _), smul_eq_mul]
  have hmass : ∀ j, μ j (Set.Icc (l j) (u j)) ≠ 0 := by
    intro j hzero
    have hr : (μ j).restrict (Set.Icc (l j) (u j)) = 0 :=
      Measure.restrict_eq_zero.mpr hzero
    have heq := hdensity j (fun _ ↦ (1 : ℝ))
    rw [hr, integral_zero_measure] at heq
    simp only [mul_one] at heq
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hout j)] at heq
    obtain ⟨t, ht⟩ := hnonzero j
    have hpos : 0 < ∫ t, β j t := (hcont j).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hcompact j) (hnonneg j) ht
    linarith
  have hmatrix : bumpMomentMatrix a β = intervalMomentMatrix a l u μ := by
    ext i j
    change (∫ t, t ^ a i * β j t) = ∫ t in Set.Icc (l j) (u j), t ^ a i ∂μ j
    rw [hdensity]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by rw [hout j t ht, zero_mul])]
    exact integral_congr_ae (.of_forall fun t ↦ mul_comm _ _)
  rw [hmatrix]
  exact intervalMomentMatrix_det_ne_zero a l u μ ha hl hsep hmass

end NavierStokes.PowerMomentMatrix
