/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.RemainderTendency
public import BoussinesqBlowup.Boundary.Stability.SplitHistory
import PDE.Analysis.Calculus.ParametricIntegral.RightDerivative
import PDE.Analysis.MeasureTheory.Lp.RadialPower.NearFarIntegrable
import BoussinesqBlowup.Boundary.FiniteRank.WellPosedSplit
import BoussinesqBlowup.Boundary.FiniteRank.KernelJets
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import BoussinesqBlowup.Boundary.Stability.VelocityModes

/-!
# The strain components of `E₄` along their ODEs

## Motivation

Four of the sixteen components of the energy are strains: integrals of `ω₁`, `η₁` or `ω` against
the kernel `f_*` over the quadrant. Do they solve the ordinary differential equations that
Lemma A.2 asks for? This module proves it along every split of an admissible history (step 3 of
the outline, the energy; question `bb-steps`).

## The idea

The four strain scalars of `E₄`, `c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)`, `c_ω(ω)` and `c_ω(η₁)`, solve
their ODEs (5.68), (5.79) from the right at every time of `[ε, T₀)`, for every split of an
admissible history. The pairings `⟨W₁ⱼ, q f_*⟩` converge (`|W₁| ≲ x₁ |x|²` near the origin by
Lemma 4.7, `W₁ = -W̄` and `W̄` decays in the far field), they are continuous in time, and they
are differentiated from the right under the integral sign: the right time derivative of `W₁ⱼ` is
the modified tendency, which vanishes outside a disc and is `O(x₁)` on it uniformly in time, so
`C |y|⁻¹ 1_{|y| < R}` dominates. The pairing of the modified tendency is then (5.68) by
`FrozenProfile.strainPairing_modifiedTendency_omega` and
`FrozenProfile.strainPairing_modifiedTendency_eta`, and the strain of the full perturbation adds
the strain response of the finite-rank part, (5.74)-(5.79).

The strain response is a sum of scalar Duhamel integrals of the kernels `k_m = c_ω(ω̂_m)`. Each
kernel is the integral of its derivative plus a jump at the stopping time, so the right
derivative of the response exists at every time, the stopping times included.

## Main results

* `Certificates.hasDerivWithJump_kernel`: the strain kernels of the modes are integrals of their
  derivatives with the jump of the strain at the stopping time (all bundles, all modes).
* `SplitHistory.IsSplit.exists_abs_remainder_le`: Lemma 4.7 along the split,
  `|W₁(t, x)| ≤ K min(x₁ |x|², 1)` on the quadrant with one constant on `[0, T₀]` (all splits of
  admissible histories; `K` is not computed).
* `SplitHistory.IsSplit.integrableOn_strainPairing`: the pairings converge (the same scope, all
  weights `q` continuous on the quadrant with `|q| ≤ 1`).
* `SplitHistory.IsSplit.continuousOn_scalarFunctional`: the six scalars are continuous in time
  (the same scope).
* `SplitHistory.IsSplit.hasDerivWithinAt_strainPairing`: the right derivative of the pairings is
  the pairing of the modified tendency (the same scope).
* `SplitHistory.IsSplit.solvesAlongPaths_strainRemainder` (`c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)`,
  `c_ω(η₁)`) and `SplitHistory.IsSplit.solvesAlongPaths_strainPerturbation` (`c_ω(ω)`): the four
  strain components solve their ODEs from the right on `[ε, T₀]` (the same scope).

## Relations

The bounds of the modified tendency are `SplitHistory.IsSplit.exists_abs_modifiedTendency_le` and
`SplitHistory.IsSplit.hasDerivWithinAt_remainder_modifiedTendency`
(`Stability/RemainderTendency.lean`). The pairings and the identities (5.68) are from
`Stability/StrainPairing.lean` and `Stability/StrainOde.lean`. The strain of the finite-rank part
is `FiniteRankData.SeparatedVorticity.strainAtOrigin_finiteRankPart`
(`FiniteRank/Representation.lean`), the jumps of the kernels use
`FiniteRankData.SeparatedSolution.jump_component_eq` (`FiniteRank/KernelJets.lean`), and the
continuity of the energy is from `FiniteRank/WellPosedSplit.lean`. The differentiation under the
integral sign from the right is of PDEAtlas.

`SplitHistory.IsSplit.solvesAlongPaths` (`Stability/ComponentCharacteristics.lean`) uses the two
theorems for the scalars of index `0` to `3`. For 3D Euler,
`EulerBlowup/Boundary/Stability/ScalarBounds.lean` and
`EulerBlowup/Boundary/Stability/StrainScalars.lean` use `Certificates.hasDerivWithJump_kernel`.

## What stays open

Nothing in this module beyond its hypotheses (`P.Spec`, the bundle, an admissible history and a
split). The equations are proved on `[ε, T₀]` for `ε > 0`; nothing is said at `t = 0`. The
forcings are not bounded here: their bounds are in `Stability/ScalarComponents.lean`.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.68), (5.74)-(5.79), Lemma 4.7
  and Lemma A.2.
-/

@[expose] public noncomputable section

open EuclideanSpace (abs_apply_le_norm)
namespace Boussinesq.BoundaryBlowup

open Set Filter MeasureTheory Metric PDE.Hyperbolic.Transport PDE.Analysis.Evolution
open HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {k : ℕ} {α : ℝ≥0}
  {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}

/-! ### Integrability on the quadrant -/

/-- A function on the quadrant bounded on a disc and by `C |y|^(b - 3)`, `b < 1`, outside it is
integrable. -/
private theorem integrableOn_quadrant_of_le {g : ℝ^2 → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict quadrant)) {R C₁ C₂ b : ℝ} (hR : 0 < R)
    (hb : b < 1) (hnear : ∀ y ∈ quadrant, ‖y‖ < R → |g y| ≤ C₁)
    (hfar : ∀ y ∈ quadrant, R ≤ ‖y‖ → |g y| ≤ C₂ * ‖y‖ ^ (b - 3)) :
    IntegrableOn g quadrant := by
  have hRp : 0 ≤ R ^ (b - 3) := Real.rpow_nonneg hR.le _
  have hRp' : 0 ≤ R ^ (3 - b) := Real.rpow_nonneg hR.le _
  have hfar' : ∀ y ∈ quadrant, R ≤ ‖y‖ → |g y| ≤ |C₂| * ‖y‖ ^ (b - 3) := fun y hy hyR ↦
    (hfar y hy hyR).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  refine integrableOn_of_norm_le_rpow_near_far (μ := volume) (a := 0) (b := 3 - b)
    (A := |C₁| + |C₂| * R ^ (b - 3)) (C := |C₂| + |C₁| * R ^ (3 - b))
    isOpen_quadrant.measurableSet hg (by simp) (by simp) (by simp; linarith)
    (fun y hy _ _ ↦ ?_) (fun y hy hy1 ↦ ?_)
  · rw [Real.norm_eq_abs, neg_zero, Real.rpow_zero, mul_one]
    rcases lt_or_ge ‖y‖ R with hyR | hyR
    · exact (hnear y hy hyR).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hRp)))
    · exact (hfar' y hy hyR).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR hyR (by linarith)) (abs_nonneg _)).trans
        (le_add_of_nonneg_left (abs_nonneg _)))
  · have hy0 : 0 < ‖y‖ := zero_lt_one.trans_le hy1
    have hyp : 0 ≤ ‖y‖ ^ (b - 3) := Real.rpow_nonneg hy0.le _
    rw [Real.norm_eq_abs, neg_sub, add_mul]
    rcases lt_or_ge ‖y‖ R with hyR | hyR
    · have hR1 : R ^ (3 - b) * R ^ (b - 3) = 1 := by
        rw [← Real.rpow_add hR, show 3 - b + (b - 3) = (0 : ℝ) by ring, Real.rpow_zero]
      have hle : R ^ (b - 3) ≤ ‖y‖ ^ (b - 3) :=
        Real.rpow_le_rpow_of_nonpos hy0 hyR.le (by linarith)
      calc |g y| ≤ |C₁| := (hnear y hy hyR).trans (le_abs_self _)
        _ = |C₁| * R ^ (3 - b) * R ^ (b - 3) := by rw [mul_assoc, hR1, mul_one]
        _ ≤ |C₁| * R ^ (3 - b) * ‖y‖ ^ (b - 3) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (abs_nonneg _) hRp')
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hyp)
    · exact (hfar' y hy hyR).trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (abs_nonneg _) hRp') hyp))

/-! ### The strain kernels of the modes -/

/-- **The strain kernels are primitives with the jump of the strain**: `k_m(τ) = c_ω(ω̂_m(τ))` is
the integral of its derivative plus `c_ω((F̂_m(T_m) - F̂_m(T_m⁻))_ω)` after the stopping time, from
the separated representation of the modes. -/
theorem Certificates.hasDerivWithJump_kernel (C : Certificates P D B) (m : D.Mode) :
    PDE.Analysis.Evolution.HasDerivWithJump (D.kernel none m) (deriv (D.kernel none m))
      (D.stoppingTime m) (strainAtOrigin (D.jump m).omega) := by
  obtain ⟨R, hfield, hcoef, hstrain, -⟩ := C.separated.exists_separated
  choose J hJ using hcoef.hasDerivWithJump
  set Rv := R.toSeparatedVorticity hstrain
  have h1 := Rv.hasDerivWithJump_kernel none m (φ' := fun n ↦ deriv (R.coeff m n)) (J := J m)
    fun n ↦ hJ m n
  have hjump : (∑ n, D.linearFunctional none (Rv.field m n) • J m n) =
      strainAtOrigin (D.jump m).omega := by
    have he : (D.jump m).omega = ∑ n, J m n • (R.field m n).omega := by
      funext x
      have := FiniteRankData.SeparatedSolution.jump_component_eq (R := R) C.spaceTime hcoef hJ m 0 x
      simp only [PerturbationState.component_zero] at this
      rw [this, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [he, strainAtOrigin_sum_smul _ _ _ fun n _ ↦ hstrain m n]
    simp only [FiniteRankData.linearFunctional, smul_eq_mul, Rv, mul_comm]
    rfl
  obtain ⟨Sc, hSc, hdiff⟩ := hcoef.differentiableAt
  rw [← hjump]
  refine h1.congr_of_countable hSc fun τ hτ hτS ↦ ?_
  have hk : D.kernel none m =
      fun τ ↦ ∑ n, D.linearFunctional none (Rv.field m n) • Rv.coeff m n τ :=
    funext fun τ ↦ by rw [Rv.kernel_eq]; simp only [smul_eq_mul, mul_comm]
  have hd : HasDerivAt (D.kernel none m)
      (∑ n, D.linearFunctional none (Rv.field m n) • deriv (R.coeff m n) τ) τ := by
    rw [hk]
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    have := (hdiff m n τ hτ hτS).hasDerivAt.const_smul (D.linearFunctional none (Rv.field m n))
    exact this
  exact hd.deriv.symm

/-! ### The pairings along a split -/

namespace SplitHistory.IsSplit

variable {S : SplitHistory P D}

/-- The modified tendency of the split at the time `t`. -/
local notation "𝕋" S:max t:max => P.modifiedTendency D.approx (SplitHistory.remainder S t)
  (SplitHistory.perturbation S t) (SplitHistory.finiteRankPart S t) (SplitHistory.residual S t)
  (SplitHistory.remainderStream S t) (SplitHistory.stream S t)

/-- **Lemma 4.7 along the split**: `|W₁(t, x)| ≤ K min(x₁ |x|², 1)` on the quadrant with one
constant for `t ∈ [0, T₀]`. -/
theorem exists_abs_remainder_le (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T) :
    ∃ K, ∀ t ∈ Icc 0 S.horizon, ∀ i, ∀ x ∈ quadrant,
      |(S.remainder t).component i x| ≤ K * min (x 0 * ‖x‖ ^ 2) 1 := by
  obtain ⟨R, hfield, hcoef, hstrain, hstream⟩ := C.separated.exists_separated
  obtain ⟨ρ, hρ⟩ := h.exists_support hT₀
  exact exists_abs_finiteRankRemainder_le_of_normalizedSolution hP R hfield hcoef hstrain hstream
    C.spaceTime (hP.originJet_modeRange_eq_zero (C.approximation hP)) h.solution hT₀
    (fun t ht ↦ h.contDiff_vorticity (Icc_subset_lifeSpan hT₀ ht))
    (fun t ht ↦ h.contDiff_temperature (Icc_subset_lifeSpan hT₀ ht)) (h.jets_Icc hT₀)
    (fun t ht ↦ h.origin t (Icc_subset_lifeSpan hT₀ (Ioo_subset_Icc_self ht)) ht.1)
    (fun t ht ↦ h.symmetric (Icc_subset_lifeSpan hT₀ ht)) hρ h.energy₁_zero_lt_top hS.eq_sub
    hS.continuousOn_coefficient

/-- The vorticity and the horizontal temperature gradient of the profile decay like
`⟨x⟩^e` with `-2 < e < 0`. -/
private theorem exists_abs_state_le (hP : P.Spec) (j : Fin 2) :
    ∃ C₀ e : ℝ, -2 < e ∧ e < 0 ∧ ∀ y ∈ upperHalfPlane,
      |P.state.component j.castSucc y| ≤ C₀ * (1 + ‖y‖) ^ e := by
  have hα := hP.farFieldExponent_mem
  simp only [mem_Ioo] at hα
  fin_cases j
  · obtain ⟨C₀, hC₀⟩ := hP.vorticity_decay
    refine ⟨C₀, P.farFieldExponent, by linarith, by linarith, fun y hy ↦ ?_⟩
    have hb := hC₀ 0 (by norm_num) y hy
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at hb
    exact hb
  · obtain ⟨C₀, hC₀⟩ := hP.temperature_decay
    refine ⟨C₀, 2 * P.farFieldExponent, by linarith, by linarith, fun y hy ↦ ?_⟩
    have hb := hC₀ 1 (by norm_num) y hy
    rw [norm_iteratedFDeriv_one, Nat.cast_one] at hb
    have he : 1 + 2 * P.farFieldExponent - 1 = 2 * P.farFieldExponent := by ring
    rw [he] at hb
    change |P.state.eta y| ≤ _
    rw [P.state_eta_eqOn hy]
    have h1 := (fderiv ℝ P.temperature y).le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
    rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans hb

/-- **The strain pairings of `W₁` converge**: `q f_* W₁ⱼ(t)` is integrable on the quadrant for
`j = ω, η`, every weight `q` continuous on the quadrant with `|q| ≤ 1` and `t ∈ [0, T₀]`. -/
theorem integrableOn_strainPairing (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {q : ℝ^2 → ℝ} (hq : ContinuousOn q quadrant) (hq1 : ∀ y, |q y| ≤ 1) (j : Fin 2) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) :
    IntegrableOn (fun y ↦ q y * strainKernel y * (S.remainder t).component j.castSucc y)
      quadrant := by
  obtain ⟨K, hK⟩ := hS.exists_abs_remainder_le hP C h hT₀
  obtain ⟨ρ, hρ⟩ := h.exists_support hT₀
  obtain ⟨C₀, e, he2, he0, hdec⟩ := exists_abs_state_le hP j
  set R := max (max ρ (2 * B.spaceTime.support)) 0 + 1 with hR
  have hR0 : 0 < R := by positivity
  have hcont : ContinuousOn (fun y ↦ (S.remainder t).component j.castSucc y) quadrant :=
    (hS.continuousOn_remainder hP C h hT₀ j.castSucc).comp
      (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ ⟨hy.2, ht⟩
  have hmeas : AEStronglyMeasurable
      (fun y ↦ q y * strainKernel y * (S.remainder t).component j.castSucc y)
      (volume.restrict quadrant) :=
    ((hq.mul continuousOn_strainKernel).mul hcont).aestronglyMeasurable
      isOpen_quadrant.measurableSet
  have hyK : ∀ y ∈ quadrant, |q y * strainKernel y * (S.remainder t).component j.castSucc y| ≤
      (‖y‖ ^ 2)⁻¹ * |(S.remainder t).component j.castSucc y| := fun y hy ↦ by
    rw [abs_mul, abs_mul]
    calc |q y| * |strainKernel y| * |(S.remainder t).component j.castSucc y|
        ≤ 1 * (‖y‖ ^ 2)⁻¹ * |(S.remainder t).component j.castSucc y| := by
          gcongr
          · exact hq1 y
          · exact abs_strainKernel_le hy
      _ = _ := by ring
  refine integrableOn_quadrant_of_le hmeas hR0 (b := 1 + e) (by linarith) (C₁ := |K| * R)
    (C₂ := |C₀|) (fun y hy hyR ↦ ?_) (fun y hy hyR ↦ ?_)
  · have hn : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
    refine (hyK y hy).trans ?_
    have h1 := hK t ht j.castSucc y hy
    have hm0 : 0 ≤ min (y 0 * ‖y‖ ^ 2) 1 := le_min (by have := hy.1; positivity) zero_le_one
    have h2 : K * min (y 0 * ‖y‖ ^ 2) 1 ≤ |K| * (y 0 * ‖y‖ ^ 2) := by
      calc K * min (y 0 * ‖y‖ ^ 2) 1 ≤ |K| * min (y 0 * ‖y‖ ^ 2) 1 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hm0
        _ ≤ |K| * (y 0 * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
    have hy0 : y 0 ≤ ‖y‖ := (le_abs_self _).trans (abs_apply_le_norm y 0)
    calc (‖y‖ ^ 2)⁻¹ * |(S.remainder t).component j.castSucc y|
        ≤ (‖y‖ ^ 2)⁻¹ * (|K| * (y 0 * ‖y‖ ^ 2)) := by gcongr; exact h1.trans h2
      _ = |K| * y 0 := by field_simp
      _ ≤ |K| * R := by gcongr; linarith
  · have hn : 0 < ‖y‖ := hR0.trans_le hyR
    have hfar := finiteRankRemainder_eq_neg hρ C.spaceTime.support.2 hS.eq_sub ht j.castSucc hy.2
      (show max ρ (2 * B.spaceTime.support) < ‖y‖ by
        have := le_max_left (max ρ (2 * B.spaceTime.support)) 0
        linarith)
    refine (hyK y hy).trans ?_
    rw [hfar, abs_neg]
    have h1 : (1 + ‖y‖) ^ e ≤ ‖y‖ ^ e :=
      Real.rpow_le_rpow_of_nonpos hn (by linarith) he0.le
    have h2 : (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ e = ‖y‖ ^ (1 + e - 3) := by
      rw [show 1 + e - 3 = e + (-2 : ℝ) by ring, Real.rpow_add hn, Real.rpow_neg hn.le,
        Real.rpow_two]
      ring
    calc (‖y‖ ^ 2)⁻¹ * |P.state.component j.castSucc y|
        ≤ (‖y‖ ^ 2)⁻¹ * (|C₀| * ‖y‖ ^ e) := by
          gcongr
          exact (hdec y hy.2).trans (mul_le_mul (le_abs_self _) h1 (by positivity)
            (abs_nonneg _))
      _ = |C₀| * ‖y‖ ^ (1 + e - 3) := by rw [← h2]; ring

/-- **The scalars of `E₄` are continuous in time** along the split, on `[0, T₀]`: the split is
energy-regular (`IsEnergyRegularOn`). -/
theorem continuousOn_scalarFunctional (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    (l : Fin 6) :
    ContinuousOn (fun t ↦ scalarFunctional (S.remainder t) (S.perturbation t) l)
      (Icc 0 S.horizon) := by
  obtain ⟨R, hfield, hcoef, hstrain, hstream⟩ := C.separated.exists_separated
  obtain ⟨ρ, hρ⟩ := h.exists_support hT₀
  have hω : ∀ t ∈ Icc 0 S.horizon, ContDiff ℝ 3 fun y ↦ S.sol.vorticity y t :=
    fun t ht ↦ h.contDiff_vorticity (Icc_subset_lifeSpan hT₀ ht)
  have hθ : ∀ t ∈ Icc 0 S.horizon, ContDiff ℝ 4 fun y ↦ S.sol.temperature y t :=
    fun t ht ↦ h.contDiff_temperature (Icc_subset_lifeSpan hT₀ ht)
  have hsym := fun t (ht : t ∈ Icc 0 S.horizon) ↦ h.symmetric (Icc_subset_lifeSpan hT₀ ht)
  have hjet := tendsto_iteratedFDeriv_finiteRankRemainder hP R hfield hcoef hstrain hstream
    C.spaceTime (hP.originJet_modeRange_eq_zero (C.approximation hP)) h.solution hT₀ hω hθ
    (h.jets_Icc hT₀)
    (fun t ht ↦ h.origin t (Icc_subset_lifeSpan hT₀ (Ioo_subset_Icc_self ht)) ht.1) hsym hρ
    h.energy₁_zero_lt_top hS.eq_sub hS.continuousOn_coefficient
  have hE := isEnergyRegularOn_of_solution hP h.solution.regularity hT₀
    (fun t ht ↦ (hsym t ht).vorticity_odd) hρ
    (fun m τ j x hτ hx hL ↦ C.spaceTime.support.2 m τ j x hτ hx hL) hS.eq_sub
    (differentiableOn_finiteRankRemainder hP R hfield hω hθ hS.eq_sub hS.continuousOn_coefficient)
    (eventually_finiteRankRemainder_sub_le hP R hfield hω hθ (h.jets_Icc hT₀) hsym hρ
      (fun m τ j x hτ hx hL ↦ C.spaceTime.support.2 m τ j x hτ hx hL)
      (fun m _ j _ hτ hx0 hx1 ↦ C.spaceTime.solution_component_eq_zero_of_axis m j hτ hx0 hx1)
      hS.eq_sub hS.continuousOn_coefficient hjet)
    (continuousOn_originLimit_perturbation hP R hfield hω hθ hS.eq_sub
      hS.continuousOn_coefficient hjet 1 0 1)
    (continuousOn_originLimit_perturbation hP R hfield hω hθ hS.eq_sub
      hS.continuousOn_coefficient hjet 0 0 1)
  intro t ht
  obtain ⟨Cv, hCv⟩ := (hE.mono_radius (le_max_left _ 1)).exists_value_sub_le
    (lt_of_lt_of_le one_pos (le_max_right _ _)) (.scalar l) ht
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε' : 0 < ε / (2 * (|Cv| + 1)) := by positivity
  filter_upwards [hCv _ hε'] with s hs
  have h1 := hs () (mem_univ _)
  rw [Real.dist_eq]
  calc |scalarFunctional (S.remainder s) (S.perturbation s) l -
        scalarFunctional (S.remainder t) (S.perturbation t) l|
      ≤ Cv * (ε / (2 * (|Cv| + 1))) := h1
    _ ≤ |Cv| * (ε / (2 * (|Cv| + 1))) := mul_le_mul_of_nonneg_right (le_abs_self _) hε'.le
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg Cv]

/-- **The right time derivative of a strain pairing** of `ω₁` or `η₁`: at every `s ∈ (0, T₀)`,
`τ ↦ ⟨W₁ⱼ(τ), q f_*⟩` has the right derivative `⟨∂ₜ⁺W₁ⱼ(s), q f_*⟩`, the pairing of the modified
tendency, which converges; the weight `q` is continuous on the quadrant with `|q| ≤ 1`. Proof:
differentiation under the integral sign from the right, with the domination
`C |y|⁻¹ 1_{|y| < R}` from `exists_abs_modifiedTendency_le`. -/
theorem hasDerivWithinAt_strainPairing (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {q : ℝ^2 → ℝ} (hq : ContinuousOn q quadrant) (hq1 : ∀ y, |q y| ≤ 1) (j : Fin 2) {s : ℝ}
    (hs : 0 < s) (hsT : s < S.horizon) :
    IntegrableOn (fun y ↦ q y * strainKernel y * (𝕋 S s) j.castSucc y) quadrant ∧
      HasDerivWithinAt (fun τ ↦ strainPairing q ((S.remainder τ).component j.castSucc))
        (strainPairing q ((𝕋 S s) j.castSucc)) (Ici s) s := by
  set δ := (S.horizon - s) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hsδ : s + δ < S.horizon := by rw [hδdef]; linarith
  obtain ⟨K, R, hK0, hR0, hKb⟩ := hS.exists_abs_modifiedTendency_le hP C h hT₀ hs
    (b := s + δ) (by linarith) hsδ
  have hq0 : MeasurableSet quadrant := isOpen_quadrant.measurableSet
  have hmem : ∀ τ ∈ Icc s (s + δ), τ ∈ Icc 0 S.horizon := fun τ hτ ↦
    ⟨hs.le.trans hτ.1, hτ.2.trans hsδ.le⟩
  have hcont : ∀ τ ∈ Icc 0 S.horizon,
      ContinuousOn (fun y ↦ (S.remainder τ).component j.castSucc y) quadrant := fun τ hτ ↦
    (hS.continuousOn_remainder hP C h hT₀ j.castSucc).comp
      (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ ⟨hy.2, hτ⟩
  refine PDE.Analysis.hasDerivWithinAt_integral_of_dominated_of_right_deriv_le
    (μ := volume.restrict quadrant)
    (F := fun τ y ↦ q y * strainKernel y * (S.remainder τ).component j.castSucc y)
    (F' := fun τ y ↦ q y * strainKernel y * (𝕋 S τ) j.castSucc y)
    (bound := fun y ↦ K * (ball (0 : ℝ^2) (R + 1)).indicator (fun y ↦ ‖y‖⁻¹) y) hδ
    (fun τ hτ ↦ ((hq.mul continuousOn_strainKernel).mul
      (hcont τ (hmem τ hτ))).aestronglyMeasurable hq0)
    (hS.integrableOn_strainPairing hP C h hT₀ hq hq1 j ⟨hs.le, hsT.le⟩) ?_ ?_ ?_
    ((integrableOn_indicator_ball_inv_norm (R + 1)).const_mul K)
  · refine (ae_restrict_iff' hq0).2 (Eventually.of_forall fun y hy ↦ ?_)
    have h1 := (hS.continuousOn_remainder hP C h hT₀ j.castSucc).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (s := Icc s (s + δ)) (t := upperHalfPlane ×ˢ Icc 0 S.horizon) (f := fun τ ↦ (y, τ))
      fun τ hτ ↦ ⟨hy.2, hmem τ hτ⟩
    exact continuousOn_const.mul h1
  · refine (ae_restrict_iff' hq0).2 (Eventually.of_forall fun y hy τ hτ ↦ ?_)
    exact (hS.hasDerivWithinAt_remainder_modifiedTendency hP C h hT₀ (hs.trans_le hτ.1)
      (hτ.2.trans hsδ) hy.2 _).const_mul _
  · refine (ae_restrict_iff' hq0).2 (Eventually.of_forall fun y hy τ hτ ↦ ?_)
    have hτI : τ ∈ Icc s (s + δ) := Ico_subset_Icc_self hτ
    obtain ⟨hb, hz⟩ := hKb τ hτI y hy j
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hyR : R < ‖y‖
    · rw [hz hyR, abs_zero, mul_zero]
      exact mul_nonneg hK0 (indicator_nonneg (fun _ _ ↦ inv_nonneg.2 (norm_nonneg _)) _)
    push Not at hyR
    have hn : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
    rw [indicator_of_mem (mem_ball_zero_iff.2 (by linarith))]
    have hy0 : y 0 ≤ ‖y‖ := (le_abs_self _).trans (abs_apply_le_norm y 0)
    calc |q y| * |strainKernel y| * |(𝕋 S τ) j.castSucc y|
        ≤ 1 * (‖y‖ ^ 2)⁻¹ * (K * ‖y‖) := by
          gcongr
          · exact hq1 y
          · exact abs_strainKernel_le hy
          · exact hb.trans (mul_le_mul_of_nonneg_left hy0 hK0)
      _ = K * ‖y‖⁻¹ := by field_simp

/-- **The strain scalars of `W₁` along their ODEs** (5.68): `c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)` and
`c_ω(η₁)` (indices `0`, `1`, `3`) solve their ODEs from the right on `[ε, T₀]`, `ε > 0`, with the
dampings `-c̄_ω^N`, `-2 c̄_ω^N` and the forcings of the bootstrap. These are three of the sixteen
equations of Lemma A.2. Proof: the right derivative of the pairing
(`hasDerivWithinAt_strainPairing`) and the identities (5.68) for the pairing of the modified
tendency. -/
theorem solvesAlongPaths_strainRemainder (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {ε : ℝ} (hε : 0 < ε) (l : Fin 6) (hl : l = 0 ∨ l = 1 ∨ l = 3) :
    SolvesAlongPaths (EnergyComponent.scalar l).domain (P.componentDamping D B (.scalar l))
      (S.componentForcing B (.scalar l))
      (fun p t ↦ (EnergyComponent.scalar l).value (S.remainder t) (S.perturbation t) p)
      ε S.horizon := by
  refine SolvesAlongPaths.of_hasDerivWithinAt (fun _ _ ↦
    (hS.continuousOn_scalarFunctional hP C h hT₀ l).mono (Icc_subset_Icc_left hε.le))
    fun _ _ s hs ↦ ?_
  have hs0 : 0 < s := hε.trans_le hs.1
  have hsT : s < S.horizon := hs.2
  have hsI : s ∈ Icc 0 S.horizon := ⟨hs0.le, hsT.le⟩
  have hχ : ContinuousOn odeCutoff quadrant := continuous_odeCutoff.continuousOn
  have h1 : ContinuousOn (1 : ℝ^2 → ℝ) quadrant := continuousOn_const
  have h11 : ∀ y, |(1 : ℝ^2 → ℝ) y| ≤ 1 := fun _ ↦ by simp
  change HasDerivWithinAt (fun t ↦ scalarFunctional (S.remainder t) (S.perturbation t) l)
    (-(P.scalarDamping B.strainDamping l) * scalarFunctional (S.remainder s) (S.perturbation s) l +
      P.scalarForcing D B S.remainder S.perturbation S.finiteRankPart S.residual
        S.remainderStream S.stream (fun m ↦ deriv (D.kernel none m))
        (fun m ↦ strainAtOrigin (D.jump m).omega) s l) (Ici s) s
  rcases hl with rfl | rfl | rfl
  · -- `c_ω(ω₁ χ_ode)`
    obtain ⟨hTi, hd⟩ := hS.hasDerivWithinAt_strainPairing hP C h hT₀ hχ abs_odeCutoff_le_one 0
      hs0 hsT
    have key := P.strainPairing_modifiedTendency_omega D.approx (S.remainder s) (S.perturbation s)
      (S.finiteRankPart s) (S.residual s) (S.remainderStream s) (S.stream s)
      (hS.integrableOn_strainPairing hP C h hT₀ hχ abs_odeCutoff_le_one 0 hsI)
      (hS.integrableOn_strainPairing hP C h hT₀ hχ abs_odeCutoff_le_one 1 hsI) hTi
    have hf : (fun t ↦ scalarFunctional (S.remainder t) (S.perturbation t) 0) =
        fun t ↦ -(4 / Real.pi) * strainPairing odeCutoff (S.remainder t).omega :=
      funext fun t ↦ strainAtOrigin_mul_eq _ _
    rw [hf]
    refine (hd.const_mul _).congr_deriv ?_
    change -(4 / Real.pi) * strainPairing odeCutoff
      (P.modifiedTendency D.approx (S.remainder s) (S.perturbation s) (S.finiteRankPart s)
        (S.residual s) (S.remainderStream s) (S.stream s) 0) = _
    rw [key]
    simp only [FrozenProfile.scalarDamping, FrozenProfile.scalarForcing, Matrix.cons_val_zero]
    rw [show scalarFunctional (S.remainder s) (S.perturbation s) 1 =
      -(4 / Real.pi) * strainPairing odeCutoff (S.remainder s).eta from strainAtOrigin_mul_eq _ _,
      show scalarFunctional (S.remainder s) (S.perturbation s) 0 =
      -(4 / Real.pi) * strainPairing odeCutoff (S.remainder s).omega from strainAtOrigin_mul_eq _ _]
    ring
  · -- `c_ω(η₁ χ_ode)`
    obtain ⟨hTi, hd⟩ := hS.hasDerivWithinAt_strainPairing hP C h hT₀ hχ abs_odeCutoff_le_one 1
      hs0 hsT
    have key := P.strainPairing_modifiedTendency_eta D.approx (S.remainder s) (S.perturbation s)
      (S.finiteRankPart s) (S.residual s) (S.remainderStream s) (S.stream s)
      (hS.integrableOn_strainPairing hP C h hT₀ hχ abs_odeCutoff_le_one 1 hsI) hTi
    have hf : (fun t ↦ scalarFunctional (S.remainder t) (S.perturbation t) 1) =
        fun t ↦ -(4 / Real.pi) * strainPairing odeCutoff (S.remainder t).eta :=
      funext fun t ↦ strainAtOrigin_mul_eq _ _
    rw [hf]
    refine (hd.const_mul _).congr_deriv ?_
    change -(4 / Real.pi) * strainPairing odeCutoff
      (P.modifiedTendency D.approx (S.remainder s) (S.perturbation s) (S.finiteRankPart s)
        (S.residual s) (S.remainderStream s) (S.stream s) 1) = _
    rw [key]
    simp only [FrozenProfile.scalarDamping, FrozenProfile.scalarForcing, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [show scalarFunctional (S.remainder s) (S.perturbation s) 1 =
      -(4 / Real.pi) * strainPairing odeCutoff (S.remainder s).eta from strainAtOrigin_mul_eq _ _]
    ring
  · -- `c_ω(η₁)`
    obtain ⟨hTi, hd⟩ := hS.hasDerivWithinAt_strainPairing hP C h hT₀ h1 h11 1 hs0 hsT
    have key := P.strainPairing_modifiedTendency_eta D.approx (S.remainder s) (S.perturbation s)
      (S.finiteRankPart s) (S.residual s) (S.remainderStream s) (S.stream s)
      (hS.integrableOn_strainPairing hP C h hT₀ h1 h11 1 hsI) hTi
    have hf : (fun t ↦ scalarFunctional (S.remainder t) (S.perturbation t) 3) =
        fun t ↦ -(4 / Real.pi) * strainPairing 1 (S.remainder t).eta :=
      funext fun t ↦ strainAtOrigin_eq _
    rw [hf]
    refine (hd.const_mul _).congr_deriv ?_
    change -(4 / Real.pi) * strainPairing 1
      (P.modifiedTendency D.approx (S.remainder s) (S.perturbation s) (S.finiteRankPart s)
        (S.residual s) (S.remainderStream s) (S.stream s) 1) = _
    rw [key]
    simp only [FrozenProfile.scalarDamping, FrozenProfile.scalarForcing, Matrix.cons_val]
    rw [show scalarFunctional (S.remainder s) (S.perturbation s) 3 =
      -(4 / Real.pi) * strainPairing 1 (S.remainder s).eta from strainAtOrigin_eq _]
    ring

/-- **The ODE of `c_ω(ω)` from the right** (5.74)-(5.79): the strain of the full perturbation
(index `2`) solves `f' = λ̄ f + B₂` from the right on `[ε, T₀]`, `ε > 0`, with the strain response
of the finite-rank part in `B₂`; the stopping times are included. Proof: `c_ω(ω)` is `c_ω(ω₁)`
plus the strain of the finite-rank part; the first is differentiated as a pairing, the second
as a sum of Duhamel integrals of the kernels (`Certificates.hasDerivWithJump_kernel`), and the
terms are regrouped as in (5.79). -/
theorem solvesAlongPaths_strainPerturbation (hS : S.IsSplit) (hP : P.Spec)
    (C : Certificates P D B) (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ)
    (hT₀ : S.horizon ∈ lifeSpan T) {ε : ℝ} (hε : 0 < ε) :
    SolvesAlongPaths (EnergyComponent.scalar 2).domain (P.componentDamping D B (.scalar 2))
      (S.componentForcing B (.scalar 2))
      (fun p t ↦ (EnergyComponent.scalar 2).value (S.remainder t) (S.perturbation t) p)
      ε S.horizon := by
  obtain ⟨R, -, -, hstrain, -⟩ := C.separated.exists_separated
  set Rv := R.toSeparatedVorticity hstrain
  have hT := C.spaceTime.stoppingTime_pos
  have hk := C.hasDerivWithJump_kernel
  refine SolvesAlongPaths.of_hasDerivWithinAt (fun _ _ ↦
    (hS.continuousOn_scalarFunctional hP C h hT₀ 2).mono (Icc_subset_Icc_left hε.le))
    fun _ _ t ht ↦ ?_
  have ht0 : 0 < t := hε.trans_le ht.1
  have htT : t < S.horizon := ht.2
  have htI : t ∈ Icc 0 S.horizon := ⟨ht0.le, htT.le⟩
  set a : D.Mode → ℝ → ℝ := fun m s ↦ D.coefficient P (S.remainder s) (S.perturbation s) m
  have hct : ∀ m, ContinuousOn (a m) (Icc 0 t) := fun m ↦
    (hS.continuousOn_coefficient m).mono (Icc_subset_Icc_right htT.le)
  have h1 : ContinuousOn (1 : ℝ^2 → ℝ) quadrant := continuousOn_const
  have h11 : ∀ y, |(1 : ℝ^2 → ℝ) y| ≤ 1 := fun _ ↦ by simp
  -- the strain of `ω₁`
  obtain ⟨hTi, hd⟩ := hS.hasDerivWithinAt_strainPairing hP C h hT₀ h1 h11 0 ht0 htT
  have key := P.strainPairing_modifiedTendency_omega D.approx (S.remainder t) (S.perturbation t)
    (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t)
    (hS.integrableOn_strainPairing hP C h hT₀ h1 h11 0 htI)
    (hS.integrableOn_strainPairing hP C h hT₀ h1 h11 1 htI) hTi
  have hf₁ : (fun τ ↦ strainAtOrigin (S.remainder τ).omega) =
      fun τ ↦ -(4 / Real.pi) * strainPairing 1 (S.remainder τ).omega :=
    funext fun τ ↦ strainAtOrigin_eq _
  have hd₁ : HasDerivWithinAt (fun τ ↦ strainAtOrigin (S.remainder τ).omega)
      (P.numericalVorticityRate * strainAtOrigin (S.remainder t).omega +
        (scalarFunctional (S.remainder t) (S.perturbation t) 3 - 4 / Real.pi *
          strainPairing 1 (P.strainForcing D.approx (S.remainder t) (S.perturbation t)
            (S.finiteRankPart t) (S.residual t) (S.remainderStream t) (S.stream t) 0)))
      (Ici t) t := by
    rw [hf₁]
    refine (hd.const_mul _).congr_deriv ?_
    change -(4 / Real.pi) * strainPairing 1
      (P.modifiedTendency D.approx (S.remainder t) (S.perturbation t) (S.finiteRankPart t)
        (S.residual t) (S.remainderStream t) (S.stream t) 0) = _
    rw [key, strainAtOrigin_eq,
      show scalarFunctional (S.remainder t) (S.perturbation t) 3 =
        -(4 / Real.pi) * strainPairing 1 (S.remainder t).eta from strainAtOrigin_eq _]
    ring
  -- the strain response of the finite-rank part
  have hd₂ : HasDerivWithinAt
      (fun τ ↦ ∑ m, ∫ s in 0..τ, a m s * D.kernel none m (τ - s))
      (∑ m, (a m t * D.kernel none m 0 + (∫ s in 0..t, a m s * deriv (D.kernel none m) (t - s)) +
        if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) *
          strainAtOrigin (D.jump m).omega else 0)) (Ici t) t := by
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun m _ ↦
      hasDerivWithinAt_integral_smul_of_hasDerivWithJump (hk m) (hT m)
        (hS.continuousOn_coefficient m) ht0.le htT
    simp only [smul_eq_mul] at h
    exact h
  -- the split of the strain
  have hsplit : ∀ τ ∈ Icc 0 S.horizon, strainAtOrigin (S.perturbation τ).omega =
      strainAtOrigin (S.remainder τ).omega +
        ∑ m, ∫ s in 0..τ, a m s * D.kernel none m (τ - s) := by
    intro τ hτ
    have hcτ : ∀ m, ContinuousOn (a m) (Icc 0 τ) := fun m ↦
      (hS.continuousOn_coefficient m).mono (Icc_subset_Icc_right hτ.2)
    rw [← Rv.strainAtOrigin_finiteRankPart hτ.1 hcτ]
    have he : (S.perturbation τ).omega = fun y ↦ (S.remainder τ).omega y +
        (Boussinesq.BoundaryBlowup.finiteRankPart P D S.remainder S.perturbation τ).omega y := by
      funext y
      have := congrArg (fun W : PerturbationState ↦ W.omega y) (hS.eq_sub τ hτ)
      simp only [PerturbationState.sub_omega, Pi.sub_apply] at this
      change _ = _ + (S.finiteRankPart τ).omega y
      linarith
    have hi₁ : IntegrableOn (fun y ↦ strainKernel y * (S.remainder τ).omega y) quadrant :=
      (hS.integrableOn_strainPairing hP C h hT₀ h1 h11 0 hτ).congr_fun
        (fun y _ ↦ by simp) isOpen_quadrant.measurableSet
    have hi₂ : IntegrableOn (fun y ↦ strainKernel y *
        (Boussinesq.BoundaryBlowup.finiteRankPart P D S.remainder S.perturbation τ).omega y)
        quadrant := by
      have hfr : (Boussinesq.BoundaryBlowup.finiteRankPart P D S.remainder S.perturbation
          τ).omega = ∑ m, (duhamel (a m) (D.solution m) τ).omega := by
        rw [Boussinesq.BoundaryBlowup.finiteRankPart, FiniteRankData.duhamelSum,
          PerturbationState.sum_omega]
      rw [hfr]
      have : (fun y ↦ strainKernel y * (∑ m, (duhamel (a m) (D.solution m) τ).omega) y) =
          fun y ↦ ∑ m, strainKernel y * (duhamel (a m) (D.solution m) τ).omega y := by
        funext y; simp only [Finset.sum_apply, Finset.mul_sum]
      rw [this]
      exact integrable_finsetSum _ fun m _ ↦ Rv.integrableOn_strain_duhamel hτ.1 (hcτ m) m
    rw [he]
    unfold strainAtOrigin
    rw [← mul_add, ← integral_add hi₁ hi₂]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)
  have hsum := (hd₁.add hd₂).congr_of_eventuallyEq (f₁ := fun τ ↦ strainAtOrigin
    (S.perturbation τ).omega) (by
      filter_upwards [inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds htT))] with τ hτ
      exact hsplit τ ⟨ht0.le.trans hτ.1, (mem_Iio.1 hτ.2).le⟩) (hsplit t htI)
  change HasDerivWithinAt (fun τ ↦ strainAtOrigin (S.perturbation τ).omega)
    (-(P.scalarDamping B.strainDamping 2) * strainAtOrigin (S.perturbation t).omega +
      P.scalarForcing D B S.remainder S.perturbation S.finiteRankPart S.residual
        S.remainderStream S.stream (fun m ↦ deriv (D.kernel none m))
        (fun m ↦ strainAtOrigin (D.jump m).omega) t 2) (Ici t) t
  refine hsum.congr_deriv ?_
  -- the algebra of (5.79)
  have hm0 : a (.inl none) t = strainAtOrigin (S.remainder t).omega := rfl
  have key := Rv.sum_responseDeriv_sub_eq (b := a) (lbar := B.strainDamping) hk ht0.le hct
  simp only [FrozenProfile.scalarDamping, FrozenProfile.scalarForcing, Matrix.cons_val]
  rw [hsplit t htI]
  linear_combination key + D.kernel none (.inl none) 0 * hm0

end SplitHistory.IsSplit

end Boussinesq.BoundaryBlowup
