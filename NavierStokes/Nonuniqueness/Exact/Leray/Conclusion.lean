/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.IntermediateExponent
public import PDE.Fluid.NavierStokes.ClassicalEnergy.LerayHopf
public import PDE.Fluid.NavierStokes.LocalEnergy.Testing
public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalSolution
public import PDE.Fluid.NavierStokes.Nonuniqueness.Statement
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalSolution
public import Upstream.PDEAtlas.Parabolic.Heat.WholeSpace.EnergyInequality

/-!
# "Conclusion of the proof": the decomposition of `u`, (2.36), and the energy equalities

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, pp. 19-20:

> Set `V = Ũ - e^Δ u_in ∈ H¹`. Then `u(x, t) = e^{tΔ} u_loc(x) + t^{-1/2} V(x/√t) + u_cor(x, t)`.
> The far-field decay established in Proposition 4, together with the heat-kernel asymptotics,
> gives `V ∈ L^q` for every `q > 2`. […] The heat semigroup estimates yield
>
> `‖ũ(t) + u_cut(t)‖_{L^q} ≲ 1 + t^{3/(2q) - 1/(2(1-ε/3))}`,
> `lim_{t↓0} ‖ũ(t) + u_cut(t) - u_loc‖₂ = 0`. (2.36)
>
> […] Its global energy equality on `[s, t] ⊂ (0, 1]` is
> `½‖u(t)‖₂² + ∫_s^t ‖∇u(r)‖₂² dr = ½‖u(s)‖₂²`. Strong initial `L²` convergence permits `s ↓ 0`,
> giving the Leray–Hopf energy equality from the prescribed initial data. Positive-time
> smoothness also implies that (1.2) holds with equality, and hence the solutions are suitable.

## Motivation

Which of the sentences of the last step of Section 2.2 does Lean have as theorems, in the
paper's own form, and for which cutoffs and corrections? PDEAtlas proves the conclusion
(suitable Leray–Hopf solutions, the `LˢLᵠ` bound) with its own intermediate statements: bounds
for the whole `u`, energy inequalities. Here are the printed ones, for every localization of the
far field and every correction of the localized problem.

## The idea

The solutions are `L.physicalVelocity U_cor = ũ + u_cut + u_cor` of the staged chain of
PDEAtlas, with `u_cut = -e^{tΔ} w` for the remainder `w` of a localization `L`, and `u_cor` a
correction of `L`. In similarity variables `Ũ + U_cut(τ) = V + G₁ * (u_loc)_τ`
(`profile_add_cutoffField`), and undoing the scaling turns `G₁ * (u_loc)_τ` into
`e^{tΔ} u_loc`. That is the printed decomposition. The `L^q` bound of (2.36) is the scaling
`‖t^{-1/2} V(·/√t)‖_q = t^{3/(2q) - 1/2} ‖V‖_q` and the smoothing of the heat flow from `L^p`,
`p = 3 - ε`, to `L^q`. The limit of (2.36) is `e^{tΔ} u_loc → u_loc` in `L²` and
`‖t^{-1/2} V(·/√t)‖₂ = t^{1/4} ‖V‖₂`.

The solutions are smooth for `0 < t < 1`, lie in the energy class and attain the datum in `L²`
(the staged chain). The energy equalities and the local energy equality are then the general
statements for classical solutions.

## Main results

All for **all** unstable profiles `D` of PDEAtlas. The statements about `V` depend on `D` only.
The statements about `ũ + u_cut` are for **all** localizations `L` of the far field of `D`. The
decomposition `velocitySlice_physicalVelocity_eq_heat` is for **all** paths `U_cor`, and the
other statements about `u` are for **all** corrections of `L`: the fixed points of all unstable
modes with the cutoff of the paper are a case (`Exact.Leray.Family`), and so are the solutions
of PDEAtlas.

* `profileRemainder`, `memLp_profileRemainder`, `contDiff_profileRemainder`,
  `memLp_fderiv_profileRemainder`: `V`, `V ∈ L^q` for `2 ≤ q ≤ ∞`, `V` smooth and `∇V ∈ L²`, so
  `V ∈ H¹`.
* `toReal_eLpNorm_fderiv_dilateField_profileRemainder` (`t > 0`),
  `toReal_eLpNorm_fderiv_physicalCorrectionField` (`0 < t ≤ 1`),
  `integrableOn_sq_toReal_eLpNorm_fderiv_dilateField_profileRemainder`: the gradient norms
  `t^{-1/4} ‖∇V‖₂` and `t^{-1/4} ‖∇U^cor(log t)‖₂` of p. 20, and the integrability at zero of
  the square of the first. For the correction the staged chain has the bound
  `‖∇U^cor(τ)‖₂ ≤ M` (`exists_toReal_eLpNorm_fderiv_correctionField_le`) and the integrability
  of `‖∇u(t)‖₂²` on `(0, 1]`.
* `lintegral_sq_eLpNorm_partialDeriv_gaussianFlow_localizedDatum_le`: the heat part,
  `∫₀¹ ‖∇e^{tΔ} u_loc‖₂² dt ≤ ½ ‖u_loc‖₂²`.
* `velocitySlice_physicalVelocity_eq_heat` (`t > 0`):
  `u(t) = e^{tΔ} u_loc + t^{-1/2} V(·/√t) + u_cor(t)`.
* `exists_eLpNorm_physical_add_cutoff_le` (`0 < t ≤ 1`, `1 ≤ p < 3`, `p ≤ q`, `2 ≤ q`),
  `tendsto_eLpNorm_physical_add_cutoff_sub`: (2.36).
* `classicalSolutionData`: the hypotheses of the classical energy theory.
* `energy_equality_initial` (`0 ≤ t ≤ 1`), `energy_equality` (`0 ≤ a ≤ b ≤ 1`),
  `local_energy_equality` (all local energy tests).

## Readings

* `V ∈ L^q` comes from the field `nearField_memLp` of PDEAtlas's profile and the heat-kernel
  asymptotics, not from the rate (1.13) of Proposition 4.
* `p` is the paper's `3 - ε`: `3/(2p) = 1/(2(1 - ε/3))`. The bound is
  `A t^{3/(2q) - 1/2} + B t^{3/(2q) - 3/(2p)}`, which on `(0, 1]` is at most
  `(A + B)(1 + t^{3/(2q) - 3/(2p)})`.
* The energy equality on `[a, b]` is stated for `0 ≤ a ≤ b ≤ 1`, which contains the printed
  `[s, t] ⊂ (0, 1]`. It is deduced from the equality from the datum, which holds up to `t = 1`.

## Relations

Uses the staged `profile_add_cutoffField`, `dilate_gaussianFlow_localizedDatum`,
`velocitySlice_physicalVelocity_eq_add`, `eLpNorm_gaussianFlow_localizedDatum_le`,
`physical_classical`, `physical_classicalEnergyClass` and `physical_trace` of
`UnstableProfile.Localization`, PDEAtlas's
`ClassicalSolutionData.kineticEnergy_add_dissipation_eq`,
`WeakSolution.weakGradientDissipation_integrableOn_of_gradient_memLp` and
`local_energy_tested_equality_of_positiveTime_regular`, and the staged
`HeatEquation.WholeSpace.lintegral_sq_eLpNorm_partialDeriv_gaussianFlow_le` (the energy
inequality of the heat equation for every `L²` datum). The solutions of PDEAtlas's family are
the case `UnstableProfile.explicitLocalization` and
`UnstableProfile.Localization.isCorrection_ancientCorrection`. Used by `Exact.Leray.ProdiSerrin`.

## What stays open

Nothing in this file.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology HeatEquation.WholeSpace IncompressibleFlow PDE.Common
open SobolevSpace.GraphSpace NavierStokes.Nonuniqueness.UnstableProfile
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable (D : Nonuniqueness.UnstableProfile)

/-! ### The profile remainder `V` and the decomposition of `u` -/

/-- **"Set `V = Ũ - e^Δ u_in`"** (p. 19): the profile minus the heat flow at time one of the
scale-invariant datum. -/
def profileRemainder : ℝ^3 → ℝ^3 :=
  D.U - gaussianFlow 1 fun x ↦ ‖x‖⁻¹ • D.A x

/-- **"`V ∈ L^q` for every `q > 2`"** (p. 19), and for `q = 2` and `q = ∞`. -/
theorem memLp_profileRemainder {q : ℝ≥0∞} (hq : 2 ≤ q) : MemLp (profileRemainder D) q volume := by
  have h := D.memLp_sub_gaussianFlow_farField
  exact h.1.of_le_exponent_of_memLp_top h.2 two_ne_zero hq

/-- `e^{-(log t)/2} = t^{-1/2}`. -/
theorem exp_neg_log_div_two {t : ℝ} (ht : 0 < t) : Real.exp (-Real.log t / 2) = (√t)⁻¹ := by
  rw [neg_div]
  exact physicalFactor_log ht

variable {D} (L : D.Localization) (Uc : ℝ → VectorH 3 3)

/-- The profile part and the cutoff part of `u` in the scaling of the similarity variables:
`ũ(t) + u_cut(t) = e^{σ/2} (Ũ + U_cut(log t))(e^{σ/2} ·)` with `σ = -log t`. -/
theorem physicalProfileField_add_physicalCutoffField_eq_dilate {t : ℝ} (ht : 0 < t) :
    physicalProfileField D t + L.physicalCutoffField t = fun x ↦
      Real.exp (-Real.log t / 2) •
        (D.U + L.cutoffField (Real.log t)) (Real.exp (-Real.log t / 2) • x) := by
  funext x
  rw [exp_neg_log_div_two ht, Pi.add_apply, Pi.add_apply, smul_add,
    L.inv_sqrt_smul_cutoffField ht x, Localization.physicalCutoffField_eq ht, Pi.neg_apply,
    physicalProfileField, dilateField, physicalFactor_log ht]

/-- **`ũ(t) + u_cut(t) = e^{tΔ} u_loc + t^{-1/2} V(·/√t)`** for `t > 0`: the two parts of `u`
that do not depend on the unstable datum. -/
theorem physicalProfileField_add_physicalCutoffField {t : ℝ} (ht : 0 < t) :
    physicalProfileField D t + L.physicalCutoffField t =
      gaussianFlow t L.datum + dilateField (√t)⁻¹ (profileRemainder D) := by
  rw [physicalProfileField_add_physicalCutoffField_eq_dilate L ht]
  funext x
  have hheat := L.dilate_gaussianFlow_localizedDatum ht x
  rw [Localization.profile_add_cutoffField, Pi.add_apply, smul_add, hheat, Pi.add_apply, add_comm,
    exp_neg_log_div_two ht]
  rfl

/-- **"Then `u(x, t) = e^{tΔ} u_loc(x) + t^{-1/2} V(x/√t) + u_cor(x, t)`"** (p. 19), for
`t > 0`. -/
theorem velocitySlice_physicalVelocity_eq_heat {t : ℝ} (ht : 0 < t) :
    velocitySlice (L.physicalVelocity Uc) t =
      gaussianFlow t L.datum +
        dilateField (√t)⁻¹ (profileRemainder D) + Localization.physicalCorrectionField Uc t := by
  rw [Localization.velocitySlice_physicalVelocity_eq_add ht,
    physicalProfileField_add_physicalCutoffField L ht]

/-! ### The gradients of the three parts (p. 20) -/

/-- A dilation by `(√1)⁻¹` does nothing. -/
theorem dilateField_inv_sqrt_one (X : ℝ^3 → ℝ^3) : dilateField (√(1 : ℝ))⁻¹ X = X := by
  funext x
  simp [dilateField]

/-- **`V = Ũ + u_cut(1) - e^Δ u_loc`**, for every localization: the decomposition
`ũ(t) + u_cut(t) = e^{tΔ} u_loc + t^{-1/2} V(·/√t)` at `t = 1`. -/
theorem profileRemainder_eq : profileRemainder D = D.U + L.physicalCutoffField 1 -
    gaussianFlow 1 L.datum := by
  have h := physicalProfileField_add_physicalCutoffField L one_pos
  rw [physicalProfileField, physicalFactor_log one_pos, dilateField_inv_sqrt_one,
    dilateField_inv_sqrt_one] at h
  rw [h, add_sub_cancel_left]

variable (D) in
/-- `V` is smooth. -/
theorem contDiff_profileRemainder : ContDiff ℝ (⊤ : ℕ∞) (profileRemainder D) := by
  rw [profileRemainder_eq (D.explicitLocalization 1 one_pos)]
  exact (D.contDiff_U.add (Localization.contDiff_physicalCutoffField 1)).sub
    (contDiff_gaussianFlow one_pos one_le_two
      ((D.explicitLocalization 1 one_pos).memLp_datum (by norm_num)))

/-- **(2.24) for `u_loc`, with one derivative**: `∇e^{tΔ} u_loc ∈ L²` at every `t > 0`. -/
theorem memLp_fderiv_gaussianFlow_localizedDatum {t : ℝ} (ht : 0 < t) :
    MemLp (fderiv ℝ (gaussianFlow t L.datum)) 2 volume := by
  have hloc := L.memLp_datum (by norm_num : (2 : ℝ≥0∞) < 3)
  have h := (memLp_iteratedFDeriv_gaussianFlow ht one_le_two le_rfl hloc 1).norm
  simp only [norm_iteratedFDeriv_one] at h
  exact (memLp_norm_iff ((contDiff_gaussianFlow ht one_le_two hloc).continuous_fderiv
    (by simp)).aestronglyMeasurable).mp h

variable (D) in
/-- **"Set `V = Ũ - e^Δ u_in ∈ H¹`"** (p. 19), the gradient: `∇V ∈ L²`. With
`memLp_profileRemainder` and `contDiff_profileRemainder`, `V` is a smooth function in `H¹`.
`V = Ũ + u_cut(1) - e^Δ u_loc`, and each of the three gradients is square integrable. -/
theorem memLp_fderiv_profileRemainder : MemLp (fderiv ℝ (profileRemainder D)) 2 volume := by
  have hU : MemLp (fderiv ℝ D.U) 2 volume := by
    have h := (D.derivatives_memLp_two 1 le_rfl).norm
    simp only [norm_iteratedFDeriv_one] at h
    exact (memLp_norm_iff (D.contDiff_U.continuous_fderiv (by simp)).aestronglyMeasurable).mp h
  have hcU : Differentiable ℝ D.U := D.contDiff_U.differentiable (by simp)
  have hcC : Differentiable ℝ ((D.explicitLocalization 1 one_pos).physicalCutoffField 1) :=
    (Localization.contDiff_physicalCutoffField 1).differentiable (by simp)
  have hcG : Differentiable ℝ (gaussianFlow 1 (D.explicitLocalization 1 one_pos).datum) :=
    (contDiff_gaussianFlow one_pos one_le_two
      ((D.explicitLocalization 1 one_pos).memLp_datum (by norm_num))).differentiable (by simp)
  have h : fderiv ℝ (profileRemainder D) = fderiv ℝ D.U +
      fderiv ℝ ((D.explicitLocalization 1 one_pos).physicalCutoffField 1) -
      fderiv ℝ (gaussianFlow 1 (D.explicitLocalization 1 one_pos).datum) := by
    rw [profileRemainder_eq (D.explicitLocalization 1 one_pos)]
    funext x
    rw [fderiv_sub ((hcU x).add (hcC x)) (hcG x), fderiv_add (hcU x) (hcC x)]
    rfl
  rw [h]
  exact (hU.add (Localization.memLp_fderiv_physicalCutoffField one_pos)).sub
    (memLp_fderiv_gaussianFlow_localizedDatum _ one_pos)

variable (D) in
/-- **"The profile remainder `t^{-1/2} V(x/√t)` [has gradient norm] `t^{-1/4} ‖∇V‖₂`"** (p. 20),
for `t > 0`. -/
theorem toReal_eLpNorm_fderiv_dilateField_profileRemainder {t : ℝ} (ht : 0 < t) :
    (eLpNorm (fderiv ℝ (dilateField (√t)⁻¹ (profileRemainder D))) 2 volume).toReal =
      t ^ (-(1 / 4) : ℝ) * (eLpNorm (fderiv ℝ (profileRemainder D)) 2 volume).toReal := by
  rw [toReal_eLpNorm_fderiv_dilateField (contDiff_profileRemainder D)
    (inv_pos.mpr (Real.sqrt_pos.mpr ht)), ← physicalFactor_log ht,
    physicalFactor_log_rpow_half ht]

variable {L Uc} in
/-- **"The correction `u_cor(x, t)` [has gradient norm] `t^{-1/4} ‖∇U^cor(log t)‖₂`"** (p. 20),
for `0 < t ≤ 1` and every correction of every localization. -/
theorem toReal_eLpNorm_fderiv_physicalCorrectionField (hUc : L.IsCorrection Uc) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    (eLpNorm (fderiv ℝ (Localization.physicalCorrectionField Uc t)) 2 volume).toReal =
      t ^ (-(1 / 4) : ℝ) *
        (eLpNorm (fderiv ℝ (Localization.correctionField Uc (Real.log t))) 2 volume).toReal := by
  rw [Localization.physicalCorrectionField_eq_dilateField ht, toReal_eLpNorm_fderiv_dilateField
    (Localization.contDiff_correctionField hUc (Real.log_nonpos ht.le ht1)) (physicalFactor_pos _),
    physicalFactor_log_rpow_half ht]

variable (D) in
/-- **"whose squares are integrable at zero"** (p. 20): the squared gradient norm
`t^{-1/2} ‖∇V‖₂²` of the profile remainder `t^{-1/2} V(x/√t)` is integrable on `(0, 1]`. -/
theorem integrableOn_sq_toReal_eLpNorm_fderiv_dilateField_profileRemainder :
    IntegrableOn (fun t : ℝ ↦
      (eLpNorm (fderiv ℝ (dilateField (√t)⁻¹ (profileRemainder D))) 2 volume).toReal ^ 2)
      (Ioc 0 1) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ) *
      (eLpNorm (fderiv ℝ (profileRemainder D)) 2 volume).toReal ^ 2) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).mul_const _
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
  have hq : (t ^ (-(1 / 4) : ℝ)) ^ 2 = t ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
    norm_num
  rw [toReal_eLpNorm_fderiv_dilateField_profileRemainder D ht.1, mul_pow, hq]

/-- **"The heat part satisfies `∫₀¹ ‖∇e^{tΔ} u_loc‖₂² dt ≤ ½ ‖u_loc‖₂²`"** (p. 20), for the
datum of every localization of the far field of an unstable profile. The sum over `i` of
`‖∂ᵢ g‖₂²` is the square of the `L²` norm of `∇g`. It is the energy inequality of the heat
equation, which holds for every square-integrable datum. -/
theorem lintegral_sq_eLpNorm_partialDeriv_gaussianFlow_localizedDatum_le :
    ∫⁻ t in Ioo (0 : ℝ) 1, ∑ i : Fin 3, eLpNorm (PDE.partialDeriv i
        (gaussianFlow t L.datum)) 2 volume ^ 2 ≤
      2⁻¹ * eLpNorm L.datum 2 volume ^ 2 :=
  lintegral_sq_eLpNorm_partialDeriv_gaussianFlow_le (L.memLp_datum (by norm_num)) 1

/-! ### (2.36) -/

/-- The bound of (2.36) in similarity variables: for `1 ≤ p < 3`, `p ≤ q` and `2 ≤ q`,
`‖Ũ + U_cut(τ)‖_{L^q} ≤ A + B e^{(τ/2)(1 - 3/p)}` for all `τ`. `A` is the norm of `V`, and `B`
comes from the smoothing of the heat flow from `L^p` to `L^q`. -/
theorem exists_eLpNorm_profile_add_cutoffField_le {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp3 : p < 3) (hpq : p ≤ q) (hq : 2 ≤ q) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ τ : ℝ,
      eLpNorm (D.U + L.cutoffField τ) q volume ≤
        ENNReal.ofReal (A + B * Real.exp (τ / 2 * (1 - 3 * p⁻¹.toReal))) := by
  have hV := memLp_profileRemainder D hq
  have hG : eLpNorm (iteratedFDeriv ℝ 0 (HeatEquation.heatKernelSchwartz 3))
      (ENNReal.youngExponent p q) volume ≠ ∞ :=
    (SchwartzMap.memLp_iteratedFDeriv _ 0 _).eLpNorm_ne_top
  have hloc := L.memLp_datum hp3
  set G := eLpNorm (iteratedFDeriv ℝ 0 (HeatEquation.heatKernelSchwartz 3))
    (ENNReal.youngExponent p q) volume
  set N := eLpNorm L.datum p volume
  refine ⟨(eLpNorm (profileRemainder D) q volume).toReal, G.toReal * N.toReal,
    ENNReal.toReal_nonneg, mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, fun τ ↦ ?_⟩
  set e := Real.exp (τ / 2 * (1 - 3 * p⁻¹.toReal))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hHb : G * (ENNReal.ofReal e * N) = ENNReal.ofReal (G.toReal * N.toReal * e) := by
    rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hG,
      ENNReal.ofReal_toReal hloc.eLpNorm_ne_top]
    ring
  rw [Localization.profile_add_cutoffField, ENNReal.ofReal_add ENNReal.toReal_nonneg
      (by positivity),
    ENNReal.ofReal_toReal hV.eLpNorm_ne_top]
  exact (eLpNorm_add_le (one_le_two.trans hq)).trans (add_le_add le_rfl
    ((L.eLpNorm_gaussianFlow_localizedDatum_le hp1 hp3 hpq τ).trans hHb.le))

/-- **(2.36), the bound**: `‖ũ(t) + u_cut(t)‖_{L^q} ≤ A t^{3/(2q) - 1/2} + B t^{3/(2q) - 3/(2p)}`
for `0 < t ≤ 1`, with `1 ≤ p < 3`, `p ≤ q` and `2 ≤ q`. With `p = 3 - ε` the second exponent is
the printed `3/(2q) - 1/(2(1 - ε/3))`, and the first term is at most `A` times the second
power. The norm is the extended one, so the statement includes that it is finite. -/
theorem exists_eLpNorm_physical_add_cutoff_le {p q : ℝ} (hp1 : 1 ≤ p) (hp3 : p < 3) (hpq : p ≤ q)
    (hq : 2 ≤ q) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      eLpNorm (physicalProfileField D t + L.physicalCutoffField t) (ENNReal.ofReal q)
        volume ≤ ENNReal.ofReal (A * t ^ ((3 / q - 1) / 2) + B * t ^ ((3 / q - 3 / p) / 2)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hQ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hq
  have hP3 : ENNReal.ofReal p < 3 := by
    rw [← ENNReal.ofReal_ofNat 3]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hp3
  have hQinv : (ENNReal.ofReal q)⁻¹.toReal = q⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hq0.le]
  have hPinv : (ENNReal.ofReal p)⁻¹.toReal = p⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le]
  obtain ⟨A, B, hA, hB, hbound⟩ := exists_eLpNorm_profile_add_cutoffField_le L
    (ENNReal.one_le_ofReal.mpr hp1) hP3 (ENNReal.ofReal_le_ofReal hpq) hQ
  refine ⟨A, B, hA, hB, fun t ht ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (D.U + L.cutoffField (Real.log t)) volume := by
    rw [Localization.profile_add_cutoffField]
    exact ((memLp_profileRemainder D hQ).add
      (L.memLp_gaussianFlow_localizedDatum hQ _)).aestronglyMeasurable
  have hmem : MemLp (D.U + L.cutoffField (Real.log t)) (ENNReal.ofReal q) volume := by
    rw [Localization.profile_add_cutoffField]
    exact (memLp_profileRemainder D hQ).add (L.memLp_gaussianFlow_localizedDatum hQ _)
  have hfin : eLpNorm (physicalProfileField D t + L.physicalCutoffField t) (ENNReal.ofReal q)
      volume ≠ ⊤ := by
    rw [physicalProfileField_add_physicalCutoffField_eq_dilate L ht.1, eLpNorm_dilate hmeas]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem.eLpNorm_ne_top
  rw [ENNReal.le_ofReal_iff_toReal_le hfin (add_nonneg
    (mul_nonneg hA (Real.rpow_nonneg ht.1.le _)) (mul_nonneg hB (Real.rpow_nonneg ht.1.le _)))]
  have hb' := ENNReal.toReal_le_of_le_ofReal
    (add_nonneg hA (mul_nonneg hB (Real.exp_pos _).le)) (hbound (Real.log t))
  rw [physicalProfileField_add_physicalCutoffField_eq_dilate L ht.1, eLpNorm_dilate hmeas,
    finrank_euclideanSpace_fin, Nat.cast_ofNat, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, hQinv]
  have hL : -Real.log t / 2 * (1 - 3 * q⁻¹) = Real.log t * ((3 / q - 1) / 2) := by
    ring
  have hLL : -Real.log t / 2 * (1 - 3 * q⁻¹) + Real.log t / 2 * (1 - 3 * p⁻¹) =
      Real.log t * ((3 / q - 3 / p) / 2) := by
    ring
  calc
    _ ≤ Real.exp (-Real.log t / 2 * (1 - 3 * q⁻¹)) *
        (A + B * Real.exp (Real.log t / 2 * (1 - 3 * (ENNReal.ofReal p)⁻¹.toReal))) :=
      mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le
    _ = A * t ^ ((3 / q - 1) / 2) + B * t ^ ((3 / q - 3 / p) / 2) := by
      rw [hPinv, Real.rpow_def_of_pos ht.1, Real.rpow_def_of_pos ht.1, ← hL, ← hLL,
        Real.exp_add]
      ring

/-- **(2.36), the limit**: `lim_{t↓0} ‖ũ(t) + u_cut(t) - u_loc‖₂ = 0`. "Indeed, the latter limit
follows from `e^{tΔ} u_loc → u_loc` in `L²` and `‖t^{-1/2} V(·/√t)‖₂ = t^{1/4} ‖V‖₂`." -/
theorem tendsto_eLpNorm_physical_add_cutoff_sub :
    Tendsto (fun t ↦ eLpNorm (physicalProfileField D t + L.physicalCutoffField t -
      L.datum) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  set u := L.datum
  have hV2 := memLp_profileRemainder D le_rfl
  have hu2 : MemLp u 2 volume := L.memLp_datum (by norm_num)
  -- the factor `t^{1/4}`
  have hfac : Tendsto (fun t ↦ ENNReal.ofReal (Real.exp (-Real.log t / 2 *
      (1 - Module.finrank ℝ (ℝ^3) * (2 : ℝ≥0∞)⁻¹.toReal)))) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ -Real.log t / 2 *
        (1 - Module.finrank ℝ (ℝ^3) * (2 : ℝ≥0∞)⁻¹.toReal)) (𝓝[>] 0) atBot := by
      have hc : (1 - (Module.finrank ℝ (ℝ^3) : ℝ) * (2 : ℝ≥0∞)⁻¹.toReal) = -(1 / 2) := by
        simp [finrank_euclideanSpace]
        norm_num
      rw [hc]
      have h := Real.tendsto_log_nhdsGT_zero.atBot_mul_const (r := 1 / 4) (by norm_num)
      refine h.congr fun t ↦ ?_
      ring
    simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hlim)
  have h₁ : Tendsto (fun t ↦ eLpNorm (fun x ↦ Real.exp (-Real.log t / 2) •
      profileRemainder D (Real.exp (-Real.log t / 2) • x)) 2 volume) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const hfac (Or.inr hV2.eLpNorm_ne_top)
    rw [zero_mul] at h
    exact h.congr fun t ↦ (eLpNorm_dilate hV2.aestronglyMeasurable (-Real.log t)).symm
  have h₂ := tendsto_eLpNorm_gaussianFlow_sub_self hu2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h₂.add h₁) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hsplit : physicalProfileField D t + L.physicalCutoffField t - u =
      (gaussianFlow t u - u) + fun x ↦ Real.exp (-Real.log t / 2) •
        profileRemainder D (Real.exp (-Real.log t / 2) • x) := by
    rw [physicalProfileField_add_physicalCutoffField L ht, exp_neg_log_div_two ht]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, dilateField]
    abel
  rw [hsplit]
  exact eLpNorm_add_le one_le_two

/-! ### The energy equalities -/

variable {L Uc}

/-- **The solutions are classical solutions with the datum `u_loc`**: smooth on `(0, 1) × ℝ³`,
in the energy class, equal to `u_loc` at `t = 0` and attaining it in `L²`. These are the
hypotheses of the energy theory of classical solutions. Here `hu₀` is any proof that the datum
is divergence free in distributions, for example `L.divergenceFree_datum`. -/
theorem classicalSolutionData (hUc : L.IsCorrection Uc)
    (hu₀ : DistributionallyDivergenceFree L.datum) :
    ClassicalSolutionData (unforcedProblem L.datum hu₀)
      (L.physicalVelocity Uc) (L.physicalPressure Uc) 1 :=
  have h := Localization.physical_classical hUc hu₀
  ClassicalSolutionData.of_unforced hu₀ (fun z hz ↦ ⟨(h z hz).1, (h z hz).2.1⟩)
    (fun z hz ↦ (h z hz).2.2.2) (fun z hz ↦ (h z hz).2.2.1)
    (Localization.physical_classicalEnergyClass hUc)
    (fun x ↦ L.physicalVelocity_timeSpaceCons_of_nonpos Uc le_rfl x)
    (Localization.physical_trace hUc.bounded)

/-- **"Strong initial `L²` convergence permits `s ↓ 0`, giving the Leray–Hopf energy equality
from the prescribed initial data"** (p. 20): for `0 ≤ t ≤ 1`,
`½‖u(t)‖₂² + ∫_0^t ‖∇u(r)‖₂² dr = ½‖u_loc‖₂²`. The right side is the kinetic energy of the datum
of the unforced problem. Here `hu₀` is any proof that the datum is divergence free in
distributions, for example `L.divergenceFree_datum`. -/
theorem energy_equality_initial (hUc : L.IsCorrection Uc)
    (hu₀ : DistributionallyDivergenceFree L.datum) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    kineticEnergy (L.physicalVelocity Uc) t +
        ∫ r in Icc 0 t, weakGradientDissipation (sliceGradient (L.physicalVelocity Uc)) r =
      initialKineticEnergy
        (unforcedProblem L.datum hu₀) := by
  have key := (classicalSolutionData hUc hu₀).kineticEnergy_add_dissipation_eq ht
  rwa [unforcedProblem_kinematicViscosity, one_mul] at key

/-- **"Its global energy equality on `[s, t] ⊂ (0, 1]` is
`½‖u(t)‖₂² + ∫_s^t ‖∇u(r)‖₂² dr = ½‖u(s)‖₂²`"** (p. 20), for `0 ≤ a ≤ b ≤ 1`, the closed end
`b = 1` and the initial time `a = 0` included. It is the difference of the equalities from the
initial datum at the times `b` and `a`; the dissipation is integrable on `[0, 1]`. -/
theorem energy_equality (hUc : L.IsCorrection Uc) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    kineticEnergy (L.physicalVelocity Uc) b +
        ∫ r in a..b, weakGradientDissipation (sliceGradient (L.physicalVelocity Uc)) r =
      kineticEnergy (L.physicalVelocity Uc) a := by
  have hu₀ := L.divergenceFree_datum
  have h := classicalSolutionData hUc hu₀
  have hint : IntegrableOn (weakGradientDissipation (sliceGradient (L.physicalVelocity Uc)))
      (Icc 0 1) :=
    h.toPressureWeakSolution.toWeakSolution.weakGradientDissipation_integrableOn_of_gradient_memLp
      h.gradient_memLp_two
  have hI : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → IntervalIntegrable
      (weakGradientDissipation (sliceGradient (L.physicalVelocity Uc))) volume 0 c :=
    fun hc hc1 ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hc).mpr
      (hint.mono_set (Icc_subset_Icc le_rfl hc1))
  have hE : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → kineticEnergy (L.physicalVelocity Uc) c +
      ∫ r in (0 : ℝ)..c, weakGradientDissipation (sliceGradient (L.physicalVelocity Uc)) r =
        initialKineticEnergy
          (unforcedProblem L.datum hu₀) := fun hc hc1 ↦ by
    rw [intervalIntegral.integral_of_le hc, ← integral_Icc_eq_integral_Ioc]
    exact energy_equality_initial hUc hu₀ ⟨hc, hc1⟩
  have hsub := intervalIntegral.integral_interval_sub_left (hI (ha.trans hab) hb)
    (hI ha (hab.trans hb))
  linarith [hE (ha.trans hab) hb, hE ha (hab.trans hb)]

/-- **"Positive-time smoothness also implies that (1.2) holds with equality"** (p. 20): the
local energy equality, for every nonnegative smooth test function with compact support in
`(0, 1) × ℝ³`. Here `hu₀` is any proof that the datum is divergence free in distributions, for
example `L.divergenceFree_datum`. -/
theorem local_energy_equality (hUc : L.IsCorrection Uc)
    (hu₀ : DistributionallyDivergenceFree L.datum)
    {φ : ℝ^(3 + 1) → ℝ} (hφ : IsLocalEnergyTest 1 φ) :
    localEnergyDissipation (unforcedProblem L.datum hu₀)
        (spatialVelocityGradient 3 (L.physicalVelocity Uc)) φ =
      localEnergyInput (unforcedProblem L.datum hu₀)
        (L.physicalVelocity Uc) (L.physicalPressure Uc) φ :=
  have h := classicalSolutionData hUc hu₀
  local_energy_tested_equality_of_positiveTime_regular h.forcing_eq_zero h.velocity_contDiffAt
    h.pressure_contDiffAt h.divergenceFreeAt h.momentum hφ

end NavierStokes.Nonuniqueness.Exact
