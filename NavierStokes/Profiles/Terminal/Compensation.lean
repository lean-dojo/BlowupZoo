/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Moments.SeparatedBumps
import NavierStokes.Profiles.Uniform.AngularReset
import Mathlib.Tactic.FinCases
import CAS.CEGA
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Three compensating bumps for the terminal heat replacement

Replacing the exterior power law by the heat profile changes three moments, the pressure,
energy and angular integrals, and Proposition A.7 restores them with three separated additive
`E`-bumps on a positive patch. In the normalized radius the profile is `x^{-1/2-λ}` and the
moment changes form one fixed map: the invertible linear part of Lemma A.1 plus a quadratic part,
which has a smooth inverse near zero with uniform bounds. The change of variable `X = R x` and the
amplitude `a` enter only through explicit factors, so the inverse and its estimates are uniform
in the transverse parameter.

## Main definitions

* `momentMap`: the normalized moment changes produced by the bump coefficients.
* `physicalMoments`: the moment changes in the physical radius.

## Main results

* `exists_normalized_compensation`: the moment map has a smooth local inverse near zero with
  uniform bounds.
* `physicalMoments_eq`: the physical moments are the normalized ones times explicit factors.
* `physicalMoments_cancel`: normalized moments that hit the normalized debt cancel the physical
  debt.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition A.7: the moment map of the three bumps, with the weights (A.43) and
  Lemma A.1, and its smooth inverse near zero.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped BigOperators ContDiff Topology

namespace NavierStokes.TerminalCompensation

/-- Coefficient vectors for the three compensating bumps, and for the three moments they repair. -/
abbrev Coeff := Fin 3 → ℝ

open Core (PositiveInterval)
open SeparatedBumps

/-- The exponent `-1/2 - λ` of the shaped-wait power profile `x^{-1/2-λ}`. -/
@[expose] noncomputable def slope (lam : ℝ) : ℝ := -1 / 2 - lam

/-- The exponents `(-3/2 - λ, -1/2 - λ, 1/2)` with which the bumps enter the linear parts of the
pressure, energy and angular moments. -/
noncomputable def powers (lam : ℝ) : Coeff := ![-1 + slope lam, slope lam, 1 / 2]

/-- The three exponents are distinct for `λ ≥ 0`, so Lemma A.1 applies. -/
theorem powers_injective (lam : ℝ) (hlam : 0 ≤ lam) : Injective (powers lam) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [powers, slope] at hij <;> norm_num <;> linarith

/-- The bilinear map giving the quadratic part `½ Σⱼ cⱼ dⱼ ∫ x^w βⱼ²` of the pressure and energy
changes; the angular moment is linear in the bumps. -/
noncomputable def quadraticBilin (P : PositiveInterval) : Coeff →ₗ[ℝ] Coeff →ₗ[ℝ] Coeff :=
  LinearMap.mk₂ ℝ (fun c d ↦ ![(1 / 2) * ∑ j, squareMoment P (-1) j * c j * d j,
      (1 / 2) * ∑ j, squareMoment P 0 j * c j * d j, 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring)

/-- The quadratic part as a continuous bilinear map. -/
noncomputable def quadraticCLM (P : PositiveInterval) : Coeff →L[ℝ] Coeff →L[ℝ] Coeff :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Coeff) (F' := Coeff)).toLinearMap.comp
      (quadraticBilin P))

/-- Coordinates of the quadratic part. -/
private theorem quadraticCLM_apply (P : PositiveInterval) (c d : Coeff) :
    quadraticCLM P c d =
      ![(1 / 2) * ∑ j, squareMoment P (-1) j * c j * d j,
        (1 / 2) * ∑ j, squareMoment P 0 j * c j * d j, 0] := rfl

/-- The power profile `x^{-1/2-λ}` that the bumps perturb. -/
@[expose] noncomputable def baseProfile (lam x : ℝ) : ℝ := x ^ slope lam

/-- One half of the squared-profile change `x^w ((E + Σ cⱼβⱼ)² - E²)/2` against the weight `x^w`. -/
noncomputable def weightedChange (P : PositiveInterval) (lam : ℝ) (c : Coeff) (w x : ℝ) : ℝ :=
  x ^ w * ((baseProfile lam x + correction P c x) ^ 2 - (baseProfile lam x) ^ 2) / 2

/-- Expansion of the squared change into its linear and quadratic parts in the correction. -/
private theorem weightedChange_identity (P : PositiveInterval) (lam : ℝ) (c : Coeff) (w x : ℝ) :
    weightedChange P lam c w x =
      x ^ (w + slope lam) * correction P c x + x ^ w * (correction P c x) ^ 2 / 2 := by
  by_cases hc : correction P c x = 0
  · simp [weightedChange, hc]
  have hx : 0 < x := P.left_pos.trans_le (correction_support P c hc).1
  rw [Real.rpow_add hx]
  unfold weightedChange baseProfile
  ring

/-- The normalized pressure, energy and angular moment changes produced by the bump coefficients
`c`. -/
noncomputable def momentMap (P : PositiveInterval) (lam : ℝ) (c : Coeff) : Coeff :=
  ![∫ x, weightedChange P lam c (-1) x,
    ∫ x, weightedChange P lam c 0 x,
    ∫ x, x ^ (1 / 2 : ℝ) * correction P c x]

/-- The moment map is the invertible linear map of Lemma A.1 plus the quadratic part. -/
private theorem momentMap_identity (P : PositiveInterval) (lam : ℝ) (hlam : 0 ≤ lam) (c : Coeff) :
    matrixEquiv P (powers lam) (powers_injective lam hlam) c + quadraticCLM P c c =
        momentMap P lam c := by
  have hint (w : ℝ) : (∫ x, weightedChange P lam c w x) =
      (∑ j, c j * bumpMoment P (w + slope lam) j) + (∑ j, (c j) ^ 2 * squareMoment P w j) / 2 := by
    simp only [funext (weightedChange_identity P lam c w)]
    rw [integral_add (weighted_correction_integrable P (w + slope lam) c)
      ((weighted_square_integrable P w c).div_const 2), integral_div,
      correction_moment, correction_square_moment]
  rw [quadraticCLM_apply]
  ext i
  simp only [Pi.add_apply, matrixEquiv_apply]
  fin_cases i <;>
    simp [momentMap, hint, correction_moment,
      powers, Fin.sum_univ_three] <;> ring

/-- The bump correction and its radial derivative are bounded by a constant times `‖c‖`, uniformly
in `x`. -/
theorem correction_first_jet_bound (P : PositiveInterval) :
    ∃ D : ℝ, 0 < D ∧ ∀ (c : Coeff) (x : ℝ),
      |correction P c x| ≤ D * ‖c‖ ∧ |deriv (correction P c) x| ≤ D * ‖c‖ := by
  obtain ⟨C₀, hC₀, hb₀⟩ := correction_derivative_bound (n := 3) P 0
  obtain ⟨C₁, hC₁, hb₁⟩ := correction_derivative_bound (n := 3) P 1
  refine ⟨C₀ + C₁ + 1, by linarith, fun c x ↦ ⟨?_, ?_⟩⟩
  · exact (hb₀ c x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c))
  · simpa only [iteratedDeriv_one] using
      (hb₁ c x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c))

/-- A smooth local inverse `g` of the moment map repairs every small moment change `d`, with
`‖g d‖ ≤ C‖d‖`, bounded derivative, correction and radial derivative of size `O(‖d‖)`, and a
positive corrected profile. -/
theorem exists_normalized_compensation (P : PositiveInterval) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ (g : Coeff → Coeff) (ε C : ℝ), 0 < ε ∧ 0 < C ∧
      ContDiffOn ℝ ∞ g (Metric.ball 0 ε) ∧ g 0 = 0 ∧
      ∀ d ∈ Metric.ball (0 : Coeff) ε,
        momentMap P lam (g d) = d ∧ ‖g d‖ ≤ C * ‖d‖ ∧ ‖fderiv ℝ g d‖ ≤ C ∧
        ∀ x : ℝ,
          (|correction P (g d) x| ≤ C * ‖d‖ ∧
            |deriv (correction P (g d)) x| ≤ C * ‖d‖) ∧
          (0 < x → 0 < baseProfile lam x + correction P (g d) x) := by
  obtain ⟨D, hD, hjet⟩ := correction_first_jet_bound P
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Icc P.left P.right, m ≤ baseProfile lam x :=
    isCompact_Icc.exists_forall_le'
      (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt (P.left_pos.trans_le hx.1)))
      fun _ hx ↦ Real.rpow_pos_of_pos (P.left_pos.trans_le hx.1) _
  obtain ⟨g, ε, C, hε, hC, hg, hzero, hspec⟩ := UniformAngularReset.exists_positive_solver
    (matrixEquiv P (powers lam) (powers_injective lam hlam)) (quadraticCLM P) (correction P)
    (baseProfile lam) (Icc P.left P.right) hD.le hm (fun c x ↦ (hjet c x).1)
    (fun c x hc ↦ correction_support P c hc) hmin
    (fun x hx ↦ by simpa only [baseProfile] using Real.rpow_pos_of_pos hx (slope lam))
  refine ⟨g, ε, C, hε, hC, hg, hzero, fun d hd ↦ ?_⟩
  obtain ⟨heq, hnorm, hderiv, hbound, hpos⟩ := hspec d hd
  change matrixEquiv P (powers lam) (powers_injective lam hlam) (g d) + quadraticCLM P (g d) (g d) =
      d at heq
  rw [momentMap_identity P lam hlam] at heq
  exact ⟨heq, hnorm, hderiv, fun x ↦
    ⟨⟨(hjet (g d) x).1.trans hbound, (hjet (g d) x).2.trans hbound⟩, hpos x⟩⟩

/-- The corrected profile `a (E(X/R) + Σ cⱼ βⱼ(X/R))` at physical radius `X`, with amplitude `a`. -/
@[expose]
noncomputable def physicalProfile (P : PositiveInterval) (lam R a : ℝ) (c : Coeff) (X : ℝ) : ℝ :=
  a * (baseProfile lam (X / R) + correction P c (X / R))

/-- The uncorrected profile `a E(X/R)`. -/
@[expose] noncomputable def cleanProfile (lam R a X : ℝ) : ℝ := a * baseProfile lam (X / R)

/-- The pressure, energy and angular moment changes of the corrected profile against the clean one,
in physical variables. -/
noncomputable def physicalMoments (P : PositiveInterval) (lam R a : ℝ) (c : Coeff) : Coeff :=
  ![∫ X, ((physicalProfile P lam R a c X) ^ 2 - (cleanProfile lam R a X) ^ 2) / X,
    ∫ X, (physicalProfile P lam R a c X) ^ 2 - (cleanProfile lam R a X) ^ 2,
    ∫ X, Real.sqrt (2 * X) * (physicalProfile P lam R a c X - cleanProfile lam R a X)]

/-- The rescaled pressure density is `(2a²/R)` times the weighted change with `w = -1`. -/
private theorem pressure_density_rescale (P : PositiveInterval) (lam R a : ℝ) (hR : 0 < R)
    (c : Coeff) (x : ℝ) :
    ((physicalProfile P lam R a c (R * x)) ^ 2 - (cleanProfile lam R a (R * x)) ^ 2) /
        (R * x) = (2 * a ^ 2 / R) * weightedChange P lam c (-1) x := by
  simp only [physicalProfile, cleanProfile, mul_div_cancel_left₀ x hR.ne',
    weightedChange, Real.rpow_neg_one, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The rescaled energy density is `2a²` times the weighted change with `w = 0`. -/
private theorem energy_density_rescale (P : PositiveInterval) (lam R a : ℝ) (hR : 0 < R)
    (c : Coeff) (x : ℝ) :
    (physicalProfile P lam R a c (R * x)) ^ 2 - (cleanProfile lam R a (R * x)) ^ 2 =
      (2 * a ^ 2) * weightedChange P lam c 0 x := by cas

/-- The rescaled angular density is `√(2R) a x^{1/2}` times the correction. -/
private theorem angular_density_rescale (P : PositiveInterval) (lam R a : ℝ) (hR : 0 < R)
    (c : Coeff) (x : ℝ) :
    Real.sqrt (2 * (R * x)) *
      (physicalProfile P lam R a c (R * x) - cleanProfile lam R a (R * x)) =
      (Real.sqrt (2 * R) * a) * (x ^ (1 / 2 : ℝ) * correction P c x) := by
  simp only [physicalProfile, cleanProfile, mul_div_cancel_left₀ x hR.ne']
  rw [← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2 * R)]
  simp only [Real.sqrt_eq_rpow]
  ring

/-- The physical moment changes are `(2a² m₀, 2Ra² m₁, R√(2R) a m₂)` in terms of the normalized
moment map `m`, by the change of variable `X = R x`. -/
theorem physicalMoments_eq (P : PositiveInterval) (lam R a : ℝ) (hR : 0 < R) (c : Coeff) :
    physicalMoments P lam R a c =
      ![2 * a ^ 2 * momentMap P lam c 0,
        2 * R * a ^ 2 * momentMap P lam c 1,
        R * Real.sqrt (2 * R) * a * momentMap P lam c 2] := by
  have integral_rescale (F : ℝ → ℝ) : (∫ X, F X) = R * ∫ x, F (R * x) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hR), smul_eq_mul]
    field_simp
  ext i
  fin_cases i
  · change (∫ X, ((physicalProfile P lam R a c X) ^ 2 - (cleanProfile lam R a X) ^ 2) / X) =
      2 * a ^ 2 * ∫ x, weightedChange P lam c (-1) x
    rw [integral_rescale]
    simp only [pressure_density_rescale P lam R a hR c, integral_const_mul]
    field_simp
  · change (∫ X, (physicalProfile P lam R a c X) ^ 2 - (cleanProfile lam R a X) ^ 2) =
      2 * R * a ^ 2 * ∫ x, weightedChange P lam c 0 x
    rw [integral_rescale]
    simp only [energy_density_rescale P lam R a hR c, integral_const_mul]
    ring
  · change (∫ X, Real.sqrt (2 * X) *
      (physicalProfile P lam R a c X - cleanProfile lam R a X)) =
      R * Real.sqrt (2 * R) * a * ∫ x, x ^ (1 / 2 : ℝ) * correction P c x
    rw [integral_rescale]
    simp only [angular_density_rescale P lam R a hR c, integral_const_mul]
    ring

/-- The reciprocals of the scale factors in `physicalMoments_eq`. -/
noncomputable def normalizationFactors (R a : ℝ) : Coeff :=
  ![(2 * a ^ 2)⁻¹, (2 * R * a ^ 2)⁻¹, (R * Real.sqrt (2 * R) * a)⁻¹]

/-- The normalized moment target for a signed debt `d`, negated so that its sum with the patch
changes is zero. -/
noncomputable def normalizedDebt (R a : ℝ) (d : Coeff) : Coeff :=
  -(normalizationFactors R a * d)

/-- If the normalized moments hit the normalized debt, the physical moment changes cancel `d`. -/
theorem physicalMoments_cancel (P : PositiveInterval) (lam R a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (c d : Coeff) (heq : momentMap P lam c = normalizedDebt R a d) :
    physicalMoments P lam R a c + d = 0 := by
  have cancel (t y : ℝ) (ht : t ≠ 0) : t * (-(t⁻¹ * y)) + y = 0 := by grind
  rw [physicalMoments_eq P lam R a hR c, heq]
  ext i
  fin_cases i
  · exact cancel (2 * a ^ 2) (d 0) (by positivity)
  · exact cancel (2 * R * a ^ 2) (d 1) (by positivity)
  · exact cancel (R * Real.sqrt (2 * R) * a) (d 2) (by positivity)

/-- The radial normalization `(d₀, d₁/R, d₂/(R√(2R)))`, independent of the amplitude. -/
@[expose] noncomputable def scaledDebt (R : ℝ) (d : Coeff) : Coeff :=
  ![d 0, d 1 / R, d 2 / (R * Real.sqrt (2 * R))]

/-- The amplitude normalization `((2a²)⁻¹, (2a²)⁻¹, a⁻¹)`. -/
noncomputable def amplitudeFactors (a : ℝ) : Coeff :=
  ![(2 * a ^ 2)⁻¹, (2 * a ^ 2)⁻¹, a⁻¹]

/-- The amplitude-normalized target, negated. -/
@[expose] noncomputable def amplitudeDebt (a : ℝ) (v : Coeff) : Coeff := -(amplitudeFactors a * v)

/-- The normalized debt factors through the radial and the amplitude normalizations. -/
theorem normalizedDebt_eq (R a : ℝ) (d : Coeff) :
    normalizedDebt R a d = amplitudeDebt a (scaledDebt R d) := by
  ext i
  fin_cases i <;> simp [normalizedDebt, normalizationFactors, amplitudeDebt, amplitudeFactors,
    scaledDebt, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The amplitude factors depend smoothly on `η` wherever the amplitude is positive. -/
theorem amplitudeFactors_contDiffOn {U : Set ℝ} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hpos : ∀ η ∈ U, 0 < a η) :
    ContDiffOn ℝ ∞ (fun η ↦ amplitudeFactors (a η)) U := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  fin_cases i
  iterate 2 exact (contDiffOn_const.mul (ha.pow 2)).inv fun η hη ↦ by have := hpos η hη; positivity
  exact ha.inv fun η hη ↦ (hpos η hη).ne'

/-- The three physical moment densities are integrable. -/
theorem physicalMoments_integrable (P : PositiveInterval) (lam R a : ℝ) (hR : 0 < R) (c : Coeff) :
    Integrable (fun X ↦ ((physicalProfile P lam R a c X) ^ 2 -
      (cleanProfile lam R a X) ^ 2) / X) ∧
    Integrable (fun X ↦ (physicalProfile P lam R a c X) ^ 2 -
      (cleanProfile lam R a X) ^ 2) ∧
    Integrable (fun X ↦ Real.sqrt (2 * X) *
      (physicalProfile P lam R a c X - cleanProfile lam R a X)) := by
  have hwc (w : ℝ) : Integrable (weightedChange P lam c w) := by
    simp only [funext (weightedChange_identity P lam c w)]
    exact (weighted_correction_integrable P (w + slope lam) c).add
      ((weighted_square_integrable P w c).div_const 2)
  refine ⟨?_, ?_, ?_⟩
  · apply (integrable_comp_mul_left_iff _ hR.ne').mp
    simp only [pressure_density_rescale P lam R a hR c]
    exact (hwc (-1)).const_mul _
  · apply (integrable_comp_mul_left_iff _ hR.ne').mp
    simp only [energy_density_rescale P lam R a hR c]
    exact (hwc 0).const_mul _
  · apply (integrable_comp_mul_left_iff _ hR.ne').mp
    simp only [angular_density_rescale P lam R a hR c]
    exact (weighted_correction_integrable P (1 / 2) c).const_mul _

/-- The whole-line moment integrals equal the usual integrals over `X > 0`. -/
theorem physicalMoments_positive_radius (P : PositiveInterval) (lam R a : ℝ) (hR : 0 < R)
    (c : Coeff) :
    physicalMoments P lam R a c =
      ![∫ X in Ioi 0, ((physicalProfile P lam R a c X) ^ 2 - (cleanProfile lam R a X) ^ 2) / X,
        ∫ X in Ioi 0, (physicalProfile P lam R a c X) ^ 2 - (cleanProfile lam R a X) ^ 2,
        ∫ X in Ioi 0, Real.sqrt (2 * X) *
          (physicalProfile P lam R a c X - cleanProfile lam R a X)] := by
  have hclean {X : ℝ} (hX : X ≤ 0) : physicalProfile P lam R a c X = cleanProfile lam R a X := by
    have hz : correction P c (X / R) = 0 := by
      by_contra hn
      linarith [(correction_tsupport P c (subset_tsupport _ hn)).1, P.left_pos,
        div_nonpos_of_nonpos_of_nonneg hX hR.le]
    simp only [physicalProfile, cleanProfile, hz, add_zero]
  ext i
  fin_cases i <;> symm <;>
    apply setIntegral_eq_integral_of_forall_compl_eq_zero <;>
    intro X hX <;>
    rw [hclean (le_of_not_gt hX)] <;> simp

end NavierStokes.TerminalCompensation
