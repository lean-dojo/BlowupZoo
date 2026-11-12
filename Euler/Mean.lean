/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Packets.Regularity.EnvelopeBounds
import Euler.Mean.Sobolev.PathLpBlocks
public import Euler.Mean.Sobolev.CylinderWordBounds
import Euler.Mean.Packets.Forcing.PressureForcing
import Euler.Mean.Packets.Regularity.Jets
import Euler.Packets.Cylinder.Budgets.CoefficientBounds

/-!
# The mean inverse: §3.3 and Lemma 3.2(a)

Section 3.3 of the paper solves the mean equation (3.19),
`B_t + M B + dq̄ = f`, `d · B = 0`, `supp B(0) ⊂ {|ℓy| ≤ 2}`,
on `[0, S]` for an angle-independent force `f`, with `B` and `q̄` angle independent. Only the
initial velocity is localized; at positive times the mean field may be nonlocal. Lemma 3.2(a)
adds the derivative bounds in the shift convention (3.1): a force of shift `d - 10` with constant
profile `h₀` gives `B`, `B_t` and `dq̄` of shift `d` with the same profile, at a radius `R = P^c`
that depends neither on `d` nor on the number of expansion terms. Proposition 3.1 uses the step in
§3.5 for the mean coefficients of each packet.

## How it works

We write the velocity as the time derivative of a displacement that vanishes at the final time,
`B = F z_t` with `div_y z = 0` and `z(S) = 0`, so that the support condition at time zero becomes
a boundary condition. The boundary term of the variational problem (3.21) uses the operator
`𝒜 = curl χ N χ curl` of (3.20), which is nonnegative and whose output is divergence free and
supported in `{|ℓy| ≤ 2}`; the problem imposes `z_t(0) = L 𝒜 z(0)`. The hard part is coercivity.
The boundary term coming from `M(0)` can be negative on a small ball, and we absorb it with the
local mass estimate (3.23), which compares `z(0)` with `w = N curl(χ curl z(0))`: the difference
is harmonic on that ball. With the smallness condition (3.11) the form is coercive, the
Lax–Milgram theorem gives `z`, and integration by parts gives the strong equation (3.24) and the
initial condition (3.25). For the derivative bounds we differentiate the weak problem by difference
quotients, put every commutator on a coefficient, and count the shifts each step costs, as in the
table (3.32).

## Main definitions

* `Euler.MeanPacketProvider.Budget`: the coefficient data and inverse budgets of the mean inverse,
  with a forcing amplitude `C_f ≥ max(1, √S)`.
* `Euler.MeanPacketProvider.Budget.pressureGradientCost`: the amplitude of the bound for `∇q̄`.
* `EulerMeanBoundary.boundaryOperator`: the operator `𝒜` of (3.20).
* `Euler.MeanSourceInverse.sourceMeanSolver`: the Lax–Milgram inverse of (3.21).

## Main results

* `Euler.MeanPacketProvider.SobolevData.path_envelope_bounds`: Lemma 3.2(a), with shift `d + 2`
  for `B` and `d + 3` for `B_t` and `dq̄`, linearly in the forcing amplitude.
* `Euler.MeanPacketProvider.Budget.word_bounds`: the same bounds as word bounds on the cylinder,
  with `∇q̄` in place of `dq̄`.
* `Euler.MeanPacketProvider.Budget.three_shift_bounds`: all three outputs at shift `d + 3`.
* `Euler.MeanPacketProvider.Budget.grade_profile_bounds`: the bounds for a force with profile
  `H₀^(2p-2)`, with the same budget at every grade `p`.
* `EulerMeanCutoffCurl.cutoff_curl_bound`: the pairing estimate (3.22) on tests.
* `EulerMeanHarmonic.localL2Energy_ball_le`: the local mass estimate (3.23).
* `Euler.MeanVariationalInverse.meanWeakSolution_strong`: the strong equation (3.24) and the
  initial condition (3.25).
* `Euler.MeanPacketProvider.Forcing.equation`: the equation of (3.19).
* `Euler.MeanPacketProvider.meanSolve_initial_support` and
  `Euler.MeanPacketProvider.meanSolve_zero_initial`: the support of `B(0)`, and `B(0) = 0` when
  `L = 0`.

## Layout

* `Solenoidal/`: the solenoidal space `L²_σ`, the gradient space and the projection `P_σ`, the
  homogeneous space `Ḣ¹` on which (3.20) is built, and integration by parts for curls.
* `Localization/`: the pairing estimate (3.22), the rescaled cutoff `χ(y) = χ_o(ℓy)`, local `L²`
  masses, dilations and mollifiers.
* `Harmonic/`: interior estimates for harmonic fields, and the split of `z(0)` into
  `w = N curl(χ curl z(0))` and a harmonic remainder, used in (3.23).
* `Boundary/`: the operator `𝒜` of (3.20), its factorial bounds displayed after (3.22), its
  translation and reflection covariance, and the local mass estimate (3.23).
* `Coefficients/`: the multipliers `F`, `Fᵀ`, `FᵀF` and `M` on `L²`, their time derivatives and
  the translation of coefficient paths.
* `Variational/`: the form (3.21) with its boundary term, its factorial bounds, and its
  Lax–Milgram inverse on spatial `L²`.
* `Fixed/`: the coercive inverse on a fixed Hilbert space of coordinate derivatives, its
  fixed-order Sobolev bounds, and its translation and reflection covariance.
* `Strong/`: the strong equation (3.24), the initial condition (3.25), and time and all-order
  estimates for the strong fields.
* `Translation/`: spatial translation of the time spaces, of the projection and of the Gram
  inverse, and the all-order spatial estimates of the proof of Lemma 3.2.
* `Reflection/`: the reflection `y ↦ -y` on `L²` and on the time spaces, for the parity of §3.5.
* `Reconstruction/`: smooth representatives from translation orbits, the initial momentum trace
  behind (3.25), and paths rebuilt from their time derivatives.
* `Continuous/`: continuous paths for `z_tt`, `B`, `B_t` and `dq̄ = f - B_t - M B`, and the
  equation of (3.19) at every time.
* `Classical/`: the constraints of (3.19) pointwise, and classical time derivatives.
* `Pressure/`: the normalized scalar `q̄` with `∇q̄ = Fᵀ dq̄`, from (3.26).
* `Sobolev/`: Sobolev bounds for `z_tt`, the time traces and the physical fields, the passage
  from uniform-time to `L²`-in-time bounds, and word bounds on the cylinder.
* `Source/`: the inverse for the coefficients of §3.2, coercive by (3.11) and (3.23), with its
  strong form and its Sobolev word estimates.
* `Packets/`: the provider used in §3.5: the data, the admissible forcing, the contract (angle
  independence, `d · B = 0`, `supp B(0) ⊂ {|ℓy| ≤ 2}`), the envelope bounds, homogeneity, parity,
  and `B(0) = 0` when `L = 0`.

## Implementation notes

The derivative bounds use bounds on `F` and `F_t` only. By `F_tt = -HF`, `F(0) = I` and
`F_t(0) = M(0)`, one integration by parts turns the form (3.21) into
`∫ (F z_t · (F b)_t - F_t z_t · F b) dt + L ⟨𝒜 z(0), b(0)⟩`
(`Euler.MeanFixedSpaceInverse.fixedMeanOperator_eq_momentum`,
`Euler.MeanPacketProvider.Data.sourceForm_eq_momentum`): the boundary term of the integration
cancels the term of `M(0)`. So `Euler.MeanPacketProvider.SobolevData` carries no bound on `H`, on
`F_tt` or on `M(0)`; these enter only through the equations (3.6) and the coercivity (3.11).

The paper allows ten shifts and absorbs constant factors into the ones it does not spend. We spend
two shifts for `B` and three for `B_t` and `dq̄`, and keep the constant factors as explicit
amplitudes: in `Euler.MeanPacketProvider.SobolevData.path_envelope_bounds` they are
`velocityAmplitude`, `derivativeAmplitude` and `pressureAmplitude` of the data
`Euler.MeanPacketProvider.SobolevData`, which depend neither on the shift nor on the profile.

Proposition 3.1 uses the step in §3.5. For `2 ≤ p ≤ N_k` the mean coefficient `B_p` solves
(3.37), which is (3.19) with the force `f̄_p` of (3.36); this force has shift `b_p - 10` and
constant profile `H₀^(2p-2)`, with `b_p` and `H₀` from (3.39). The budget
`Euler.MeanPacketProvider.Budget` is fixed by the source data before the grade `p`, and
`Euler.MeanPacketProvider.Budget.grade_profile_bounds` gives the bounds at every grade that
`Euler.MeanPacketProvider.Budget.grade_bounds` passes to the recursion. The support of `B_p(0)`
gives the support `{|a| ≤ 2}` of the initial mean increment in Claim 3 (§3.9), and
`B_p(0) = 0` when `L = 0`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3 and Lemma 3.2(a).
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8, the same step in more detail.
-/

public section

section

noncomputable section

namespace Euler.MeanPacketProvider.SobolevData

open Euler.MeanTimeContinuousTranslation Euler.ParameterWordGevrey Euler.Gevrey
  Euler.PacketProfileRecursion
open scoped ContDiff

variable {D : Data} {ι : Type*} [Fintype ι] {q : ℕ} {R : ℝ}

/-- The Sobolev radius is nonnegative. -/
theorem radius_nonneg (E : SobolevData D ι q R) : 0 ≤ R := by
  have hr : 0 ≤ E.Rc := (by norm_num : (0 : ℝ) ≤ 1024).trans E.radius_lower
  have hrc := sobolevCoefficientRadius_nonneg (ι := ι) E.Rc hr
  have hm : 0 ≤ E.M := (by norm_num : (0 : ℝ) ≤ 1).trans E.inverse_cost_lower
  exact (mul_nonneg (mul_nonneg (by norm_num) hm) (by linarith)).trans E.radius_budget

/-- **Lemma 3.2(a), the mean inverse.** The data `D` carry the coefficients of the mean equation
(3.19) with the hypotheses of §3.2, and `E` holds Gevrey bounds for `F` and `F_t` only
and the budgets of the inverse of (3.21) at the radius `R`, with forcing amplitude
`C_f ≥ max(1, √S)`. Suppose the angle-independent force `f` has shift `d` with constant profile
`A` in the sense of (3.1): for every `n`, the sum over derivative words of length `n` of the
`H^q` norms of `f` (sums of the `L²` norms of all derivatives of order at most `q`), taken
uniformly in time, is at most `A R^(n+d) ((n+d)!)²`. Then `B` has shift
`d + 2`, and `B_t` and `dq̄ = f - B_t - M B` have shift `d + 3`, with the profile `A` multiplied
by `E.velocityAmplitude`, `E.derivativeAmplitude` and `E.pressureAmplitude`. The radius and the
amplitudes depend neither on `d` nor on `A`. The paper allows ten shifts and absorbs the
amplitudes into them. -/
theorem path_envelope_bounds (E : SobolevData D ι q R)
    (hCf1 : 1 ≤ E.Cf) (hCfT : Real.sqrt D.T ≤ E.Cf)
    (directions : ι → ℝ^3) (hd : ∀ i, ‖directions i‖ ≤ 1)
    {raw : VectorField} (G : Forcing D raw) (d : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b G.path) n a ≤
      A*majorant R d n) :
    (∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b G.velocityPath) n a ≤
      A*(E.velocityAmplitude*majorant R (d+2) n)) ∧
    (∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b G.derivativePath) n a ≤
      A*(E.derivativeAmplitude*majorant R (d+3) n)) ∧
    (∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b G.pressureForcePath) n a ≤
      A*(E.pressureAmplitude*majorant R (d+3) n)) := by
  apply E.envelope_bounds directions hd G d A hA
  · intro n a
    have h := (pathLp_block_le directions q D.T D.T_pos.le G.path G.path_orbit n a).trans
      (mul_le_mul_of_nonneg_left (hb n a) (Real.sqrt_nonneg D.T))
    have hm := mul_nonneg hA (majorant_nonneg R E.radius_nonneg d n)
    have hc := mul_le_mul_of_nonneg_right hCfT hm
    exact h.trans (by nlinarith)
  · intro n a
    have hm := mul_nonneg hA (majorant_nonneg R E.radius_nonneg d n)
    have hc := mul_le_mul_of_nonneg_right hCf1 hm
    exact (hb n a).trans (by nlinarith)

end Euler.MeanPacketProvider.SobolevData

end

end

section

/-!
## The mean inverse on the cylinder

A budget adds the lower bounds `C_f ≥ 1` and `C_f ≥ √S` to the coefficient data, so it is fixed
by the source data before the forcing amplitude, shift or grade. The bounds of Lemma 3.2(a) are
restated for fields on the cylinder `ℝ³ × 𝕋`, measured by words in the three label directions
and the angle, which is the form in which the recursion of §3.5 reads them. The third output is
the pressure gradient `∇q̄ = Fᵀ dq̄` of (3.26).
-/

noncomputable section

namespace Euler.MeanPacketProvider

open Set Real ContinuousLinearMap InnerProductSpace Euler.MeanCoefficients
  Euler.MeanTimeContinuousTranslation Euler.ParameterWordGevrey Euler.Gevrey
  Euler.MeanStrongContinuousGevrey Euler.PacketPointJets Euler.PacketProfileRecursion
  Euler.PacketCylinderField
open Euler.CylinderSobolev (spatialDirection spatialDirection_norm_le)
open scoped ContDiff BoundedContinuousFunction

/-- The Sobolev budget of the mean inverse in the four cylinder directions, with a forcing
amplitude at least `max 1 (√T)` that pays for the inclusion of continuous paths into L² in time.
-/
structure Budget (D : Data) (q : ℕ) (R : ℝ) extends SobolevData D (Fin 4) q R where
  /-- The forcing amplitude is at least one. -/
  forcing_one : 1 ≤ Cf
  /-- The forcing amplitude is at least `√T`. -/
  forcing_time : sqrt D.T ≤ Cf

/-- The frame of the source data as a coefficient path on the cylinder domain. -/
def Data.frameCoefficient (D : Data) : Coefficient D.T
    (fun z ↦ D.F.field (D.clamp z.1) z.2.1) where
  path := D.F.field
  orbit := D.F.translation_contDiff
  raw_eq t x θ := by rw [Data.clamp_coe]

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)
  (P : ℝ) [Fact (0 < P)]

/-- The mean pressure force as a cylinder field. -/
def pressureForceCylinderField : Euler.PacketCylinderField.Field P D.T G.pressureForce :=
  G.pressureForceForcing.toCylinderField P

/-- The spatial gradient `∇q̄` of the normalized mean pressure as a cylinder field, obtained by
applying `Fᵀ` to the pressure force. -/
@[expose] def pressureGradientCylinderField :
    Euler.PacketCylinderField.Field P D.T (pressureGradient G.scalar) :=
  (D.frameCoefficient.adjoint.multiply (G.pressureForceCylinderField P)).congr (by
    intro t x θ
    change pressureGradient G.scalar (t,(x,θ)) =
      (D.F.field (D.clamp t) x).adjoint (G.pressureForce (t,(x,θ)))
    rw [Data.clamp_coe]
    change (toDual ℝ ℝ^3).symm ((pressureJet G.scalar (t,(x,θ))).2.comp spatialInjection) = _
    rw [pressureJet_spatial_derivative G.scalar t x θ
      ((G.scalar_spatial_smooth t).differentiable (by simp) (x,θ))]
    exact G.scalarGradient_eq t x θ)

/-- A spatial block bound on the translation orbit gives the cylinder word bound, with the
embedding factor absorbed into the amplitude. -/
private theorem restore_cylinder_word_bound {q d : ℕ} {R A C : ℝ}
    (hb : ∀ n a, block spatialDirection q (fun b : ℝ^3 ↦ pathTranslation D.T b G.path) n a ≤
      ((P⁻¹*sqrt P)*A)*(C*majorant R d n)) :
    (G.toCylinderField P).WordBound q R (A*C) d := by
  have hh := G.toCylinderField_word_bound P (A := ((P⁻¹*sqrt P)*A)*C) (fun n a ↦
    (hb n a).trans_eq (by ring))
  have hC : sqrt P*(((P⁻¹*sqrt P)*A)*C) = A*C := by
    calc
      _ = (sqrt P*(P⁻¹*sqrt P))*(A*C) := by ring
      _ = _ := by rw [embedding_mean_norm_product, one_mul]
  simpa only [hC] using hh

end Forcing

namespace Budget

variable {D : Data} {q : ℕ} {R : ℝ} (B : Budget D q R)

/-- Amplitude of the mean velocity estimate. -/
@[expose] def velocityCost : ℝ := B.toSobolevData.velocityAmplitude
/-- Amplitude of the mean time-derivative estimate. -/
@[expose] def derivativeCost : ℝ := B.toSobolevData.derivativeAmplitude
/-- Amplitude of the pressure-force estimate. -/
@[expose] def pressureForceCost : ℝ := B.toSobolevData.pressureAmplitude
/-- Amplitude of the pressure-gradient estimate, the pressure-force cost times the frame
multiplier cost. -/
@[expose] def pressureGradientCost : ℝ :=
  3*sobolevCoefficientAmplitude (Fin 4) q B.Rc B.CF*B.pressureForceCost

/-- The coefficient radius is nonnegative. -/
theorem coefficient_radius_nonneg : 0 ≤ B.Rc :=
  (by norm_num : (0:ℝ) ≤ 1024).trans B.radius_lower

/-- The Sobolev radius is at least one and dominates the coefficient radius requirement. -/
theorem radius_bounds : 1 ≤ R ∧ sobolevCoefficientRadius (Fin 4) B.Rc ≤ R := by
  have hr := sobolevCoefficientRadius_nonneg (ι := Fin 4) B.Rc B.coefficient_radius_nonneg
  have hm := B.inverse_cost_lower
  have h := B.radius_budget
  constructor <;> nlinarith only [hr, hm, h]

/-- All four output costs are nonnegative. -/
theorem costs_nonneg : 0 ≤ B.velocityCost ∧ 0 ≤ B.derivativeCost ∧
    0 ≤ B.pressureForceCost ∧ 0 ≤ B.pressureGradientCost := by
  have hF := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q B.Rc B.CF
    B.coefficient_radius_nonneg B.CF_nonneg
  have hF₁ := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q B.Rc B.CF₁
    B.coefficient_radius_nonneg B.CF₁_nonneg
  have hT := coordinateTraceCost_nonneg D.T D.T_pos.le
  have hf := B.Cf_nonneg
  unfold velocityCost derivativeCost pressureGradientCost pressureForceCost
    SobolevData.velocityAmplitude SobolevData.derivativeAmplitude SobolevData.pressureAmplitude
  constructor
  · positivity
  constructor
  · positivity
  constructor <;> positivity

/-- Gevrey bound for the translated frame coefficient path. -/
private theorem frameCoefficient_bound (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath D.frameCoefficient.path) a‖ ≤
      B.CF*majorant B.Rc 0 n :=
  D.F.norm_iteratedFDeriv_translation_le n (B.CF*majorant B.Rc 0 n)
    (mul_nonneg B.CF_nonneg (majorant_nonneg B.Rc B.coefficient_radius_nonneg 0 n))
    (B.frame_bound n) a

/-- Word bounds at the forcing radius for the cylinder fields of `B`, `B_t` and the pressure force.
The period factors from the angular average and the constant extension cancel. -/
private theorem physical_word_bounds (P : ℝ) [Fact (0 < P)] {raw : VectorField}
    (G : Forcing D raw) (d : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hG : (G.toCylinderField P).WordBound q R A d) :
    (G.vectorCylinderField P).WordBound q R (A*B.velocityCost) (d+2) ∧
    (G.vectorDerivativeCylinderField P).WordBound q R (A*B.derivativeCost) (d+3) ∧
    (G.pressureForceCylinderField P).WordBound q R (A*B.pressureForceCost) (d+3) := by
  have hA' : 0 ≤ (P⁻¹*sqrt P)*A := by
    have hp := (Fact.out : 0 < P)
    positivity
  obtain ⟨hv, hd, hp⟩ := B.toSobolevData.path_envelope_bounds B.forcing_one B.forcing_time
    spatialDirection spatialDirection_norm_le G d ((P⁻¹*sqrt P)*A) hA'
    (G.ordinary_word_bound P hG)
  exact ⟨G.vectorForcing.restore_cylinder_word_bound P hv,
    G.vectorDerivativeForcing.restore_cylinder_word_bound P hd,
    G.pressureForceForcing.restore_cylinder_word_bound P hp⟩

/-- The mean solver costs at most three shifts at the same radius, with amplitudes linear in the
forcing amplitude. The third output is the pressure gradient `∇q̄`. -/
private theorem word_bounds (P : ℝ) [Fact (0 < P)] {raw : VectorField}
    (G : Forcing D raw) (d : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hG : (G.toCylinderField P).WordBound q R A d) :
    (G.vectorCylinderField P).WordBound q R (A*B.velocityCost) (d+2) ∧
    (G.vectorDerivativeCylinderField P).WordBound q R (A*B.derivativeCost) (d+3) ∧
    (G.pressureGradientCylinderField P).WordBound q R (A*B.pressureGradientCost) (d+3) := by
  obtain ⟨hv, hd, hp⟩ := B.physical_word_bounds P G d A hA hG
  have hprod := hp.multiply D.frameCoefficient.adjoint B.Rc B.CF
    B.coefficient_radius_nonneg B.CF_nonneg (mul_nonneg hA B.costs_nonneg.2.2.1) B.radius_bounds.2
    (D.frameCoefficient.adjoint_bound B.Rc B.CF B.frameCoefficient_bound)
  refine ⟨hv, hd, ?_⟩
  change (D.frameCoefficient.adjoint.multiply (G.pressureForceCylinderField P)).WordBound q R
    (A*B.pressureGradientCost) (d+3)
  convert! hprod using 1
  unfold pressureGradientCost
  ring

/-- `word_bounds` with the forcing bound taken from any cylinder field of the raw forcing. -/
private theorem word_bounds_of_field (P : ℝ) [Fact (0 < P)] {raw : VectorField}
    (G : Forcing D raw) (F : Euler.PacketCylinderField.Field P D.T raw)
    (d : ℕ) (A : ℝ) (hA : 0 ≤ A) (hF : F.WordBound q R A d) :
    (G.vectorCylinderField P).WordBound q R (A*B.velocityCost) (d+2) ∧
    (G.vectorDerivativeCylinderField P).WordBound q R (A*B.derivativeCost) (d+3) ∧
    (G.pressureGradientCylinderField P).WordBound q R (A*B.pressureGradientCost) (d+3) :=
  B.word_bounds P G d A hA (hF.transfer (G.toCylinderField P))

/-- The velocity, time derivative and pressure gradient all obey word bounds with shift `d + 3`,
well within the allowance of ten shifts. -/
private theorem three_shift_bounds (P : ℝ) [Fact (0 < P)] {raw : VectorField}
    (G : Forcing D raw) (F : Euler.PacketCylinderField.Field P D.T raw)
    (d : ℕ) (A : ℝ) (hA : 0 ≤ A) (hF : F.WordBound q R A d) :
    (G.vectorCylinderField P).WordBound q R (A*B.velocityCost) (d+3) ∧
    (G.vectorDerivativeCylinderField P).WordBound q R (A*B.derivativeCost) (d+3) ∧
    (G.pressureGradientCylinderField P).WordBound q R (A*B.pressureGradientCost) (d+3) := by
  obtain ⟨hv, hd, hp⟩ := B.word_bounds_of_field P G F d A hA hF
  exact ⟨hv.mono_shift B.radius_bounds.1 (mul_nonneg hA B.costs_nonneg.1) (by omega), hd, hp⟩

/-- `three_shift_bounds` for a force with the constant profile `H₀^(2p-2)` that (3.39) gives the
mean force at order `p`. The same source budget applies at every grade. -/
theorem grade_profile_bounds (P : ℝ) [Fact (0 < P)] {raw : VectorField}
    (G : Forcing D raw) (F : Euler.PacketCylinderField.Field P D.T raw)
    (p d : ℕ) (A H₀ : ℝ) (hA : 0 ≤ A) (hH₀ : 0 ≤ H₀)
    (hF : F.WordBound q R (A * H₀ ^ (2 * p - 2)) d) :
    (G.vectorCylinderField P).WordBound q R ((A*B.velocityCost)*H₀^(2*p-2)) (d+3) ∧
    (G.vectorDerivativeCylinderField P).WordBound q R ((A*B.derivativeCost)*H₀^(2*p-2)) (d+3) ∧
    (G.pressureGradientCylinderField P).WordBound q R ((A*B.pressureGradientCost)*H₀^(2*p-2))
    (d+3) := by
  have hh := B.three_shift_bounds P G F d (A*H₀^(2*p-2)) (mul_nonneg hA (pow_nonneg hH₀ _)) hF
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hh

end Budget
end Euler.MeanPacketProvider

end

end
