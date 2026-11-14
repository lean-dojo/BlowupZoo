/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.WholeSpace.Gaussian.Elliptic
import Euler.Analysis.Cutoffs.LogarithmicOptimization
import Euler.LocalTheory.Sobolev.VorticityCoordinates
import Euler.LocalTheory.Continuation.Logarithmic.Control
import Euler.LocalTheory.Continuation.Vorticity
import Euler.LocalTheory.Continuation.Basic
public import Euler.LocalTheory.Continuation.Maximal.VorticityIntegral

/-!
# The logarithmic gradient bound and the vorticity criterion

The vorticity assertion of Theorem 1.1, `∫₀^{T*} ‖curl u(t)‖_∞ dt = ∞`, is the Beale-Kato-Majda
criterion for the maximal solution. §6.3 proves it from the logarithmic bound (6.7),
`‖∇u‖_∞ ≤ C (1 + ‖u‖_{L²} + ‖ω‖_∞ log(e + ‖u‖_{H³}))`, where `‖u‖_{L²} = ‖u₀‖_{L²}` by
conservation of energy. In scalar form: if `ΔA = ∂ₐG - ∂_b J` with `G` and `J` bounded by `W`,
then every first derivative of `A` is at most `C (1 + ‖A‖_{L²} + W log(e + H))`, where `H`
bounds `‖∇³A‖_{L²}`. The paper splits the Biot-Savart kernel into the regions `|z| < d`,
`d < |z| < 2` and a far region. The split here is in heat time
(`Euler.WholeSpaceGaussian.elliptic_derivative_split`): heat times below `ε`, heat times between
`ε` and `1`, and the average at time `1` give the terms `ε^{1/4} H`, `W log(1/ε)` and `‖A‖_{L²}`.
The choice `ε = (e + H)^{-4}` of `Euler.LogarithmicCutoff.optimize_bound` takes the place of the
choice of `d`. Each coordinate of a divergence-free velocity satisfies such an identity, with `G`
and `J` coordinates of the vorticity, and this gives (6.7). The Grönwall step for
`log(e + ‖u‖_{H³})` then bounds the gradient integral by an exponential of the vorticity
integral. So bounded vorticity integrals would give an evolution on `[0, T*]`, which
`EulerOrdinarySobolev.FiniteLifespan.no_endpoint` excludes.

## Main results

* `Euler.WholeSpaceGaussian.elliptic_derivative_logarithmic`: the scalar logarithmic bound.
* `EulerOrdinarySobolev.logarithmic_gradient_bound`: the bound (6.7) at one time.
* `EulerOrdinarySobolev.Evolution.gradientIntegral_of_vorticity_bound`: a bound on the
  vorticity integral bounds the gradient integral.
* `EulerOrdinarySobolev.FiniteLifespan.vorticity_lintegral_eq_top`: the vorticity assertion of
  Theorem 1.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3 and Theorem 1.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
* J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler
  equations*, Comm. Math. Phys. 94 (1984), no. 1, 61–66,
  [doi:10.1007/BF01212349](https://doi.org/10.1007/BF01212349).
  The maximum norm of the vorticity controls the breakdown of smooth solutions: the continuation
  criterion stated in Section 1.1 of OpenAI's paper.
-/

public section

section

noncomputable section

namespace Euler.WholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter Set EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerOrdinarySobolev Laplacian
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-- The least common coefficient for the low, middle, and high heat scales. -/
def splitCost : ℝ := max lowCost (max middleCost 3)

/-- A constant dominates the split cost exactly when it dominates the low and middle costs and
`3`. -/
private theorem splitCost_le_iff {C : ℝ} :
    splitCost ≤ C ↔ lowCost ≤ C ∧ middleCost ≤ C ∧ 3 ≤ C := by
  simp only [splitCost, max_le_iff]

/-- The split cost dominates the low cost, the middle cost and `3`. -/
private theorem splitCost_bounds : lowCost ≤ splitCost ∧ middleCost ≤ splitCost ∧ 3 ≤ splitCost :=
  splitCost_le_iff.mp le_rfl

/-- The split cost is nonnegative. -/
private theorem splitCost_nonneg : 0 ≤ splitCost :=
  (by norm_num : (0 : ℝ) ≤ 3).trans splitCost_bounds.2.2

/-- The split cost is positive. -/
private theorem splitCost_pos : 0 < splitCost :=
  (by norm_num : (0 : ℝ) < 3).trans_le splitCost_bounds.2.2

/-- The heat split `elliptic_derivative_split`, optimized over the heat time by
`Euler.LogarithmicCutoff.optimize_bound`: `‖∂ⱼA(x)‖ ≤ C (1 + ‖A‖_{L²} + 4 W log(e + H))`, with
`C` the split cost and `H` a bound for the third derivative tensor `‖∇³A‖_{L²}`. -/
private theorem elliptic_derivative_logarithmic_bound (A G J : SmoothL2Field ℝ) (a b j : Fin 3)
    (hΔ : ∀ y, Δ A.field y = ∂[a] G.field y - ∂[b] J.field y)
    (W : ℝ) (hG : ∀ y, ‖G.field y‖ ≤ W) (hJ : ∀ y, ‖J.field y‖ ≤ W)
    (H : ℝ) (hH : ‖A.jetLp 3‖ ≤ H) (x : ℝ^3) :
    ‖∂[j] A.field x‖ ≤ splitCost * (1 + ‖A.toLp‖ + 4 * W * Real.log (Real.exp 1 + H)) := by
  have hH0 : 0 ≤ H := (norm_nonneg (A.jetLp 3)).trans hH
  have hW : 0 ≤ W := (norm_nonneg (G.field x)).trans (hG x)
  apply Euler.LogarithmicCutoff.optimize_bound _ splitCost ‖A.toLp‖ W H
    splitCost_nonneg hH0
  intro ε hε hε1
  have he : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε.le hε1.le)
  have hr : 0 ≤ ε ^ ((1:ℝ) / 4) := Real.rpow_nonneg hε.le _
  obtain ⟨hl, hm, hh⟩ := splitCost_bounds
  calc
    _ ≤ lowCost * ‖A.toLp‖ + middleCost * W * (-Real.log ε) + 3 * ε ^ ((1:ℝ) / 4) * ‖A.jetLp 3‖ :=
      elliptic_derivative_split A G J a b j hΔ W hG hJ x hε hε1.le
    _ =
        lowCost * ‖A.toLp‖ + middleCost * (W * (-Real.log ε)) +
        3 * (ε ^ ((1:ℝ) / 4) * ‖A.jetLp 3‖) := by ring
    _ ≤
        splitCost * ‖A.toLp‖ + splitCost * (W * (-Real.log ε)) +
        splitCost * (ε ^ ((1:ℝ) / 4) * H) := by
      apply add_le_add
      · exact add_le_add (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hm (mul_nonneg hW he))
      · exact mul_le_mul hh (mul_le_mul_of_nonneg_left hH hr)
          (mul_nonneg hr (norm_nonneg _)) splitCost_nonneg
    _ = _ := by ring

/-- The logarithmic derivative estimate in the form
`‖∂ⱼA(x)‖ ≤ 4 C (1 + ‖A‖_{L²} + W log(e + H))`, with `C` the split cost and `H` a bound for the
third derivative tensor `‖∇³A‖_{L²}`. -/
theorem elliptic_derivative_logarithmic (A G J : SmoothL2Field ℝ) (a b j : Fin 3)
    (hΔ : ∀ y, Δ A.field y = ∂[a] G.field y - ∂[b] J.field y)
    (W : ℝ) (hG : ∀ y, ‖G.field y‖ ≤ W) (hJ : ∀ y, ‖J.field y‖ ≤ W)
    (H : ℝ) (hH : ‖A.jetLp 3‖ ≤ H) (x : ℝ^3) :
    ‖∂[j] A.field x‖ ≤ 4 * splitCost * (1 + ‖A.toLp‖ + W * Real.log (Real.exp 1 + H)) := by
  have h := elliptic_derivative_logarithmic_bound A G J a b j hΔ W hG hJ H hH x
  have hdiff : 0 ≤ splitCost * (3 + 3 * ‖A.toLp‖) :=
    mul_nonneg splitCost_nonneg (by positivity)
  nlinarith only [h, hdiff]

end Euler.WholeSpaceGaussian

end

end

section

/-!
The whole-space logarithmic gradient estimate.  Every input norm belongs
to the given smooth L² field, and the vorticity is its curl.
The proof uses the constructed Gaussian kernel and its heat equation.
-/

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter Set Finset EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanCutoffCurl EulerMeanClassical
  Euler.WholeSpaceGaussian
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-- The constant `12 C = 3 · 4 C` in the logarithmic bound for the velocity gradient, with `C`
the split cost. -/
def logarithmicGradientConstant : ℝ := 12 * splitCost

/-- The logarithmic gradient constant is positive. -/
private theorem logarithmicGradientConstant_pos : 0 < logarithmicGradientConstant :=
  mul_pos (by norm_num) splitCost_pos

/-- The logarithmic gradient constant is nonnegative. -/
private theorem logarithmicGradientConstant_nonneg : 0 ≤ logarithmicGradientConstant :=
  logarithmicGradientConstant_pos.le

/-- The logarithmic gradient bound (6.7) of §6.3 at one time. A divergence-free smooth `L²`
field `A` on `ℝ³` with `‖curl A‖_∞ ≤ W` satisfies
`‖∇A(x)‖ ≤ K (1 + ‖A‖_{L²} + W log(e + ‖A‖_{H³}))` with the explicit constant
`K = logarithmicGradientConstant`, where `‖A‖_{H³}` is `tensorNorm 3 A`. With `ω = curl A`, each
coordinate satisfies `ΔAⱼ = ∂_{j+2} ω_{j+1} - ∂_{j+1} ω_{j+2}`, and the heat split
`Euler.WholeSpaceGaussian.elliptic_derivative_logarithmic` bounds its derivatives. The heat
split replaces the Biot-Savart kernel split of the paper. -/
theorem logarithmic_gradient_bound (A : SmoothL2Field ℝ^3)
    (hdiv : ∀ y, EulerSmoothLimit.divergence A.field y = 0) (W : ℝ)
    (hW : ∀ y, ‖vectorCurl A.field y‖ ≤ W) (x : ℝ^3) :
    ‖fderiv ℝ A.field x‖ ≤ logarithmicGradientConstant *
      (1 + ‖A.toLp‖ + W * Real.log (Real.exp 1 + tensorNorm 3 A)) := by
  have hW0 : 0 ≤ W := (norm_nonneg (vectorCurl A.field 0)).trans (hW 0)
  have hH0 := tensorNorm_nonneg 3 A
  have harg : 1 ≤ Real.exp 1 + tensorNorm 3 A :=
    (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans (le_add_of_nonneg_right hH0)
  have hlog : 0 ≤ Real.log (Real.exp 1 + tensorNorm 3 A) := Real.log_nonneg harg
  let K : ℝ := 4 * splitCost * (1 + ‖A.toLp‖ + W * Real.log (Real.exp 1 + tensorNorm 3 A))
  have hK : 0 ≤ K := by dsimp [K]; positivity [splitCost_nonneg]
  have hcomponent (i : Fin 3) (y : ℝ^3) :
      ‖(componentField (vorticityField A) i).field y‖ ≤ W := by
    rw [componentField_apply]
    exact (PiLp.norm_apply_le ((vorticityField A).field y) i).trans
      (by simpa only [vorticityField_apply] using hW y)
  have hjet : ‖A.jetLp 3‖ ≤ tensorNorm 3 A :=
    single_le_sum (fun _ _ ↦ norm_nonneg _) (by decide : 3 ∈ range (3 + 1))
  have hentries (i j : Fin 3) : ‖(fderiv ℝ A.field x (basisVector i)) j‖ ≤ K := by
    have h := elliptic_derivative_logarithmic (componentField A j)
      (componentField (vorticityField A) (j + 1)) (componentField (vorticityField A) (j + 2))
      (j + 2) (j + 1) i (componentField_laplacian A hdiv j) W
      (hcomponent (j + 1)) (hcomponent (j + 2)) (tensorNorm 3 A)
      ((componentField_jetLp_norm A j 3).trans hjet) x
    rw [componentField_partial] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) splitCost_nonneg)
    linarith [componentField_toLp_norm A j]
  have h := operator_norm_le_of_entries (fderiv ℝ A.field x) K hK hentries
  exact h.trans_eq (by unfold logarithmicGradientConstant; dsimp [K]; ring)

/-- The bound of `logarithmic_gradient_bound` for a field whose `L²` class is solenoidal. This
is the hypothesis `hlog` of
`EulerOrdinarySobolev.FiniteLifespan.vorticity_unbounded_of_logarithmic`. -/
theorem logarithmic_gradient_bound_solenoidal (A : SmoothL2Field ℝ^3) (W : ℝ)
    (hA : A.toLp ∈ solenoidalSpace) (hW : ∀ y, ‖vectorCurl A.field y‖ ≤ W) (x : ℝ^3) :
    ‖fderiv ℝ A.field x‖ ≤ logarithmicGradientConstant *
      (1 + ‖A.toLp‖ + W * Real.log (Real.exp 1 + tensorNorm 3 A)) :=
  logarithmic_gradient_bound A
    (solenoidal_representative_divergence A.toLp hA A.field A.smooth A.toLp_ae) W hW x

end EulerOrdinarySobolev

end

end

section

/-! Reduction of the vorticity blowup criterion to the whole-space
logarithmic gradient inequality. The geometric inequality remains an
explicit hypothesis here and is discharged by the kernel argument. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set Real EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerMeanSolenoidal

variable (C : ℝ) (hC : 0 ≤ C)
  (hlog : ∀ (A : SmoothL2Field ℝ^3) (W : ℝ), A.toLp ∈ solenoidalSpace →
    (∀ x, ‖EulerMeanCutoffCurl.vectorCurl A.field x‖ ≤ W) → ∀ x,
      ‖fderiv ℝ A.field x‖ ≤ C * (1 + ‖A.toLp‖ + W * log (exp 1 + tensorNorm 3 A)))

include hC hlog

/-- A bound `G` on the vorticity integral bounds the gradient integral by
`exp (C (T_max + G))`, with `C` depending on the initial velocity. -/
private theorem Evolution.gradientIntegral_of_vorticity_bound {T : ℝ} {hT : 0 ≤ T}
    (U : Evolution T hT) (Tmax G : ℝ) (hTmax : T ≤ Tmax)
    (hG : ∀ t, U.vorticityIntegral t ≤ G) (t : Icc (0 : ℝ) T) :
    U.gradientIntegral t ≤
      exp (logarithmicGronwallConstant C (U.velocity ⟨0, le_rfl, hT⟩) * (Tmax + G)) := by
  apply U.gradientIntegral_logarithmic_uniform C hC U.vorticityNormPath
    U.vorticityNormPath_nonneg _ Tmax G hTmax hG t
  intro s
  apply (U.gradientNormPath_le_iff s _).mpr
  exact hlog (U.velocity s) (U.vorticityNormPath s) (U.solenoidal s) (U.pointwise_vorticity_le s)

/-- On a finite lifespan the vorticity integral exceeds every bound. This is the conclusion
`∫₀^{T*} ‖curl u‖_∞ dt = ∞` of §6.3. -/
private theorem FiniteLifespan.vorticity_unbounded_of_logarithmic {A : SmoothL2Field ℝ^3}
    (L : FiniteLifespan A) (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (hSL : S < L.duration) (t : Icc (0 : ℝ) S),
      G < (L.evolution S hS hSL).vorticityIntegral t := by
  by_contra hn
  push Not at hn
  apply L.no_endpoint
  apply L.endpoint_of_bounded_gradient
    (exp (logarithmicGronwallConstant C A * (L.duration + G)))
  intro S hS hSL t
  have h := (L.evolution S hS hSL).gradientIntegral_of_vorticity_bound C hC hlog
    L.duration G hSL.le (hn S hS hSL) t
  simpa only [L.evolution_initial S hS hSL] using h

end EulerOrdinarySobolev

end

end

section

/-! The ordinary Euler vorticity blowup criterion, with the whole-space
logarithmic estimate proved and instantiated. No spatial estimate or
unboundedness assumption remains in these conclusions. -/

noncomputable section

namespace EulerOrdinarySobolev.FiniteLifespan

open Set Filter MeasureTheory EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field
open scoped ENNReal

variable {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)

/-- Partial vorticity integrals exceed every finite bound. -/
theorem vorticityIntegral_unbounded (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (hSL : S < L.duration)
      (t : Icc (0 : ℝ) S), G < (L.evolution S hS hSL).vorticityIntegral t :=
  vorticity_unbounded_of_logarithmic logarithmicGradientConstant
    logarithmicGradientConstant_nonneg logarithmic_gradient_bound_solenoidal L G

/-- The vorticity assertion of Theorem 1.1: the maximal solution `u` on `[0, T*)` of a finite
lifespan has `∫₀^{T*} ‖curl u(t)‖_∞ dt = ∞`. This is the Beale–Kato–Majda criterion, proved
in §6.3 through the logarithmic bound (6.7) (`logarithmic_gradient_bound`). The integral is the
lower Lebesgue integral of `‖ω(t)‖_∞` over `[0, T*)` in `[0, ∞]`, so the divergence does not
depend on the convention for nonintegrable real integrals. -/
theorem vorticity_lintegral_eq_top :
    (∫⁻ r in Ico (0 : ℝ) L.duration, ENNReal.ofReal (L.maximalVorticityDensity r))=⊤ :=
  L.maximalVorticity_lintegral_eq_top L.vorticityIntegral_unbounded

end EulerOrdinarySobolev.FiniteLifespan

end

end
