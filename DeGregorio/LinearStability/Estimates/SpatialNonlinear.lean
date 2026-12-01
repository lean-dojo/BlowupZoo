/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Estimates.Nonlinear
import CAS.ExactTactic

/-!
# Spatial nonlinear energy bounds

Endpoint cancellation retains the combination `a + (x - z) w' / (2 w)` in the
transport coefficient. Taking the minimum of the two endpoint bounds gives
the spatial coefficients `Z₁` and `Z₂` of (10.15) and (10.18) in the supplementary
material of Chen, Hou and Huang, with `a = 3/2` and `a = 1/2`, respectively.

The curvature term uses a weighted Young inequality and a local vorticity
envelope, giving `Z₃` from (10.20). The local velocity estimates, the weighted
Hilbert comparison, and the numerical spatial margin are hypotheses.

## Main definitions

* `spatialNonlinearCoefficient`: the coefficients `Z₁` and `Z₂`, the better of the two
  endpoint estimates at each point.
* `spatialCrossCoefficient`: the coefficient `Z₃`.

## Main results

* `nonlinear_coefficients_le_spatial`: the `Z₁`, `Z₂` bounds for the damping coefficients.
* `abs_integral_nonlinear_cross_le_spatial`: the `Z₃` bound for the curvature term.
* `nonlinearEnergyProduction_le_spatial`: the spatial nonlinear bound (10.21).

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Sections 10.2 and 10.3, equations (10.11) to (10.21).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace DeGregorio.LinearStability

/-- One endpoint contribution to `Z₁` or `Z₂`. The velocity derivative difference
is bounded by `A E`, and the velocity remainder by `R |d| E`. -/
def endpointNonlinearCoefficient (a γ A R d w wX : ℝ) : ℝ :=
  γ * |a + d * wX / (2 * w)| + a * A + R * |d * wX / (2 * w)|

/-- Independent trace, amplitude, remainder and logarithmic bounds control one
endpoint coefficient. The trace and remainder upper bounds are nonnegative. -/
theorem endpointNonlinearCoefficient_le_of_bounds
    {a γ A R d w wX Γ K S B H : ℝ}
    (ha : 0 ≤ a) (hΓ : 0 ≤ Γ) (hS : 0 ≤ S)
    (hγ : γ ≤ Γ) (hA : A ≤ K) (hR : R ≤ S)
    (hshift : |a + d * wX / (2 * w)| ≤ B)
    (hlog : |d * wX / (2 * w)| ≤ H) :
    endpointNonlinearCoefficient a γ A R d w wX ≤ Γ * B + a * K + S * H := by
  unfold endpointNonlinearCoefficient
  exact add_le_add
    (add_le_add
      ((mul_le_mul_of_nonneg_right hγ (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hshift hΓ))
      (mul_le_mul_of_nonneg_left hA ha))
    ((mul_le_mul_of_nonneg_right hR (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hlog hS))

/-- The better of the origin and right endpoint estimates, keeping the spatial
dependence of the weight and of the velocity difference and remainder bounds. -/
def spatialNonlinearCoefficient
    (a γ₀ γL A₀ AL R₀ RL L x w wX : ℝ) : ℝ :=
  min (endpointNonlinearCoefficient a γ₀ A₀ R₀ x w wX)
    (endpointNonlinearCoefficient a γL AL RL (x - L) w wX)

/-- Cancellation of the normalized transport at an endpoint proves the local
coefficient estimate without separately bounding its two singular summands. -/
private theorem abs_transport_coefficient_le_endpoint
    {a c x z E γ A R : ℝ} {u uX w wX : ℝ → ℝ}
    (ha : 0 ≤ a) (hnormalization : c * z + u z = 0)
    (htrace : |c + uX z| ≤ γ * E)
    (hdifference : |uX x - uX z| ≤ A * E)
    (hremainder : |u x - u z - uX z * (x - z)| ≤ R * |x - z| * E) :
    |a * (c + uX x) + (c * x + u x) * wX x / (2 * w x)| ≤
      endpointNonlinearCoefficient a γ A R (x - z) (w x) (wX x) * E := by
  have hu : u z = -c * z := by linarith
  have heq :
      a * (c + uX x) + (c * x + u x) * wX x / (2 * w x) =
        (c + uX z) * (a + (x - z) * wX x / (2 * w x)) +
          a * (uX x - uX z) +
          (u x - u z - uX z * (x - z)) * (wX x / (2 * w x)) := by
    rw [hu]
    ring
  rw [heq]
  calc
    _ ≤ |c + uX z| * |a + (x - z) * wX x / (2 * w x)| +
        a * |uX x - uX z| +
        |u x - u z - uX z * (x - z)| * |wX x / (2 * w x)| := by
      simpa only [abs_mul, abs_of_nonneg ha] using
        (abs_add_le
          ((c + uX z) * (a + (x - z) * wX x / (2 * w x)) +
            a * (uX x - uX z))
          ((u x - u z - uX z * (x - z)) * (wX x / (2 * w x)))).trans
          (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (γ * E) * |a + (x - z) * wX x / (2 * w x)| +
        a * (A * E) + (R * |x - z| * E) * |wX x / (2 * w x)| := by
      gcongr
    _ = _ := by
      unfold endpointNonlinearCoefficient
      rw [mul_div_assoc, abs_mul]
      ring

/-- Both endpoint estimates hold simultaneously, so their minimum controls the
transport coefficient. This includes zero energy. -/
private theorem abs_transport_coefficient_le_spatial
    {a c L x E γ₀ γL A₀ AL R₀ RL : ℝ} {u uX w wX : ℝ → ℝ}
    (ha : 0 ≤ a) (hE : 0 ≤ E) (hzero : u 0 = 0) (hL : c * L + u L = 0)
    (htrace₀ : |c + uX 0| ≤ γ₀ * E) (htraceL : |c + uX L| ≤ γL * E)
    (hdiff₀ : |uX x - uX 0| ≤ A₀ * E) (hdiffL : |uX x - uX L| ≤ AL * E)
    (hrem₀ : |u x - u 0 - uX 0 * x| ≤ R₀ * |x| * E)
    (hremL : |u x - u L - uX L * (x - L)| ≤ RL * |x - L| * E) :
    |a * (c + uX x) + (c * x + u x) * wX x / (2 * w x)| ≤
      spatialNonlinearCoefficient a γ₀ γL A₀ AL R₀ RL L x (w x) (wX x) * E := by
  have h₀ := abs_transport_coefficient_le_endpoint (w := w) (wX := wX) ha
    (by simpa using hzero : c * 0 + u 0 = 0) htrace₀ hdiff₀
    (by simpa only [sub_zero] using hrem₀)
  have h₁ := abs_transport_coefficient_le_endpoint (w := w) (wX := wX) ha
    hL htraceL hdiffL hremL
  simpa only [spatialNonlinearCoefficient, sub_zero, min_mul_of_nonneg _ _ hE] using
    le_min h₀ h₁

/-- The exact vorticity and derivative damping coefficients satisfy the spatial
`Z₁`, `Z₂` bounds from the same endpoint velocity estimates. -/
theorem nonlinear_coefficients_le_spatial
    {c L x E γ₀ γL A₀ AL R₀ RL : ℝ} {u uX φ φX ψ ψX : ℝ → ℝ}
    (hφ : φ x ≠ 0) (hψ : ψ x ≠ 0)
    (hE : 0 ≤ E) (hzero : u 0 = 0) (hL : c * L + u L = 0)
    (htrace₀ : |c + uX 0| ≤ γ₀ * E) (htraceL : |c + uX L| ≤ γL * E)
    (hdiff₀ : |uX x - uX 0| ≤ A₀ * E) (hdiffL : |uX x - uX L| ≤ AL * E)
    (hrem₀ : |u x - u 0 - uX 0 * x| ≤ R₀ * |x| * E)
    (hremL : |u x - u L - uX L * (x - L)| ≤ RL * |x - L| * E) :
    |dampingCoefficient c c u uX φ φX x| ≤
        spatialNonlinearCoefficient (3 / 2) γ₀ γL A₀ AL R₀ RL L x (φ x) (φX x) * E ∧
      |derivativeDampingCoefficient c u uX ψ ψX x| ≤
        spatialNonlinearCoefficient (1 / 2) γ₀ γL A₀ AL R₀ RL L x (ψ x) (ψX x) * E := by
  have h₀ := abs_transport_coefficient_le_spatial (a := 3 / 2) (w := φ) (wX := φX)
    (by norm_num) hE hzero hL htrace₀ htraceL hdiff₀ hdiffL hrem₀ hremL
  have h₁ := abs_transport_coefficient_le_spatial (a := 1 / 2) (w := ψ) (wX := ψX)
    (by norm_num) hE hzero hL htrace₀ htraceL hdiff₀ hdiffL hrem₀ hremL
  have hD :
      dampingCoefficient c c u uX φ φX x =
        3 / 2 * (c + uX x) + (c * x + u x) * φX x / (2 * φ x) := by
    unfold dampingCoefficient transportWeightDerivative transportProfile
    cas
  have hD₁ :
      derivativeDampingCoefficient c u uX ψ ψX x =
        1 / 2 * (c + uX x) + (c * x + u x) * ψX x / (2 * ψ x) := by
    unfold derivativeDampingCoefficient transportWeightDerivative transportProfile
    cas
  exact ⟨hD ▸ h₀, hD₁ ▸ h₁⟩

/-- The cross coefficient `Z₃`. Here `w` is the weight in the curvature
Hilbert estimate and `K E` bounds the vorticity at the same spatial point. -/
def spatialCrossCoefficient (b K ψ w : ℝ) : ℝ :=
  b * w / ψ + K ^ 2 * ψ / (4 * b * w)

/-- Pointwise weighted Young bound for the curvature term. It keeps the local
vorticity envelope and does not divide by the energy. -/
theorem abs_nonlinear_cross_le_young_density
    {v q qX ψ w b K E : ℝ}
    (hψ : 0 ≤ ψ) (hw : 0 < w) (hb : 0 < b)
    (hE : 0 ≤ E) (hq : |q| ≤ K * E) :
    |v * q * qX * ψ| ≤
      E * (b * v ^ 2 * w + K ^ 2 * qX ^ 2 * ψ ^ 2 / (4 * b * w)) := by
  have hy := two_mul_le_add_mul_sq (a := |v|) (b := K * |qX| * ψ)
    (show 0 < 2 * b * w by positivity)
  have heq :
      (2 * b * w) * |v| ^ 2 + (2 * b * w)⁻¹ * (K * |qX| * ψ) ^ 2 =
        2 * (b * v ^ 2 * w + K ^ 2 * qX ^ 2 * ψ ^ 2 / (4 * b * w)) := by
    simp only [mul_pow, sq_abs]
    cas
  rw [heq] at hy
  have hy' : |v| * (K * |qX| * ψ) ≤
      b * v ^ 2 * w + K ^ 2 * qX ^ 2 * ψ ^ 2 / (4 * b * w) := by
    linarith
  calc
    _ = |v| * |q| * |qX| * ψ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hψ]
    _ ≤ |v| * (K * E) * |qX| * ψ := by gcongr
    _ = E * (|v| * (K * |qX| * ψ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy' hE

/-- The weighted curvature comparison turns the Young bound into the spatial
`Z₃` integral. Only the comparison is an operator estimate; the other inputs
are local amplitude bounds and integrability of the displayed densities. -/
private theorem abs_integral_nonlinear_cross_le_spatial
    {L b E : ℝ} {uXX q qX ψ w K : ℝ → ℝ}
    (hb : 0 < b) (hE : 0 ≤ E)
    (hψ : ∀ x ∈ Ioo 0 L, 0 < ψ x) (hw : ∀ x ∈ Ioo 0 L, 0 < w x)
    (hq : ∀ x ∈ Ioo 0 L, |q x| ≤ K x * E)
    (hcurvature : IntegrableOn (fun x ↦ uXX x ^ 2 * w x) (Ioo 0 L))
    (hderivative : IntegrableOn (fun x ↦ qX x ^ 2 * w x) (Ioo 0 L))
    (hremainder : IntegrableOn
      (fun x ↦ K x ^ 2 * qX x ^ 2 * ψ x ^ 2 / (4 * b * w x)) (Ioo 0 L))
    (hcross : IntegrableOn (fun x ↦ uXX x * q x * qX x * ψ x) (Ioo 0 L))
    (hhilbert : (∫ x in Ioo 0 L, uXX x ^ 2 * w x) ≤
      ∫ x in Ioo 0 L, qX x ^ 2 * w x) :
    |∫ x in Ioo 0 L, uXX x * q x * qX x * ψ x| ≤
      E * ∫ x in Ioo 0 L, spatialCrossCoefficient b (K x) (ψ x) (w x) *
        qX x ^ 2 * ψ x := by
  have hmajorant : IntegrableOn
      (fun x ↦ b * uXX x ^ 2 * w x +
        K x ^ 2 * qX x ^ 2 * ψ x ^ 2 / (4 * b * w x)) (Ioo 0 L) := by
    refine ((hcurvature.const_mul b).add hremainder).congr ?_
    filter_upwards with x
    simp only [Pi.add_apply, mul_assoc]
  have hbound :
      |∫ x in Ioo 0 L, uXX x * q x * qX x * ψ x| ≤
        E * (b * (∫ x in Ioo 0 L, uXX x ^ 2 * w x) +
          ∫ x in Ioo 0 L, K x ^ 2 * qX x ^ 2 * ψ x ^ 2 / (4 * b * w x)) := by
    calc
      _ ≤ ∫ x in Ioo 0 L, |uXX x * q x * qX x * ψ x| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x in Ioo 0 L, E * (b * uXX x ^ 2 * w x +
          K x ^ 2 * qX x ^ 2 * ψ x ^ 2 / (4 * b * w x)) := by
        apply integral_mono_ae hcross.abs (hmajorant.const_mul E)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact abs_nonlinear_cross_le_young_density (hψ x hx).le (hw x hx) hb hE (hq x hx)
      _ = _ := by
        simp_rw [mul_assoc b, integral_const_mul]
        rw [integral_add (hcurvature.const_mul b) hremainder, integral_const_mul]
  refine hbound.trans ?_
  apply mul_le_mul_of_nonneg_left _ hE
  calc
    _ ≤ b * (∫ x in Ioo 0 L, qX x ^ 2 * w x) +
        ∫ x in Ioo 0 L, K x ^ 2 * qX x ^ 2 * ψ x ^ 2 / (4 * b * w x) :=
      add_le_add (mul_le_mul_of_nonneg_left hhilbert hb.le) le_rfl
    _ = ∫ x in Ioo 0 L, b * (qX x ^ 2 * w x) +
        K x ^ 2 * qX x ^ 2 * ψ x ^ 2 / (4 * b * w x) := by
      rw [integral_add (hderivative.const_mul b) hremainder, integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hψx := (hψ x hx).ne'
      have hwx := (hw x hx).ne'
      unfold spatialCrossCoefficient
      cas

/-- The full spatial nonlinear bound (10.21) follows from local velocity
estimates at both endpoints, a local vorticity envelope, and the weighted
curvature comparison. No scalar supremum of the three coefficients is taken. -/
theorem nonlinearEnergyProduction_le_spatial
    {L μ c b E γ₀ γL : ℝ} {u uX uXX q qX φ φX ψ ψX w K A₀ AL R₀ RL : ℝ → ℝ}
    (hμ : 0 ≤ μ) (hb : 0 < b) (hE : 0 ≤ E)
    (hφ : ∀ x ∈ Ioo 0 L, 0 < φ x) (hψ : ∀ x ∈ Ioo 0 L, 0 < ψ x)
    (hw : ∀ x ∈ Ioo 0 L, 0 < w x)
    (hzero : u 0 = 0) (hL : c * L + u L = 0)
    (htrace₀ : |c + uX 0| ≤ γ₀ * E) (htraceL : |c + uX L| ≤ γL * E)
    (hdiff₀ : ∀ x ∈ Ioo 0 L, |uX x - uX 0| ≤ A₀ x * E)
    (hdiffL : ∀ x ∈ Ioo 0 L, |uX x - uX L| ≤ AL x * E)
    (hrem₀ : ∀ x ∈ Ioo 0 L, |u x - u 0 - uX 0 * x| ≤ R₀ x * |x| * E)
    (hremL : ∀ x ∈ Ioo 0 L,
      |u x - u L - uX L * (x - L)| ≤ RL x * |x - L| * E)
    (hq : ∀ x ∈ Ioo 0 L, |q x| ≤ K x * E)
    (hcurvature : IntegrableOn (fun x ↦ uXX x ^ 2 * w x) (Ioo 0 L))
    (hderivative : IntegrableOn (fun x ↦ qX x ^ 2 * w x) (Ioo 0 L))
    (hremainder : IntegrableOn
      (fun x ↦ K x ^ 2 * qX x ^ 2 * ψ x ^ 2 / (4 * b * w x)) (Ioo 0 L))
    (hhilbert : (∫ x in Ioo 0 L, uXX x ^ 2 * w x) ≤
      ∫ x in Ioo 0 L, qX x ^ 2 * w x)
    (hN₀ : IntegrableOn
      (fun x ↦ dampingCoefficient c c u uX φ φX x * q x ^ 2 * φ x) (Ioo 0 L))
    (hN₁ : IntegrableOn
      (fun x ↦ derivativeDampingCoefficient c u uX ψ ψX x * qX x ^ 2 * ψ x) (Ioo 0 L))
    (hcross : IntegrableOn (fun x ↦ uXX x * q x * qX x * ψ x) (Ioo 0 L)) :
    let Z₁ := fun x ↦ spatialNonlinearCoefficient (3 / 2) γ₀ γL
      (A₀ x) (AL x) (R₀ x) (RL x) L x (φ x) (φX x)
    let Z₂ := fun x ↦ spatialNonlinearCoefficient (1 / 2) γ₀ γL
      (A₀ x) (AL x) (R₀ x) (RL x) L x (ψ x) (ψX x)
    let Z₃ := fun x ↦ spatialCrossCoefficient b (K x) (ψ x) (w x)
    IntegrableOn (fun x ↦ Z₁ x * q x ^ 2 * φ x) (Ioo 0 L) →
    IntegrableOn (fun x ↦ Z₂ x * qX x ^ 2 * ψ x) (Ioo 0 L) →
    nonlinearEnergyProduction L μ c u uX uXX q qX φ φX ψ ψX ≤
      E * (∫ x in Ioo 0 L, Z₁ x * q x ^ 2 * φ x) +
        μ * E * ∫ x in Ioo 0 L, (Z₂ x + Z₃ x) * qX x ^ 2 * ψ x := by
  intro Z₁ Z₂ Z₃ hZ₁ hZ₂
  have hcoef (x : ℝ) (hx : x ∈ Ioo 0 L) :=
    nonlinear_coefficients_le_spatial (φX := φX) (ψX := ψX)
      (hφ x hx).ne' (hψ x hx).ne' hE hzero hL
      htrace₀ htraceL (hdiff₀ x hx) (hdiffL x hx) (hrem₀ x hx) (hremL x hx)
  have h₀ :
      (∫ x in Ioo 0 L, dampingCoefficient c c u uX φ φX x * q x ^ 2 * φ x) ≤
        E * ∫ x in Ioo 0 L, Z₁ x * q x ^ 2 * φ x := by
    rw [← integral_const_mul]
    apply integral_mono_ae hN₀ (hZ₁.const_mul E)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hcoef x hx).1) (mul_nonneg (sq_nonneg (q x)) (hφ x hx).le)
    simpa only [Z₁, mul_assoc, mul_comm, mul_left_comm] using h
  have h₁ :
      (∫ x in Ioo 0 L, derivativeDampingCoefficient c u uX ψ ψX x * qX x ^ 2 * ψ x) ≤
        E * ∫ x in Ioo 0 L, Z₂ x * qX x ^ 2 * ψ x := by
    rw [← integral_const_mul]
    apply integral_mono_ae hN₁ (hZ₂.const_mul E)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hcoef x hx).2) (mul_nonneg (sq_nonneg (qX x)) (hψ x hx).le)
    simpa only [Z₂, mul_assoc, mul_comm, mul_left_comm] using h
  have h₃ := abs_integral_nonlinear_cross_le_spatial hb hE hψ hw hq hcurvature
    hderivative hremainder hcross hhilbert
  have hZ₃ : IntegrableOn (fun x ↦ Z₃ x * qX x ^ 2 * ψ x) (Ioo 0 L) := by
    refine ((hderivative.const_mul b).add hremainder).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hψx := (hψ x hx).ne'
    have hwx := (hw x hx).ne'
    dsimp [Z₃, spatialCrossCoefficient]
    cas
  have hsum :
      (∫ x in Ioo 0 L, (Z₂ x + Z₃ x) * qX x ^ 2 * ψ x) =
        (∫ x in Ioo 0 L, Z₂ x * qX x ^ 2 * ψ x) +
          ∫ x in Ioo 0 L, Z₃ x * qX x ^ 2 * ψ x := by
    simp_rw [add_mul]
    exact integral_add hZ₂ hZ₃
  unfold nonlinearEnergyProduction
  rw [hsum]
  have h := add_le_add h₀
    (mul_le_mul_of_nonneg_left (add_le_add h₁ ((le_abs_self _).trans h₃)) hμ)
  exact h.trans_eq (by dsimp [Z₃]; ring)

end DeGregorio.LinearStability
