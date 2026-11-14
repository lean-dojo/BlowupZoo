/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Slow.Base.Borel

/-!
# The swirl of the slow base

The `q ^ A`-normalized tangential velocity of the slow base is `√(2X) / C` times the cut series of
the swirl profiles. Its correction from the order-zero term is `O(q^(2h))` in every jet, and the
angular momentum `x₁ u₂ - x₂ u₁` of the base velocity is `r² / C` times the summed swirl, that is
`r q^(-A)` times the normalized tangential velocity.

## Main definitions

* `normalizedSwirl`, `leadingSwirl`: the normalized tangential velocity and its order-zero term.

## Main results

* `normalized_tangential_bounds`: both normalized tangential components are `O(q^(2h))` away
  from their order-zero terms.
* `baseVelocity_angularMoment`: the angular momentum of the base velocity is `r² / C` times the
  summed swirl.
* `angularMoment_eq_normalizedSwirl`: it is `r q^(-A)` times `normalizedSwirl`.
* `baseVelocity_one_eq_normalizedSwirl`: on the half-plane `x₂ = 0`, `x₁ > 0`, the tangential
  velocity is `q^(-A)` times `normalizedSwirl`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 5.5: the swirl estimate `D^I(q^A u_{θ,B} - E₀) = O(q^{2h})` of (5.42).
-/

noncomputable section

namespace NavierStokes.SlowBorelBase

open Set Filter Function
open scoped Topology ContDiff BigOperators

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

section NormalizedTangential

/-- Multiplication by a smooth fixed inner-coordinate factor preserves the
derived q^(2h) bound. This handles the radius factor on an active annulus. -/
private theorem normalized_correction_smul_inner {a : ℕ → ℕ} {h : ℝ} (hh : 0 < h)
    {f : ℕ → Inner → V} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    {K U : Set Inner} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (ha : AdmissibleScales h f K a) {r : Inner → ℝ} (hr : ContDiffOn ℝ ∞ r U)
    (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ K,
      ‖blownJet m (fun y ↦ r y.2 • (slowSum a h f y - f 0 y.2)) (q, w)‖ ≤
        C * q ^ (2 * h) := by
  classical
  let R : Chart → ℝ := fun y ↦ r y.2
  have hR : ContDiffOn ℝ ∞ R (univ ×ˢ U) :=
    hr.comp contDiffOn_snd (fun y hy ↦ hy.2)
  have hc : IsCompact (({1} : Set ℝ) ×ˢ K) := isCompact_singleton.prod hK
  have hcU : ({1} : Set ℝ) ×ˢ K ⊆ univ ×ˢ U := fun _ hy ↦ ⟨mem_univ _, hKU hy.2⟩
  choose A hA hAb using fun i ↦ JetBounds.compact_jet_bound (isOpen_univ.prod hU) hR hc hcU i
  choose B hB hBb using fun i ↦ normalized_correction_bound hh hf hK ha i
  let C := (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i * B (m - i)) + 1
  have hsum : 0 ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i * B (m - i) := by
    apply Finset.sum_nonneg
    intro i _
    have hAi := zero_le_one.trans (hA i)
    have hBi := (hB (m - i)).le
    positivity
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro q hq hq1 w hw
  let F : Chart → V := fun y ↦ slowSum a h f y - f 0 y.2
  have hFs {y : Chart} (hy : 0 < y.1) : ContDiffAt ℝ ∞ F y :=
    (slowSum_smoothAt ha.strictMono hf h hy).sub (((hf 0).comp contDiff_snd).contDiffAt)
  have hFc : ContDiffOn ℝ ∞ (F ∘ scaleMap q) (Ioi 0 ×ˢ U) := by
    intro y hy
    apply ContDiffAt.contDiffWithinAt
    exact (hFs (mul_pos hq hy.1)).comp y (scaleMap q).contDiff.contDiffAt
  have hRp : ContDiffOn ℝ ∞ R (Ioi 0 ×ˢ U) := hR.mono (prod_mono (subset_univ _) Subset.rfl)
  have hpoint : ((1 : ℝ), w) ∈ Ioi 0 ×ˢ U := ⟨by norm_num, hKU hw⟩
  have hb := JetBounds.norm_iteratedFDeriv_smul_le_on (isOpen_Ioi.prod hU) hRp hFc hpoint
    (Core.natCast_le_infty m)
  change ‖iteratedFDeriv ℝ m (fun y ↦ R y • (F ∘ scaleMap q) y) (1, w)‖ ≤ _
  refine hb.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * A i * B (m - i)) * q ^ (2 * h) := by
      apply Finset.sum_le_sum
      intro i _
      have hAi : ‖iteratedFDeriv ℝ i R (1, w)‖ ≤ A i := hAb i i le_rfl (1, w) ⟨rfl, hw⟩
      have hBi : ‖iteratedFDeriv ℝ (m - i) (F ∘ scaleMap q) (1, w)‖ ≤
          B (m - i) * q ^ (2 * h) := hBb (m - i) q hq hq1 w hw
      have hAi0 := zero_le_one.trans (hA i)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hAi (by positivity)) hBi
        (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i * B (m - i)) * q ^ (2 * h) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ C * q ^ (2 * h) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
      (Real.rpow_nonneg hq.le _)

/-- The `q ^ A`-normalized tangential velocity `√(2X) / C` times the cut swirl series. -/
noncomputable def normalizedSwirl (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients)
    (y : Chart) : ℝ := Real.sqrt (2 * y.2.1) / C * slowSum a h d.phi y

/-- The order-zero normalized tangential velocity `√(2X) / C * φ_0`. -/
noncomputable def leadingSwirl (C : ℝ) (d : Coefficients) (w : Inner) : ℝ :=
  Real.sqrt (2 * w.1) / C * d.phi 0 w

/-- Both normalized tangential components have the claimed O(q^(2h))
correction on every fixed active annulus, in every fixed blown-up jet. -/
theorem normalized_tangential_bounds {a : ℕ → ℕ} {h C lo hi : ℝ}
    (hh : 0 < h) (hlo : 0 < lo) {d : Coefficients} (hd : SmoothCoefficients d)
    (ha : AdmissibleScales h (coefficientBundle C d) (innerBox lo hi) a) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ innerBox lo hi,
      ‖blownJet m (fun y ↦ normalizedSwirl a h C d y - leadingSwirl C d y.2) (q, w)‖ ≤
        B * q ^ (2 * h) ∧
      ‖blownJet m (fun y ↦ slowSum a h d.axial y - d.axial 0 y.2) (q, w)‖ ≤
        B * q ^ (2 * h) := by
  have hphi : AdmissibleScales h d.phi (innerBox lo hi) a := admissible_component hd ha 6
  have hax : AdmissibleScales h d.axial (innerBox lo hi) a := admissible_component hd ha 5
  have hU : IsOpen {w : Inner | 0 < w.1} := isOpen_lt continuous_const continuous_fst
  have hr : ContDiffOn ℝ ∞ (fun w : Inner ↦ Real.sqrt (2 * w.1) / C) {w | 0 < w.1} := by
    intro w hw
    exact (((contDiffAt_const.mul contDiffAt_fst).sqrt
      (ne_of_gt (mul_pos (by norm_num) hw))).div_const C).contDiffWithinAt
  have hKU : innerBox lo hi ⊆ {w : Inner | 0 < w.1} := fun _ hw ↦ hlo.trans_le hw.1.1
  obtain ⟨A, hA, hAb⟩ := normalized_correction_smul_inner hh hd.phi
    (innerBox_isCompact lo hi) hU hKU hphi hr m
  obtain ⟨B, hB, hBb⟩ := normalized_correction_bound hh hd.axial (innerBox_isCompact lo hi) hax m
  refine ⟨A + B, add_pos hA hB, fun q hq hq1 w hw ↦ ⟨?_, ?_⟩⟩
  · have heq : (fun y ↦ normalizedSwirl a h C d y - leadingSwirl C d y.2) =
        (fun y ↦ (Real.sqrt (2 * y.2.1) / C) • (slowSum a h d.phi y - d.phi 0 y.2)) := by
      funext y
      simp only [normalizedSwirl, leadingSwirl, smul_eq_mul, mul_sub]
    rw [heq]
    exact (hAb q hq hq1 w hw).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB.le) (Real.rpow_nonneg hq.le _))
  · exact (hBb q hq hq1 w hw).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hA.le) (Real.rpow_nonneg hq.le _))

end NormalizedTangential

section PhysicalIdentification

/-- The angular momentum `x₁ u₂ - x₂ u₁` of the base velocity is `r² / C` times the
summed swirl with power `-A - 1/2`. -/
private theorem baseVelocity_angularMoment {a : ℕ → ℕ} (ha : StrictMono a) {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d : Coefficients} (hd : SmoothCoefficients d)
    (C : ℝ) {t : ℝ} (ht : t < 1) (x : ℝ^3) :
    -x 1 * baseVelocity a h C d (t, x) 0 + x 0 * baseVelocity a h C d (t, x) 1 =
      (2 * AxisymmetricFields.radialEnergy x) * C⁻¹ *
        physicalProfile a h (-CoordinateAlgebra.A h - 1 / 2) d.phi
          (AxisymmetricFields.profilePoint t x) := by
  have hH : DifferentiableAt ℝ (streamFactor a h C d) (AxisymmetricFields.profilePoint t x) :=
    (physicalProfile_smoothAt ha hh hh1 (bundleComponent_smooth hd C 0)
      (-CoordinateAlgebra.A h) ht).differentiableAt (by simp)
  have hK : DifferentiableAt ℝ (swirlPotential a h C d) (AxisymmetricFields.profilePoint t x) :=
    (physicalProfile_smoothAt ha hh hh1 (bundleComponent_smooth hd C 1)
      (1 / 2 - CoordinateAlgebra.A h) ht).differentiableAt (by simp)
  rw [baseVelocity, AxisymmetricFields.velocity_zero _ _ _ _ hH hK,
    AxisymmetricFields.velocity_one _ _ _ _ hH hK,
    partialS_swirlPotential ha hh hh1 hd C ht]
  unfold AxisymmetricFields.radialEnergy
  ring

/-- `normalizedSwirl` is the q^A-normalized tangential velocity:
the displayed Cartesian angular momentum is r times q^(-A) times that value.
The identity includes the axis without division by r. -/
private theorem angularMoment_eq_normalizedSwirl {a : ℕ → ℕ} (ha : StrictMono a) {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d : Coefficients} (hd : SmoothCoefficients d)
    (C : ℝ) {t : ℝ} (ht : t < 1) (x : ℝ^3) :
    -x 1 * baseVelocity a h C d (t, x) 0 + x 0 * baseVelocity a h C d (t, x) 1 =
      Real.sqrt (2 * AxisymmetricFields.radialEnergy x) *
        (cartesianChart h (t, x)).1 ^ (-CoordinateAlgebra.A h) *
          normalizedSwirl a h C d (cartesianChart h (t, x)) := by
  rw [baseVelocity_angularMoment ha hh hh1 hd C ht]
  let p := AxisymmetricFields.profilePoint t x
  let q := (physicalChart h p).1
  let s := AxisymmetricFields.radialEnergy x
  let v := slowSum a h d.phi (physicalChart h p)
  have hq : 0 < q := physicalChart_positive hh hh1 ht
  have hs : 0 ≤ 2 * s := mul_nonneg (by norm_num) (AxisymmetricFields.radialEnergy_nonneg x)
  have hsqrt : Real.sqrt (2 * s) ^ 2 = 2 * s := Real.sq_sqrt hs
  change (2 * s) * C⁻¹ * (q ^ (-CoordinateAlgebra.A h - 1 / 2) * v) =
    Real.sqrt (2 * s) * q ^ (-CoordinateAlgebra.A h) *
      (Real.sqrt (2 * (s / q)) / C * v)
  symm
  calc
    _ = Real.sqrt (2 * s) ^ 2 * C⁻¹ *
        (q ^ (-CoordinateAlgebra.A h) / q ^ (1 / 2 : ℝ)) * v := by
      rw [show 2 * (s / q) = (2 * s) / q by ring, Real.sqrt_div hs q,
        Real.sqrt_eq_rpow q]
      ring
    _ = _ := by
      rw [hsqrt, Real.rpow_sub hq]
      ring

/-- If `x 1 = 0` and `0 < x 0`, the tangential velocity `baseVelocity a h C d (t, x) 1` is
`q ^ (-A)` times `normalizedSwirl` at the Cartesian chart point of `(t, x)`, whose first
coordinate is `q`. -/
theorem baseVelocity_one_eq_normalizedSwirl {a : ℕ → ℕ} (ha : StrictMono a) {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d : Coefficients} (hd : SmoothCoefficients d)
    (C : ℝ) {t : ℝ} (ht : t < 1) (x : ℝ^3) (hx1 : x 1 = 0) (hx0 : 0 < x 0) :
    baseVelocity a h C d (t, x) 1 =
      (cartesianChart h (t, x)).1 ^ (-CoordinateAlgebra.A h) *
        normalizedSwirl a h C d (cartesianChart h (t, x)) := by
  have he := angularMoment_eq_normalizedSwirl ha hh hh1 hd C ht x
  have hs : Real.sqrt (2 * AxisymmetricFields.radialEnergy x) = x 0 := by
    rw [AxisymmetricFields.radialEnergy, hx1,
      show 2 * ((x 0 ^ 2 + 0 ^ 2) / 2) = x 0 ^ 2 by ring, Real.sqrt_sq hx0.le]
  rw [hx1, neg_zero, zero_mul, zero_add, hs, mul_assoc] at he
  exact mul_left_cancel₀ hx0.ne' he

end PhysicalIdentification

end NavierStokes.SlowBorelBase
