/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

public import NavierStokes.Waves.Phase.MovingFrame
public import NavierStokes.Torus.Charts.ChartScales
import PDE.Analysis.Normed.PiLp.CompareExp
public import NavierStokes.Torus.Charts.PhaseCalculus

/-!
# Estimates for the phase normal

The first estimate of Lemma 7.1, `|n_Φ - B_s(s(v), K)| + |n_Φ'| ≤ C/S*` in (7.9), with an
explicit constant. The angular wave number is rounded so that `kp` is a nonzero integer, and
the representative frequency `(p̃/R₀, p_z) = B_s(K - σu*g₀/(L_s|g₀|²))` of Section 7.1 has
slope `(p̃/R₀, p_z) · g₀ = -σB_s u*/L_s`. Starting from local `C¹`/`C²` bounds on the base
(`LocalBaseBounds`), the three coefficient errors of Step 1 of the proof of Lemma 7.1 (slow box
diameter `S*⁻³`, base comparison `ε²`, rounding `k⁻¹`) are assembled into
`phaseConstant M · phaseError S ε k`, which is at most `4/S*` on large bands. A second part
bounds the moving-frame quantities (scale, radial slope, direction, angular velocity) and their
pulse derivatives once the normal is within half its size of the reference. The bound of a
Euclidean norm by the sum of its coordinates is LeanPDE's `PiLp.norm_le_sum_norm`.

## Main definitions

* `roundedFrequency`, `representativeFrequency`: the rounded wave number and `(p̃/R₀, p_z)`.
* `phaseError`, `phaseConstant`: the error terms of Step 1 of the proof of Lemma 7.1.
* `LocalBaseBounds`: local `C¹`/`C²` bounds on the base.

## Main results

* `phaseNormal_estimates`: the first estimate of Lemma 7.1.
* `phaseError_le_four_div`, `eventually_band_conditions`: the bound `4/S*` on large bands.
* `normal_lower_bounds`, `angularVelocity_bound`: the moving-frame bounds.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.1: the first estimate in equation (7.9), Steps 1 and 2 of its proof.
-/

public section

open NavierStokes.PhaseCalculus (Slow)

namespace NavierStokes.PhaseEstimates

open Set Filter
open scoped Topology InnerProductSpace
open MovingFrameODE (tail normalScale radialSlope normalDirection pack quarterTurn)
open PhaseCalculus (slowR slowZ)

/-- Rounding to a nonzero integer: the floor, with `0` replaced by `1`. The distance to the
input is at most one. -/
noncomputable def nonzeroRound (x : ℝ) : ℤ := if Int.floor x = 0 then 1 else Int.floor x

/-- The rounding is never zero. -/
theorem nonzeroRound_ne_zero (x : ℝ) : nonzeroRound x ≠ 0 := by
  unfold nonzeroRound
  split_ifs with h <;> simp [h]

/-- The rounded wave number `p = [k p̃]/k`, so that `kp` is a nonzero integer. -/
noncomputable def roundedFrequency (k target : ℝ) : ℝ := (nonzeroRound (k * target) : ℝ) / k

/-- `k · roundedFrequency k p̃` is the integer `nonzeroRound (k p̃)`. -/
theorem roundedFrequency_integer {k : ℝ} (hk : k ≠ 0) (target : ℝ) :
    k * roundedFrequency k target = (nonzeroRound (k * target) : ℝ) := by cas

/-- The rounding error is at most `1/k`. -/
theorem roundedFrequency_error {k : ℝ} (hk : 0 < k) (target : ℝ) :
    |roundedFrequency k target - target| ≤ 1 / k := by
  have heq : roundedFrequency k target - target =
      ((nonzeroRound (k * target) : ℝ) - k * target) / k := by cas
  rw [heq, abs_div, abs_of_pos hk]
  refine div_le_div_of_nonneg_right ?_ hk.le
  have hlo := Int.floor_le (k * target)
  have hhi := Int.lt_floor_add_one (k * target)
  unfold nonzeroRound
  split_ifs with h
  · rw [h, Int.cast_zero] at hlo hhi
    exact abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The representative tangential frequency `B(K - σu g/(L|g|²))` of Section 7.1. -/
noncomputable def representativeFrequency (B sigma u L : ℝ) (K g : ℝ^2) : ℝ^2 :=
  B • (K - (sigma * u / (L * ‖g‖ ^ 2)) • g)

/-- The tilt from `BK` has length `|B||σ||u|/(|L||g|)`. -/
private theorem representative_tilt (B sigma u L : ℝ) (K g : ℝ^2) :
    ‖representativeFrequency B sigma u L K g - B • K‖ =
      |B| * |sigma| * |u| / (|L| * ‖g‖) := by
  by_cases hg : g = 0
  · simp [representativeFrequency, hg]
  have hnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have heq : representativeFrequency B sigma u L K g - B • K =
      -(B * (sigma * u / (L * ‖g‖ ^ 2))) • g := by
    unfold representativeFrequency
    module
  rw [heq, norm_smul]
  simp only [norm_neg, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_norm]
  by_cases hL : L = 0
  · simp [hL]
  · have habsL : |L| ≠ 0 := abs_ne_zero.mpr hL
    field_simp

/-- The slot coordinate `s(v) = σ(u/2 + uv/L)` of (7.2). -/
noncomputable def signedSlot (sigma u L v : ℝ) : ℝ := sigma * (u / 2 + u * v / L)

/-! ## Local C2 control implies the derivative comparison at the representative -/

section LocalBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a convex set with `‖D²F₀‖ ≤ M`, the derivative of `F` at `q` along a vector of length at
most one differs from that of `F₀` at `q₀` by at most `M · diameter` plus the `C¹` distance
`baseError` of `F` from `F₀` at `q`. -/
private theorem local_directional_derivative_close {F F0 : E → ℝ} {U : Set E} {q q0 e : E}
    {M diameter baseError : ℝ} (hM : 0 ≤ M) (hU : Convex ℝ U)
    (hq : q ∈ U) (hq0 : q0 ∈ U)
    (hC2 : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ F0) x)
    (hsecond : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ F0) x‖ ≤ M)
    (hdiameter : ‖q - q0‖ ≤ diameter)
    (hbase : ‖fderiv ℝ F q - fderiv ℝ F0 q‖ ≤ baseError) (he : ‖e‖ ≤ 1) :
    |fderiv ℝ F q e - fderiv ℝ F0 q0 e| ≤ M * diameter + baseError := by
  have hop : ‖fderiv ℝ F q - fderiv ℝ F0 q0‖ ≤ M * diameter + baseError := by
    calc
      _ ≤ ‖fderiv ℝ F q - fderiv ℝ F0 q‖ + ‖fderiv ℝ F0 q - fderiv ℝ F0 q0‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ baseError + M * diameter := add_le_add hbase
        ((hU.norm_image_sub_le_of_norm_fderiv_le hC2 hsecond hq0 hq).trans (by gcongr))
      _ = _ := add_comm _ _
  calc
    _ = ‖(fderiv ℝ F q - fderiv ℝ F0 q0) e‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ F q - fderiv ℝ F0 q0‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M * diameter + baseError) * 1 :=
      mul_le_mul hop he (norm_nonneg _) ((norm_nonneg _).trans hop)
    _ = _ := mul_one _

end LocalBase

/-! ## Pointwise error estimates before choosing the band scale -/

/-- Error in the radial slope `pF_R + p_zG_R`: rounding of `p` plus the base errors in
`F_R, G_R`. -/
private theorem radial_frequency_error {p target pz a a0 b b0 M rounding base : ℝ}
    (hp : |p - target| ≤ rounding) (ha : |a| ≤ M)
    (htarget : |target| ≤ M) (hpz : |pz| ≤ M)
    (ha0 : |a - a0| ≤ base) (hb0 : |b - b0| ≤ base) :
    |(p * a + pz * b) - (target * a0 + pz * b0)| ≤ M * rounding + 2 * M * base := by
  have hM : 0 ≤ M := (abs_nonneg _).trans ha
  have hr : 0 ≤ rounding := (abs_nonneg _).trans hp
  calc
    _ = |(p - target) * a + target * (a - a0) + pz * (b - b0)| := by congr 1; ring
    _ ≤ |p - target| * |a| + |target| * |a - a0| + |pz| * |b - b0| := by
      simpa only [abs_mul] using
        abs_add_three ((p - target) * a) (target * (a - a0)) (pz * (b - b0))
    _ ≤ rounding * M + M * base + M * base := by gcongr
    _ = _ := by ring

/-- Error in the angular component `p/R`: rounding of `p` plus the change of radius. -/
private theorem angular_frequency_error {p target R R0 M rounding diameter : ℝ}
    (hR : R ≠ 0) (hR0 : R0 ≠ 0)
    (hp : |p - target| ≤ rounding) (htarget : |target| ≤ M)
    (hRi : |1 / R| ≤ M) (hR0i : |1 / R0| ≤ M) (hRd : |R - R0| ≤ diameter) :
    |p / R - target / R0| ≤ M * rounding + M ^ 3 * diameter := by
  have hM : 0 ≤ M := (abs_nonneg _).trans htarget
  have hr : 0 ≤ rounding := (abs_nonneg _).trans hp
  calc
    _ = |(p - target) * (1 / R) + target * (1 / R) * (1 / R0) * (R0 - R)| := by grind
    _ ≤ |p - target| * |1 / R| + |target| * |1 / R| * |1 / R0| * |R - R0| := by
      simpa only [abs_mul, abs_sub_comm R0 R] using
        abs_add_le ((p - target) * (1 / R)) (target * (1 / R) * (1 / R0) * (R0 - R))
    _ ≤ rounding * M + M * M * M * diameter := by gcongr
    _ = _ := by ring

/-- Size bound `|pF_Z + p_zG_Z| ≤ 3M²` for the axial shear term. -/
private theorem axial_frequency_bound {p target pz a b M rounding : ℝ}
    (hM : 1 ≤ M) (hr : rounding ≤ 1) (hp : |p - target| ≤ rounding)
    (htarget : |target| ≤ M) (hpz : |pz| ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |p * a + pz * b| ≤ 3 * M ^ 2 := by
  have hpp : |p| ≤ 2 * M := by grind
  calc
    _ ≤ |p| * |a| + |pz| * |b| := by simpa only [abs_mul] using abs_add_le (p * a) (pz * b)
    _ ≤ (2 * M) * M + M * M := by gcongr
    _ = _ := by ring

/-- The normal of (7.4) as a function of its scalar ingredients:
`(x₀ - v(pF_R + p_zG_R), p/R, p_z - εv(pF_Z + p_zG_Z))`. -/
@[expose] noncomputable def explicitNormal (ε p pz x0 R v FR GR FZ GZ : ℝ) : ℝ^3 :=
  !₂[x0 - v * (p * FR + pz * GR), p / R, pz - ε * v * (p * FZ + pz * GZ)]

/-- The reference normal `B_s(s(v), K)` of (7.9). -/
noncomputable def referenceNormal (B sigma u L v : ℝ) (K : ℝ^2) : ℝ^3 :=
  pack (B * signedSlot sigma u L v) (B • K)

/-- The normal error from the three coefficient errors. The pulse coordinate `v` multiplies only
the radial slope error and the axial shear. -/
private theorem normal_error_from_components
    {ε p pz R v FR GR FZ GZ B sigma u L radial angular axial shear : ℝ} {K : ℝ^2}
    (hRadial : |p * FR + pz * GR - (-sigma * B * u / L)| ≤ radial)
    (hAngular : |p / R - B * K 0| ≤ angular)
    (hAxial : |pz - B * K 1| ≤ axial)
    (hShear : |p * FZ + pz * GZ| ≤ shear) :
    ‖explicitNormal ε p pz (sigma * B * u / 2) R v FR GR FZ GZ -
      referenceNormal B sigma u L v K‖ ≤
      |v| * radial + angular + axial + |ε| * |v| * shear := by
  have hrad : |sigma * B * u / 2 - v * (p * FR + pz * GR) - B * signedSlot sigma u L v| ≤
      |v| * radial := by
    have heq : sigma * B * u / 2 - v * (p * FR + pz * GR) - B * signedSlot sigma u L v =
        -v * (p * FR + pz * GR - (-sigma * B * u / L)) := by cas
    rw [heq, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hRadial (abs_nonneg _)
  have hz : |pz - ε * v * (p * FZ + pz * GZ) - B * K 1| ≤ axial + |ε| * |v| * shear := by
    calc
      _ = |(pz - B * K 1) - ε * v * (p * FZ + pz * GZ)| := by congr 1; ring
      _ ≤ |pz - B * K 1| + |ε * v * (p * FZ + pz * GZ)| := abs_sub _ _
      _ = |pz - B * K 1| + |ε| * |v| * |p * FZ + pz * GZ| := by rw [abs_mul, abs_mul]
      _ ≤ axial + |ε| * |v| * shear := add_le_add hAxial
        (mul_le_mul_of_nonneg_left hShear (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have h := (PiLp.norm_le_sum_norm (explicitNormal ε p pz (sigma * B * u / 2) R v FR GR FZ GZ -
    referenceNormal B sigma u L v K)).trans_eq (Fin.sum_univ_three _)
  change ‖explicitNormal ε p pz (sigma * B * u / 2) R v FR GR FZ GZ -
      referenceNormal B sigma u L v K‖ ≤
    |sigma * B * u / 2 - v * (p * FR + pz * GR) - B * signedSlot sigma u L v| +
    |p / R - B * K 0| + |pz - ε * v * (p * FZ + pz * GZ) - B * K 1| at h
  linarith only [h, hrad, hAngular, hz]

/-- The slope identity `p̃F_R⁰ + p_zG_R⁰ = -σBu/L` in coordinates, for `g₀ = (R₀F_R⁰, G_R⁰)`. -/
private theorem representative_slope_coordinates
    {B sigma u L R0 target pz FR0 GR0 : ℝ} {K g : ℝ^2}
    (hR0 : R0 ≠ 0) (hg : g ≠ 0) (horth : ⟪K, g⟫_ℝ = 0)
    (hgdef : g = !₂[R0 * FR0, GR0])
    (hfreq : (!₂[target / R0, pz] : ℝ^2) = representativeFrequency B sigma u L K g) :
    target * FR0 + pz * GR0 = -sigma * B * u / L := by
  have h : ⟪representativeFrequency B sigma u L K g, g⟫_ℝ = -sigma * B * u / L := by
    have hnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    simp only [representativeFrequency, real_inner_smul_left, inner_sub_left,
      real_inner_self_eq_norm_sq, horth]
    by_cases hL : L = 0
    · simp [hL]
    · field_simp
      ring
  rw [← hfreq, hgdef] at h
  have hi : ⟪(!₂[target / R0, pz] : ℝ^2), (!₂[R0 * FR0, GR0] : ℝ^2)⟫_ℝ =
      target * FR0 + pz * GR0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    field_simp
  rwa [hi] at h

/-- The error scale `1/S + Sε² + S/k + εS` of the proof of Lemma 7.1. -/
noncomputable def phaseError (S ε k : ℝ) : ℝ := 1 / S + S * ε ^ 2 + S / k + ε * S
/-- The constant `8M³ + 2M⁴` multiplying `phaseError`. -/
noncomputable def phaseConstant (M : ℝ) : ℝ := 8 * M ^ 3 + 2 * M ^ 4

/-- For `S ≥ 1`: `S⁻³ ≤ S⁻¹` and `S · S⁻³ ≤ S⁻¹`. -/
theorem inverse_cube_bounds {S : ℝ} (hS : 1 ≤ S) :
    1 / S ^ 3 ≤ 1 / S ∧ S * (1 / S ^ 3) ≤ 1 / S := by
  have hS0 : 0 < S := one_pos.trans_le hS
  have h2 : S ≤ S ^ 2 := le_self_pow₀ hS two_ne_zero
  have h3 : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS (by norm_num)
  refine ⟨one_div_le_one_div_of_le hS0 (h2.trans h3), ?_⟩
  rw [show S * (1 / S ^ 3) = 1 / S ^ 2 by field_simp]
  exact one_div_le_one_div_of_le hS0 h2

/-- With `|L| ≳ S`, the tilt is at most `M⁴/S`. -/
private theorem representative_tilt_scaled {B sigma u L M S : ℝ} {g : ℝ^2}
    (hM : 0 ≤ M) (hB : |B| ≤ M) (hsigma : |sigma| = 1)
    (hu : |u| ≤ M) (hg : 1 / ‖g‖ ≤ M) (hL : 1 / |L| ≤ M / S) :
    |B| * |sigma| * |u| / (|L| * ‖g‖) ≤ M ^ 4 / S := by
  rw [hsigma, mul_one]
  calc
    _ = |B| * |u| * (1 / ‖g‖) * (1 / |L|) := by ring
    _ ≤ M * M * M * (M / S) := by gcongr
    _ = _ := by ring

/-- The error terms of both estimates in (7.9), with `|v| ≤ MS`, box diameter `S⁻³` and tilt at
most `M⁴/S`, are bounded by `phaseConstant M · phaseError S ε k`. -/
private theorem error_terms_le {M S ε k v tilt : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hk : 0 < k) (hε : 0 ≤ ε)
    (hv : |v| ≤ M * S) (htilt : tilt ≤ M ^ 4 / S) :
    |v| * (M * (1 / k) + 2 * M * (M * (1 / S ^ 3 + ε ^ 2))) +
        M * (1 / k) + M ^ 3 * (1 / S ^ 3) + 2 * tilt + |ε| * |v| * (3 * M ^ 2) ≤
      phaseConstant M * phaseError S ε k ∧
    M ^ 3 / S + (M * (1 / k) + 2 * M * (M * (1 / S ^ 3 + ε ^ 2))) + |ε| * (3 * M ^ 2) ≤
      phaseConstant M * phaseError S ε k := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  rw [abs_of_nonneg hε]
  obtain ⟨hc1, hc2⟩ := inverse_cube_bounds hS
  have hk' : 1 / k ≤ S / k := by gcongr
  have hε' : ε ≤ ε * S := le_mul_of_one_le_right hε hS
  have hε2 : ε ^ 2 ≤ S * ε ^ 2 := le_mul_of_one_le_left (sq_nonneg ε) hS
  have hM2 : M ≤ M ^ 2 := le_self_pow₀ hM two_ne_zero
  have hM3 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have ha : 0 ≤ 1 / S := by positivity
  have hb : 0 ≤ S * ε ^ 2 := by positivity
  have hc : 0 ≤ S / k := by positivity
  have hd : 0 ≤ ε * S := by positivity
  have hv' : |v| * (M * (1 / k) + 2 * M * (M * (1 / S ^ 3 + ε ^ 2))) ≤
      M ^ 2 * (S / k) + 2 * M ^ 3 * (S * (1 / S ^ 3) + S * ε ^ 2) := by
    calc _ ≤ (M * S) * (M * (1 / k) + 2 * M * (M * (1 / S ^ 3 + ε ^ 2))) := by gcongr
      _ = _ := by ring
  have hεv : ε * |v| * (3 * M ^ 2) ≤ 3 * M ^ 3 * (ε * S) := by
    calc _ ≤ ε * (M * S) * (3 * M ^ 2) := by gcongr
      _ = _ := by ring
  have hdiv : M ^ 3 / S = M ^ 3 * (1 / S) := by ring
  have hdiv4 : M ^ 4 / S = M ^ 4 * (1 / S) := by ring
  have hM3' : 0 ≤ M ^ 3 := by positivity
  have hM4 : 0 ≤ M ^ 4 := by positivity
  have h23 := sub_nonneg.2 hM3
  have h13 := sub_nonneg.2 (hM2.trans hM3)
  unfold phaseConstant phaseError
  constructor <;> linarith only [hv', hεv, htilt, hdiv, hdiv4, mul_le_mul_of_nonneg_left hk' hM0,
    mul_le_mul_of_nonneg_left hc1 hM3', mul_le_mul_of_nonneg_left hc2 hM3',
    mul_le_mul_of_nonneg_left hc1 (sq_nonneg M), mul_le_mul_of_nonneg_left hε2 (sq_nonneg M),
    mul_le_mul_of_nonneg_left hε' (sq_nonneg M),
    mul_nonneg hM3' ha, mul_nonneg hM3' hb, mul_nonneg hM3' hc, mul_nonneg hM3' hd,
    mul_nonneg hM4 ha, mul_nonneg hM4 hb, mul_nonneg hM4 hc, mul_nonneg hM4 hd,
    mul_nonneg h23 ha, mul_nonneg h23 hb, mul_nonneg h23 hc, mul_nonneg h23 hd,
    mul_nonneg h13 ha, mul_nonneg h13 hb, mul_nonneg h13 hc, mul_nonneg h13 hd]

/-- If `S²ε² ≤ 1`, `S²/k ≤ 1` and `εS² ≤ 1`, then `phaseError ≤ 4/S`. -/
theorem phaseError_le_four_div {S ε k : ℝ} (hS : 0 < S)
    (hε2 : S ^ 2 * ε ^ 2 ≤ 1) (hk2 : S ^ 2 / k ≤ 1) (hε1 : ε * S ^ 2 ≤ 1) :
    phaseError S ε k ≤ 4 / S := by
  have h1 : S * ε ^ 2 ≤ 1 / S := (le_div_iff₀ hS).2 (by nlinarith only [hε2])
  have h2 : S / k ≤ 1 / S := (le_div_iff₀ hS).2 (by rwa [div_mul_eq_mul_div, ← pow_two])
  have h3 : ε * S ≤ 1 / S := (le_div_iff₀ hS).2 (by nlinarith only [hε1])
  unfold phaseError
  rw [show 4 / S = 4 * (1 / S) by ring]
  linarith only [h1, h2, h3]

/-- The pulse derivative `n_Φ' = (-(pF_R + p_zG_R), 0, -ε(pF_Z + p_zG_Z))`. -/
noncomputable def normalVelocity (ε p pz FR GR FZ GZ : ℝ) : ℝ^3 :=
  !₂[-(p * FR + pz * GR), 0, -ε * (p * FZ + pz * GZ)]

/-- Bound on `|n_Φ'|` from the slope and the axial shear. -/
private theorem normalVelocity_bound {ε p pz FR GR FZ GZ slope error shear : ℝ}
    (herror : |p * FR + pz * GR - slope| ≤ error)
    (hshear : |p * FZ + pz * GZ| ≤ shear) :
    ‖normalVelocity ε p pz FR GR FZ GZ‖ ≤ |slope| + error + |ε| * shear := by
  have h := (PiLp.norm_le_sum_norm (normalVelocity ε p pz FR GR FZ GZ)).trans_eq
    (Fin.sum_univ_three _)
  change ‖normalVelocity ε p pz FR GR FZ GZ‖ ≤
    |-(p * FR + pz * GR)| + |(0 : ℝ)| + |-ε * (p * FZ + pz * GZ)| at h
  simp only [abs_neg, abs_zero, add_zero, abs_mul] at h
  linarith only [h, abs_sub_abs_le_abs_sub (p * FR + pz * GR) slope, herror,
    mul_le_mul_of_nonneg_left hshear (abs_nonneg ε)]

/-- With `|L| ≳ S`, the representative slope `σBu/L` is at most `M³/S`. -/
private theorem representative_slope_scaled {B sigma u L M S : ℝ}
    (hM : 0 ≤ M) (hB : |B| ≤ M) (hsigma : |sigma| = 1)
    (hu : |u| ≤ M) (hL : 1 / |L| ≤ M / S) :
    |-sigma * B * u / L| ≤ M ^ 3 / S := by
  rw [abs_div, abs_mul, abs_mul, abs_neg, hsigma, one_mul]
  calc
    _ = |B| * |u| * (1 / |L|) := by ring
    _ ≤ M * M * (M / S) := by gcongr
    _ = _ := by ring

/-! ## Lower bounds and the normalized frame -/

/-- The tangential part `(n_θ, n_z)` is no longer than `n`. -/
theorem tail_norm_le (n : ℝ^3) : ‖tail n‖ ≤ ‖n‖ := by
  have h2 := EuclideanSpace.norm_sq_fin_two (tail n)
  have h3 := PhaseCalculus.vec3_norm_sq n
  change ‖tail n‖ ^ 2 = (n 1) ^ 2 + (n 2) ^ 2 at h2
  nlinarith only [h2, h3, sq_nonneg (n 0), norm_nonneg (tail n), norm_nonneg n]

/-- The tangential length `|n_tan|` is within `δ` of `B` when `n` is within `δ` of `(Bs, BK)`. -/
private theorem normalScale_close {n : ℝ^3} {K : ℝ^2} {B s δ : ℝ}
    (hB : 0 < B) (hK : ‖K‖ = 1)
    (hclose : ‖n - pack (B * s) (B • K)‖ ≤ δ) :
    |normalScale n - B| ≤ δ := by
  have ht := (tail_norm_le (n - pack (B * s) (B • K))).trans hclose
  rw [MovingFrameODE.tail_sub, MovingFrameODE.tail_pack] at ht
  have h := (abs_norm_sub_norm_le (tail n) (B • K)).trans ht
  simpa only [normalScale, norm_smul, Real.norm_eq_abs,
    abs_of_pos hB, hK, mul_one] using h

/-- If `n` is within `δ ≤ B/2` of `(Bs, BK)`, both `|n_tan|` and `|n|` are at least `B/2`. The
tangential bound is the one the frame (7.7) needs. -/
theorem normal_lower_bounds {n : ℝ^3} {K : ℝ^2} {B s δ : ℝ}
    (hB : 0 < B) (hK : ‖K‖ = 1) (hδ : δ ≤ B / 2)
    (hclose : ‖n - pack (B * s) (B • K)‖ ≤ δ) :
    B / 2 ≤ normalScale n ∧ B / 2 ≤ ‖n‖ ∧
      tail n ≠ 0 ∧ n ≠ 0 := by
  have hc := (abs_le.mp (normalScale_close hB hK hclose)).1
  have hlow : B / 2 ≤ normalScale n := by linarith only [hc, hδ]
  have hnlow : B / 2 ≤ ‖n‖ := hlow.trans (tail_norm_le n)
  exact ⟨hlow, hnlow, norm_pos_iff.mp ((half_pos hB).trans_le hlow),
    norm_pos_iff.mp ((half_pos hB).trans_le hnlow)⟩

/-- The radial slope `s_a = n_r/|n_tan|` of (7.7) is within `2(1+|s|)δ/B` of `s`. -/
theorem radialSlope_close {n : ℝ^3} {K : ℝ^2} {B s δ : ℝ}
    (hB : 0 < B) (hK : ‖K‖ = 1) (hδ : δ ≤ B / 2)
    (hclose : ‖n - pack (B * s) (B • K)‖ ≤ δ) :
    |radialSlope n - s| ≤ 2 * (1 + |s|) * δ / B := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hclose
  obtain ⟨hlow, _, hne, _⟩ := normal_lower_bounds hB hK hδ hclose
  have hβ : 0 < normalScale n := MovingFrameODE.normalScale_pos hne
  have hscale := normalScale_close hB hK hclose
  have hr := (PiLp.norm_apply_le (n - pack (B * s) (B • K)) 0).trans hclose
  change |n 0 - B * s| ≤ δ at hr
  have heq : radialSlope n - s =
      ((n 0 - B * s) + s * (B - normalScale n)) / normalScale n := by
    unfold radialSlope
    field_simp ; ring
  rw [heq, abs_div, abs_of_pos hβ]
  calc
    _ ≤ (|n 0 - B * s| + |s| * |normalScale n - B|) / normalScale n := by
      gcongr ?_ / _
      simpa only [abs_mul, abs_sub_comm B] using abs_add_le (n 0 - B * s) (s * (B - normalScale n))
    _ ≤ (δ + |s| * δ) / (B / 2) := by gcongr
    _ = _ := by ring

/-- The tangential direction `K_a` of (7.7) is within `4δ/B` of `K`. -/
theorem normalDirection_close {n : ℝ^3} {K : ℝ^2} {B s δ : ℝ}
    (hB : 0 < B) (hK : ‖K‖ = 1) (hδ : δ ≤ B / 2)
    (hclose : ‖n - pack (B * s) (B • K)‖ ≤ δ) :
    ‖normalDirection n - K‖ ≤ 4 * δ / B := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hclose
  obtain ⟨hlow, _, hne, _⟩ := normal_lower_bounds hB hK hδ hclose
  have hβ : 0 < normalScale n := MovingFrameODE.normalScale_pos hne
  have ht := (tail_norm_le (n - pack (B * s) (B • K))).trans hclose
  rw [MovingFrameODE.tail_sub, MovingFrameODE.tail_pack] at ht
  have hc := normalScale_close hB hK hclose
  have heq : normalDirection n - K =
      (normalScale n)⁻¹ • (tail n - B • K) +
      ((B - normalScale n) / normalScale n) • K := by
    unfold normalDirection
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp ; ring
  rw [heq]
  calc
    _ ≤ (normalScale n)⁻¹ * ‖tail n - B • K‖ + |normalScale n - B| / normalScale n :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ), hK, mul_one, abs_div, abs_of_pos hβ,
        abs_sub_comm B])
    _ ≤ (normalScale n)⁻¹ * δ + δ / normalScale n := by gcongr
    _ = 2 * δ / normalScale n := by ring
    _ ≤ 2 * δ / (B / 2) := by gcongr
    _ = _ := by ring

/-- The quarter turn is an isometry. -/
theorem quarterTurn_norm (w : ℝ^2) : ‖quarterTurn w‖ = ‖w‖ := by
  have h := MovingFrameODE.quarterTurn_inner w w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith only [h, norm_nonneg w, norm_nonneg (quarterTurn w)]

/-- The perpendicular `N_a` of (7.7) is within `4δ/B` of the rotated `K`. -/
theorem transverseDirection_close {n : ℝ^3} {K : ℝ^2} {B s δ : ℝ}
    (hB : 0 < B) (hK : ‖K‖ = 1) (hδ : δ ≤ B / 2)
    (hclose : ‖n - pack (B * s) (B • K)‖ ≤ δ) :
    ‖quarterTurn (normalDirection n) - quarterTurn K‖ ≤
      4 * δ / B := by
  rw [← map_sub, quarterTurn_norm]
  exact normalDirection_close hB hK hδ hclose

/-- The derivative `n_tan · n_tan'/|n_tan|` of the tangential length. -/
@[expose] noncomputable def scaleDerivative (n n' : ℝ^3) : ℝ :=
  ⟪tail n, tail n'⟫_ℝ / normalScale n

/-- The derivative of the radial slope `s_a`. -/
@[expose] noncomputable def slopeDerivative (n n' : ℝ^3) : ℝ :=
  (n' 0 - radialSlope n * scaleDerivative n n') / normalScale n

/-- The derivative of the tangential direction `K_a`. -/
@[expose] noncomputable def directionDerivative (n n' : ℝ^3) : ℝ^2 :=
  (normalScale n)⁻¹ •
    (tail n' - scaleDerivative n n' • normalDirection n)

/-- The rotation speed of `K_a`, the component of its derivative along `N_a`. -/
@[expose] noncomputable def angularVelocity (n n' : ℝ^3) : ℝ :=
  ⟪quarterTurn (normalDirection n), directionDerivative n n'⟫_ℝ

/-- Derivative of the tangential length along a curve of normals. -/
theorem hasDerivAt_normalScale {n : ℝ → ℝ^3} {n' : ℝ^3} {v : ℝ}
    (hn : HasDerivAt n n' v) (hne : tail (n v) ≠ 0) :
    HasDerivAt (fun s ↦ normalScale (n s)) (scaleDerivative (n v) n') v := by
  have ht : HasDerivAt (fun s ↦ tail (n s)) (tail n') v :=
    MovingFrameODE.tailCLM.hasFDerivAt.comp_hasDerivAt v hn
  have h := ht.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  simpa only [normalScale, scaleDerivative, Real.sqrt_sq_eq_abs, abs_norm,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

/-- Derivative of the radial slope along a curve of normals. -/
theorem hasDerivAt_radialSlope {n : ℝ → ℝ^3} {n' : ℝ^3} {v : ℝ}
    (hn : HasDerivAt n n' v) (hne : tail (n v) ≠ 0) :
    HasDerivAt (fun s ↦ radialSlope (n s)) (slopeDerivative (n v) n') v := by
  have hβ := MovingFrameODE.normalScale_pos hne
  let pr : ℝ^3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  have hr : HasDerivAt (fun s ↦ (n s) 0) (n' 0) v :=
    pr.hasFDerivAt.comp_hasDerivAt v hn
  have heq : slopeDerivative (n v) n' =
      (n' 0 * normalScale (n v) - (n v) 0 * scaleDerivative (n v) n') /
        normalScale (n v) ^ 2 := by
    unfold slopeDerivative radialSlope
    field_simp [hβ.ne']
  rw [heq]
  exact hr.div (hasDerivAt_normalScale hn hne) hβ.ne'

/-- The unit frame `(K_a, N_a)` rotates with speed `angularVelocity`: `K_a' = ω N_a` and
`N_a' = -ω K_a`. -/
theorem hasDerivAt_frame {n : ℝ → ℝ^3} {n' : ℝ^3} {v : ℝ}
    (hn : HasDerivAt n n' v) (hne : tail (n v) ≠ 0) :
    HasDerivAt (fun s ↦ normalDirection (n s))
      (angularVelocity (n v) n' • quarterTurn (normalDirection (n v))) v ∧
    HasDerivAt (fun s ↦ quarterTurn (normalDirection (n s)))
      (-angularVelocity (n v) n' • normalDirection (n v)) v := by
  have ht : HasDerivAt (fun s ↦ tail (n s)) (tail n') v :=
    MovingFrameODE.tailCLM.hasFDerivAt.comp_hasDerivAt v hn
  have hunit : ∀ᶠ s in nhds v, ‖normalDirection (n s)‖ = 1 := by
    have he : ∀ᶠ s in nhds v, tail (n s) ≠ 0 := ht.continuousAt.eventually_ne hne
    filter_upwards [he] with s hs
    exact MovingFrameODE.normalDirection_unit hs
  have hβ := MovingFrameODE.normalScale_pos hne
  have hd : HasDerivAt (fun s ↦ normalDirection (n s)) (directionDerivative (n v) n') v := by
    convert! ((hasDerivAt_normalScale hn hne).fun_inv hβ.ne').smul ht using 1
    unfold directionDerivative normalDirection
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hβ.ne'] ; ring
  have hrot := MovingFrameODE.unit_curve_rotation hd hunit
  have hk : HasDerivAt (fun s ↦ normalDirection (n s))
      (angularVelocity (n v) n' • quarterTurn (normalDirection (n v))) v :=
    hrot ▸ hd
  exact ⟨hk, MovingFrameODE.hasDerivAt_quarterTurn_of_rotation hk⟩

/-- `|d|n_tan|/dv| ≤ |n'|`. -/
private theorem scaleDerivative_bound {n n' : ℝ^3} (hne : tail n ≠ 0) :
    |scaleDerivative n n'| ≤ ‖n'‖ := by
  have hβ := MovingFrameODE.normalScale_pos hne
  unfold scaleDerivative
  rw [abs_div, abs_of_pos hβ, div_le_iff₀ hβ, mul_comm ‖n'‖]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (tail_norm_le n') hβ.le)

/-- Bound on the slope derivative when `|n_tan| ≥ B/2` and `|n'| ≤ η`. -/
theorem slopeDerivative_bound {n n' : ℝ^3} {B η : ℝ}
    (hB : 0 < B) (hlow : B / 2 ≤ normalScale n) (hn' : ‖n'‖ ≤ η) :
    |slopeDerivative n n'| ≤ 2 * (1 + |radialSlope n|) * η / B := by
  have hβ : 0 < normalScale n := lt_of_lt_of_le (half_pos hB) hlow
  have hne : tail n ≠ 0 := norm_pos_iff.mp hβ
  have hη : 0 ≤ η := (norm_nonneg _).trans hn'
  have hr : |n' 0| ≤ η := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le n' 0).trans hn'
  have hb : |scaleDerivative n n'| ≤ η := (scaleDerivative_bound hne).trans hn'
  unfold slopeDerivative
  rw [abs_div, abs_of_pos hβ]
  calc
    _ ≤ (|n' 0| + |radialSlope n| * |scaleDerivative n n'|) / normalScale n := by
      gcongr ?_ / _
      simpa only [abs_mul] using abs_sub (n' 0) (radialSlope n * scaleDerivative n n')
    _ ≤ (η + |radialSlope n| * η) / (B / 2) := by gcongr
    _ = _ := by ring

/-- `|ω| ≤ 4η/B` under the same hypotheses. -/
theorem angularVelocity_bound {n n' : ℝ^3} {B η : ℝ}
    (hB : 0 < B) (hlow : B / 2 ≤ normalScale n) (hn' : ‖n'‖ ≤ η) :
    |angularVelocity n n'| ≤ 4 * η / B := by
  have hβ : 0 < normalScale n := lt_of_lt_of_le (half_pos hB) hlow
  have hne : tail n ≠ 0 := norm_pos_iff.mp hβ
  have hη : 0 ≤ η := (norm_nonneg _).trans hn'
  have hb : |scaleDerivative n n'| ≤ η := (scaleDerivative_bound hne).trans hn'
  have ht : ‖tail n'‖ ≤ η := (tail_norm_le n').trans hn'
  have hs : ‖tail n' - scaleDerivative n n' • normalDirection n‖ ≤ 2 * η := by
    have h := norm_sub_le (tail n') (scaleDerivative n n' • normalDirection n)
    rw [norm_smul, Real.norm_eq_abs, MovingFrameODE.normalDirection_unit hne, mul_one] at h
    linarith only [h, hb, ht]
  unfold angularVelocity
  have h := abs_real_inner_le_norm
    (quarterTurn (normalDirection n)) (directionDerivative n n')
  rw [quarterTurn_norm, MovingFrameODE.normalDirection_unit hne, one_mul] at h
  refine h.trans ?_
  unfold directionDerivative
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ)]
  calc
    _ ≤ (normalScale n)⁻¹ * (2 * η) := by gcongr
    _ = 2 * η / normalScale n := by ring
    _ ≤ 2 * η / (B / 2) := by gcongr
    _ = _ := by ring

/-! ## Local base hypotheses -/

/-- Local `C¹`/`C²` bounds on a slow box `U` for the base frequencies `F, G` and their order-zero
limits `F₀, G₀`: the limits have `C²` norm at most `M`, and `F, G` are within `Mε²` of them
in `C¹`. -/
structure LocalBaseBounds (F G F0 G0 : Slow → ℝ) (U : Set Slow) (M ε : ℝ) : Prop where
  /-- The slow box is convex. -/
  convex : Convex ℝ U
  /-- `F` is differentiable on `U`. -/
  differentiableF : ∀ x ∈ U, DifferentiableAt ℝ F x
  /-- `G` is differentiable on `U`. -/
  differentiableG : ∀ x ∈ U, DifferentiableAt ℝ G x
  /-- `F₀` is differentiable on `U`. -/
  referenceF : ∀ x ∈ U, DifferentiableAt ℝ F0 x
  /-- `G₀` is differentiable on `U`. -/
  referenceG : ∀ x ∈ U, DifferentiableAt ℝ G0 x
  /-- `DF₀` is differentiable on `U`. -/
  secondF : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ F0) x
  /-- `DG₀` is differentiable on `U`. -/
  secondG : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ G0) x
  /-- `‖D²F₀‖ ≤ M`. -/
  secondF_bound : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ F0) x‖ ≤ M
  /-- `‖D²G₀‖ ≤ M`. -/
  secondG_bound : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ G0) x‖ ≤ M
  /-- `‖DF₀‖ ≤ M`. -/
  firstF_bound : ∀ x ∈ U, ‖fderiv ℝ F0 x‖ ≤ M
  /-- `|F - F₀| ≤ Mε²`. -/
  valueF_error : ∀ x ∈ U, |F x - F0 x| ≤ M * ε ^ 2
  /-- `‖DF - DF₀‖ ≤ Mε²`. -/
  firstF_error : ∀ x ∈ U, ‖fderiv ℝ F x - fderiv ℝ F0 x‖ ≤ M * ε ^ 2
  /-- `‖DG - DG₀‖ ≤ Mε²`. -/
  firstG_error : ∀ x ∈ U, ‖fderiv ℝ G x - fderiv ℝ G0 x‖ ≤ M * ε ^ 2
  /-- `|F_R| ≤ M`. -/
  radialF_bound : ∀ x ∈ U, |slowR F x| ≤ M
  /-- `|F_Z| ≤ M`. -/
  axialF_bound : ∀ x ∈ U, |slowZ F x| ≤ M
  /-- `|G_Z| ≤ M`. -/
  axialG_bound : ∀ x ∈ U, |slowZ G x| ≤ M

/-- `F_R, G_R` at `q` are within `M(diameter + ε²)` of `F₀_R, G₀_R` at `q₀`. -/
private theorem localBase_derivative_errors {F G F0 G0 : Slow → ℝ} {U : Set Slow}
    {M ε diameter : ℝ} {q q0 : Slow} (h : LocalBaseBounds F G F0 G0 U M ε)
    (hM : 0 ≤ M) (hq : q ∈ U) (hq0 : q0 ∈ U) (hd : ‖q - q0‖ ≤ diameter) :
    |slowR F q - slowR F0 q0| ≤ M * (diameter + ε ^ 2) ∧
    |slowR G q - slowR G0 q0| ≤ M * (diameter + ε ^ 2) := by
  have he : ‖((1, (0, 0)) : Slow)‖ ≤ 1 := by norm_num
  have hF := local_directional_derivative_close hM h.convex hq hq0 h.secondF h.secondF_bound
    hd (h.firstF_error q hq) he
  have hG := local_directional_derivative_close hM h.convex hq hq0 h.secondG h.secondG_bound
    hd (h.firstG_error q hq) he
  simpa only [slowR, mul_add] using And.intro hF hG

/-- `F(q)` is within `M(diameter + ε²)` of `F₀(q₀)`. -/
theorem localBase_value_error {F G F0 G0 : Slow → ℝ} {U : Set Slow}
    {M ε diameter : ℝ} {q q0 : Slow} (h : LocalBaseBounds F G F0 G0 U M ε)
    (hM : 0 ≤ M) (hq : q ∈ U) (hq0 : q0 ∈ U) (hd : ‖q - q0‖ ≤ diameter) :
    |F q - F0 q0| ≤ M * (diameter + ε ^ 2) := by
  have hlocal := h.convex.norm_image_sub_le_of_norm_fderiv_le h.referenceF h.firstF_bound hq0 hq
  have hloc : |F0 q - F0 q0| ≤ M * diameter := by
    simpa only [Real.norm_eq_abs] using hlocal.trans (mul_le_mul_of_nonneg_left hd hM)
  calc
    _ ≤ |F q - F0 q| + |F0 q - F0 q0| := abs_sub_le _ _ _
    _ ≤ M * ε ^ 2 + M * diameter := add_le_add (h.valueF_error q hq) hloc
    _ = _ := by ring

/-- The shear vector `g = (RF_R, G_R)` of the base; `g₀` is its value at the representative. -/
@[expose] noncomputable def shearVector (F G : Slow → ℝ) (q : Slow) : ℝ^2 :=
  !₂[q.1 * slowR F q, slowR G q]

/-- `|g(q) - g₀(q₀)| ≤ 4M²(diameter + ε²)`. -/
theorem localBase_shear_error {F G F0 G0 : Slow → ℝ} {U : Set Slow}
    {M ε diameter : ℝ} {q q0 : Slow} (h : LocalBaseBounds F G F0 G0 U M ε)
    (hM : 1 ≤ M) (hq : q ∈ U) (hq0 : q0 ∈ U) (hd : ‖q - q0‖ ≤ diameter)
    (hR0 : |q0.1| ≤ M) :
    ‖shearVector F G q - shearVector F0 G0 q0‖ ≤ 4 * M ^ 2 * (diameter + ε ^ 2) := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hd0 : 0 ≤ diameter := (norm_nonneg _).trans hd
  obtain ⟨hF, hG⟩ := localBase_derivative_errors h hM0 hq hq0 hd
  have hR : |q.1 - q0.1| ≤ diameter := by
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using (norm_fst_le (q - q0)).trans hd
  have ha : |q.1 * slowR F q - q0.1 * slowR F0 q0| ≤
      diameter * M + M * (M * (diameter + ε ^ 2)) := by
    calc
      _ = |(q.1 - q0.1) * slowR F q + q0.1 * (slowR F q - slowR F0 q0)| := by congr 1; ring
      _ ≤ |q.1 - q0.1| * |slowR F q| + |q0.1| * |slowR F q - slowR F0 q0| := by
        simpa only [abs_mul] using
          abs_add_le ((q.1 - q0.1) * slowR F q) (q0.1 * (slowR F q - slowR F0 q0))
      _ ≤ _ := by gcongr; exact h.radialF_bound q hq
  have hn := EuclideanSpace.norm_le_abs_add_abs_fin_two (shearVector F G q - shearVector F0 G0 q0)
  change ‖shearVector F G q - shearVector F0 G0 q0‖ ≤
    |q.1 * slowR F q - q0.1 * slowR F0 q0| +
    |slowR G q - slowR G0 q0| at hn
  have he0 : 0 ≤ diameter + ε ^ 2 := by positivity
  have hh := mul_le_mul_of_nonneg_right (le_self_pow₀ hM two_ne_zero) he0
  have hd' : diameter * M ≤ M * (diameter + ε ^ 2) := by nlinarith
  linarith only [hn, ha, hG, hh, hd', mul_nonneg (sq_nonneg M) he0]

/-- The first estimate in (7.9) for `PhaseCalculus.phaseNormal` with the rounded angular wave
number, from the local base bounds on a slow box of diameter `S⁻³`. -/
theorem phaseNormal_estimates
    {F G F0 G0 : Slow → ℝ} {U : Set Slow} {q q0 : Slow}
    {ε target pz v θ B sigma u L M S k : ℝ} {K : ℝ^2}
    (hbase : LocalBaseBounds F G F0 G0 U M ε)
    (hq : q ∈ U) (hq0 : q0 ∈ U) (hdiameter : ‖q - q0‖ ≤ 1 / S ^ 3)
    (hR : q.1 ≠ 0) (hR0 : q0.1 ≠ 0)
    (hg : shearVector F0 G0 q0 ≠ 0) (horth : ⟪K, shearVector F0 G0 q0⟫_ℝ = 0)
    (hfreq : (!₂[target / q0.1, pz] : ℝ^2) =
      representativeFrequency B sigma u L K (shearVector F0 G0 q0))
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hk : 1 ≤ k) (hε : 0 < ε)
    (htarget : |target| ≤ M) (hpz : |pz| ≤ M) (hB : |B| ≤ M)
    (hsigma : |sigma| = 1) (hu : |u| ≤ M) (hgi : 1 / ‖shearVector F0 G0 q0‖ ≤ M)
    (hL : 1 / |L| ≤ M / S) (hv : |v| ≤ M * S)
    (hRi : |1 / q.1| ≤ M) (hR0i : |1 / q0.1| ≤ M) :
    ‖PhaseCalculus.phaseNormal ε (roundedFrequency k target) pz (sigma * B * u / 2) F G
      (q, (θ, v)) -
      referenceNormal B sigma u L v K‖ ≤ phaseConstant M * phaseError S ε k ∧
    ‖PhaseCalculus.normalSlotDerivative ε (roundedFrequency k target) pz F G q‖ ≤
      phaseConstant M * phaseError S ε k := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hk0 : 0 < k := one_pos.trans_le hk
  have hp := roundedFrequency_error hk0 target
  have hround : 1 / k ≤ 1 := (div_le_one hk0).2 hk
  obtain ⟨hFR, hGR⟩ := localBase_derivative_errors hbase hM0 hq hq0 hdiameter
  have hrad := radial_frequency_error hp (hbase.radialF_bound q hq) htarget hpz hFR hGR
  rw [representative_slope_coordinates hR0 hg horth rfl hfreq] at hrad
  have hshear := axial_frequency_bound hM hround hp htarget hpz (hbase.axialF_bound q hq)
    (hbase.axialG_bound q hq)
  have hc (i : Fin 2) := PiLp.norm_apply_le (representativeFrequency B sigma u L K
    (shearVector F0 G0 q0) - B • K) i
  rw [representative_tilt, ← hfreq] at hc
  obtain ⟨hc0, hc1⟩ : |target / q0.1 - B * K 0| ≤ |B| * |sigma| * |u| /
      (|L| * ‖shearVector F0 G0 q0‖) ∧ |pz - B * K 1| ≤ |B| * |sigma| * |u| /
      (|L| * ‖shearVector F0 G0 q0‖) := ⟨by simpa using hc 0, by simpa using hc 1⟩
  have hRd : |q.1 - q0.1| ≤ 1 / S ^ 3 := by
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using (norm_fst_le (q - q0)).trans hdiameter
  have hangular := (abs_sub_le _ (target / q0.1) _).trans (add_le_add
    (angular_frequency_error hR hR0 hp htarget hRi hR0i hRd) hc0)
  obtain ⟨herr, hvel⟩ := error_terms_le hM hS hk0 hε.le hv
    (representative_tilt_scaled hM0 hB hsigma hu hgi hL)
  rw [PhaseCalculus.phaseNormal_formula _ _ _ _ F G (q, (θ, v)) hε.ne'
    (hbase.differentiableF q hq) (hbase.differentiableG q hq)]
  constructor
  · have h := normal_error_from_components (ε := ε) (v := v) hrad hangular hc1 hshear
    exact h.trans (by linarith only [herr])
  · have h := normalVelocity_bound (ε := ε) hrad hshear
    exact h.trans (by linarith only [hvel, representative_slope_scaled hM0 hB hsigma hu hL])

/-- If `|s| ≤ A`, the radial slope of a nearby normal is at most `1 + 2A`. -/
theorem radialSlope_uniform_bound {n : ℝ^3} {K : ℝ^2} {B s δ A : ℝ}
    (hB : 0 < B) (hK : ‖K‖ = 1) (hδ : δ ≤ B / 2)
    (hclose : ‖n - pack (B * s) (B • K)‖ ≤ δ) (hs : |s| ≤ A) :
    |radialSlope n| ≤ 1 + 2 * A := by
  have hc := radialSlope_close hB hK hδ hclose
  have hscale : 2 * (1 + |s|) * δ / B ≤ 1 + |s| := by
    apply (div_le_iff₀ hB).2
    have h := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 2 * (1 + |s|) by positivity)
    nlinarith only [h]
  have h := abs_add_le (radialSlope n - s) s
  rw [sub_add_cancel] at h
  linarith only [hc, hscale, h, hs]

/-- Uniform bounds on the unrounded wave numbers `p̃` and `p_z` from the representative
frequency formula. -/
theorem representative_uniform_frequency_bounds
    {B sigma u L M S R0 target pz : ℝ} {K g : ℝ^2}
    (hR0 : R0 ≠ 0) (hM : 0 ≤ M) (hS : 1 ≤ S)
    (hB : |B| ≤ M) (hsigma : |sigma| = 1) (hu : |u| ≤ M)
    (hg : 1 / ‖g‖ ≤ M) (hL : 1 / |L| ≤ M / S) (hK : ‖K‖ = 1)
    (hRbound : |R0| ≤ M)
    (hfreq : (!₂[target / R0, pz] : ℝ^2) = representativeFrequency B sigma u L K g) :
    |target| ≤ M * (M + M ^ 4) ∧ |pz| ≤ M + M ^ 4 := by
  have htilt := representative_tilt_scaled hM hB hsigma hu hg hL
  have hinv : M ^ 4 / S ≤ M ^ 4 := div_le_self (pow_nonneg hM 4) hS
  have hf : ‖representativeFrequency B sigma u L K g‖ ≤ M + M ^ 4 := by
    have h := norm_add_le (representativeFrequency B sigma u L K g - B • K) (B • K)
    rw [sub_add_cancel, representative_tilt, norm_smul, Real.norm_eq_abs, hK, mul_one] at h
    linarith only [h, hB, htilt, hinv]
  have h0 := (PiLp.norm_apply_le (representativeFrequency B sigma u L K g) 0).trans hf
  have h1 := (PiLp.norm_apply_le (representativeFrequency B sigma u L K g) 1).trans hf
  rw [← hfreq] at h0 h1
  have htarget : |target / R0| ≤ M + M ^ 4 := by simpa [abs_div] using h0
  constructor
  · have heq : target = R0 * (target / R0) := by field_simp
    calc
      |target| = |R0| * |target / R0| := by nth_rw 1 [heq]; rw [abs_mul]
      _ ≤ M * (M + M ^ 4) := mul_le_mul hRbound htarget (abs_nonneg _) hM
  · simpa using h1

/-- The carrier `k = ⌈ε^{-1/2}⌉` is at least one. -/
theorem chart_carrier_ge_one (h : ℝ) (n : ℕ) : 1 ≤ (ChartScales.carrier h n : ℝ) := by
  have hk : 0 < (ChartScales.carrier h n : ℝ) :=
    Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h n)
  have hn : 0 < ChartScales.carrier h n := by exact_mod_cast hk
  exact_mod_cast Nat.succ_le_of_lt hn

/-- `S* = ℓ² → ∞`. -/
theorem chart_S_tendsto_atTop : Tendsto ChartScales.S atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop

/-- For `h > 0`, the hypotheses of `phaseError_le_four_div` hold on all large dyadic bands,
with `S = ℓ²`, `ε = Q^h` and `k = ⌈ε^{-1/2}⌉`. -/
theorem eventually_band_conditions (h : ℝ) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ ChartScales.S n ∧
      ChartScales.S n ^ 2 * ChartScales.epsilon h n ^ 2 ≤ 1 ∧
      ChartScales.S n ^ 2 / (ChartScales.carrier h n : ℝ) ≤ 1 ∧
      ChartScales.epsilon h n * ChartScales.S n ^ 2 ≤ 1 := by
  have hS := chart_S_tendsto_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  have h2 := ChartScales.eventually_slow_power_epsilon_lt h hh 2 2 1 (by norm_num) (by norm_num)
  have h1 := ChartScales.eventually_slow_power_epsilon_lt h hh 2 1 1 (by norm_num) (by norm_num)
  have hk :=
    (tendsto_order.1 (ChartScales.slow_power_div_carrier_tendsto_zero h hh 2)).2 1 one_pos
  filter_upwards [hS, h2, hk, h1] with n hn hn2 hnk hn1
  refine ⟨hn, ?_, ?_, ?_⟩
  · simpa only [Real.rpow_two] using hn2.le
  · simpa only [Real.rpow_two] using hnk.le
  · simpa only [Real.rpow_two, Real.rpow_one, mul_comm] using hn1.le

end NavierStokes.PhaseEstimates
