/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Similarity.Profile

/-!
# Radial divisibility and regular slow-order sources

The radial source `Ω_k` of (5.6) in Section 5.1 of the paper. Since (5.2) gives `V_j = X v_j`
with smooth `v_j`, every term of `Ω_k` is divisible by `X`, and `omegaDivX` is an explicit
formula for `Ω_k / X` with no division by `X`. The operators `T` and `Z` are those of (4.2),
taken from `SimilarityProfile`.

## Main definitions

* `omega`: the radial source `Ω_k` of (5.6).
* `omegaDivX`: the quotient `Ω_k / X` without division.

## Main results

* `omega_axisFactor`, `omega_quotient_eq`: the factorization of `Ω_k` by `X`.
* `omegaDivX_smooth`: the quotient is smooth at the axis when the input profiles are.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 5.1: the source `Ω_k` of (5.6) and its divisibility by `X`, from `V_j = X v_j` in (5.2).
-/

public section

open NavierStokes.CoordinateAlgebra (D L)

noncomputable section

namespace NavierStokes.AxisSourceRegularity

open SimilarityProfile Set Filter
open SlowExpansionResidual (Z2)
open scoped BigOperators Topology ContDiff

/-- The profile `X v`, written `V = X v` in (5.2). -/
noncomputable def axisFactor (v : InnerProfile) (w : InnerPoint) : ℝ := w.1 * v w

/-- The `X` derivative of `X v` is `v + X ∂_X v`. -/
theorem partialX_axisFactor {v : InnerProfile} {w : InnerPoint}
    (hv : DifferentiableAt ℝ v w) :
    partialX (axisFactor v) w = v w + w.1 * partialX v w := by
  change (fderiv ℝ (fun y : InnerPoint ↦ y.1 * v y) w) (1, 0) = _
  rw [(hasFDerivAt_fst.fun_mul hv.hasFDerivAt).fderiv]
  simp [partialX]
  ring

/-- The `η` derivative of `X v` is `X ∂_η v`. -/
private theorem partialEta_axisFactor {v : InnerProfile} {w : InnerPoint}
    (hv : DifferentiableAt ℝ v w) :
    partialEta (axisFactor v) w = w.1 * partialEta v w := by
  change (fderiv ℝ (fun y : InnerPoint ↦ y.1 * v y) w) (0, 1) = _
  rw [(hasFDerivAt_fst.fun_mul hv.hasFDerivAt).fderiv]
  simp [partialEta]

/-- Factoring out X shifts the similarity exponent by one. -/
private theorem T_axisFactor (h b : ℝ) {v : InnerProfile} {w : InnerPoint}
    (hv : DifferentiableAt ℝ v w) :
    T h b (axisFactor v) w = w.1 * T h (b - 1) v w := by
  simp only [T, CoordinateAlgebra.timeCoeff, partialX_axisFactor hv,
    partialEta_axisFactor hv, axisFactor]
  ring

/-- Factoring out `X` shifts the exponent of the operator `Z` of (4.2) by one. -/
theorem Z_axisFactor (h b : ℝ) {v : InnerProfile} {w : InnerPoint}
    (hv : DifferentiableAt ℝ v w) :
    Z h b (axisFactor v) w = w.1 * Z h (b - 1) v w := by
  simp only [Z, CoordinateAlgebra.axialCoeff, partialX_axisFactor hv,
    partialEta_axisFactor hv, axisFactor]
  ring

/-- The operator `Z` depends only on the germ of the profile. -/
theorem Z_congr_germ (h b : ℝ) {f g : InnerProfile} {w : InnerPoint}
    (hfg : f =ᶠ[𝓝 w] g) : Z h b f w = Z h b g w := by
  simp only [Z, CoordinateAlgebra.axialCoeff, partialX, partialEta,
    hfg.eq_of_nhds, hfg.fderiv_eq]

/-- The second `X` derivative of `X v` is `2 ∂_X v + X ∂_X² v`. -/
private theorem partialXX_axisFactor {v : InnerProfile} {w : InnerPoint}
    (hv : ContDiffAt ℝ 2 v w) :
    partialX (partialX (axisFactor v)) w =
      2 * partialX v w + w.1 * partialX (partialX v) w := by
  have heq : partialX (axisFactor v) =ᶠ[𝓝 w] (fun y ↦ v y + y.1 * partialX v y) := by
    filter_upwards [hv.eventually (by norm_num)] with y hy
    exact partialX_axisFactor (hy.differentiableAt (by norm_num))
  have hx := (partialX_smoothAt hv (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change (fderiv ℝ (partialX (axisFactor v)) w) (1, 0) = _
  rw [heq.fderiv_eq,
    ((hv.differentiableAt (by norm_num)).hasFDerivAt.fun_add
      (hasFDerivAt_fst.fun_mul hx.hasFDerivAt)).fderiv]
  simp [partialX]
  ring

/-- Factoring out `X` shifts both exponents of `Z2` by one. -/
theorem Z2_axisFactor (h b : ℝ) {v : InnerProfile} {w : InnerPoint}
    (hv : ContDiffAt ℝ 2 v w) (hL : L h w.2 ≠ 0) :
    Z2 h b (axisFactor v) w = w.1 * Z2 h (b - 1) v w := by
  have heq : Z h b (axisFactor v) =ᶠ[𝓝 w] axisFactor (Z h (b - 1) v) := by
    filter_upwards [hv.eventually (by norm_num)] with y hy
    exact Z_axisFactor h b (hy.differentiableAt (by norm_num))
  change Z h (b - D h) (Z h b (axisFactor v)) w = _
  rw [Z_congr_germ h (b - D h) heq,
    Z_axisFactor h (b - D h) ((Z_smoothAt hv hL).differentiableAt (by norm_num))]
  have he : b - D h - 1 = b - 1 - D h := by ring
  rw [he]
  rfl

/-- The radial transport term `X vᵢ (X vⱼ)' - X vᵢ X vⱼ / (2X)` equals `X vᵢ (vⱼ/2 + X vⱼ')`. -/
theorem radial_advection_axisFactor {vi vj : InnerProfile} {w : InnerPoint}
    (hvj : DifferentiableAt ℝ vj w) :
    axisFactor vi w * (partialX (axisFactor vj) w - axisFactor vj w / (2 * w.1)) =
      w.1 * (vi w * (vj w / 2 + w.1 * partialX vj w)) := by
  rw [partialX_axisFactor hvj]
  unfold axisFactor
  by_cases hX : w.1 = 0
  · simp [hX]
  · field_simp [hX]
    ring

/-- The exponent `2 k h` of the slow order `k`. -/
noncomputable def slowOrder (h : ℝ) (k : ℕ) : ℝ := 2 * (k : ℝ) * h

/-- The axial viscosity source `Z2 (V_{k-1})` of order `k`, zero at order `0`. -/
noncomputable def shiftedAxial (h : ℝ) (V : ℕ → InnerProfile) : ℕ → InnerProfile
  | 0 => fun _ ↦ 0
  | k + 1 => Z2 h (slowOrder h k) (V k)

/-- The axial viscosity source of order `k` after factoring out `X`. -/
@[expose] noncomputable def shiftedAxialFactor (h : ℝ) (v : ℕ → InnerProfile) : ℕ → InnerProfile
  | 0 => fun _ ↦ 0
  | k + 1 => Z2 h (slowOrder h k - 1) (v k)

/-- The radial source `Ω_k` of (5.6). -/
noncomputable def omega (h : ℝ) (U V : ℕ → InnerProfile) (k : ℕ) (w : InnerPoint) : ℝ :=
  T h (slowOrder h k) (V k) w +
    (∑ ij ∈ Finset.antidiagonal k,
      (V ij.1 w * (partialX (V ij.2) w - V ij.2 w / (2 * w.1)) +
        U ij.1 w * Z h (slowOrder h ij.2) (V ij.2) w)) -
    2 * w.1 * partialX (partialX (V k)) w - shiftedAxial h V k w

/-- An expression for `Ω_k / X` with no division by `X`. -/
@[expose]
noncomputable def omegaDivX (h : ℝ) (U v : ℕ → InnerProfile) (k : ℕ) (w : InnerPoint) : ℝ :=
  T h (slowOrder h k - 1) (v k) w +
    (∑ ij ∈ Finset.antidiagonal k,
      (v ij.1 w * (v ij.2 w / 2 + w.1 * partialX (v ij.2) w) +
        U ij.1 w * Z h (slowOrder h ij.2 - 1) (v ij.2) w)) -
    (4 * partialX (v k) w + 2 * w.1 * partialX (partialX (v k)) w) -
    shiftedAxialFactor h v k w

/-- The axial viscosity source of `X v` is `X` times the factored source. -/
private theorem shiftedAxial_axisFactor (h : ℝ) (v : ℕ → InnerProfile) (k : ℕ) (w : InnerPoint)
    (hv : ∀ j, j ≤ k → ContDiffAt ℝ 2 (v j) w) (hL : L h w.2 ≠ 0) :
    shiftedAxial h (fun j ↦ axisFactor (v j)) k w = w.1 * shiftedAxialFactor h v k w := by
  cases k with
  | zero => simp [shiftedAxial, shiftedAxialFactor]
  | succ k => exact Z2_axisFactor h (slowOrder h k) (hv k (Nat.le_succ k)) hL

/-- Every term in the finite Ω_k source has the factor X. -/
theorem omega_axisFactor (h : ℝ) (U v : ℕ → InnerProfile) (k : ℕ) (w : InnerPoint)
    (hv : ∀ j, j ≤ k → ContDiffAt ℝ 2 (v j) w) (hL : L h w.2 ≠ 0) :
    omega h U (fun j ↦ axisFactor (v j)) k w = w.1 * omegaDivX h U v k w := by
  have hpair : ∀ ij ∈ Finset.antidiagonal k,
      axisFactor (v ij.1) w *
        (partialX (axisFactor (v ij.2)) w - axisFactor (v ij.2) w / (2 * w.1)) +
        U ij.1 w * Z h (slowOrder h ij.2) (axisFactor (v ij.2)) w =
      w.1 * (v ij.1 w * (v ij.2 w / 2 + w.1 * partialX (v ij.2) w) +
        U ij.1 w * Z h (slowOrder h ij.2 - 1) (v ij.2) w) := by
    intro ij hij
    have hj : ij.2 ≤ k := by
      have he := Finset.mem_antidiagonal.mp hij
      omega
    rw [radial_advection_axisFactor ((hv ij.2 hj).differentiableAt (by norm_num)),
      Z_axisFactor h (slowOrder h ij.2) ((hv ij.2 hj).differentiableAt (by norm_num))]
    ring
  unfold omega omegaDivX
  rw [T_axisFactor h (slowOrder h k) ((hv k le_rfl).differentiableAt (by norm_num)),
    Finset.sum_congr rfl hpair, ← Finset.mul_sum,
    partialXX_axisFactor (hv k le_rfl), shiftedAxial_axisFactor h v k w hv hL]
  ring

/-- Off the axis, `Ω_k(X v) / X` is `omegaDivX`. -/
theorem omega_quotient_eq (h : ℝ) (U v : ℕ → InnerProfile) (k : ℕ) (w : InnerPoint)
    (hv : ∀ j, j ≤ k → ContDiffAt ℝ 2 (v j) w) (hL : L h w.2 ≠ 0) (hX : w.1 ≠ 0) :
    omega h U (fun j ↦ axisFactor (v j)) k w / w.1 = omegaDivX h U v k w := by
  rw [omega_axisFactor h U v k w hv hL, mul_div_cancel_left₀ _ hX]

/-- The `X` derivative of a smooth profile is smooth. -/
theorem partialX_smooth {v : InnerProfile} {w : InnerPoint}
    (hv : ContDiffAt ℝ ∞ v w) : ContDiffAt ℝ ∞ (partialX v) w :=
  partialX_smoothAt hv (by simp)

/-- The `η` derivative of a smooth profile is smooth. -/
private theorem partialEta_smooth {v : InnerProfile} {w : InnerPoint}
    (hv : ContDiffAt ℝ ∞ v w) : ContDiffAt ℝ ∞ (partialEta v) w :=
  partialEta_smoothAt hv (by simp)

/-- The operator `T` of (4.2) preserves smoothness where `L ≠ 0`. -/
theorem T_smooth (h b : ℝ) {v : InnerProfile} {w : InnerPoint}
    (hv : ContDiffAt ℝ ∞ v w) (hL : L h w.2 ≠ 0) : ContDiffAt ℝ ∞ (T h b v) w := by
  exact (((contDiffAt_const.mul hv).add
    ((contDiffAt_const.mul contDiffAt_snd).mul (partialEta_smooth hv))).add
    (contDiffAt_fst.mul (partialX_smooth hv))).div
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_snd.pow 2))) hL

/-- The operator `Z` of (4.2) preserves smoothness where `L ≠ 0`. -/
theorem Z_smooth (h b : ℝ) {v : InnerProfile} {w : InnerPoint}
    (hv : ContDiffAt ℝ ∞ v w) (hL : L h w.2 ≠ 0) : ContDiffAt ℝ ∞ (Z h b v) w := by
  exact ((((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_const).mul hv).add
    ((contDiffAt_const.sub (contDiffAt_snd.pow 2)).mul (partialEta_smooth hv)) |>.sub
    (((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_fst).mul (partialX_smooth hv))).div
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_snd.pow 2))) hL

/-- The operator `Z2` preserves smoothness where `L ≠ 0`. -/
theorem Z2_smooth (h b : ℝ) {v : InnerProfile} {w : InnerPoint}
    (hv : ContDiffAt ℝ ∞ v w) (hL : L h w.2 ≠ 0) : ContDiffAt ℝ ∞ (Z2 h b v) w :=
  Z_smooth h (b - D h) (Z_smooth h b hv hL) hL

/-- Both indices of a pair in the antidiagonal of `k` are at most `k`. -/
theorem antidiagonal_indices_le {i j k : ℕ} (hij : (i, j) ∈ Finset.antidiagonal k) :
    i ≤ k ∧ j ≤ k := by
  have he := Finset.mem_antidiagonal.mp hij
  omega

/-- The quotient formula is smooth at the axis, using only the finite input
profiles occurring at this order. No division by the radial coordinate remains. -/
theorem omegaDivX_smooth (h : ℝ) (U v : ℕ → InnerProfile) (k : ℕ) (w : InnerPoint)
    (hU : ∀ j, j ≤ k → ContDiffAt ℝ ∞ (U j) w)
    (hv : ∀ j, j ≤ k → ContDiffAt ℝ ∞ (v j) w) (hL : L h w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (omegaDivX h U v k) w := by
  have hs : ContDiffAt ℝ ∞ (fun y ↦ ∑ ij ∈ Finset.antidiagonal k,
      (v ij.1 y * (v ij.2 y / 2 + y.1 * partialX (v ij.2) y) +
        U ij.1 y * Z h (slowOrder h ij.2 - 1) (v ij.2) y)) w := by
    apply ContDiffAt.sum
    intro ij hij
    obtain ⟨hi, hj⟩ := antidiagonal_indices_le hij
    exact ((hv ij.1 hi).mul (((hv ij.2 hj).div contDiffAt_const (by norm_num)).add
      (contDiffAt_fst.mul (partialX_smooth (hv ij.2 hj))))).add
      ((hU ij.1 hi).mul (Z_smooth h _ (hv ij.2 hj) hL))
  have hp : ContDiffAt ℝ ∞ (shiftedAxialFactor h v k) w := by
    cases k with
    | zero => exact contDiffAt_const
    | succ k => exact Z2_smooth h _ (hv k (Nat.le_succ k)) hL
  exact (((T_smooth h _ (hv k le_rfl) hL).add hs).sub
    ((contDiffAt_const.mul (partialX_smooth (hv k le_rfl))).add
      ((contDiffAt_const.mul contDiffAt_fst).mul
        (partialX_smooth (partialX_smooth (hv k le_rfl)))))).sub hp

/-- The already constructed source `Ω_{k-1}/X` at order `k`, zero at order `0`. -/
@[expose] noncomputable def previousOmegaDivX (h : ℝ) (U v : ℕ → InnerProfile) : ℕ → InnerProfile
  | 0 => fun _ ↦ 0
  | k + 1 => omegaDivX h U v k

end NavierStokes.AxisSourceRegularity
