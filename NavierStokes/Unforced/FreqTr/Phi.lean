/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers

/-!
# Bounds for the field that the bilinear term is tested against

The bilinear term is defined through the trilinear form at `Φ = phiX τ ψ`, the field with Fourier
transform `2π|ξ| exp(-4π² τ |ξ|²) ψ(ξ)`, so its bound needs the size of `Φ` in `L²` and `L⁶`. This
is `Breakdown.Freq.phiBoundsVelocity`: if `FieldOpRealized`, `HeatSemigroup` and
`VelocityInvertsHalfSsp` hold, then `‖Φ‖_{L²} ≤ C τ^(-1/2) ‖ψ‖` and `‖Φ‖_{L⁶} ≤ C τ⁻¹ ‖ψ‖` for
`τ > 0`. It also proves `PhiVelocity`: `Φ` is almost everywhere the velocity of `h` when
`h = 4π²|ξ|² heatX τ ψ`. `NavierStokes.Unforced.FreqTr.Realization` passes `PhiBounds` to
`Breakdown.Freq.bilinExistsBound` and `PhiVelocity` to `Breakdown.Freq.mildOfWeak`.

## Motivation

The bilinear term is defined by testing the trilinear form against the field
`Φ = phiX τ ψ`, the field with Fourier transform `2π|ξ| exp(-4π² τ |ξ|²) ψ(ξ)`. Its existence and
its bound `τ^(-3/4)` need the size of `Φ` in `L²` and in `L⁶`. The module proves these bounds
and identifies `Φ` as a velocity. It serves the realization of the equations on the Fourier
side (step 1 of the chain; question `unforced`). Every headline chain reaches it.

## The idea

In physical space `Φ = -Δ e^{τΔ} ψ`. The multiplier `2π|ξ| exp(-4π² τ |ξ|²)` is at most
`τ^(-1/2)`, because `y e^{-y} ≤ 1`; this gives `‖Φ‖_{L²} ≤ C τ^(-1/2) ‖ψ‖`. For `L⁶` the symbol
`h = 4π²|ξ|² exp(-4π² τ |ξ|²) ψ` lies in `X` with `‖h‖ ≤ τ⁻¹ ‖ψ‖`, and `h` is `2π|ξ|` times
the symbol of `Φ`. The statement `VelocityInvertsHalfSsp` then says that `Φ` is the velocity
of `h` almost everywhere. The velocity map is bounded from `X` to `L⁶`, so
`‖Φ‖_{L⁶} ≤ C τ⁻¹ ‖ψ‖`. A real, even, bounded and continuous multiplier keeps the subspace
`Sig`; this is used for both symbols.

## Main results

* **all** `Breakdown.Freq.phiBoundsVelocity`: if `FieldOpRealized`, `HeatSemigroup` and
  `VelocityInvertsHalfSsp` hold, then there is `C` such that for all `τ > 0` and `ψ` in `X` the
  field `phiX τ ψ` is in `L⁶`, `‖phiX τ ψ‖_{L²} ≤ C τ^(-1/2) ‖ψ‖` and
  `‖phiX τ ψ‖_{L⁶} ≤ C τ⁻¹ ‖ψ‖` (`PhiBounds`); and if `h` is `-Δ` of `heatX τ ψ`, then
  `phiX τ ψ` is the velocity of `h` almost everywhere (`PhiVelocity`).
* **general lemma** `Breakdown.Freq.Internal.Phi.scalarOp_norm_le`: its norm on `L²` is at most the
  bound of `m`.
* **general lemma** `Breakdown.Freq.Internal.Phi.scalarOp_mem`: if `m` is also even, the operator
  maps `Sig` into `Sig`.
* **general lemma** `Breakdown.Freq.Internal.Phi.phiFactor_le`: `|phiFactor τ ξ| ≤ τ^(-1/2)` for
  `τ > 0`.
* **general lemma** `Breakdown.Freq.Internal.Phi.phiFactor_sq_le`: `phiFactor τ ξ ² ≤ τ⁻¹`.
* **general lemma** `Breakdown.Freq.Internal.Phi.sspHeat_le`:
  `|sspFactor ξ · heatFactor τ ξ| ≤ τ⁻¹` for `τ > 0`.

There are 8 further lemmas on the multipliers.

## Relations

`NavierStokes.Unforced.FreqTr.VelocityInvert` proves `Breakdown.Freq.VelocityInvertsHalfSsp`.
`NavierStokes.Unforced.FreqTr.Realization` closes the theorem as `Breakdown.Freq.phi_holds` and
passes it to `Breakdown.Freq.bilinExistsBound` and `Breakdown.Freq.mildOfWeak`. The lemmas on
scalar multipliers are reused in `NavierStokes.Unforced.FreqTr.BilinCont`,
`NavierStokes.Unforced.FreqTr.MildOfWeak`, `NavierStokes.Unforced.Cert.DenseEnergyCurveBand`,
`NavierStokes.Unforced.Cert.GradInvSpec`, `NavierStokes.Unforced.Frac.RPhi` and
`NavierStokes.Unforced.Torus.HeatDivFreeCont`.

The module uses the shared lemma `Breakdown.Freq.scalar_ae` of
`NavierStokes.Unforced.FreqTr.Statements`.

The module uses the shared lemmas `PDE.Analysis.mul_exp_neg_le_one` of
`PDE.Analysis.Scalar.Powers`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.Phi

theorem fieldOp_realized_or_zero (A : Space → Space) (F : Space → Coef →L[ℝ] Coef) :
    IsRealizedBy (fieldOp A F) A F ∨ fieldOp A F = 0 := by
  unfold fieldOp
  split_ifs with h
  · exact Or.inl h.choose_spec
  · exact Or.inr rfl

/-- If `FieldOpRealized` holds, the operator on `L²` that multiplies by a continuous real function
`m` with `|m ξ| ≤ C` has norm at most `C`. That is, `‖fieldOp id (fun ξ => m ξ •
ContinuousLinearMap.id ℝ Coef) f‖ ≤ C * ‖f‖` for every `f` in `L2C`. -/
theorem scalarOp_norm_le (h1 : FieldOpRealized) {m : Space → ℝ} (hm : Continuous m) {C : ℝ}
    (hC : ∀ ξ, |m ξ| ≤ C) (f : L2C) :
    ‖fieldOp id (fun ξ => m ξ • ContinuousLinearMap.id ℝ Coef) f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [scalar_ae h1 hm hC f] with ξ hξ
  rw [hξ, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)

/-- If `FieldOpRealized` holds, the operator on `L²` that multiplies by a continuous, bounded and
even real function `m` maps `Sig` into `Sig`. That is, `fieldOp id (fun ξ => m ξ •
ContinuousLinearMap.id ℝ Coef) x` is in `Sig` for every `x` in `Sig`, when `|m ξ| ≤ C` and
`m (-ξ) = m ξ` for all `ξ`. -/
theorem scalarOp_mem (h1 : FieldOpRealized) {m : Space → ℝ} (hm : Continuous m) {C : ℝ}
    (hC : ∀ ξ, |m ξ| ≤ C) (hneg : ∀ ξ, m (-ξ) = m ξ) {x : L2C} (hx : x ∈ Sig) :
    fieldOp id (fun ξ => m ξ • ContinuousLinearMap.id ℝ Coef) x ∈ Sig := by
  set y := fieldOp id (fun ξ => m ξ • ContinuousLinearMap.id ℝ Coef) x with hy
  have hyae := scalar_ae h1 hm hC x
  simp only [Sig, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hx ⊢
  obtain ⟨hx1, hx2⟩ := hx
  constructor
  · rcases fieldOp_realized_or_zero (fun ξ => -ξ) (fun _ => conjVec) with hR | hR
    · have hrefl : reflConj = fieldOp (fun ξ => -ξ) (fun _ => conjVec) := rfl
      rw [hrefl] at hx1 ⊢
      have hneg' : Filter.Tendsto (fun ξ : Space => -ξ) (ae volume) (ae volume) :=
        (Measure.measurePreserving_neg volume).quasiMeasurePreserving.tendsto_ae
      have hyneg := hyae.comp_tendsto hneg'
      have hxa := hR x
      rw [hx1] at hxa
      apply Lp.ext
      filter_upwards [hR y, hyneg, hyae, hxa] with ξ e1 e2 e3 e4
      rw [e1, e3]
      simp only [Function.comp] at e2
      rw [e2, hneg, e4, map_smul]
    · have h0 : reflConj = 0 := hR
      rw [h0] at hx1 ⊢
      have hx0 : x = 0 := by simpa using hx1.symm
      rw [hy, hx0, map_zero]
      simp
  · rcases fieldOp_realized_or_zero id longitudinal with hR | hR
    · apply Lp.ext
      have hxa := hR x
      rw [hx2] at hxa
      filter_upwards [hR y, hyae, hxa, Lp.coeFn_zero Coef 2 (volume : Measure Space)] with ξ e1 e2 e3 e4
      rw [e1, e4]
      simp only [id] at e3 ⊢
      rw [e2, map_smul]
      rw [← e3]
      simp
    · rw [hR]
      simp

theorem sspHeat_eq {τ : ℝ} (hτ : 0 < τ) (ξ : Space) :
    sspFactor ξ * heatFactor τ ξ =
      τ⁻¹ * ((4 * π ^ 2 * τ * ‖ξ‖ ^ 2) * Real.exp (-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2))) := by
  unfold sspFactor heatFactor
  rw [max_eq_left hτ.le]
  field_simp

theorem sspHeat_nonneg (τ : ℝ) (ξ : Space) : 0 ≤ sspFactor ξ * heatFactor τ ξ := by
  unfold sspFactor heatFactor
  positivity

/-- `|sspFactor ξ · heatFactor τ ξ| ≤ τ⁻¹` for `τ > 0`. -/
theorem sspHeat_le {τ : ℝ} (hτ : 0 < τ) (ξ : Space) : |sspFactor ξ * heatFactor τ ξ| ≤ τ⁻¹ := by
  rw [abs_of_nonneg (sspHeat_nonneg τ ξ), sspHeat_eq hτ]
  have : (4 * π ^ 2 * τ * ‖ξ‖ ^ 2) * Real.exp (-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2)) ≤ 1 :=
    mul_exp_neg_le_one _
  calc τ⁻¹ * ((4 * π ^ 2 * τ * ‖ξ‖ ^ 2) * Real.exp (-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2))) ≤ τ⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hτ.le)
    _ = τ⁻¹ := mul_one _

/-- `phiFactor τ ξ ^ 2 ≤ τ⁻¹` for `τ > 0`. -/
theorem phiFactor_sq_le {τ : ℝ} (hτ : 0 < τ) (ξ : Space) : phiFactor τ ξ ^ 2 ≤ τ⁻¹ := by
  have e : phiFactor τ ξ ^ 2 =
      (sspFactor ξ * heatFactor τ ξ) * Real.exp (-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2)) := by
    unfold phiFactor sspFactor heatFactor
    rw [max_eq_left hτ.le]
    ring
  have hle : Real.exp (-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ 4 * π ^ 2 * τ * ‖ξ‖ ^ 2 := by positivity
      linarith)
  rw [e]
  calc (sspFactor ξ * heatFactor τ ξ) * Real.exp (-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2))
      ≤ (sspFactor ξ * heatFactor τ ξ) * 1 := mul_le_mul_of_nonneg_left hle (sspHeat_nonneg τ ξ)
    _ ≤ τ⁻¹ := by rw [mul_one]; exact le_of_abs_le (sspHeat_le hτ ξ)

/-- `|phiFactor τ ξ| ≤ τ^(-1/2)` for `τ > 0`. -/
theorem phiFactor_le {τ : ℝ} (hτ : 0 < τ) (ξ : Space) : |phiFactor τ ξ| ≤ τ ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, abs_of_nonneg (phiFactor_nonneg _ ξ),
    ← Real.sqrt_sq (phiFactor_nonneg (τ := τ) ξ)]
  exact Real.sqrt_le_sqrt (phiFactor_sq_le hτ ξ)

theorem continuous_sspHeat (τ : ℝ) : Continuous (fun ξ => sspFactor ξ * heatFactor τ ξ) := by
  unfold sspFactor heatFactor
  fun_prop

end Internal.Phi

open Internal.Phi in
/-- If `FieldOpRealized`, `HeatSemigroup` and `VelocityInvertsHalfSsp` hold, then `PhiBounds` and
`PhiVelocity` hold. `PhiBounds` says that there is `C` such that for all `τ > 0` and `ψ` in `X` the
field `phiX τ ψ` is in `L⁶`, with `L²` norm at most `C * τ ^ (-1/2) * ‖ψ‖` and `L⁶` norm at most
`C * τ ^ (-1) * ‖ψ‖`. `PhiVelocity` says that for `τ > 0`, if `h` is `-Δ` of `heatX τ ψ`
(`IsSspOf (heatX τ ψ) h`), then `phiX τ ψ` is the velocity of `h` almost everywhere. -/
theorem phiBoundsVelocity (h1 : FieldOpRealized) (h2 : HeatSemigroup) (h3 : VelocityInvertsHalfSsp) :
    PhiBounds ∧ PhiVelocity := by
  have hheat : ∀ τ (ψ : X), ((heatX τ ψ : X) : L2C) =ᵐ[volume]
      fun ξ => heatFactor τ ξ • (ψ : L2C) ξ := by
    intro τ ψ
    rw [h2.2.2.2.2.2 τ ψ]
    exact scalar_ae h1 (continuous_heatFactor τ) (heatFactor_le τ) (ψ : L2C)
  have hvel : PhiVelocity := by
    intro τ hτ ψ h hssp
    have hgmem := scalarOp_mem h1 (continuous_phiFactor τ) (phiFactor_le hτ)
      (fun ξ => by simp [phiFactor]) ψ.2
    have hg : IsHalfSspOf ⟨_, hgmem⟩ h := by
      unfold IsHalfSspOf
      filter_upwards [hssp, hheat τ ψ,
        scalar_ae h1 (continuous_phiFactor τ) (phiFactor_le hτ) (ψ : L2C)] with ξ e1 e2 e3
      rw [e1, e2, e3, smul_smul, smul_smul]
      congr 1
      unfold sspFactor heatFactor phiFactor
      rw [max_eq_left hτ.le]
      ring
    exact (h3 _ h hg).symm
  refine ⟨⟨‖toPhys‖ + ‖velocity‖ + 1, fun τ hτ ψ => ?_⟩, hvel⟩
  have hmem := scalarOp_mem h1 (continuous_sspHeat τ) (sspHeat_le hτ)
    (fun ξ => by simp [sspFactor, heatFactor]) ψ.2
  have hssp : IsSspOf (heatX τ ψ) ⟨_, hmem⟩ := by
    unfold IsSspOf
    filter_upwards [hheat τ ψ,
      scalar_ae h1 (continuous_sspHeat τ) (sspHeat_le hτ) (ψ : L2C)] with ξ e1 e2
    rw [e2, e1, smul_smul]
  have hae := hvel τ hτ ψ _ hssp
  have hXn := scalarOp_norm_le h1 (continuous_sspHeat τ) (sspHeat_le hτ) (ψ : L2C)
  have hPn := scalarOp_norm_le h1 (continuous_phiFactor τ) (phiFactor_le hτ) (ψ : L2C)
  have hψ : 0 ≤ ‖ψ‖ := norm_nonneg _
  have hk : 0 ≤ τ ^ (-(1 / 2 : ℝ)) := by positivity
  have hT : 0 ≤ ‖toPhys‖ := norm_nonneg _
  have hV : 0 ≤ ‖velocity‖ := norm_nonneg _
  refine ⟨(Lp.memLp _).ae_eq hae.symm, ?_, ?_⟩
  · rw [← Lp.norm_def]
    have e : phiX τ ψ = toPhys (fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef)
      (ψ : L2C)) := rfl
    rw [e]
    calc ‖toPhys (fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) (ψ : L2C))‖
        ≤ ‖toPhys‖ * ‖fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef)
          (ψ : L2C)‖ := toPhys.le_opNorm _
      _ ≤ ‖toPhys‖ * (τ ^ (-(1 / 2 : ℝ)) * ‖ψ‖) := mul_le_mul_of_nonneg_left hPn hT
      _ ≤ (‖toPhys‖ + ‖velocity‖ + 1) * τ ^ (-(1 / 2 : ℝ)) * ‖ψ‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hk hψ)
  · rw [eLpNorm_congr_ae hae, ← Lp.norm_def, Real.rpow_neg_one]
    have hi : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
    calc ‖velocity ⟨_, hmem⟩‖ ≤ ‖velocity‖ * ‖(⟨_, hmem⟩ : X)‖ := velocity.le_opNorm _
      _ ≤ ‖velocity‖ * (τ⁻¹ * ‖ψ‖) := mul_le_mul_of_nonneg_left hXn hV
      _ ≤ (‖toPhys‖ + ‖velocity‖ + 1) * τ⁻¹ * ‖ψ‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hi hψ)

end Breakdown.Freq
