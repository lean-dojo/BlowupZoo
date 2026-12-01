/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TailStatements
public import NavierStokes.Unforced.Cert.CoerciveGain
public import NavierStokes.Unforced.Cert.CoerciveModeDerivative
public import NavierStokes.Unforced.Cert.CoerciveModeRotation
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof
public import NavierStokes.Unforced.Cert.CoerciveRotation
import PDE.Analysis.Complex.NormSq

/-!
# The azimuthal gain of a mode at almost every point: `(|n| - 1) |v| ≤ r |∇v|` and analogues

At distance `r` from the axis, a mode of azimuthal frequency `n` is at most `r/(|n| - 1)` times its
gradient: `(|n| - 1)₊ |v_ι| ≤ r |G_ι|`, and similarly for the gradient and for the curl.
`Breakdown.CertCell.TailBand.angularModePointwise` proves these relations (`AngularRelations`) at
almost every time and point, for every perturbation of period `P > 0` and every harmonic `ι`.
`NavierStokes.Unforced.CertCell.TailAngularPlane` transfers them to the half plane.

## Motivation

Modes that a cell does not resolve, and all modes outside the mesh, are handled by tests on
the coefficients of the quadratic form of one mode. The tests gain from the azimuthal
frequency `n`: at distance `r` from the axis a mode is at most `r/(|n| - 1)` times its
gradient. This module proves these relations for almost every time and point. It serves the
tail part of the cell layer (question `unforced`).

## The idea

Let `v_ι`, `G_ι`, `H_ι` be the modes of a perturbation, of its gradient and of its second
derivative for a harmonic `ι = (a, n)`. A rotation by `ψ` about the axis multiplies a mode by
`e^{inψ}` and rotates its components. Differentiating in `ψ` gives, for the azimuthal field
`τ(y) = (-y₁, y₀, 0)`, the identity `G_ι τ = i n v_ι + B v_ι`, where `B` is the generator of
the rotation of the components; its norm is at most `1` on vectors and at most `2` on
matrices. Since `|τ(y)| = r`, this gives `(|n| - 1)₊ |v_ι| ≤ r |G_ι|` and
`(|n| - 2)₊ |G_ι| ≤ r |H_ι|`. The curl of the identity for `G_ι` gives
`(|n| - 1)₊ |curl G_ι| ≤ r |∇ curl|`, with `∇ curl = curlGradOfSecondDeriv H_ι`. Together
with `|curl G_ι|² ≤ 2 |G_ι|²` these are the relations `AngularRelations |n| r` between the
five norms `|H_ι|`, `|∇ curl|`, `|G_ι|`, `|curl G_ι|` and `|v_ι|`. The identities hold on
almost every time slice, where the modes have weak derivatives; a measurability argument
passes to almost every point of space-time.

## Main results

* **definition** `Breakdown.CertCell.TailBand.AngularModePointwise`: the proposition that for
  every perturbation `(v, G, H, g)` with period `P > 0` and every harmonic `ι`, for almost
  every `(σ, y)`, `AngularRelations |ι.2| (cylRadius y)` holds for the norms of
  `modeSecondDeriv ι H σ y`, of its curl gradient, of `modeGrad ι G σ y`, of its curl and of
  `modeVel ι v σ y`.
* **all** `Breakdown.CertCell.TailBand.angularModePointwise_of`: `AngularModePointwise` from
  `Coercive.ModeDerivativeHolds` and `Coercive.ModeRotationHolds`.
* **all** `Breakdown.CertCell.TailBand.angularModePointwise`: `AngularModePointwise`, with the
  two hypotheses supplied by their proofs.

The 12 other declarations are private: norms of arrays, the lower bound that follows from the
identity, `|curl g|² ≤ 2 |g|²`, and the curl of the identity.

## Relations

`Breakdown.CertCell.TailBand.AngularRelations` is defined in
`NavierStokes.Unforced.CertCell.TailStatements`. It says that the five numbers are
nonnegative and that `xo² ≤ 2 x1²`, `(k - 1)₊ x0 ≤ r x1`, `(k - 2)₊ x1 ≤ r x2` and
`(k - 1)₊ xo ≤ r xc`. The proof uses `Breakdown.Coercive.GainInternal.angular_identity` and
the bounds of the generators from `NavierStokes.Unforced.Cert.CoerciveGain`, the module behind
the headline theorem on the azimuthal gain
(`Breakdown.Coercive.modeAzimuthalGainHolds_proof_of`), and
`Breakdown.Coercive.modeDerivativeHolds_of`, `Breakdown.Coercive.modeRotationHolds_of`.
Compared with that theorem, the statement here has no restriction `|n| ≥ 2` and adds the
relation for the curl. `NavierStokes.Unforced.CertCell.TailAngularPlane` transfers the
relations to the half plane (`Breakdown.CertCell.TailBand.angularModeBounds`).

## What stays open

Nothing: the relations are proved for every perturbation as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace CertCell

namespace TailBand

/-- The proposition that the modes of a perturbation satisfy the angular relations at almost every
point. For every perturbation `(v, G, H, g)` with period `P > 0` and every harmonic `ι`, for almost
every `(σ, y)`, `AngularRelations |ι.2| (cylRadius y)` holds for five norms. They are the norms of
`modeSecondDeriv ι H σ y`, of its curl gradient, of `modeGrad ι G σ y`, of its curl and of
`modeVel ι v σ y`. -/
def AngularModePointwise : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g → 0 < P → ∀ ι : ℤ × ℤ,
    ∀ᵐ z : ℝ × Space, AngularRelations |(ι.2 : ℝ)| (cylRadius z.2)
      (Real.sqrt (cnormSq (modeSecondDeriv ι H z.1 z.2))) (Real.sqrt (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι H z.1 z.2))))
      (Real.sqrt (cnormSq (modeGrad ι G z.1 z.2))) (Real.sqrt (cnormSq (curlOfGrad (modeGrad ι G z.1 z.2))))
      (Real.sqrt (cnormSq (modeVel ι v z.1 z.2)))

namespace Internal

open Coercive Coercive.GainInternal

private theorem sqrt_cnormSq_eq {β : Type*} [Fintype β] (x : β → ℂ) :
    Real.sqrt (cnormSq x) = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ β)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

private theorem lower_of_identity {β : Type*} [Fintype β] (w u Bw : β → ℂ) (k c : ℝ) (hc : 0 ≤ c)
    (hB : cnormSq Bw ≤ c ^ 2 * cnormSq w) (hid : ∀ b, u b = (k : ℂ) * Complex.I * w b + Bw b) :
    (|k| - c) * Real.sqrt (cnormSq w) ≤ Real.sqrt (cnormSq u) := by
  have hBn : ‖(WithLp.toLp 2 Bw : EuclideanSpace ℂ β)‖ ≤ c * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ β)‖ := by
    have h := Real.sqrt_le_sqrt hB
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, sqrt_cnormSq_eq, sqrt_cnormSq_eq] at h
    exact h
  have hu : (WithLp.toLp 2 u : EuclideanSpace ℂ β)
      = ((k : ℂ) * Complex.I) • (WithLp.toLp 2 w : EuclideanSpace ℂ β) + WithLp.toLp 2 Bw := by
    rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
    congr 1
    funext b
    simp [hid b]
  have h1 := norm_sub_norm_le (((k : ℂ) * Complex.I) • (WithLp.toLp 2 w : EuclideanSpace ℂ β))
    (-(WithLp.toLp 2 Bw : EuclideanSpace ℂ β))
  rw [sub_neg_eq_add, norm_neg, norm_smul, ← hu] at h1
  have hk : ‖(k : ℂ) * Complex.I‖ = |k| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hk] at h1
  rw [sqrt_cnormSq_eq, sqrt_cnormSq_eq]
  linarith

private theorem contract_le {β : Type*} [Fintype β] (g : β → Fin 3 → ℂ) (y : Space) :
    Real.sqrt (cnormSq (fun b => ∑ j, g b j * (azimuthalField y j : ℂ)))
      ≤ cylRadius y * Real.sqrt (∑ b, ∑ j, ‖g b j‖ ^ 2) := by
  have hrow : ∀ b, ‖∑ j, g b j * (azimuthalField y j : ℂ)‖ ^ 2 ≤ (∑ j, ‖g b j‖ ^ 2) * cylRadius y ^ 2 := by
    intro b
    have h1 : ‖∑ j, g b j * (azimuthalField y j : ℂ)‖ ≤ ∑ j, ‖g b j‖ * |azimuthalField y j| := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖g b j‖) (fun j => |azimuthalField y j|)
    simp only [sq_abs] at h2
    rw [azimuthalField_sq y] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hle : cnormSq (fun b => ∑ j, g b j * (azimuthalField y j : ℂ))
      ≤ cylRadius y ^ 2 * ∑ b, ∑ j, ‖g b j‖ ^ 2 := by
    rw [cnormSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => (hrow b).trans (le_of_eq (mul_comm _ _))
  have hr : 0 ≤ cylRadius y := Real.sqrt_nonneg _
  calc Real.sqrt (cnormSq (fun b => ∑ j, g b j * (azimuthalField y j : ℂ)))
      ≤ Real.sqrt (cylRadius y ^ 2 * ∑ b, ∑ j, ‖g b j‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = cylRadius y * Real.sqrt (∑ b, ∑ j, ‖g b j‖ ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]

private theorem gain_max {β : Type*} [Fintype β] (w : β → ℂ) (g : β → Fin 3 → ℂ) (Bw : β → ℂ)
    (y : Space) (k c : ℝ) (hc : 0 ≤ c) (hB : cnormSq Bw ≤ c ^ 2 * cnormSq w)
    (hid : ∀ b, ∑ j, g b j * (azimuthalField y j : ℂ) = (k : ℂ) * Complex.I * w b + Bw b) :
    max (|k| - c) 0 * Real.sqrt (cnormSq w) ≤ cylRadius y * Real.sqrt (∑ b, ∑ j, ‖g b j‖ ^ 2) := by
  rcases le_total (|k| - c) 0 with h | h
  · rw [max_eq_right h, zero_mul]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rw [max_eq_left h]
    exact (lower_of_identity w (fun b => ∑ j, g b j * (azimuthalField y j : ℂ)) Bw k c hc hB hid).trans
      (contract_le g y)

private theorem curlOfGrad_zero (g : Fin 3 × Fin 3 → ℂ) : curlOfGrad g 0 = g (2, 1) - g (1, 2) := by
  simp [curlOfGrad, alternatingSymbol, Fin.sum_univ_three]
  ring

private theorem curlOfGrad_one (g : Fin 3 × Fin 3 → ℂ) : curlOfGrad g 1 = g (0, 2) - g (2, 0) := by
  simp [curlOfGrad, alternatingSymbol, Fin.sum_univ_three]
  ring

private theorem curlOfGrad_two (g : Fin 3 × Fin 3 → ℂ) : curlOfGrad g 2 = g (1, 0) - g (0, 1) := by
  simp [curlOfGrad, alternatingSymbol, Fin.sum_univ_three]
  ring

private theorem cnormSq_curlOfGrad_le (g : Fin 3 × Fin 3 → ℂ) :
    cnormSq (curlOfGrad g) ≤ 2 * cnormSq g := by
  have e : cnormSq (curlOfGrad g) = ‖g (2, 1) - g (1, 2)‖ ^ 2 + ‖g (0, 2) - g (2, 0)‖ ^ 2
      + ‖g (1, 0) - g (0, 1)‖ ^ 2 := by
    rw [cnormSq, Fin.sum_univ_three, curlOfGrad_zero, curlOfGrad_one, curlOfGrad_two]
  have f : cnormSq g = ∑ i : Fin 3, ∑ j : Fin 3, ‖g (i, j)‖ ^ 2 := by
    rw [cnormSq, Fintype.sum_prod_type]
  rw [e, f]
  simp only [Fin.sum_univ_three]
  have hn : ∀ i j, 0 ≤ ‖g (i, j)‖ ^ 2 := fun _ _ => sq_nonneg _
  nlinarith [norm_sub_sq_le_two_mul (g (2, 1)) (g (1, 2)), norm_sub_sq_le_two_mul (g (0, 2)) (g (2, 0)),
    norm_sub_sq_le_two_mul (g (1, 0)) (g (0, 1)), hn 0 0, hn 1 1, hn 2 2]

private def pairGen (b c : Fin 3 × Fin 3) : ℂ :=
  ((azimuthalField (unitVector c.1) b.1 : ℝ) : ℂ) * (if b.2 = c.2 then 1 else 0)
    + (if b.1 = c.1 then 1 else 0) * ((-azimuthalField (unitVector b.2) c.2 : ℝ) : ℂ)

private def vecGen (b c : Fin 3) : ℂ := ((azimuthalField (unitVector c) b : ℝ) : ℂ)

private theorem curl_identity (M : Fin 3 × Fin 3 → ℂ) (h : Fin 3 × Fin 3 × Fin 3 → ℂ) (a : Fin 3 → ℂ)
    (k : ℂ) (hid : ∀ b : Fin 3 × Fin 3, ∑ j, h (b.1, j, b.2) * a j = k * M b + ∑ c, pairGen b c * M c) (i : Fin 3) :
    ∑ l, curlGradOfSecondDeriv h (i, l) * a l = k * curlOfGrad M i + ∑ c, vecGen i c * curlOfGrad M c := by
  have h21 := hid (2, 1)
  have h12 := hid (1, 2)
  have h02 := hid (0, 2)
  have h20 := hid (2, 0)
  have h10 := hid (1, 0)
  have h01 := hid (0, 1)
  simp only [pairGen, Fintype.sum_prod_type, Fin.sum_univ_three] at h21 h12 h02 h20 h10 h01
  simp [azimuthalField, unitVector] at h21 h12 h02 h20 h10 h01
  simp only [Fin.sum_univ_three, vecGen, curlOfGrad_zero, curlOfGrad_one, curlOfGrad_two]
  simp [curlGradOfSecondDeriv, alternatingSymbol, azimuthalField, unitVector, Fin.sum_univ_three]
  fin_cases i
  · simp [curlOfGrad_zero]
    linear_combination h21 - h12
  · simp [curlOfGrad_one]
    linear_combination h02 - h20
  · simp [curlOfGrad_two]
    linear_combination h10 - h01

end Internal

open Coercive Coercive.GainInternal Internal in
/-- The angular relations between a mode `v_ι`, its gradient `G_ι` and its second derivative `H_ι`
hold at almost every time and point. The hypotheses are `Breakdown.Coercive.ModeDerivativeHolds` and
`Breakdown.Coercive.ModeRotationHolds`. On almost every time slice the proof gets
`G_ι τ = i n v_ι + B v_ι`, with `n` the azimuthal frequency, `τ(y) = (-y₁, y₀, 0)` and `B` the
generator of the rotation of the components, and the same identity for `G_ι` and `H_ι`, from
`Breakdown.Coercive.GainInternal.angular_identity`, takes the curl with `curl_identity` and turns
each identity into a bound with `gain_max`; a measurability argument then passes to almost every
point of space-time. -/
theorem angularModePointwise_of (hD : Coercive.ModeDerivativeHolds) (hR : Coercive.ModeRotationHolds) :
    AngularModePointwise := by
  intro Γ P v G H g hv _ ι
  have hRot := axialRotationHolds_proof
  -- By `hD` the modes have weak gradients for almost every `σ` (`hD1`, `hD2`). By `hR` they
  -- transform under the rotations by `s n`, which tend to zero.
  obtain ⟨hD1, hD2, -⟩ := hD Γ P v G H g hv ι
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hsdef
  have hs0 : ∀ n, s n ≠ 0 := fun n => by positivity
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hR1 := Measure.ae_ae_of_ae_prod (ae_all_iff.2 (fun n => (hR Γ P v G H g hv ι (s n)).1))
  have hR2 := Measure.ae_ae_of_ae_prod (ae_all_iff.2 (fun n => (hR Γ P v G H g hv ι (s n)).2))
  -- For almost every `σ` and almost every `y`, the three inequalities with the factor `cylRadius y`
  -- hold (`hslice`).
  have hslice : ∀ᵐ σ, ∀ᵐ y,
      max (|(ι.2 : ℝ)| - 1) 0 * Real.sqrt (cnormSq (modeVel ι v σ y))
          ≤ cylRadius y * Real.sqrt (cnormSq (modeGrad ι G σ y)) ∧
        max (|(ι.2 : ℝ)| - 2) 0 * Real.sqrt (cnormSq (modeGrad ι G σ y))
          ≤ cylRadius y * Real.sqrt (cnormSq (modeSecondDeriv ι H σ y)) ∧
        max (|(ι.2 : ℝ)| - 1) 0 * Real.sqrt (cnormSq (curlOfGrad (modeGrad ι G σ y)))
          ≤ cylRadius y * Real.sqrt (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι H σ y))) := by
    filter_upwards [hD1, hD2, hR1, hR2] with σ h1 h2 h3 h4
    obtain ⟨hw1, hg1, hweak1⟩ := weak_components (fun y => modeVel ι v σ y)
      (fun y => modeGrad ι G σ y) h1.1 h1.2
    have hc2 := fun l => weak_components (fun y i => modeGrad ι G σ y (i, l))
      (fun y ij => modeSecondDeriv ι H σ y (ij.1, ij.2, l)) (h2 l).1 (h2 l).2
    -- For almost every `y`, the gradient mode applied to `azimuthalField y` is `ι.2 * Complex.I`
    -- times the velocity mode plus a rotation term (`hid1`).
    have hid1 := angular_identity hRot (fun y => modeVel ι v σ y) (fun y b j => modeGrad ι G σ y (b, j))
      (ι.2 : ℝ) (fun ψ b c => ((axialRot ψ (unitVector c) b : ℝ) : ℂ))
      (fun b c => ((azimuthalField (unitVector c) b : ℝ) : ℂ)) hw1 (fun b j => hg1 b j)
      (fun φ hφ b j => hweak1 φ hφ b j)
      (fun b c => by simp only [unit_apply hRot]; split_ifs <;> simp)
      (fun b c => (hasDerivAt_axialRot (unitVector c) b).ofReal_comp) s hs0 hs
      (fun n => by
        filter_upwards [h3] with y hy b
        have := congrFun (hy n) b
        simpa [rotC] using this)
    -- The same identity one order up, for the gradient mode and the second derivative mode, with
    -- the generator `pairGen` (`hid2`).
    have hid2 := angular_identity hRot (β := Fin 3 × Fin 3) (fun y => modeGrad ι G σ y)
      (fun y b j => modeSecondDeriv ι H σ y (b.1, j, b.2)) (ι.2 : ℝ)
      (fun ψ b c => ((axialRot ψ (unitVector c.1) b.1 : ℝ) : ℂ) * ((axialRot (-ψ) (unitVector b.2) c.2 : ℝ) : ℂ))
      pairGen
      (fun b => (hc2 b.2).1 b.1) (fun b j => (hc2 b.2).2.1 b.1 j)
      (fun φ hφ b j => (hc2 b.2).2.2 φ hφ b.1 j)
      (fun b c => by
        have e2 : axialRot (-0) (unitVector b.2) c.2 = if b.2 = c.2 then 1 else 0 := by
          rw [neg_zero, unit_apply hRot]; exact if_congr eq_comm rfl rfl
        rw [unit_apply hRot, e2]
        obtain ⟨b1, b2⟩ := b
        obtain ⟨c1, c2⟩ := c
        by_cases h1 : b1 = c1 <;> by_cases h2 : b2 = c2 <;> simp [h1, h2, Prod.ext_iff])
      (fun b c => by
        have d1 := (hasDerivAt_axialRot (unitVector c.1) b.1).ofReal_comp
        have d2 := (hasDerivAt_axialRot_neg (unitVector b.2) c.2).ofReal_comp
        have e1 : ((axialRot 0 (unitVector c.1) b.1 : ℝ) : ℂ) = if b.1 = c.1 then 1 else 0 := by
          rw [unit_apply hRot]; split_ifs <;> simp
        have e2 : ((axialRot (-0) (unitVector b.2) c.2 : ℝ) : ℂ) = if b.2 = c.2 then 1 else 0 := by
          rw [neg_zero, unit_apply hRot, if_congr eq_comm rfl rfl]; split_ifs <;> simp
        have := d1.mul d2
        rw [e1, e2] at this
        unfold pairGen
        exact this)
      s hs0 hs
      (fun n => by
        filter_upwards [h4] with y hy b
        have := congrFun (hy n) b
        rw [this]
        simp only [rotCMat, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        ring)
    -- Where both identities hold, `gain_max` gives the three inequalities. The third one uses the
    -- curl of `hid2` (`curl_identity`).
    filter_upwards [hid1, hid2] with y hy1 hy2
    have eG : ∑ b : Fin 3, ∑ j : Fin 3, ‖modeGrad ι G σ y (b, j)‖ ^ 2 = cnormSq (modeGrad ι G σ y) := by
      rw [cnormSq, Fintype.sum_prod_type]
    have eH : ∑ b : Fin 3 × Fin 3, ∑ j : Fin 3, ‖modeSecondDeriv ι H σ y (b.1, j, b.2)‖ ^ 2
        = cnormSq (modeSecondDeriv ι H σ y) := by
      simp only [cnormSq, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have eC : ∑ b : Fin 3, ∑ j : Fin 3, ‖curlGradOfSecondDeriv (modeSecondDeriv ι H σ y) (b, j)‖ ^ 2
        = cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι H σ y)) := by
      rw [cnormSq, Fintype.sum_prod_type]
    refine ⟨?_, ?_, ?_⟩
    · have := gain_max (modeVel ι v σ y) (fun b j => modeGrad ι G σ y (b, j))
        (fun b => ∑ c, ((azimuthalField (unitVector c) b : ℝ) : ℂ) * modeVel ι v σ y c) y (ι.2 : ℝ) 1
        zero_le_one (vel_bound _) hy1
      rwa [eG] at this
    · have := gain_max (β := Fin 3 × Fin 3) (modeGrad ι G σ y) (fun b j => modeSecondDeriv ι H σ y (b.1, j, b.2))
        (fun b => ∑ c, pairGen b c * modeGrad ι G σ y c) y (ι.2 : ℝ) 2 zero_le_two (grad_bound _) hy2
      rwa [eH] at this
    · have hc := curl_identity (modeGrad ι G σ y) (modeSecondDeriv ι H σ y) (fun j => (azimuthalField y j : ℂ))
        (((ι.2 : ℝ) : ℂ) * Complex.I) hy2
      have := gain_max (curlOfGrad (modeGrad ι G σ y)) (fun b j => curlGradOfSecondDeriv (modeSecondDeriv ι H σ y) (b, j))
        (fun b => ∑ c, vecGen b c * curlOfGrad (modeGrad ι G σ y) c) y (ι.2 : ℝ) 1 zero_le_one
        (vel_bound _) hc
      rwa [eC] at this
  have hcn : ∀ {β : Type} [Fintype β], Continuous (fun x : β → ℂ => Real.sqrt (cnormSq x)) := by
    intro β _
    unfold cnormSq
    fun_prop
  have hcurl : Continuous (fun x : Fin 3 × Fin 3 → ℂ => Real.sqrt (cnormSq (curlOfGrad x))) := by
    unfold cnormSq curlOfGrad
    fun_prop
  have hcgh : Continuous (fun x : Fin 3 × Fin 3 × Fin 3 → ℂ => Real.sqrt (cnormSq (curlGradOfSecondDeriv x))) := by
    unfold cnormSq curlGradOfSecondDeriv
    fun_prop
  have aG := modeGrad_aesm hRot ι G hv.measurable_gradient
  have aH := modeSecondDeriv_aesm hRot ι H hv.measurable_secondDeriv
  have mV := hcn.comp_aestronglyMeasurable (modeVel_aesm hRot ι v hv.measurable_velocity)
  have mG := hcn.comp_aestronglyMeasurable aG
  have mH := hcn.comp_aestronglyMeasurable aH
  have mC := hcurl.comp_aestronglyMeasurable aG
  have mCH := hcgh.comp_aestronglyMeasurable aH
  have mr : AEStronglyMeasurable (fun z : ℝ × Space => cylRadius z.2) volume := by
    have hc : Continuous (fun z : ℝ × Space => cylRadius z.2) := by
      unfold cylRadius
      fun_prop
    exact hc.aestronglyMeasurable
  -- The three inequalities hold for almost every point `z` of space-time (`hall`), once the set
  -- where they hold is null measurable.
  have hall := ae_of_ae_ae (p := fun z : ℝ × Space =>
      max (|(ι.2 : ℝ)| - 1) 0 * Real.sqrt (cnormSq (modeVel ι v z.1 z.2))
          ≤ cylRadius z.2 * Real.sqrt (cnormSq (modeGrad ι G z.1 z.2)) ∧
        max (|(ι.2 : ℝ)| - 2) 0 * Real.sqrt (cnormSq (modeGrad ι G z.1 z.2))
          ≤ cylRadius z.2 * Real.sqrt (cnormSq (modeSecondDeriv ι H z.1 z.2)) ∧
        max (|(ι.2 : ℝ)| - 1) 0 * Real.sqrt (cnormSq (curlOfGrad (modeGrad ι G z.1 z.2)))
          ≤ cylRadius z.2 * Real.sqrt (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι H z.1 z.2)))) ?_ hslice
  -- At such a point the relations of the statement hold: nonnegative norms, the curl bound
  -- `cnormSq_curlOfGrad_le`, and the inequalities `a1`, `a2`, `a3`.
  · filter_upwards [hall] with z hz
    obtain ⟨a1, a2, a3⟩ := hz
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
      Real.sqrt_nonneg _, ?_, a1, a2, a3⟩
    rw [Real.sq_sqrt (by unfold cnormSq; positivity), Real.sq_sqrt (by unfold cnormSq; positivity)]
    exact cnormSq_curlOfGrad_le _
  -- The set where the inequalities hold is null measurable, because both sides of each are
  -- measurable (`mV` to `mCH`, `mr`).
  · rw [Set.ofPred_and, Set.ofPred_and]
    refine NullMeasurableSet.inter ?_ (NullMeasurableSet.inter ?_ ?_)
    · exact AEStronglyMeasurable.nullMeasurableSet_le (aestronglyMeasurable_const.mul mV) (mr.mul mG)
    · exact AEStronglyMeasurable.nullMeasurableSet_le (aestronglyMeasurable_const.mul mG) (mr.mul mH)
    · exact AEStronglyMeasurable.nullMeasurableSet_le (aestronglyMeasurable_const.mul mC) (mr.mul mCH)

/-- The angular relations of a mode hold at almost every time and point, for every perturbation and
harmonic. The proof is `angularModePointwise_of` applied to
`Breakdown.Coercive.modeDerivativeHolds_of` and `Breakdown.Coercive.modeRotationHolds_of`, which
take `Breakdown.Coercive.axialRotationHolds_proof` and
`Breakdown.Coercive.perturbationLocalIntegrabilityHolds_proof`. -/
theorem angularModePointwise : AngularModePointwise :=
  angularModePointwise_of
    (Coercive.modeDerivativeHolds_of Coercive.axialRotationHolds_proof
      Coercive.perturbationLocalIntegrabilityHolds_proof)
    (Coercive.modeRotationHolds_of Coercive.axialRotationHolds_proof
      Coercive.perturbationLocalIntegrabilityHolds_proof)

end TailBand

end CertCell

end Breakdown
