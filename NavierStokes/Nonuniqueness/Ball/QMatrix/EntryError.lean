/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.WeightError
public import NavierStokes.Nonuniqueness.Ball.QMatrix.RemainderBounds
public import NavierStokes.Nonuniqueness.Ball.Quadrature
public import NavierStokes.Nonuniqueness.Ball.RadialRule

/-!
# Ingredients of the entry bounds

* `sum_frame_eq_sum_fp`: the frame coefficients of a mode vanish off the frame indices of its
  family, so the pairings over the nine frame index pairs reduce to the frame slot pairs.
* `compensationRadialFunction_published`: the radial integrand of the published compensation
  through the grid numerators, `r² ∑ᵢⱼ Rᵢ R'ⱼ pairFactor i j r`.
* `abs_prod_sub_le`: the error of a product of three approximate factors.
* `abs_iteratedDeriv_compensationRadialFunction_le`: the derivatives of order `64` and `1` of
  the radial integrand on `[0, 32]`, from the rates of the radial modes, the coefficient budgets
  and angular integrals below `513`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile Finset Real
open PDE.Analysis

/-! ### Frame support -/

/-- The frame coefficients `u` of a mode of family `k` vanish off the frame indices of `k`. -/
def FrameSupported : ModeKind → (Fin 3 → ℝ) → Prop
  | .meridional, u => u 2 = 0
  | .azimuthal, u => u 0 = 0 ∧ u 1 = 0

/-- A radial basis mode has only the frame components of its kind: meridional modes vanish in
component two, and azimuthal modes vanish in components zero and one. -/
theorem frameSupported_basisFrameRadial (R : ℝ) (k : ModeKind) (l : ℕ) (α r : ℝ) :
    FrameSupported k (basisFrameRadial R k l α r) := by
  cases k
  · simp only [FrameSupported, basisFrameRadial]
    split_ifs <;> simp
  · simp [FrameSupported, basisFrameRadial]

/-- The radial derivative-amplitude bounds vanish in the same unused frame components as the
underlying mode family. -/
theorem frameSupported_basisRadialAmplitude (k : ModeKind) (l : ℕ) (α : ℝ) :
    FrameSupported k (basisRadialAmplitude k l α) := by
  cases k
  · simp only [FrameSupported, basisRadialAmplitude]
    split_ifs <;> simp
  · simp [FrameSupported, basisRadialAmplitude]

/-- Pairings over the nine frame index pairs reduce to the frame slot pairs. -/
theorem sum_frame_eq_sum_fp {kA kB : ModeKind} {u v : Fin 3 → ℝ} (hu : FrameSupported kA u)
    (hv : FrameSupported kB v) (F : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, u i * v j * F i j = ∑ j ∈ range (fpCount kA kB),
      u (fpI kA kB j) * v (fpJ kA kB j) * F (fpI kA kB j) (fpJ kA kB j) := by
  cases kA <;> cases kB <;> simp only [FrameSupported] at hu hv
  · simp [Fin.sum_univ_three, fpCount, fpI, fpJ, sum_range_succ, hu, hv]
    ring
  · simp [Fin.sum_univ_three, fpCount, fpI, fpJ, sum_range_succ, hu, hv.1, hv.2]
  · simp [Fin.sum_univ_three, fpCount, fpI, fpJ, sum_range_succ, hu.1, hu.2, hv]
  · simp [Fin.sum_univ_three, fpCount, fpI, fpJ, hu.1, hu.2, hv.1, hv.2]

/-! ### The published integrand -/

/-- The angular and radial factor `∑ₙ Aₙ ∑ₘ qₘₙ ρₘ(π r / 64)` of the frame index pair `(i, j)`,
with the coefficients `qₘₙ` of the published compensation as grid numerators over `2 ^ 128`. -/
def pairFactor (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (r : ℝ) : ℝ :=
  ∑ n ∈ range 150, compensationAngularIntegral k l k' l' i j n *
    ∑ m ∈ range 300, (qNum (compensationSlot i j) m n : ℝ) / 2 ^ 128 *
      compensationRadialMode (compensationSlot i j) m (π * r / 64)

/-- The published compensation coefficient sum equals `pairFactor` after replacing coefficients by
their `2^128` grid numerators and collecting angular modes first. -/
theorem sum_coefficient_eq_pairFactor (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (r : ℝ) :
    ∑ m : Fin 300, ∑ n : Fin 150, publishedCompensation.coefficient (compensationSlot i j) m n *
        compensationRadialMode (compensationSlot i j) m (π * r / 64) *
          compensationAngularIntegral k l k' l' i j n = pairFactor k l k' l' i j r := by
  have h (m : Fin 300) (n : Fin 150) :
      publishedCompensation.coefficient (compensationSlot i j) m n *
        compensationRadialMode (compensationSlot i j) m (π * r / 64) *
          compensationAngularIntegral k l k' l' i j n =
      (qNum (compensationSlot i j) m n : ℝ) / 2 ^ 128 *
        compensationRadialMode (compensationSlot i j) m (π * r / 64) *
          compensationAngularIntegral k l k' l' i j n := by
    rw [publishedCompensation_coefficient_qNum]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ ∑ n : Fin 150, (qNum (compensationSlot i j) m n : ℝ) /
      2 ^ 128 * compensationRadialMode (compensationSlot i j) m (π * r / 64) *
        compensationAngularIntegral k l k' l' i j n) 300]
  have hin (m : ℕ) : ∑ n : Fin 150, (qNum (compensationSlot i j) m n : ℝ) / 2 ^ 128 *
      compensationRadialMode (compensationSlot i j) m (π * r / 64) *
        compensationAngularIntegral k l k' l' i j n =
      ∑ n ∈ range 150, (qNum (compensationSlot i j) m n : ℝ) / 2 ^ 128 *
        compensationRadialMode (compensationSlot i j) m (π * r / 64) *
          compensationAngularIntegral k l k' l' i j n :=
    Fin.sum_univ_eq_sum_range (fun n ↦ (qNum (compensationSlot i j) m n : ℝ) / 2 ^ 128 *
      compensationRadialMode (compensationSlot i j) m (π * r / 64) *
        compensationAngularIntegral k l k' l' i j n) 150
  simp only [hin]
  unfold pairFactor
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  ring

/-- The published radial pairing integrand is the squared radius times the frame-component pair sum
with `pairFactor`, exposing the form evaluated by the block quadrature. -/
theorem compensationRadialFunction_published (k : ModeKind) (l : ℕ) (α : ℝ) (k' : ModeKind)
    (l' : ℕ) (α' r : ℝ) :
    compensationRadialFunction publishedCompensation k l α k' l' α' r =
      r ^ 2 * ∑ i, ∑ j, basisFrameRadial 32 k l α r i * basisFrameRadial 32 k' l' α' r j *
        pairFactor k l k' l' i j r := by
  unfold compensationRadialFunction
  simp only [sum_coefficient_eq_pairFactor]

/-! ### Products of approximate factors -/

/-- The error of a product `R R' C` of three approximate factors `κ a`, `κ' b`, `c`. -/
theorem abs_prod_sub_le {R R' C κ κ' a b c δ δ' μ μ' ε : ℝ} (hR : |R - κ * a| ≤ |κ| * δ)
    (hR' : |R' - κ' * b| ≤ |κ'| * δ') (ha : |a| ≤ μ) (hb : |b| ≤ μ') (hC : |c - C| ≤ ε)
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    |R * R' * C - κ * κ' * (c * a * b)| ≤
      |κ * κ'| * ((δ * (μ' + δ') + μ * δ') * (|c| + ε) + μ * μ' * ε) := by
  have hR'abs : |R'| ≤ |κ'| * (μ' + δ') := by
    calc |R'| = |κ' * b + (R' - κ' * b)| := by ring_nf
      _ ≤ |κ' * b| + |R' - κ' * b| := abs_add_le _ _
      _ ≤ |κ'| * μ' + |κ'| * δ' := by
          rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hR'
      _ = _ := by ring
  have hCabs : |C| ≤ |c| + ε := by
    calc |C| = |c - (c - C)| := by ring_nf
      _ ≤ |c| + |c - C| := abs_sub _ _
      _ ≤ _ := by linarith
  have e : R * R' * C - κ * κ' * (c * a * b) =
      (R - κ * a) * R' * C + κ * a * (R' - κ' * b) * C + κ * κ' * a * b * (C - c) := by ring
  rw [e]
  have hμ : 0 ≤ μ := (abs_nonneg _).trans ha
  have hμ' : 0 ≤ μ' := (abs_nonneg _).trans hb
  have hε : 0 ≤ ε := (abs_nonneg _).trans hC
  have hk := abs_nonneg κ
  have hk' := abs_nonneg κ'
  have h1 : |(R - κ * a) * R' * C| ≤ |κ| * δ * (|κ'| * (μ' + δ')) * (|c| + ε) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hR hR'abs (abs_nonneg _) (by positivity)) hCabs (abs_nonneg _)
      (by positivity)
  have h2 : |κ * a * (R' - κ' * b) * C| ≤ |κ| * μ * (|κ'| * δ') * (|c| + ε) := by
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha hk) hR' (abs_nonneg _)
      (by positivity)) hCabs (abs_nonneg _) (by positivity)
  have h3 : |κ * κ' * a * b * (C - c)| ≤ |κ| * |κ'| * μ * μ' * ε := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_sub_comm]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb
      (abs_nonneg _) (by positivity)) hC (abs_nonneg _) (by positivity)
  calc _ ≤ |(R - κ * a) * R' * C| + |κ * a * (R' - κ' * b) * C| + |κ * κ' * a * b * (C - c)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |κ| * δ * (|κ'| * (μ' + δ')) * (|c| + ε) + |κ| * μ * (|κ'| * δ') * (|c| + ε) +
          |κ| * |κ'| * μ * μ' * ε := add_le_add (add_le_add h1 h2) h3
    _ = _ := by rw [abs_mul]; ring

end NavierStokes.Nonuniqueness.Ball
