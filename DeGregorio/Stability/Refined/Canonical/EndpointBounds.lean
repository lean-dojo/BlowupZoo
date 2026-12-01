/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.EndpointBoxes
public import DeGregorio.Stability.Refined.Canonical.EndpointJets

/-!
# Refined boundary reserve near the endpoints

The numerical boxes apply after exact cancellation of the canonical profile's
endpoint zeros. The third jet is always the outgoing jet; no matching third
derivatives at spline knots are asserted.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles CAS.Splines Set
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "D₀" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)

/-- The natural origin cancellation bounds the coefficient and its outgoing derivative. -/
theorem abs_scaledCoefficients_origin {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 800)) :
    |x * A₀ x| ≤ 1 ∧ |x ^ 2 * refinedCoefficientRightDeriv x| ≤ 1 := by
  let F := f₀ x / x
  let T := (((referenceInput exactSlopes).polynomialData referenceMesh).piece 0
    ).derivative.derivative.derivative.eval x
  have hx' : x ∈ Ioo (0 : ℝ) 10 := ⟨hx.1, by linarith [hx.2]⟩
  have hxbox : x ∈ Icc (0 : ℝ) (1 / 800) := ⟨hx.1.le, hx.2.le⟩
  have hF := profile_div_coord_mem_origin ⟨hx.1, hx.2.le⟩
  have hFX := deriv_profile_mem_origin ⟨hx.1, hx.2.le⟩
  have hT := third_jet_mem_origin x
  change F ∈ Icc (-1 : ℝ) (-999 / 1000) at hF
  change T ∈ Icc (0 : ℝ) (1 / 10) at hT
  have hFne : F ≠ 0 := by linarith [hF.2]
  have hx0 := hx.1.ne'
  have hf : f₀ x = x * F := by dsimp only [F]; cas
  have hp : x ∈ Ico (referenceMesh.panelLeft 0) (referenceMesh.panelRight 0) := by
    simpa [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot] using And.intro hx.1.le hx.2
  have hfxx := (referenceInput exactSlopes).deriv_deriv_compactOddProfile_eq_piece
    referenceMesh referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
    c2SlopeEquations_exactSlopes 0 (by simpa only [referenceMesh_endpoints.2] using hx')
      ⟨hp.1, hp.2.le⟩
  change deriv (deriv f₀) x = _ at hfxx
  rw [first_second_jet_eq] at hfxx
  change deriv (deriv f₀) x = x * T at hfxx
  let a := T * (100 - x ^ 2) / (100 * (-F))
  let b := (-F * (100 - x ^ 2) * T +
    T * ((100 - x ^ 2) * deriv f₀ x + (x ^ 2 + 100) * F)) / (100 * F ^ 2)
  have hA : x * A₀ x = a := by
    rw [← scaledCoefficient_eq_actual hx', hf, hfxx]
    unfold scaledCoefficient
    dsimp only [a]
    cas
  have hB : x ^ 2 * refinedCoefficientRightDeriv x = b := by
    rw [← scaledCoefficientDeriv_eq_actual 0 hx' hp, hf, hfxx]
    unfold scaledCoefficientDeriv
    change (x * (-(x * F)) * (100 - x ^ 2) * T +
      x * T * (x * (100 - x ^ 2) * deriv f₀ x - (x ^ 2 + 100) * (-(x * F)))) /
        (100 * (-(x * F)) ^ 2) = b
    dsimp only [b]
    cas
  have ha : a ∈ Icc (-1 : ℝ) 1 := abs_le.mp
    (abs_origin_scaledCoefficient_le x F T hxbox hF hT)
  have hb : b ∈ Icc (-1 : ℝ) 1 := abs_le.mp
    (abs_origin_scaledCoefficientDeriv_le x F (deriv f₀ x) T hxbox hF hFX hT)
  constructor
  · rw [hA]
    exact abs_le.mpr ha
  · rw [hB]
    exact abs_le.mpr hb

/-- The first open panel has at least half the vorticity weight available. -/
theorem half_energyWeight_le_boundaryWeight_origin {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 800)) :
    (1 / 2) * φ x ≤ Refined.boundaryWeight 10 A₀ refinedCoefficientRightDeriv φ x := by
  let F := f₀ x / x
  let a := x * A₀ x
  let b := x ^ 2 * refinedCoefficientRightDeriv x
  have hx' : x ∈ Ioo (0 : ℝ) 10 := ⟨hx.1, by linarith [hx.2]⟩
  have hxbox : x ∈ Icc (0 : ℝ) (1 / 800) := ⟨hx.1.le, hx.2.le⟩
  have hF := profile_div_coord_mem_origin ⟨hx.1, hx.2.le⟩
  have hFX := deriv_profile_mem_origin ⟨hx.1, hx.2.le⟩
  have hab := abs_scaledCoefficients_origin hx
  have ha : a ∈ Icc (-1 : ℝ) 1 := abs_le.mp hab.1
  have hb : b ∈ Icc (-1 : ℝ) 1 := abs_le.mp hab.2
  have hx0 := hx.1.ne'
  have hf : f₀ x = x * F := by dsimp only [F]; cas
  have hd : D₀ x = x * (F - deriv f₀ x / 5) := by
    have hx4 : x ≤ 4 := by linarith [hx.2]
    simp only [profileCombination, originCutoff_eq_one hx4, rightCutoff_eq_zero hx4,
      one_mul, zero_mul, add_zero, originProfileFactor, hf]
    cas
  have heq : reserveMargin x (x * (F - deriv f₀ x / 5)) (scaledBulk x a b true) =
      x * ((137 / 20) * Comparison.kernelNumerator x * (10 - x) -
        scaledBulk x a b true * (x + 10) * (-F + deriv f₀ x / 5)) := by
    unfold reserveMargin
    cas
  apply half_energyWeight_le_boundaryWeight_of_margin hx'
  change 0 ≤ reserveMargin x (D₀ x) (scaledBulk x a b (decide (x ≤ 13 / 2)))
  rw [show decide (x ≤ (13 / 2 : ℝ)) = true by
    simp only [decide_eq_true_eq]; linarith [hx.2], hd, heq]
  exact mul_nonneg hx.1.le (origin_reserve_nonneg x F (deriv f₀ x) a b hxbox hF hFX ha hb)

/-- At the right endpoint, one additional endpoint factor controls the outgoing derivative. -/
theorem abs_scaledCoefficients_right {x : ℝ}
    (hx : x ∈ Ico (3999 / 400 : ℝ) 10) :
    |x * A₀ x| ≤ 1 ∧ |(10 - x) * (x ^ 2 * refinedCoefficientRightDeriv x)| ≤ 10 := by
  obtain ⟨i, hi, hp⟩ := exists_right_endpoint_panel hx
  let F := f₀ x / (x - 10)
  let T := (((referenceInput exactSlopes).polynomialData referenceMesh).piece i
    ).derivative.derivative.derivative.eval x
  have hx' : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [hx.1], hx.2⟩
  have hxbox : x ∈ Icc (3999 / 400 : ℝ) 10 := ⟨hx.1, hx.2.le⟩
  have hF := profile_div_endpoint_mem_right hx
  obtain ⟨hFX, hFXX, hT⟩ := jets_mem_right i hi hx' ⟨hp.1, hp.2.le⟩
  change F ∈ Icc (663 / 1000 : ℝ) (665 / 1000) at hF
  change T ∈ Icc (-200 : ℝ) 200 at hT
  have hFne : F ≠ 0 := by linarith [hF.1]
  have hx0 := hx'.1.ne'
  have hr : x - 10 ≠ 0 := by linarith [hx.2]
  have hf : f₀ x = -(10 - x) * F := by dsimp only [F]; cas
  let a := deriv (deriv f₀) x * (x + 10) / (100 * F)
  let c := (x * (10 - x) * F * (x + 10) * T +
    deriv (deriv f₀) x * (x * (x + 10) * deriv f₀ x - (x ^ 2 + 100) * F)) / (100 * F ^ 2)
  have hA : x * A₀ x = a := by
    rw [← scaledCoefficient_eq_actual hx', hf]
    unfold scaledCoefficient
    dsimp only [a]
    cas
  have hC : (10 - x) * (x ^ 2 * refinedCoefficientRightDeriv x) = c := by
    rw [← scaledCoefficientDeriv_eq_actual i hx' hp, hf]
    unfold scaledCoefficientDeriv
    change (10 - x) * ((x * (-(-(10 - x) * F)) * (100 - x ^ 2) * T +
      deriv (deriv f₀) x * (x * (100 - x ^ 2) * deriv f₀ x -
        (x ^ 2 + 100) * (-(-(10 - x) * F)))) / (100 * (-(-(10 - x) * F)) ^ 2)) = c
    dsimp only [c]
    cas
  have ha : a ∈ Icc (-1 : ℝ) 1 := abs_le.mp
    (abs_right_scaledCoefficient_le x F (deriv (deriv f₀) x) hxbox hF hFXX)
  have hc : c ∈ Icc (-10 : ℝ) 10 := abs_le.mp
    (abs_right_scaledCoefficientDeriv_le x F (deriv f₀ x) (deriv (deriv f₀) x) T
      hxbox hF hFX hFXX hT)
  constructor
  · rw [hA]
    exact abs_le.mpr ha
  · rw [hC]
    exact abs_le.mpr hc

/-- The last two outgoing panels have at least half the vorticity weight available. -/
theorem half_energyWeight_le_boundaryWeight_right {x : ℝ}
    (hx : x ∈ Ico (3999 / 400 : ℝ) 10) :
    (1 / 2) * φ x ≤ Refined.boundaryWeight 10 A₀ refinedCoefficientRightDeriv φ x := by
  let F := f₀ x / (x - 10)
  let a := x * A₀ x
  let c := (10 - x) * (x ^ 2 * refinedCoefficientRightDeriv x)
  have hx' : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [hx.1], hx.2⟩
  have hxbox : x ∈ Icc (3999 / 400 : ℝ) 10 := ⟨hx.1, hx.2.le⟩
  have hF := profile_div_endpoint_mem_right hx
  obtain ⟨i, hi, hp⟩ := exists_right_endpoint_panel hx
  have hFX := (jets_mem_right i hi hx' ⟨hp.1, hp.2.le⟩).1
  have hac := abs_scaledCoefficients_right hx
  have ha : a ∈ Icc (-1 : ℝ) 1 := abs_le.mp hac.1
  have hc : c ∈ Icc (-10 : ℝ) 10 := abs_le.mp hac.2
  have hr : x - 10 ≠ 0 := by linarith [hx.2]
  have hf : f₀ x = -(10 - x) * F := by dsimp only [F]; cas
  have hd : D₀ x = (10 - x) * (-F + deriv f₀ x / 3) := by
    have hx6 : 6 ≤ x := by linarith [hx.1]
    simp only [profileCombination, originCutoff_eq_zero hx6, rightCutoff_eq_one hx6,
      zero_mul, one_mul, zero_add, rightProfileFactor, hf]
    cas
  have heq : reserveMargin x ((10 - x) * (-F + deriv f₀ x / 3))
      (rightScaledBulk x a c) = (10 - x) *
        ((137 / 20) * Comparison.kernelNumerator x * x -
          rightScaledBulk x a c * (x + 10) * (F - deriv f₀ x / 3)) := by
    unfold reserveMargin
    cas
  apply half_energyWeight_le_boundaryWeight_of_margin hx'
  change 0 ≤ reserveMargin x (D₀ x)
    (scaledBulk x a (x ^ 2 * refinedCoefficientRightDeriv x) (decide (x ≤ 13 / 2)))
  rw [show decide (x ≤ (13 / 2 : ℝ)) = false by
    simp only [decide_eq_false_iff_not]; linarith [hx.1], ← rightScaledBulk_eq, hd, heq]
  exact mul_nonneg (sub_nonneg.mpr hx.2.le)
    (right_reserve_nonneg x F (deriv f₀ x) a c hxbox hF hFX ha hc)

end DeGregorio.Stability.Refined.Canonical
