/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyBounds
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Scaling

/-!
# Bilinearity and symmetry of the energy node sums

The programs of the energy rows are linear in the coefficients (`energyCore_smul`), so the mass
and gradient node sums scale with both fields (`massNodeSum_smul`, `gradientNodeSum_smul`); the
sine rule pairs rows symmetrically, so both node sums are symmetric (`massNodeSum_comm`,
`gradientNodeSum_comm`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis Finset FiniteRank

variable {M L : ℕ}

private theorem polarStencil_smul {N : ℕ} (l : ℕ) (c : ℝ) (a : Fin N → ℝ) (m : ℕ) :
    polarStencil l (fun k ↦ c * a k) m = c * polarStencil l a m := by
  simp only [polarStencil, extCol, predCol]
  split_ifs <;> ring

/-- Scaling an odd coefficient table scales every radial, doubled-polar or swirl source coefficient,
including the swirl fallback for higher source indices. -/
theorem srcCoeff_smul (c : ℝ) (B : OddCoefficients M L) (src : ℕ) (l : Fin L) (m : ℕ) :
    srcCoeff (c • B) src l m = c * srcCoeff B src l m := by
  rcases src with _ | _ | src
  · exact cFormOf_smul l c _ m
  · simp only [srcCoeff, OddCoefficients.smul_radial, Pi.smul_apply, smul_eq_mul]
    rw [← cFormOf_smul]
    congr 1
    funext k
    exact polarStencil_smul l c _ k
  · exact cFormOf_smul 1 c _ m

/-- Each of the nine first-stage source/transform combinations is homogeneous in the field
coefficients. -/
theorem energyStageOne_smul (c : ℝ) (B : OddCoefficients M L) {v : ℕ} (hv : v < 9) (l : Fin L)
    (β : ℝ) : energyStageOne (c • B) v l β = c * energyStageOne B v l β := by
  rw [energyStageOne_eq_srcCoeff _ hv, energyStageOne_eq_srcCoeff _ hv, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [srcCoeff_smul]
  ring

/-- Every scalar energy-program row is homogeneous in the field coefficients, including the
final-program fallback. -/
theorem energyCore_smul (c : ℝ) (B : OddCoefficients M L) (comp : ℕ) (β : ℝ) (t : ℕ) :
    energyCore (c • B) comp β t = c * energyCore B comp β t := by
  unfold energyCore
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x hx ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [energyStageOne_smul c B (energyTerms_lt comp x hx).1]
  ring

/-- Scaling a field scales its complete energy coefficient row pointwise at any node and program. -/
theorem energyCore_smul_fun (c : ℝ) (B : OddCoefficients M L) (comp : ℕ) (β : ℝ) :
    energyCore (c • B) comp β = fun t ↦ c * energyCore B comp β t :=
  funext (energyCore_smul c B comp β)

/-- The finite Laurent moment pairing is symmetric in its two rows for either trigonometric type,
because its moment depends only on the summed indices. -/
theorem laurentGram_comm (isCos : Bool) (T : ℕ) (φ ψ : ℕ → ℝ) :
    laurentGram isCos T φ ψ = laurentGram isCos T ψ φ := by
  unfold laurentGram
  rw [sum_comm]
  refine congrArg _ (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_)
  rw [add_comm j i]
  ring

namespace OddCoefficients

/-- When the angular rule resolves all field frequencies, scaling the two fields scales their
discrete mass pairing by the product of the scalars. -/
theorem massNodeSum_smul (c c' : ℝ) (B B' : OddCoefficients M L) {N P : ℕ} (hP : 0 < P)
    (hLP : 2 * L ≤ P) : (c • B).massNodeSum (c' • B') N P = c * c' * B.massNodeSum B' N P := by
  rw [massNodeSum_eq_energyCore _ _ hP hLP, massNodeSum_eq_energyCore _ _ hP hLP,
    Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [energyCore_smul_fun, energyCore_smul_fun, laurentGram_smul]
  ring

/-- For equal field scales and a resolving angular rule, the discrete gradient pairing is
homogeneous separately in both fields. -/
theorem gradientNodeSum_smul (c c' : ℝ) (B B' : OddCoefficients M L)
    (hss : B'.scale = B.scale) {N P : ℕ} (hP : 0 < P) (hLP : 2 * L ≤ P) :
    (c • B).gradientNodeSum (c' • B') N P = c * c' * B.gradientNodeSum B' N P := by
  rw [gradientNodeSum_eq_energyCore _ _ (by simpa using hss) hP hLP,
    gradientNodeSum_eq_energyCore _ _ hss hP hLP, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [energyCore_smul_fun, energyCore_smul_fun, laurentGram_smul, OddCoefficients.smul_scale]
  ring

/-- A positive angular rule resolving frequencies through `2*L` gives a symmetric discrete mass
pairing. -/
theorem massNodeSum_comm (B B' : OddCoefficients M L) {N P : ℕ} (hP : 0 < P)
    (hLP : 2 * L ≤ P) : B.massNodeSum B' N P = B'.massNodeSum B N P := by
  rw [massNodeSum_eq_energyCore _ _ hP hLP, massNodeSum_eq_energyCore _ _ hP hLP]
  simp only [laurentGram_comm _ _ (energyCore B _ _)]

/-- For equal field scales and a resolving angular rule, exchanging the two fields preserves the
discrete gradient pairing. -/
theorem gradientNodeSum_comm (B B' : OddCoefficients M L) (hss : B'.scale = B.scale)
    {N P : ℕ} (hP : 0 < P) (hLP : 2 * L ≤ P) :
    B.gradientNodeSum B' N P = B'.gradientNodeSum B N P := by
  rw [gradientNodeSum_eq_energyCore _ _ hss hP hLP,
    gradientNodeSum_eq_energyCore _ _ hss.symm hP hLP, hss]
  simp only [laurentGram_comm _ _ (energyCore B _ _)]

end OddCoefficients

end NavierStokes.Nonuniqueness.Determinant
