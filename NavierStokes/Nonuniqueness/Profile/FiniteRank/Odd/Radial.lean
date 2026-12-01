/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.Candidate
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.RadialPhysical

/-!
# Radial basis of the odd finite-rank fields

The odd finite-rank fields use a layout in which every radial family has the parity of a smooth
field at the origin. The first spherical column of the radial and polar velocity keeps the odd
cosines `cos((2m+1)β)`; every later column, and every swirl column, uses the vanishing family
`cos((2m+1)β) - cos((2m+3)β) = 2 sin β sin((2m+2)β)`, which is zero at `β = 0`; the pressure
uses the even sines `sin((2m+2)β)`.

A vanishing column with `N` coefficients is the odd cosine column with the `N + 1` differenced
coefficients `radialCosineCoefficients`, so its physical factor is the first branch of
`Eigenpair.physicalRadialMode` and shares its derivative, bounds and tails. The polar overwrite
uses the `10` stencil on the first column and on later columns the stencil
`-(m/2) h_{m-1} + 2 h_m + ((m+2)/2) h_{m+1}` of the vanishing family, with the odd spherical
eigenvalue `(2l+1)(2l+2)`; it cancels the compactified radial divergence exactly. Every physical
factor is an even function of the radius.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open NavierStokes.SpectralProfile (radialDivergence lowerRadialIndex)
open NavierStokes.SpectralProfile.Eigenpair (oddCosineMode radialMode radialEvaluation
  radialModeDerivative hasDerivAt_radialMode hasDerivAt_radialEvaluation
  radialDivergence_oddCosineMode divergenceCoefficients radialEvaluation_divergenceCoefficients
  angularEigenvalue physicalRadialMode physicalRadialMode_balance_eq polarCoefficients
  firstPolarEvaluation_zero)
open scoped BigOperators

/-! ### The vanishing cosine family -/

/-- The radial family of descriptor `1d`, `cos((2m+1)β) - cos((2m+3)β)`. -/
def vanishingCosineMode (m : ℕ) (β : ℝ) : ℝ := oddCosineMode m β - oddCosineMode (m + 1) β

/-- Every vanishing mode is zero at the origin. -/
theorem vanishingCosineMode_zero (m : ℕ) : vanishingCosineMode m 0 = 0 := by
  simp [vanishingCosineMode, oddCosineMode]

/-- The odd cosine modes have the derivative of the first branch. -/
theorem hasDerivAt_oddCosineMode (m : ℕ) (β : ℝ) :
    HasDerivAt (oddCosineMode m) (radialModeDerivative 0 m β) β := by
  have h := hasDerivAt_radialMode 0 m β
  rwa [show radialMode 0 m = oddCosineMode m from funext fun t ↦ by simp [radialMode]] at h

/-- The vanishing modes have the derivative of the difference of their two cosines. -/
theorem hasDerivAt_vanishingCosineMode (m : ℕ) (β : ℝ) :
    HasDerivAt (vanishingCosineMode m)
      (radialModeDerivative 0 m β - radialModeDerivative 0 (m + 1) β) β :=
  (hasDerivAt_oddCosineMode m β).sub (hasDerivAt_oddCosineMode (m + 1) β)

/-- The vanishing modes have the stencil `-(m/2) h_{m-1} + 2 h_m + ((m+2)/2) h_{m+1}`, written
with the lower neighbour `cos((2m-1)β) - cos((2m+1)β)`, whose coefficient vanishes at `m = 0`. -/
theorem radialDivergence_vanishingCosineMode (m : ℕ) (β : ℝ) :
    radialDivergence (vanishingCosineMode m) β =
      2 * vanishingCosineMode m β + ((m : ℝ) + 2) / 2 * vanishingCosineMode (m + 1) β -
        (m : ℝ) / 2 * (Real.cos ((2 * (m : ℝ) - 1) * β) - oddCosineMode m β) := by
  have h0 := hasDerivAt_oddCosineMode m β
  have h1 := hasDerivAt_oddCosineMode (m + 1) β
  have hd := (hasDerivAt_vanishingCosineMode m β).deriv
  have hr0 := radialDivergence_oddCosineMode m β
  have hr1 := radialDivergence_oddCosineMode (m + 1) β
  rw [radialDivergence, h0.deriv] at hr0
  rw [radialDivergence, h1.deriv] at hr1
  rw [radialDivergence, hd]
  simp only [vanishingCosineMode, Nat.cast_add, Nat.cast_one] at hr0 hr1 ⊢
  rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring] at hr1
  simp only [oddCosineMode, Nat.cast_add, Nat.cast_one] at hr0 hr1 ⊢
  linear_combination hr0 - hr1

/-! ### The column-dependent radial basis -/

/-- The radial basis of a spherical column: odd cosines in the first column and the vanishing
family in every later column. -/
def oddRadialMode (l m : ℕ) (β : ℝ) : ℝ :=
  if l = 0 then oddCosineMode m β else vanishingCosineMode m β

/-- Every later column takes the vanishing family. -/
theorem oddRadialMode_of_ne_zero {l : ℕ} (hl : l ≠ 0) (m : ℕ) :
    oddRadialMode l m = vanishingCosineMode m := by
  funext β
  simp [oddRadialMode, hl]

/-- The column index selecting the vanishing family. Every nonzero index selects it. -/
def vanishingCosineBranch : ℕ := 1

/-- The vanishing branch index is nonzero. -/
theorem vanishingCosineBranch_ne_zero : vanishingCosineBranch ≠ 0 := one_ne_zero

/-- Evaluation of a radial coefficient column in its basis. -/
def oddRadialEvaluation (N l : ℕ) (β : ℝ) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun c := ∑ m, c m * oddRadialMode l m β
  map_add' c d := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1
    ext m
    ring

/-- One basis function of a column written in the odd cosines `cos((2k+1)β)`, `k ≤ N`, over
any ring of coefficients. -/
def radialCosineColumn {R : Type*} [Ring R] {N : ℕ} (l : ℕ) (m : Fin N) : Fin (N + 1) → R :=
  Pi.single m.castSucc 1 - if l = 0 then 0 else Pi.single m.succ 1

/-- The coefficients of a column in the odd cosines `cos((2k+1)β)`, `k ≤ N`, over any ring of
coefficients. -/
def radialCosineCoefficients {R : Type*} [Ring R] {N : ℕ} (l : ℕ) (c : Fin N → R) :
    Fin (N + 1) → R :=
  ∑ m, c m • radialCosineColumn l m

/-- The cosine coefficients represent the column: every column is a finite odd cosine series. -/
theorem oddRadialEvaluation_eq {N : ℕ} (l : ℕ) (c : Fin N → ℝ) (β : ℝ) :
    oddRadialEvaluation N l β c = radialEvaluation (N + 1) 0 β (radialCosineCoefficients l c) := by
  classical
  have hsingle (k : Fin (N + 1)) :
      radialEvaluation (N + 1) 0 β (Pi.single k 1) = oddCosineMode k β := by
    simp [radialEvaluation, Pi.single_apply, ite_mul, radialMode]
  have hcol (m : Fin N) :
      radialEvaluation (N + 1) 0 β (radialCosineColumn l m) = oddRadialMode l m β := by
    by_cases hl : l = 0
    · simp [radialCosineColumn, hl, hsingle, oddRadialMode]
    · simp [radialCosineColumn, hl, hsingle, oddRadialMode, vanishingCosineMode]
  rw [radialCosineCoefficients, map_sum]
  simp only [map_smul, smul_eq_mul, hcol]
  rfl

/-- Every later column vanishes at the origin; the first column keeps its coefficient sum. -/
theorem oddRadialEvaluation_zero {N : ℕ} (l : ℕ) (c : Fin N → ℝ) :
    oddRadialEvaluation N l 0 c = if l = 0 then ∑ m, c m else 0 := by
  by_cases hl : l = 0
  · simp [oddRadialEvaluation, oddRadialMode, hl, oddCosineMode]
  · simp [oddRadialEvaluation, oddRadialMode, hl, vanishingCosineMode_zero]

/-- On the first column the basis is that of the odd eigenfunction candidate. -/
theorem oddRadialEvaluation_zero_column {N : ℕ} (c : Fin N → ℝ) (β : ℝ) :
    oddRadialEvaluation N 0 β c = radialEvaluation N 0 β c := by
  simp [oddRadialEvaluation, radialEvaluation, oddRadialMode, radialMode]

/-! ### The divergence stencil and the polar overwrite -/

/-- One column of the vanishing-family stencil `div_matrix(M, "1d")`, with an additional output
row. At mode zero the lower-neighbour coefficient vanishes. -/
def vanishingDivergenceColumn {N : ℕ} (m : Fin N) : Fin (N + 1) → ℝ :=
  (2 : ℝ) • Pi.single m.castSucc 1 + (((m : ℝ) + 2) / 2) • Pi.single m.succ 1 -
    ((m : ℝ) / 2) • Pi.single (lowerRadialIndex m) 1

/-- The source divergence stencil of a column: `10` on the first column, `1d` on later ones. -/
def oddDivergenceCoefficients {N : ℕ} (l : ℕ) (c : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  if l = 0 then divergenceCoefficients 0 c else ∑ m, c m • vanishingDivergenceColumn m

/-- Each vanishing stencil column evaluates to the radial divergence of its mode. -/
theorem oddRadialEvaluation_vanishingDivergenceColumn {N : ℕ} {l : ℕ} (hl : l ≠ 0)
    (m : Fin N) (β : ℝ) :
    oddRadialEvaluation (N + 1) l β (vanishingDivergenceColumn m) =
      radialDivergence (vanishingCosineMode m) β := by
  classical
  have hsingle (k : Fin (N + 1)) :
      oddRadialEvaluation (N + 1) l β (Pi.single k 1) = vanishingCosineMode k β := by
    simp [oddRadialEvaluation, Pi.single_apply, ite_mul, oddRadialMode, hl]
  rw [vanishingDivergenceColumn, map_sub, map_add, map_smul, map_smul, map_smul,
    hsingle, hsingle, hsingle, radialDivergence_vanishingCosineMode]
  simp only [smul_eq_mul, Fin.val_castSucc, Fin.val_succ]
  by_cases hm : m.val = 0
  · simp [hm]
  · have hpos : 1 ≤ m.val := by omega
    simp only [lowerRadialIndex, vanishingCosineMode, oddCosineMode, Nat.sub_add_cancel hpos,
      Nat.cast_sub hpos, Nat.cast_one]
    rw [show 2 * ((m : ℝ) - 1) + 1 = 2 * (m : ℝ) - 1 by ring]

/-- The stencil represents the radial divergence of the whole column, on every column. -/
theorem oddRadialEvaluation_oddDivergenceCoefficients {N : ℕ} (l : ℕ) (c : Fin N → ℝ)
    (β : ℝ) :
    oddRadialEvaluation (N + 1) l β (oddDivergenceCoefficients l c) =
      radialDivergence (fun t ↦ oddRadialEvaluation N l t c) β := by
  by_cases hl : l = 0
  · subst hl
    simp only [oddDivergenceCoefficients, ite_true, oddRadialEvaluation_zero_column]
    rw [radialEvaluation_divergenceCoefficients]
  · simp only [oddDivergenceCoefficients, hl, ite_false, map_sum, map_smul, smul_eq_mul,
      oddRadialEvaluation_vanishingDivergenceColumn hl]
    have hmode (m : Fin N) := hasDerivAt_vanishingCosineMode m β
    have hsum : HasDerivAt (fun t ↦ oddRadialEvaluation N l t c)
        (∑ m, c m * (radialModeDerivative 0 m β - radialModeDerivative 0 (m + 1) β)) β := by
      have heq : (fun t ↦ oddRadialEvaluation N l t c) =
          fun t ↦ ∑ m, c m * vanishingCosineMode m t := by
        funext t
        simp [oddRadialEvaluation, oddRadialMode, hl]
      rw [heq]
      exact HasDerivAt.fun_sum fun m _ ↦ (hmode m).const_mul (c m)
    rw [radialDivergence, hsum.deriv]
    have hval : oddRadialEvaluation N l β c = ∑ m, c m * vanishingCosineMode m β := by
      simp [oddRadialEvaluation, oddRadialMode, hl]
    rw [hval, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [radialDivergence, (hmode m).deriv]
    ring

/-- The polar overwrite of a column: its stencil scaled by the negative inverse odd spherical
eigenvalue. -/
def oddPolarCoefficients {N L : ℕ} (c : Fin N → ℝ) (l : Fin L) : Fin (N + 1) → ℝ :=
  -(angularEigenvalue l)⁻¹ • oddDivergenceCoefficients l c

/-- The overwritten polar column cancels the compactified radial divergence of the column. -/
theorem odd_modal_divergence_eq_zero {N L : ℕ} (c : Fin N → ℝ) (l : Fin L) (β : ℝ) :
    radialDivergence (fun t ↦ oddRadialEvaluation N l t c) β +
      angularEigenvalue l * oddRadialEvaluation (N + 1) l β (oddPolarCoefficients c l) = 0 := by
  have hμ : angularEigenvalue l ≠ 0 := by unfold angularEigenvalue; positivity
  rw [oddPolarCoefficients, map_smul, smul_eq_mul, oddRadialEvaluation_oddDivergenceCoefficients]
  field_simp
  ring

/-- On the first column the polar overwrite is that of the odd eigenfunction candidate. -/
theorem oddPolarCoefficients_first {N L : ℕ} (c : Fin N → ℝ) (l : Fin L) (hl : l.val = 0) :
    oddPolarCoefficients c l = polarCoefficients c l := by
  simp only [oddPolarCoefficients, polarCoefficients, oddDivergenceCoefficients, hl, ite_true]

/-! ### Physical radial factors -/

/-- The physical factor `cos β · (column)` at radius `r`, `β = arctan (r / scale)`: the first
branch of `Eigenpair.physicalRadialMode` with the cosine coefficients of the column. -/
def physicalOddRadialMode {N : ℕ} (scale : ℝ) (l : ℕ) (c : Fin N → ℝ) : ℝ → ℝ :=
  physicalRadialMode scale 0 (radialCosineCoefficients l c)

/-- The physical factor is the compactification multiplier times the column. -/
theorem physicalOddRadialMode_apply {N : ℕ} (scale : ℝ) (l : ℕ) (c : Fin N → ℝ) (r : ℝ) :
    physicalOddRadialMode scale l c r = Real.cos (Real.arctan (r / scale)) *
      oddRadialEvaluation N l (Real.arctan (r / scale)) c := by
  rw [physicalOddRadialMode, physicalRadialMode, oddRadialEvaluation_eq]

/-- The physical radial balance `r F' + 2F + μG = 0` of each overwritten column. -/
theorem physicalOddRadialMode_balance {N L : ℕ} (scale : ℝ) (c : Fin N → ℝ) (l : Fin L)
    (r : ℝ) :
    r * deriv (physicalOddRadialMode scale l c) r + 2 * physicalOddRadialMode scale l c r +
      angularEigenvalue l * physicalOddRadialMode scale l (oddPolarCoefficients c l) r = 0 := by
  rw [physicalOddRadialMode_apply scale l (oddPolarCoefficients c l), physicalOddRadialMode,
    physicalRadialMode_balance_eq]
  have hf : (fun t ↦ radialEvaluation (N + 1) 0 t (radialCosineCoefficients l c)) =
      fun t ↦ oddRadialEvaluation N l t c := by
    funext t
    exact (oddRadialEvaluation_eq l c t).symm
  rw [hf]
  exact mul_eq_zero_of_right _ (odd_modal_divergence_eq_zero c l _)

/-- At the origin every later physical column vanishes; the first keeps its coefficient sum. -/
theorem physicalOddRadialMode_zero {N : ℕ} (scale : ℝ) (l : ℕ) (c : Fin N → ℝ) :
    physicalOddRadialMode scale l c 0 = if l = 0 then ∑ m, c m else 0 := by
  rw [physicalOddRadialMode_apply]
  simp [oddRadialEvaluation_zero]

/-- Every later physical column vanishes at the origin. -/
theorem physicalOddRadialMode_zero_of_ne_zero {N : ℕ} (scale : ℝ) {l : ℕ} (hl : l ≠ 0)
    (c : Fin N → ℝ) : physicalOddRadialMode scale l c 0 = 0 := by
  simp [physicalOddRadialMode_zero, hl]

/-- The first overwritten polar value at the origin is the negative radial coefficient sum. -/
theorem physicalOddRadialMode_polar_zero_first {N L : ℕ} (scale : ℝ) (c : Fin N → ℝ)
    (l : Fin L) (hl : l.val = 0) :
    physicalOddRadialMode scale l (oddPolarCoefficients c l) 0 = -∑ m, c m := by
  have h := firstPolarEvaluation_zero c l hl
  rw [hl] at h
  rw [physicalOddRadialMode_apply, oddPolarCoefficients_first c l hl, hl]
  simpa [oddRadialEvaluation_zero_column] using h

/-- Every physical factor of the odd cosine branch is an even function of the radius. -/
theorem physicalRadialMode_zero_neg {N : ℕ} (scale : ℝ) (c : Fin N → ℝ) (r : ℝ) :
    physicalRadialMode scale 0 c (-r) = physicalRadialMode scale 0 c r := by
  simp only [physicalRadialMode, neg_div, Real.arctan_neg, Real.cos_neg, radialEvaluation,
    LinearMap.coe_mk, AddHom.coe_mk, radialMode, ite_true, oddCosineMode, mul_neg]

/-- Every physical factor of the layout is an even function of the radius. -/
theorem physicalOddRadialMode_neg {N : ℕ} (scale : ℝ) (l : ℕ) (c : Fin N → ℝ) (r : ℝ) :
    physicalOddRadialMode scale l c (-r) = physicalOddRadialMode scale l c r :=
  physicalRadialMode_zero_neg scale _ r

end NavierStokes.Nonuniqueness.FiniteRank
