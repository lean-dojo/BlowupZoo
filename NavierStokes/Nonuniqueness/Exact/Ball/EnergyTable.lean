/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.MatrixProblem
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center

/-!
# The matrix `B` of the matrix problem: numbers from level 8's table

## Motivation

The eigenvalue problem behind the matrix (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) has the diagonal matrix `B` of the energies `‖ψ_p‖²_{H¹(Ω),η₂}` of the raw modes. A
certificate of (4.74) to (4.76) needs these numbers with error bounds. Does it need a
quadrature for them?

## The idea

No. The entry is `B_pp = ((α_p / 32)² + η₂) ∫_{B(0,32)} |ψ_p|²`. The modes are level 8's, and
level 8 has two tables checked by the kernel: bounds of the squared norms on the grid `2⁻⁴⁰`,
and numerators on the grid `2⁻⁶⁴` within one unit of the roots. The product of the two
enclosures encloses `B_pp`.

## Main results

For the November data (scope: one example, all `1257` even and all `1260` odd coordinates):

* `November.evenEnergyDiag_mem`, `November.oddEnergyDiag_mem`: every diagonal entry of `B` lies
  between two explicit rational numbers built from level 8's stored integers.

## Relations

The entries are `November.evenEnergyDiag_eq`, `oddEnergyDiag_eq` (`MatrixProblem`). The tables
are level 8's `evenCapMass_mem`, `evenCapRoot_mem`
(`NavierStokes/Nonuniqueness/Ball/CaptureCertificates/Even/Center.lean`) and `oddCapMass_mem`,
`oddCapRoot_mem` (`Odd/Center.lean`); they rest on the kernel checks of the shards `Mass*` and
on `integral_norm_sq_mem_of_massCheck`. `November.evenEnergyDiag_norm_mem` (`MatrixProblem`) is
the enclosure of the squared norm for an arbitrary rational interval around the root.

## What stays open

The enclosures are as wide as level 8's table. Evaluated outside the kernel, the relative width
of the bounds of the squared norms is at most `4.6·10⁻⁶` in the even sector and `4.2·10⁻⁷` in
the odd sector. That is narrow against the room of (4.74) and (4.75) and wider than the bound
`2.8·10⁻⁷` of (4.76). The narrower enclosures that the certificate of (4.76) uses are
`November.evenEnergyDiag_mem_narrow`, `oddEnergyDiag_mem_narrow`
(`NavierStokes/Nonuniqueness/ExactCert/BallNorms/`), from a table on root intervals of half
width `2⁻⁴⁸`: its two bounds are within `10⁻¹⁰` of each other.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (6.6), p. 63.
-/

@[expose] public noncomputable section

open MeasureTheory PDE.Fluid.Stokes.Ball NavierStokes.Nonuniqueness.Ball
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-- **The diagonal of the even matrix `B` between explicit numbers.** With `n_p` level 8's
numerator of the root of the even coordinate `p` (the root is within `2⁻⁶⁴` of `n_p / 2⁶⁴`) and
`m_p ≤ M_p` level 8's stored bounds of the squared norm on the grid `2⁻⁴⁰`,

`(((n_p - 1) / 2⁶⁴ / 32)² + η₂) m_p / 2⁴⁰ ≤ B_pp ≤ (((n_p + 1) / 2⁶⁴ / 32)² + η₂) M_p / 2⁴⁰`.

Both tables are checked by the kernel in level 8. -/
theorem evenEnergyDiag_mem (p : Fin 1257) :
    (((((evenRadialMode p).numerator - 1 : ℕ) : ℝ) / 2 ^ 64 / 32) ^ 2 + eta2) *
        ((evenCapMlo p : ℝ) / 2 ^ 40) ≤ evenEigenTable.energyDiag eta2 p ∧
      evenEigenTable.energyDiag eta2 p ≤
        (((((evenRadialMode p).numerator : ℝ) + 1) / 2 ^ 64 / 32) ^ 2 + eta2) *
          ((evenCapMhi p : ℝ) / 2 ^ 40) := by
  obtain ⟨h0, hlo, hhi⟩ := evenCapRoot_mem p
  obtain ⟨mlo, mhi⟩ := evenCapMass_mem p
  have hM : ballMassMatrix evenTrialFunction p p = ∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪evenBasisFunction p (evenRoot p) x, evenBasisFunction p (evenRoot p) x⟫ := rfl
  rw [hM] at mlo mhi
  rw [evenEnergyDiag_eq p]
  have hη : (0 : ℝ) < eta2 := by norm_num [eta2]
  have hlo0 : (0 : ℝ) ≤ (((evenRadialMode p).numerator - 1 : ℕ) : ℝ) / 2 ^ 64 := by positivity
  have hmlo0 : (0 : ℝ) ≤ (evenCapMlo p : ℝ) / 2 ^ 40 := by positivity
  constructor
  · refine mul_le_mul ?_ mlo hmlo0 (add_nonneg (sq_nonneg _) hη.le)
    gcongr
  · refine mul_le_mul ?_ mhi (hmlo0.trans mlo) (add_nonneg (sq_nonneg _) hη.le)
    gcongr

/-- **The diagonal of the odd matrix `B` between explicit numbers**, as for the even matrix.
The first coordinate is the zero mode `e_z`, with numerator `0`. -/
theorem oddEnergyDiag_mem (p : Fin 1260) :
    (((((oddRadialMode p).numerator - 1 : ℕ) : ℝ) / 2 ^ 64 / 32) ^ 2 + eta2) *
        ((oddCapMlo p : ℝ) / 2 ^ 40) ≤ oddEigenTable.energyDiag eta2 p ∧
      oddEigenTable.energyDiag eta2 p ≤
        (((((oddRadialMode p).numerator : ℝ) + 1) / 2 ^ 64 / 32) ^ 2 + eta2) *
          ((oddCapMhi p : ℝ) / 2 ^ 40) := by
  obtain ⟨h0, hlo, hhi⟩ := oddCapRoot_mem p
  obtain ⟨mlo, mhi⟩ := oddCapMass_mem p
  have hM : ballMassMatrix oddTrialFunction p p = ∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪oddBasisFunction p (oddRoot p) x, oddBasisFunction p (oddRoot p) x⟫ := rfl
  rw [hM] at mlo mhi
  rw [oddEnergyDiag_eq p]
  have hη : (0 : ℝ) < eta2 := by norm_num [eta2]
  have hlo0 : (0 : ℝ) ≤ (((oddRadialMode p).numerator - 1 : ℕ) : ℝ) / 2 ^ 64 := by positivity
  have hmlo0 : (0 : ℝ) ≤ (oddCapMlo p : ℝ) / 2 ^ 40 := by positivity
  constructor
  · refine mul_le_mul ?_ mlo hmlo0 (add_nonneg (sq_nonneg _) hη.le)
    gcongr
  · refine mul_le_mul ?_ mhi (hmlo0.trans mlo) (add_nonneg (sq_nonneg _) hη.le)
    gcongr

end NavierStokes.Nonuniqueness.Exact.November
