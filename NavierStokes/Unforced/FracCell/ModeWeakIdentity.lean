/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StCornerModesOpen
public import NavierStokes.Unforced.FracCell.CylModeWeak
import PDE.Analysis.Calculus.FDeriv
import PDE.Analysis.MeasureTheory.Integral

/-!
# Weak derivatives in `r` and `z` of the angular modes of a field of second order

Integrating the angular modes by parts in the half plane `(r, z)` gives the relations between the
data of a cell. `Breakdown.CellCert.CellFormula.modeWeakIdentity` has the four weak identities this
uses: for a field of second order, against smooth `ψ` with compact support in `r > 0`,
`∂_r v_n = G_n[a, 0]`, `∂_z v_n = G_n[a, 2]` and `∂_r G_n[a, 2] = ∂_z G_n[a, 0] = H_n[a, 0, 2]`.
`NavierStokes.Unforced.FracCell.ModeRadialWeakProof` and
`NavierStokes.Unforced.FracCell.HeightModeIbp` use it.

## Motivation

The relations between the data of a cell, and the traces on its faces, come from integrating
the angular modes by parts in the half plane `(r, z)`. This module provides the four weak
identities that these arguments use (`ModeWeakIdentityStatement`). It serves the analogue
with fractional dissipation (question `unforced`), and the cell layer of the unforced chain
reaches it too.

## The idea

`CylModeWeakStatement` is the general fact: if `f` on `ℝ³` has the weak gradient `g`, then the
angular modes of a smooth frame functional of `f` have, in the half plane, the weak
derivatives in `r` and in `z` given by the modes of `g` in the radial and in the axial
direction, against smooth test functions with compact support in `r > 0`. Applied to the
velocity `v` with gradient `G` it gives `∂_r v_n = G_n[a, 0]` and `∂_z v_n = G_n[a, 2]`. Applied
to `G` with the second derivative `H` it gives `∂_z G_n[a, 0] = H_n[a, 0, 2]`. The remaining
identity `∂_r G_n[a, 2] = H_n[a, 0, 2]` follows from these three, because the two mixed weak
derivatives of `v_n` agree. The frame functionals are smooth functions of the point
`(cos θ, sin θ)` of the circle.

## Main results

* **all** `Breakdown.CellCert.CellFormula.modeWeakIdentity`: `ModeWeakIdentityStatement` holds:
  for a field of second order, every `n`, `a` and every smooth `ψ` with compact support in
  `r > 0`, the four identities `∫ ∂ψ F = -∫ ψ F'` hold for the four pairs above.
* **all** `Breakdown.CellCert.CellFormula.modeWeakIdentity_of`: the same from
  `CylModeWeakStatement` as a hypothesis.

The other 24 declarations are private: the smooth frame functionals, local integrability of
the columns of `G` and `H`, and the identity for the mixed second derivative.

## Relations

`Breakdown.CellCert.CellFormula.ModeWeakIdentityStatement` is defined in
`NavierStokes.Unforced.FracCell.StCornerModesOpen` and
`Breakdown.CellCert.CellFormula.CylModeWeakStatement` in
`NavierStokes.Unforced.FracCell.StCylModeWeak`; the latter is proved in
`NavierStokes.Unforced.FracCell.CylModeWeak`. `modeWeakIdentity` is used by
`NavierStokes.Unforced.FracCell.ModeRadialWeakProof`,
`NavierStokes.Unforced.FracCell.HeightModeIbp`,
`NavierStokes.Unforced.FracCell.CornerIndependenceParts`,
`NavierStokes.Unforced.FracCell.RadialMixedWeak` and modules `StrainFace*`.

## What stays open

Nothing: the statement is proved for every field of second order.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

private def unitAt (q : ℝ × ℝ) : Fin 3 → Space :=
  ![EuclideanSpace.single 0 q.1 + EuclideanSpace.single 1 q.2,
    EuclideanSpace.single 0 (-q.2) + EuclideanSpace.single 1 q.1, axialUnit]

private theorem unitAt_circle (θ : ℝ) : unitAt (Real.cos θ, Real.sin θ) = frameUnit θ := rfl

private def angQ (a : Fin 3) (q : ℝ × ℝ) : Space →L[ℝ] ℝ :=
  ∑ k : Fin 3, unitAt q a k • EuclideanSpace.proj k

private def angL (a : Fin 3) (θ : ℝ) : Space →L[ℝ] ℝ := angQ a (Real.cos θ, Real.sin θ)

private theorem angL_apply (a : Fin 3) (θ : ℝ) (u : Space) : angL a θ u = inner ℝ u (frameUnit θ a) := by
  simp [angL, angQ, unitAt_circle, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private theorem unitAt_coord_smooth (a k : Fin 3) : ContDiff ℝ ∞ (fun q : ℝ × ℝ => unitAt q a k) := by
  fin_cases a <;> fin_cases k <;>
    simp [unitAt, axialUnit] <;>
    first | exact contDiff_const | exact contDiff_fst | exact contDiff_snd | exact contDiff_snd.neg

private theorem unitAt_smooth (a : Fin 3) : ContDiff ℝ ∞ (fun q : ℝ × ℝ => unitAt q a) :=
  (contDiff_piLp 2).2 fun k => unitAt_coord_smooth a k

private theorem angQ_smooth (a : Fin 3) : ContDiff ℝ ∞ (angQ a) := by
  unfold angQ
  exact ContDiff.sum fun k _ => (unitAt_coord_smooth a k).smul contDiff_const

private def colQ (a : Fin 3) (q : ℝ × ℝ) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (angQ a q).comp (ContinuousLinearMap.apply ℝ Space (unitAt q 0))

private def colL (a : Fin 3) (θ : ℝ) : (Space →L[ℝ] Space) →L[ℝ] ℝ := colQ a (Real.cos θ, Real.sin θ)

private theorem colQ_smooth (a : Fin 3) : ContDiff ℝ ∞ (colQ a) :=
  (angQ_smooth a).clm_comp ((ContinuousLinearMap.apply ℝ Space).contDiff.comp (unitAt_smooth 0))

private theorem colL_apply (a : Fin 3) (θ : ℝ) (M : Space →L[ℝ] Space) :
    colL a θ M = inner ℝ (M (frameUnit θ 0)) (frameUnit θ a) := by
  simp only [colL, colQ, unitAt_circle, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact angL_apply a θ _

private theorem memLp_col' {G : Space → (Space →L[ℝ] Space)} (hm : AEStronglyMeasurable G volume)
    (hi : Integrable (fun y => entrySq (G y))) (j : Fin 3) : MemLp (fun y => G y (unitVector j)) 2 volume := by
  have hmj : AEStronglyMeasurable (fun y => G y (unitVector j)) volume :=
    hm.apply_continuousLinearMap (unitVector j)
  refine (memLp_two_iff_integrable_sq_norm hmj).2 (hi.mono' (hmj.norm.pow 2) (Filter.Eventually.of_forall fun y => ?_))
  simp only [Real.norm_eq_abs, abs_pow, sq_abs]
  unfold entrySq
  exact Finset.single_le_sum (f := fun i => ‖G y (unitVector i)‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)

def IsTest2 (ψ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ p ∈ tsupport ψ, 0 < p.1

private theorem test_facts {ψ : ℝ × ℝ → ℝ} (hψ : IsTest2 ψ) (u : ℝ × ℝ) :
    IsTest2 (fun p => fderiv ℝ ψ p u) :=
  ⟨(hψ.1.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiff_const, hψ.2.1.fderiv_apply (𝕜 := ℝ) u,
    fun p hp => hψ.2.2 p (tsupport_fderiv_apply_subset ℝ u hp)⟩

theorem third_of {V g0 g2 h : ℝ × ℝ → ℂ}
    (I1 : ∀ ψ, IsTest2 ψ → ∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * V p = -∫ p, (ψ p : ℂ) * g0 p)
    (I2 : ∀ ψ, IsTest2 ψ → ∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * V p = -∫ p, (ψ p : ℂ) * g2 p)
    (I4 : ∀ ψ, IsTest2 ψ → ∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * g0 p = -∫ p, (ψ p : ℂ) * h p)
    (ψ : ℝ × ℝ → ℝ) (hψ : IsTest2 ψ) :
    ∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * g2 p = -∫ p, (ψ p : ℂ) * h p := by
  have a := I2 _ (test_facts hψ (1, 0))
  have b := I1 _ (test_facts hψ (0, 1))
  have e : (fun p => ((fderiv ℝ (fun q => fderiv ℝ ψ q (1, 0)) p (0, 1) : ℝ) : ℂ) * V p) =
      fun p => ((fderiv ℝ (fun q => fderiv ℝ ψ q (0, 1)) p (1, 0) : ℝ) : ℂ) * V p :=
    funext fun p => by rw [fderiv_fderiv_apply_comm_of_contDiff hψ.1]
  rw [e, b, I4 ψ hψ] at a
  rw [neg_neg] at a
  rw [a, neg_neg]

theorem modeWeakIdentity_of (h : CylModeWeakStatement) : ModeWeakIdentityStatement := by
  intro m v G H hs n a
  have hv : LocallyIntegrable v volume := hs.velocity_six.locallyIntegrable (by norm_num)
  have hGc : ∀ j, LocallyIntegrable (fun y => G y (unitVector j)) volume := fun j =>
    (memLp_col' hs.measurable_gradient hs.gradient_two j).locallyIntegrable (by norm_num)
  have hG : LocallyIntegrable G volume := loc_of_cols hs.measurable_gradient hGc
  have hHc : ∀ j, LocallyIntegrable (fun y => H y (unitVector j)) volume := fun j =>
    loc_of_cols (hs.measurable_second.apply_continuousLinearMap (unitVector j)) fun i =>
      (memLp_col2 hs.measurable_second hs.second_two j i).locallyIntegrable (by norm_num)
  have hweakG : ∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) • G y = -∫ y, φ y • H y (unitVector j) := by
    intro φ hφ j
    have hd : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have i1 : Integrable (fun y => fderiv ℝ φ y (unitVector j) • G y) volume :=
      hG.integrable_smul_left_of_hasCompactSupport hd (hφ.2.fderiv_apply (𝕜 := ℝ) _)
    have i2 : Integrable (fun y => φ y • H y (unitVector j)) volume :=
      (hHc j).integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
    have key : ∀ i, (∫ y, fderiv ℝ φ y (unitVector j) • G y) (unitVector i) =
        (-∫ y, φ y • H y (unitVector j)) (unitVector i) := by
      intro i
      rw [neg_apply, ContinuousLinearMap.integral_apply i1, ContinuousLinearMap.integral_apply i2]
      simpa using hs.weak_second φ hφ i j
    refine ContinuousLinearMap.ext fun u => ?_
    rw [vec_expand u]
    simp only [map_sum, map_smul, key]
  have hmv : ∀ p : ℝ × ℝ, modeVec m n v p.1 p.2 a = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        (angL a θ (v (cylPoint p.1 θ p.2)) : ℂ) := by
    intro p
    simp only [modeVec, angL_apply, CellAnalysis.frameVec_unit]
  have hgm : ∀ (b : Fin 3) (p : ℝ × ℝ), gradMode m n G a b p = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        (angL a θ (G (cylPoint p.1 θ p.2) (frameUnit θ b)) : ℂ) := by
    intro b p
    simp only [gradMode, modeMat, angL_apply]
    rfl
  have hth : ∀ p : ℝ × ℝ, modeThird m n H a 0 2 p = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
        (colL a θ (H (cylPoint p.1 θ p.2) axialUnit) : ℂ) := by
    intro p
    simp only [modeThird, colL_apply]
    rfl
  have I1 : ∀ ψ, IsTest2 ψ → ∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * modeVec m n v p.1 p.2 a =
      -∫ p, (ψ p : ℂ) * gradMode m n G a 0 p := by
    intro ψ hψ
    simp only [hmv, hgm]
    exact integral_mul_const_mul_eq_neg _ (h Space v G hv hGc hs.weak_gradient (angQ a) (angQ_smooth a) m n ψ
      hψ.1 hψ.2.1 hψ.2.2).1
  have I2 : ∀ ψ, IsTest2 ψ → ∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * modeVec m n v p.1 p.2 a =
      -∫ p, (ψ p : ℂ) * gradMode m n G a 2 p := by
    intro ψ hψ
    simp only [hmv, hgm]
    exact integral_mul_const_mul_eq_neg _ (h Space v G hv hGc hs.weak_gradient (angQ a) (angQ_smooth a) m n ψ
      hψ.1 hψ.2.1 hψ.2.2).2
  have I4 : ∀ ψ, IsTest2 ψ → ∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * gradMode m n G a 0 p =
      -∫ p, (ψ p : ℂ) * modeThird m n H a 0 2 p := by
    intro ψ hψ
    simp only [hth, hgm]
    have : CompleteSpace (Space →L[ℝ] Space) := complete_of_proper
    exact integral_mul_const_mul_eq_neg _ (h (Space →L[ℝ] Space) G H hG hHc hweakG (colQ a) (colQ_smooth a) m n ψ
      hψ.1 hψ.2.1 hψ.2.2).2
  intro ψ hψ hc hpos
  have ht : IsTest2 ψ := ⟨hψ, hc, hpos⟩
  exact ⟨I1 ψ ht, I2 ψ ht, third_of I1 I2 I4 ψ ht, I4 ψ ht⟩

theorem modeWeakIdentity : ModeWeakIdentityStatement :=
  modeWeakIdentity_of cylModeWeak

end Breakdown.CellCert.CellFormula
