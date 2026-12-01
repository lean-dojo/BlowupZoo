/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core

/-!
# The stretch form is invariant under the flip `y ↦ (y₀, -y₁, -y₂)`

The stretch form of a model that commutes with the flip `y ↦ (y₀, -y₁, -y₂)` takes the same value at
a point and at its image under the flip. The main result is `Breakdown.CertCell.Bridge.stretchFlip`,
the proposition `StretchFlipHolds`: if the fields `v` and `G` also commute with the flip at `y`,
then `stretchFormWith W HW v G σ` has the same value at `flipPoint y` and at `y`.
`Breakdown.CertCell.modeDensityBridge_closed` in `NavierStokes.Unforced.CertCell.CellLayerJunctions`
passes it to `Breakdown.CertCell.Bridge.modeDensityBridge`, which turns the space-time integrals of
the densities into forms on the half plane.

## Motivation

The cell layer replaces integrals over all of space by integrals over the upper half space,
using the flip symmetry of the data. For the stretch term this needs that the stretch form of a
flip-invariant model takes the same value at a point and at its image under the flip. This
module proves that identity at every point. It serves the bridge from space-time integrals of
the densities to forms on the half plane in the cell layer (question `unforced`).

## The idea

The flip `y ↦ (y₀, -y₁, -y₂)` is the rotation by `π` about the first coordinate axis. It
multiplies the component `i` of a vector by `s_i = frameSign i`, which is `1` for `i = 0` and
`-1` otherwise. If a field commutes with the flip, its derivative at the flipped point picks
up one sign for each index, and so does a second derivative. The curl of a gradient
(`curlVec`) and the gradient of the vorticity of the model (`vortGrad`) are contractions with
the alternating symbol, and `ε_{ijl} s_j s_l = s_i ε_{ijl}`, so they pick up the signs of their
free indices. The stretch form `CoerciveWeak.stretchFormWith` has three terms, `-ω · S ω`,
`(v · ∇Ω) · ω` and `½ ∑ ε_{iml} (∇Ω)_{jm} G_{ji} v_l`, with `ω` the curl of the perturbation,
`S` the symmetric part of the gradient of the model and `∇Ω` the gradient of its vorticity. In
each term every sign occurs an even number of times, or the three signs occur once each, and
`s₀ s₁ s₂ = 1`. The Lean proof substitutes these rules, expands the sums over the three
indices and closes the identity by algebra.

## Main results

* **all** `Breakdown.CertCell.Bridge.stretchFlip`: the proposition `StretchFlipHolds`. For
  every model `(W, HW)` with `W σ (flip y) = flip (W σ y)` and
  `HW σ (flip y) (flip a) (flip b) = flip (HW σ y a b)` for all arguments, with every `W σ`
  differentiable, and for all fields `v`, `G`, every time `σ` and every point `y` such that
  `v σ (flip y) = flip (v σ y)` and `G σ (flip y) (flip a) = flip (G σ y a)` for all `a`:
  `stretchFormWith W HW v G σ (flip y) = stretchFormWith W HW v G σ y`.

The 15 other declarations are private: the action of the flip on coordinates, on unit vectors,
on the derivative of a field that commutes with it, on `curlVec` and on `vortGrad`.

## Relations

`Breakdown.CertCell.Bridge.StretchFlipHolds` and
`Breakdown.CertCell.Bridge.IsFlipInvariantModel` are defined in
`NavierStokes.Unforced.CertCell.BridgeStatements`, and the stretch form
`Breakdown.CoerciveWeak.stretchFormWith` in `NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`.
`NavierStokes.Unforced.CertCell.CellLayerJunctions` passes the theorem to
`Breakdown.CertCell.Bridge.modeDensityBridge`, which proves
`Breakdown.CertCell.Bridge.ModeDensityBridgeHolds`. The version for a perturbation, almost
everywhere, is `Breakdown.CertCell.Bridge.Internal.StretchMeanParts.stretch_flip_ae` of
`NavierStokes.Unforced.CertCell.StretchMeanIntegral`.

## What stays open

Nothing: the identity is proved for all fields as stated. That the model and the fields `v`
and `G` commute with the flip at the point are hypotheses of the statement.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

private lemma frameSign_zero : frameSign 0 = 1 := by simp [frameSign]

private lemma frameSign_one : frameSign 1 = -1 := by simp [frameSign]

private lemma frameSign_two : frameSign 2 = -1 := by simp [frameSign]

private lemma flipPoint_unitVector (j : Fin 3) : unitVector j = frameSign j • flipPoint (unitVector j) := by
  ext i
  rw [PiLp.smul_apply, flip_coord, smul_eq_mul, ← mul_assoc]
  fin_cases j <;> fin_cases i <;> simp [unitVector, frameSign_zero, frameSign_one, frameSign_two]

private lemma sign_symbol_pair (i j l : Fin 3) :
    alternatingSymbol i j l * (frameSign j * frameSign l) = frameSign i * alternatingSymbol i j l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [alternatingSymbol, frameSign]

private def flipMap : Space →L[ℝ] Space :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (unitVector 0)
    - (EuclideanSpace.proj (1 : Fin 3)).smulRight (unitVector 1)
    - (EuclideanSpace.proj (2 : Fin 3)).smulRight (unitVector 2)

private lemma flipMap_apply (y : Space) : flipMap y = flipPoint y := by
  simp [flipMap, flipPoint]

private lemma fderiv_flip (W : Space → Space) (hW : Differentiable ℝ W)
    (hF : ∀ y, W (flipPoint y) = flipPoint (W y)) (y a : Space) :
    fderiv ℝ W (flipPoint y) (flipPoint a) = flipPoint (fderiv ℝ W y a) := by
  have hc : W ∘ flipMap = flipMap ∘ W := by
    funext x
    simp only [Function.comp_apply, flipMap_apply, hF]
  have h1 : fderiv ℝ (W ∘ flipMap) y = (fderiv ℝ W (flipMap y)).comp flipMap := by
    rw [fderiv_comp y (hW _) flipMap.differentiableAt, flipMap.fderiv]
  have h2 : fderiv ℝ (flipMap ∘ W) y = flipMap.comp (fderiv ℝ W y) := by
    rw [fderiv_comp y flipMap.differentiableAt (hW _), flipMap.fderiv]
  have h3 := congrArg (fun L => L a) (h1.symm.trans ((congrArg (fun f => fderiv ℝ f y) hc).trans h2))
  simpa only [ContinuousLinearMap.comp_apply, flipMap_apply] using h3

private lemma map_unit_flip (A B : Space →L[ℝ] Space) (h : ∀ a, A (flipPoint a) = flipPoint (B a))
    (j i : Fin 3) : A (unitVector j) i = frameSign i * frameSign j * B (unitVector j) i := by
  rw [flipPoint_unitVector j, A.map_smul, h, PiLp.smul_apply, smul_eq_mul, flip_coord, ← flipPoint_unitVector]
  ring

private lemma bilin_unit_flip (A B : Space →L[ℝ] Space →L[ℝ] Space)
    (h : ∀ a b, A (flipPoint a) (flipPoint b) = flipPoint (B a b)) (m a b : Fin 3) :
    A (unitVector m) (unitVector a) b
      = frameSign m * frameSign a * frameSign b * B (unitVector m) (unitVector a) b := by
  rw [flipPoint_unitVector m, flipPoint_unitVector a, A.map_smul, smul_apply,
    (A (flipPoint (unitVector m))).map_smul, h, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    flip_coord, ← flipPoint_unitVector, ← flipPoint_unitVector]
  ring

private lemma curlVec_flip (A B : Space →L[ℝ] Space) (h : ∀ a, A (flipPoint a) = flipPoint (B a)) (i : Fin 3) :
    curlVec A i = frameSign i * curlVec B i := by
  rw [curlVec_apply, curlVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_unit_flip A B h]
  have := sign_symbol_pair i j l
  linear_combination (B (unitVector j) l) * this

private lemma vortGrad_flip (A B : Space →L[ℝ] Space →L[ℝ] Space)
    (h : ∀ a b, A (flipPoint a) (flipPoint b) = flipPoint (B a b)) (j m : Fin 3) :
    vortGrad A j m = frameSign j * frameSign m * vortGrad B j m := by
  unfold vortGrad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bilin_unit_flip A B h]
  have := sign_symbol_pair j a b
  linear_combination (frameSign m * B (unitVector m) (unitVector a) b) * this

/-- The stretch form `stretchFormWith W HW v G σ` takes the same value at `y` and at its image under
the flip `y ↦ (y₀, -y₁, -y₂)`. The hypotheses are that the model `(W, HW)` commutes with the flip,
that every `W σ` is differentiable, and that `v` and `G` commute with the flip at `y`. The proof
gives each component the sign `frameSign` of each of its indices (`map_unit_flip`, `curlVec_flip`,
`vortGrad_flip`), expands the three sums of `stretchFormWith` and closes the identity with `ring`.
-/
theorem stretchFlip : StretchFlipHolds := by
  intro W HW hM hW v G σ y hv hG
  have hD : ∀ j i, fderiv ℝ (W σ) (flipPoint y) (unitVector j) i
      = frameSign i * frameSign j * fderiv ℝ (W σ) y (unitVector j) i :=
    map_unit_flip _ _ (fderiv_flip (W σ) (hW σ) (hM.field_flip σ) y)
  have hC : ∀ i, curlVec (G σ (flipPoint y)) i = frameSign i * curlVec (G σ y) i :=
    curlVec_flip _ _ hG
  have hGc : ∀ j i, G σ (flipPoint y) (unitVector j) i = frameSign i * frameSign j * G σ y (unitVector j) i :=
    map_unit_flip _ _ hG
  have hV : ∀ m, v σ (flipPoint y) m = frameSign m * v σ y m := fun m => by
    rw [hv, flip_coord]
  have hH : ∀ j m, vortGrad (HW σ (flipPoint y)) j m = frameSign j * frameSign m * vortGrad (HW σ y) j m :=
    vortGrad_flip _ _ (hM.hessian_flip σ y)
  unfold CoerciveWeak.stretchFormWith
  simp only [hD, hC, hGc, hV, hH]
  simp only [Fin.sum_univ_three]
  simp only [frameSign_zero, frameSign_one, frameSign_two]
  norm_num [alternatingSymbol]
  ring

end Bridge

end CertCell

end Breakdown
