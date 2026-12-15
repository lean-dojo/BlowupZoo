/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.Operator
public import BoussinesqBlowup.Boundary.Interfaces.Certificates
import BoussinesqBlowup.Boundary.Analysis.InitialData
import BoussinesqBlowup.Boundary.FiniteRank.Amplitudes
import BoussinesqBlowup.Boundary.FiniteRank.RangeJets
import BoussinesqBlowup.Boundary.Stability.NonlinearJets
import BoussinesqBlowup.Boundary.Stream.QuadraticVanishing
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.FDeriv.Calculus
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.LocalizedQuartic
import PDE.FDeriv.Laplacian.Product
import PDE.FDeriv.Laplacian.Regularity
import PDE.FDeriv.PartialDeriv.Smooth
import PDE.FDeriv.PartialDeriv.WithinVanishing
import PDE.FDeriv.Reflection.Coordinate
import PDE.Fluid.Boussinesq.VorticityStream.OriginJetUniqueness

/-!
# The corrections of the approximate solutions of the modes near the origin

## Motivation

The approximate solution `F̂_m(t)` of each mode must vanish to second order at the origin and have
the symmetry of the perturbation, Part I (4.22a). Is this a property that has to be asked of the
computed data, or does it follow from how Part II builds the approximate solutions? (question
`bb-assumed`)

## The idea

Part II, Sections 3.2-3.5, builds `F̂_m` from a computed state `W` in two corrections. The first,
(3.13), subtracts the linear jets: `ω - ω_x(0) χ₁₁`, `η - η_x(0) χ₂₁`, `ξ`, with
`χ₁₁ = Δ((x y²/2) κ_* κ_*)` and `χ₂₁ = x κ_* κ_*`, which are odd in `x₁` with `∂ₓχ(0) = 1`. The
second, (3.34), adds `a ∘ χ_·2` with `χ₁₂ = Δ((x y³/6) κ_* κ_*)`, `χ₂₂ = x y κ_* κ_*` and
`χ₃₂ = (x²/2) κ_* κ_*`, which are `O(|x|²)` (the first by `Δ((x y³/6) κ) = x y + O(|x|³)` for a
smooth cutoff with `κ(0) = 1`). For a `C²` state whose components `ω`, `η` are odd in `x₁` and
whose `ξ` is even and vanishes on the vertical axis, the value and the first derivatives of every
corrected component vanish at the origin: by the parity, by the subtracted jets and, for `∂ᵧ`,
because the component vanishes on the axis. So `F̂_m(t) = O(|x|²)` and the symmetry of `F̂_m(t)`
follow from the parity of the computed state, which is the hypothesis
`SpaceTimeSpec.computedRaw_parity`; the regularity `C²` of the computed state follows from that of
`F̂_m(t)`, since the correctors are smooth. After the stopping time `F̂_m(t)` is the second
correction alone.

At time zero Part II takes the amplitudes `a_m(0) = D²F̄_m(0) - D²F̂_m^{(1)}(0)` (after (3.36)),
the jets of the range of the mode minus those of the first correction. The jets of `a ∘ χ_·2`
at the origin are `a`, since `∂ₓ∂ᵧ(x y + O(|x|³)) = 1`, `∂ₓ∂ᵧ(x y κ) = 1` and `∂ₓ²(x²/2 κ) = 1`
there, and jets add. So `F̂_m(0)` has the jets of `F̄_m`, which is what the proof uses of the
cubic vanishing (4.22b) of the initial mismatch; for a velocity mode, whose range has no jets,
`F̂_m(0)` then vanishes to third order by the quadratic Taylor expansion of a symmetric state.

## Main results

* `modeErrorCutoffScale_one_pos`, `contDiff_modeErrorCutoff`, `modeErrorCutoff_zero`,
  `contDiff_streamCorrector`, `partialDeriv_laplacian_streamCorrector_zero`: the cutoff
  `κ_* κ_*` and the cubic `(x y²/2) κ_* κ_*` of Part I (7.12) are smooth, and
  `∂ₓΔ((x y²/2) κ_* κ_*)(0) = 1` (explicit functions).
* `contDiff_modeErrorCorrector`, `modeErrorCorrector_coordinateReflection`,
  `contDiff_laplacian_modeErrorCorrector`, `laplacian_modeErrorCorrector_coordinateReflection`:
  the corrector `(x y³/6) κ_* κ_*` of (5.92) and its Laplacian are smooth and odd in `x₁`
  (explicit functions).
* `IsTangentiallyEven.partialDeriv_zero_eq_zero`: an even function has `∂ₓf = 0` on the vertical
  axis (all differentiable functions).
* `FiniteRankData.solution_eq_of_lt`, `FiniteRankData.solution_eq_of_le`: `F̂_m(t)` is the sum of
  the two corrections before the stopping time and the second one after it (all data).
* `SpaceTimeSpec.odd`, `SpaceTimeSpec.even`: the symmetry of `F̂_m(t)`, Part I (4.22a) (all data
  with `SpaceTimeSpec`).
* `SpaceTimeSpec.vanishes`: `F̂_m(t) = O(|x|²)`, Part I (4.22a) (all data with `SpaceTimeSpec`).
* `originLimit_partialDeriv_partialDeriv`, `originJet_secondCorrection`: the origin limit of a
  second derivative of a `C²` function is its value at the origin, and `D²(a ∘ χ_·2)(0) = a`
  (all `C²` functions; all amplitudes).
* `isBigO_localizedQuartic`, `streamStrain_eq_zero_of_isBigO`: `x y³/6` times a continuous
  function is `O(|x|⁴)`, and a `C²` function that is `O(|x|⁴)` has no strain (all functions).
* `FiniteRankData.streamStrain_tailStream`, `FiniteRankData.streamStrain_solutionStream_of_lt`,
  `FiniteRankData.streamStrain_solutionStream_of_le`: the stream of the second correction has no
  strain, so before the stopping time the strain of `F̂_m` is that of its numerical part, and after
  it zero (all data; the first with a `C²` stream).
* `FiniteRankData.originJet_solution_of_le`, `SpaceTimeSpec.originJet_solution_of_lt`: the jets of
  `F̂_m(t)` are `a_m(t)` after the stopping time and `D²Ŵ^{(1)}(t) + a_m(t)` before it (all data;
  all data with `SpaceTimeSpec`).
* `SpaceTimeCertificates.originJet_solution_zero`: `D²F̂_m(0) = D²F̄_m(0)`, the part of
  Part I (4.22b) at time zero that the proof uses (all data with `SpaceTimeCertificates`).
* `SpaceTimeCertificates.vanishesToOrder_solution_zero`: `F̂_m(0) = O(|x|³)` when the jets of
  `F̄_m` vanish (the same scope).

## Relations

The corrections `PerturbationState.firstCorrection` and `secondCorrection`, the correctors
`streamCorrector`, `etaCorrector` and `modeErrorCorrector`, and the numerical parts and tails of
the modes are defined in `Interfaces/Profile.lean` and `Interfaces/FiniteRank.lean`.
`Stability/PoissonErrorSplit.lean` uses `partialDeriv_laplacian_streamCorrector_zero` for (7.13),
and `Stability/ModeErrors.lean` uses the corrector `(x y³/6) κ_* κ_*` for the Poisson errors of
the modes. `SpaceTimeSpec.vanishes`, `SpaceTimeSpec.odd` and `SpaceTimeSpec.even` are used by
`FiniteRank/KernelJets.lean`, `FiniteRank/JetEvolution.lean`, `FiniteRank/NearField.lean` and
`Stability/ModeErrors.lean`. The quadratic Taylor expansion is
`PerturbationState.hasQuadraticJet` (`Stability/NonlinearJets.lean`).
`SpaceTimeCertificates.originJet_solution_zero` gives the initial jet kernels of the modes
(`FiniteRank/KernelJets.lean`), and `SpaceTimeCertificates.vanishesToOrder_solution_zero` the
bounds of the ranges of the velocity modes for 3D Euler
(`EulerBlowup/Boundary/Stability/ModeRangeBounds.lean`).

## What stays open

The amplitudes of the second correction are stored. They are asked to be given by Duhamel's
formula (3.33) of Part II, `SpaceTimeSpec.amplitude_eq`, with a forcing (3.22) that is integrable
and continuous off a countable set, `SpaceTimeSpec.forcing_regular`; their values at time zero,
`SpaceTimeCertificates.amplitude_zero`, and the equations (3.21), `SpaceTimeSpec.amplitude_deriv`,
follow (`FiniteRank/Amplitudes.lean`). The cubic vanishing (4.22b) of the residuals and of the
initial mismatch of the strain and nonlinear modes is not proved; the proof uses only their jets.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data II: Rigorous numerics*, arXiv:2305.05660v3, Sections 3.2-3.5.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter Asymptotics IncompressibleFlow PDE PDE.Common
open PDE (laplacian partialDerivWithin)
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### The cutoff `κ_* κ_*` and the cubic `(x y²/2) κ_* κ_*` of (7.12) -/

/-- The outer scale `ν₂` of the cutoff `χ_ε̂` is positive. -/
theorem modeErrorCutoffScale_one_pos : (0 : ℝ) < modeErrorCutoffScale 1 := by
  norm_num [modeErrorCutoffScale]

/-- The cutoff `χ_ε̂` is smooth. -/
theorem contDiff_modeErrorCutoff : ContDiff ℝ (⊤ : ℕ∞) modeErrorCutoff := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have hκ := contDiff_nearCutoff (ν₁ := modeErrorCutoffScale 0) modeErrorCutoffScale_one_pos
  unfold modeErrorCutoff
  exact (hκ.comp h0).mul (hκ.comp h1)

/-- `χ_ε̂(0) = 1`. -/
theorem modeErrorCutoff_zero : modeErrorCutoff 0 = 1 := by
  simp [modeErrorCutoff, nearCutoff, Real.smoothTransition.zero]

/-- The corrector `(x y²/2) χ_ε̂` of (7.12) is smooth. -/
theorem contDiff_streamCorrector : ContDiff ℝ ∞ streamCorrector := by
  have h0 : ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  unfold streamCorrector
  exact ((h0.mul (h1.pow 2)).div_const 2).mul contDiff_modeErrorCutoff

/-- `∂ₓΔ((x y²/2) χ)(0) = 1` for a smooth cutoff `χ` with `χ(0) = 1`. Proof: `∂ₓΔ = Δ∂ₓ` on smooth
functions, `∂ₓ((x y²/2) χ) = (y²/2) χ + (x y²/2) ∂ₓχ`, and by the product rule only
`Δ(y²/2) χ(0) = 1` survives at the origin. -/
private theorem partialDeriv_laplacian_localizedCubic_zero {χ : ℝ^2 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (h0 : χ 0 = 1) :
    (∂[0] (laplacian fun y : ℝ^2 ↦ y 0 * y 1 ^ 2 / 2 * χ y)) 0 = 1 := by
  have sc : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y : ℝ^2 ↦ y i) := fun i ↦
    (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).contDiff
  set q : ℝ^2 → ℝ := fun y ↦ 1 / 2 * (y 0 * (y 1 * y 1)) with hq
  set b : ℝ^2 → ℝ := fun y ↦ 1 / 2 * (y 1 * y 1) with hb
  set χ₀ := ∂[0] χ with hχ₀
  have sq : ContDiff ℝ ∞ q := contDiff_const.mul ((sc 0).mul ((sc 1).mul (sc 1)))
  have sb : ContDiff ℝ ∞ b := contDiff_const.mul ((sc 1).mul (sc 1))
  have sχ₀ : ContDiff ℝ ∞ χ₀ := hχ.partialDeriv (k := ∞) 0
  have hq0 : ∂[0] q = b := by
    funext y
    have dc := fun i : Fin 2 ↦ (sc i).differentiable (by simp) y
    simp (disch := fun_prop) only [hq, hb, partialDeriv_mul, partialDeriv_coord,
      partialDeriv_const]
    simp
  have hq1 : ∂[1] q = fun y ↦ y 0 * y 1 := by
    funext y
    have dc := fun i : Fin 2 ↦ (sc i).differentiable (by simp) y
    simp (disch := fun_prop) only [hq, partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
    ring
  have hb0 : ∂[0] b = fun _ ↦ 0 := by
    funext y
    have dc := fun i : Fin 2 ↦ (sc i).differentiable (by simp) y
    simp (disch := fun_prop) only [hb, partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
  have hb1 : ∂[1] b = fun y ↦ y 1 := by
    funext y
    have dc := fun i : Fin 2 ↦ (sc i).differentiable (by simp) y
    simp (disch := fun_prop) only [hb, partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
    ring
  have hlq : laplacian q 0 = 0 := by
    simp only [laplacian, Fin.sum_univ_two]
    rw [show (fun y ↦ (∂[0] q) y) = ∂[0] q from rfl, show (fun y ↦ (∂[1] q) y) = ∂[1] q from rfl,
      hq0, hq1, hb0]
    have dc := fun i : Fin 2 ↦ (sc i).differentiable (by simp) (0 : ℝ^2)
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord]
    simp
  have hlb : laplacian b 0 = 1 := by
    simp only [laplacian, Fin.sum_univ_two]
    rw [show (fun y ↦ (∂[0] b) y) = ∂[0] b from rfl, show (fun y ↦ (∂[1] b) y) = ∂[1] b from rfl,
      hb0, hb1]
    simp [partialDeriv_coord]
  have hQ : (fun y : ℝ^2 ↦ y 0 * y 1 ^ 2 / 2 * χ y) = fun y ↦ q y * χ y := by
    funext y
    simp only [hq]
    ring
  have sQ : ContDiff ℝ ∞ (fun y ↦ q y * χ y) := sq.mul hχ
  have hQ0 : ∂[0] (fun y ↦ q y * χ y) = fun y ↦ b y * χ y + q y * χ₀ y := by
    funext y
    rw [partialDeriv_mul ((sq.differentiable (by simp)) y) ((hχ.differentiable (by simp)) y), hq0]
  rw [hQ, ← laplacian_partialDeriv_eq sQ 0 0]
  change laplacian (∂[0] (fun y ↦ q y * χ y)) 0 = 1
  rw [hQ0, laplacian_add _ _ 0 ((sb.mul hχ).contDiffAt.of_le (by simp))
      ((sq.mul sχ₀).contDiffAt.of_le (by simp)),
    laplacian_mul (sb.contDiffAt.of_le (by simp)) ((hχ.of_le (by simp)).contDiffAt),
    laplacian_mul (sq.contDiffAt.of_le (by simp)) ((sχ₀.of_le (by simp)).contDiffAt),
    hlb, hlq, Fin.sum_univ_two, Fin.sum_univ_two, hb0, hb1, hq0, hq1, h0]
  simp [hb, hq]

/-- **`∂ₓΔ((x y²/2) χ_ε̂)(0) = 1`**, the normalization `∂ₓ(-Δ)φ̄_cor(0) = c` of the rank-one
correction `φ̄_cor = -c (x y²/2) χ_ε̂` of Part I (7.12). -/
theorem partialDeriv_laplacian_streamCorrector_zero :
    (∂[0] (laplacian streamCorrector)) 0 = 1 :=
  partialDeriv_laplacian_localizedCubic_zero contDiff_modeErrorCutoff modeErrorCutoff_zero

/-! ### The corrector `(x y³/6) χ_ε̂` -/

/-- The corrector `(x₁ x₂³/6) χ_ε̂` is smooth. -/
theorem contDiff_modeErrorCorrector : ContDiff ℝ (⊤ : ℕ∞) modeErrorCorrector := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  unfold modeErrorCorrector
  exact ((h0.mul (h1.pow 3)).div_const 6).mul contDiff_modeErrorCutoff

/-- The corrector `(x₁ x₂³/6) χ_ε̂` is odd in `x₁`. -/
theorem modeErrorCorrector_coordinateReflection (x : ℝ^2) :
    modeErrorCorrector (coordinateReflection 0 x) = -modeErrorCorrector x := by
  simp only [modeErrorCorrector, modeErrorCutoff, coordinateReflection_apply_same,
    coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide), nearCutoff, abs_neg]
  ring

/-- The Laplacian of the corrector `(x₁ x₂³/6) χ_ε̂` is `C²`. -/
theorem contDiff_laplacian_modeErrorCorrector : ContDiff ℝ 2 (laplacian modeErrorCorrector) :=
  contDiff_modeErrorCorrector.coordinate_laplacian (by simp)

/-- The Laplacian of the corrector `(x₁ x₂³/6) χ_ε̂` is odd in `x₁`. -/
theorem laplacian_modeErrorCorrector_coordinateReflection (x : ℝ^2) :
    laplacian modeErrorCorrector (coordinateReflection 0 x) = -laplacian modeErrorCorrector x := by
  have h : (fun y ↦ modeErrorCorrector (coordinateReflection 0 y)) = -modeErrorCorrector := by
    funext y
    simp [modeErrorCorrector_coordinateReflection]
  rw [← laplacian_comp_coordinateReflection 0 modeErrorCorrector x
    (contDiff_modeErrorCorrector.of_le (by simp)), h, laplacian_neg]

/-! ### The correctors of the first correction (3.13) -/

/-- The cutoff `χ_ε̂` is even in `x₁`. -/
private theorem modeErrorCutoff_coordinateReflection (x : ℝ^2) :
    modeErrorCutoff (coordinateReflection 0 x) = modeErrorCutoff x := by
  simp only [modeErrorCutoff, coordinateReflection_apply_same,
    coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide), nearCutoff, abs_neg]

/-- The corrector `x₁ χ_ε̂` is smooth. -/
private theorem contDiff_etaCorrector : ContDiff ℝ (⊤ : ℕ∞) etaCorrector := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  unfold etaCorrector
  exact h0.mul contDiff_modeErrorCutoff

/-- `∂ₓ(x₁ χ_ε̂)(0) = 1`. -/
private theorem partialDeriv_etaCorrector_zero : (∂[0] etaCorrector) 0 = 1 := by
  have h0 : DifferentiableAt ℝ (fun x : ℝ^2 ↦ x 0) 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hκ : DifferentiableAt ℝ modeErrorCutoff 0 :=
    (contDiff_modeErrorCutoff.differentiable (by simp)) 0
  rw [show etaCorrector = fun y ↦ y 0 * modeErrorCutoff y from rfl,
    PDE.partialDeriv_mul h0 hκ, partialDeriv_coord, modeErrorCutoff_zero]
  simp

/-- The Laplacian of the corrector `(x₁ x₂²/2) χ_ε̂` is odd in `x₁`. -/
private theorem laplacian_streamCorrector_coordinateReflection (x : ℝ^2) :
    laplacian streamCorrector (coordinateReflection 0 x) = -laplacian streamCorrector x := by
  have h : (fun y ↦ streamCorrector (coordinateReflection 0 y)) = -streamCorrector := by
    funext y
    simp only [streamCorrector, modeErrorCutoff_coordinateReflection,
      coordinateReflection_apply_same,
      coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide), Pi.neg_apply]
    ring
  rw [← laplacian_comp_coordinateReflection 0 streamCorrector x
    (contDiff_streamCorrector.of_le (by simp)), h, laplacian_neg]

/-! ### Quadratic vanishing from the parity -/

/-- An even function in `x₁` (on the closed upper half-plane) differentiable at a point `x` of the
vertical axis `x₁ = 0`, `x₂ ≥ 0`, has `∂ₓf(x) = 0`: along the horizontal line through `x` it is
even about `x`. -/
theorem IsTangentiallyEven.partialDeriv_zero_eq_zero {f : ℝ^2 → ℝ} (hf : IsTangentiallyEven f)
    {x : ℝ^2} (hx0 : x 0 = 0) (hx1 : 0 ≤ x 1) (hd : DifferentiableAt ℝ f x) : (∂[0] f) x = 0 := by
  set e : ℝ^2 := EuclideanSpace.single 0 1
  set g : ℝ → ℝ := fun s ↦ f (x + s • e)
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hg : HasDerivAt g (fderiv ℝ f x e) 0 := by
    have h0 : x + (0 : ℝ) • e = x := by simp
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0.symm
  have heven : (fun s ↦ g (-s)) = g := by
    funext s
    have h := hf (x + s • e) (by simpa [e] using hx1)
    have hr : coordinateReflection (0 : Fin 2) (x + s • e) = x + (-s) • e := by
      ext i; fin_cases i <;> simp [e, coordinateReflection_apply_same,
        coordinateReflection_apply_of_ne, hx0]
    simp only [g]
    rw [← hr, h]
  have hneg : HasDerivAt (fun s ↦ g (-s)) (-(fderiv ℝ f x e)) 0 := by
    have hg' : HasDerivAt g (fderiv ℝ f x e) (-0) := by rw [neg_zero]; exact hg
    have := hg'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  rw [heven] at hneg
  have := hg.unique hneg
  change fderiv ℝ f x e = 0
  linarith

/-- A function differentiable at the origin that vanishes on the ray `x₁ = 0`, `x₂ ≥ 0` has
`∂ᵧf(0) = 0`. -/
private theorem partialDeriv_one_eq_zero_of_axis {f : ℝ^2 → ℝ} (hd : DifferentiableAt ℝ f 0)
    (haxis : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → f x = 0) : (∂[1] f) 0 = 0 := by
  have h := PDE.fderivWithin_apply_eq_zero_of_ray (s := univ) (p := (0 : ℝ^2))
    (v := EuclideanSpace.single 1 1) (f := f)
    (fun t ht ↦ ⟨mem_univ _, haxis _ (by simp) (by simpa using ht)⟩) hd.differentiableWithinAt
  rw [fderivWithin_univ] at h
  exact h

/-- A `C²` function that vanishes on the vertical axis `x₁ = 0`, `x₂ ≥ 0` and has `∂ₓf(0) = 0` is
`O(|x|²)` at the origin. Proof: its value and its two first derivatives vanish at the origin,
`∂ᵧ` because it vanishes on the axis; then `vanishesToOrder_of_words`. -/
private theorem vanishesToOrder_two_of_axis {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 2 f)
    (haxis : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → f x = 0) (hx : (∂[0] f) 0 = 0) :
    VanishesToOrder 2 f := by
  have hd : DifferentiableAt ℝ f 0 := (hf.differentiable (by norm_num)) 0
  refine vanishesToOrder_of_words hf fun l hl ↦ ?_
  match l, hl with
  | [], _ => simpa [iteratedPartialDeriv] using haxis 0 (by simp) (by simp)
  | [a], _ =>
    change (∂[a] f) 0 = 0
    fin_cases a
    · exact hx
    · exact partialDeriv_one_eq_zero_of_axis hd haxis

/-- The jet `ω_x(0)` of a `C²` function is `∂ₓf(0)`. -/
private theorem xDerivAtOrigin_eq_partialDeriv {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 2 f) :
    xDerivAtOrigin f = (∂[0] f) 0 :=
  originLimit_eq ((contDiff_partialDeriv (n := 1) hf 0).continuous.continuousAt)

/-- A corrected odd component `f - f_x(0) χ`, with `f` and `χ` odd in `x₁` and `C²` and
`∂ₓχ(0) = 1`, is `O(|x|²)` at the origin. -/
private theorem vanishesToOrder_two_sub_xDeriv_mul {f χ : ℝ^2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hfo : IsTangentiallyOdd f) (hχ : ContDiff ℝ 2 χ)
    (hχo : ∀ x, χ (coordinateReflection 0 x) = -χ x) (hχ0 : (∂[0] χ) 0 = 1) :
    VanishesToOrder 2 fun x ↦ f x - xDerivAtOrigin f * χ x := by
  have hd : ContDiff ℝ 2 fun x ↦ f x - xDerivAtOrigin f * χ x :=
    hf.sub (contDiff_const.mul hχ)
  refine vanishesToOrder_two_of_axis hd (fun x hx0 hx1 ↦ ?_) ?_
  · refine IsTangentiallyOdd.apply_eq_zero (f := fun x ↦ f x - xDerivAtOrigin f * χ x)
      (fun y hy ↦ ?_) hx0 hx1
    simp only [hfo y hy, hχo y]
    ring
  · rw [PDE.partialDeriv_sub ((hf.differentiable (by norm_num)) 0)
      (((contDiff_const.mul hχ).differentiable (by norm_num)) 0), partialDeriv_const_mul_fun]
    dsimp only
    rw [hχ0, xDerivAtOrigin_eq_partialDeriv hf]
    ring

/-- `x_i x_j = O(|x|²)`. -/
private theorem isBigO_coord_mul_coord (i j : Fin 2) :
    (fun x : ℝ^2 ↦ x i * x j) =O[𝓝 0] fun x ↦ ‖x‖ ^ 2 := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, norm_pow, norm_norm, sq]
  exact mul_le_mul (EuclideanSpace.abs_apply_le_norm x i) (EuclideanSpace.abs_apply_le_norm x j)
    (abs_nonneg _) (norm_nonneg _)

/-- A multiple of `x_i x_j` by a continuous function is `O(|x|²)` at the origin. -/
private theorem vanishesToOrder_two_coord_mul_coord_mul {g : ℝ^2 → ℝ} (hg : Continuous g)
    (i j : Fin 2) (c : ℝ) : VanishesToOrder 2 fun x ↦ x i * x j * c * g x := by
  have hκ : (fun x ↦ c * g x) =O[𝓝 (0 : ℝ^2)] fun _ ↦ (1 : ℝ) :=
    ((continuous_const.mul hg).tendsto 0).isBigO_one ℝ
  have h := (isBigO_coord_mul_coord i j).mul hκ
  simp only [mul_one] at h
  refine (h.congr_left fun x ↦ ?_).mono nhdsWithin_le_nhds
  ring

/-- `χ₁₂ = Δ((x y³/6) χ_ε̂) = x y + O(|x|³) = O(|x|²)`, by
`PDE.laplacian_localizedQuartic_sub_isBigO`. -/
private theorem vanishesToOrder_two_laplacian_modeErrorCorrector :
    VanishesToOrder 2 (laplacian modeErrorCorrector) := by
  change VanishesToOrder 2 (laplacian fun y : ℝ^2 ↦ y 0 * y 1 ^ 3 / 6 * modeErrorCutoff y)
  have h := PDE.laplacian_localizedQuartic_sub_isBigO contDiff_modeErrorCutoff
    modeErrorCutoff_zero
  have h3 : (fun x : ℝ^2 ↦ ‖x‖ ^ 3) =O[𝓝 0] fun x ↦ ‖x‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ^2) one_pos] with x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa using (Metric.mem_ball.1 hx).le
    simp only [norm_pow, norm_norm, one_mul]
    calc ‖x‖ ^ 3 = ‖x‖ ^ 2 * ‖x‖ := by ring
      _ ≤ ‖x‖ ^ 2 * 1 := by gcongr
      _ = ‖x‖ ^ 2 := mul_one _
  refine (((h.trans h3).add (isBigO_coord_mul_coord 0 1)).congr_left fun x ↦ ?_).mono
    nhdsWithin_le_nhds
  ring

/-- `χ₂₂ = x y κ_* κ_* = O(|x|²)`. -/
private theorem vanishesToOrder_two_chi22 :
    VanishesToOrder 2 fun x : ℝ^2 ↦ x 0 * x 1 * modeErrorCutoff x := by
  simpa using vanishesToOrder_two_coord_mul_coord_mul contDiff_modeErrorCutoff.continuous 0 1 1

/-- `χ₃₂ = (x²/2) κ_* κ_* = O(|x|²)`. -/
private theorem vanishesToOrder_two_chi32 :
    VanishesToOrder 2 fun x : ℝ^2 ↦ x 0 ^ 2 / 2 * modeErrorCutoff x := by
  refine (vanishesToOrder_two_coord_mul_coord_mul contDiff_modeErrorCutoff.continuous 0 0
    (1 / 2)).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  ring

/-! ### The two corrections -/

namespace PerturbationState

/-- The first correction of a `C²` state whose components `ω`, `η` are odd in `x₁` and whose `ξ` is
even in `x₁` and vanishes on the vertical axis vanishes to second order at the origin. -/
private theorem firstCorrection_vanishes {W : PerturbationState} (hω : ContDiff ℝ 2 W.omega)
    (hη : ContDiff ℝ 2 W.eta) (hξ : ContDiff ℝ 2 W.xi) (hωo : IsTangentiallyOdd W.omega)
    (hηo : IsTangentiallyOdd W.eta) (hξe : IsTangentiallyEven W.xi)
    (hξa : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → W.xi x = 0) (j : Fin 3) :
    VanishesToOrder 2 (W.firstCorrection.component j) := by
  fin_cases j
  · exact vanishesToOrder_two_sub_xDeriv_mul hω hωo
      (contDiff_streamCorrector.coordinate_laplacian (by simp))
      laplacian_streamCorrector_coordinateReflection partialDeriv_laplacian_streamCorrector_zero
  · exact vanishesToOrder_two_sub_xDeriv_mul hη hηo (contDiff_etaCorrector.of_le (by simp))
      (fun x ↦ by simp only [etaCorrector, modeErrorCutoff_coordinateReflection,
        coordinateReflection_apply_same]; ring)
      partialDeriv_etaCorrector_zero
  · exact vanishesToOrder_two_of_axis hξ hξa
      (hξe.partialDeriv_zero_eq_zero (by simp) (by simp) ((hξ.differentiable (by norm_num)) 0))

end PerturbationState

/-- The second correction vanishes to second order at the origin. -/
private theorem secondCorrection_vanishes (a : Fin 3 → ℝ) (j : Fin 3) :
    VanishesToOrder 2 ((secondCorrection a).component j) := by
  fin_cases j
  · exact vanishesToOrder_two_laplacian_modeErrorCorrector.const_mul_left (a 0)
  · exact vanishesToOrder_two_chi22.const_mul_left (a 1)
  · exact vanishesToOrder_two_chi32.const_mul_left (a 2)

/-- The components `ω`, `η` of the second correction are odd in `x₁`, and `ξ` is even in `x₁` and
vanishes on the vertical axis. -/
private theorem secondCorrection_parity (a : Fin 3 → ℝ) :
    IsTangentiallyOdd (secondCorrection a).omega ∧ IsTangentiallyOdd (secondCorrection a).eta ∧
      IsTangentiallyEven (secondCorrection a).xi ∧
      ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → (secondCorrection a).xi x = 0 := by
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x hx _ ↦ ?_⟩
  · simp only [secondCorrection, laplacian_modeErrorCorrector_coordinateReflection]
    ring
  · simp only [secondCorrection, modeErrorCutoff_coordinateReflection,
      coordinateReflection_apply_same,
      coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)]
    ring
  · simp only [secondCorrection, modeErrorCutoff_coordinateReflection,
      coordinateReflection_apply_same]
    ring
  · simp [secondCorrection, hx]

/-! ### The jets at the origin -/

/-- For a `C²` function the limit at the origin of a second derivative is its value there:
`originLimit (∂ₐ∂_b f) = ∂ₐ∂_b f(0)`. Proof: the second derivative is continuous
(`originLimit_eq`). -/
theorem originLimit_partialDeriv_partialDeriv {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 2 f) (a b : Fin 2) :
    originLimit (∂[a] (∂[b] f)) = iteratedPartialDeriv [a, b] f 0 :=
  originLimit_eq (contDiff_iteratedPartialDeriv_of_le hf [a, b] (by simp)).continuous.continuousAt

/-- A localized quartic vanishes to fourth order: `|(x y³/6) χ| = O(|x|⁴)` for a continuous
cutoff `χ`. -/
theorem isBigO_localizedQuartic {χ : ℝ^2 → ℝ} (hχc : Continuous χ) :
    (fun x : ℝ^2 ↦ x 0 * x 1 ^ 3 / 6 * χ x) =O[𝓝 0] fun x ↦ ‖x‖ ^ 4 := by
  have hχ : χ =O[𝓝 0] fun _ ↦ (1 : ℝ) := (hχc.tendsto 0).isBigO_one ℝ
  have hc : (fun x : ℝ^2 ↦ x 0 * x 1 ^ 3 / 6) =O[𝓝 0] fun x ↦ ‖x‖ ^ 4 := by
    refine IsBigO.of_bound (1 / 6) (Eventually.of_forall fun x ↦ ?_)
    have a0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have a1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    rw [Real.norm_eq_abs, norm_pow, norm_norm]
    have e : |x 0 * x 1 ^ 3 / 6| = |x 0| * |x 1| ^ 3 / 6 := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    rw [e]
    calc |x 0| * |x 1| ^ 3 / 6 ≤ ‖x‖ * ‖x‖ ^ 3 / 6 := by gcongr
      _ = 1 / 6 * ‖x‖ ^ 4 := by ring
  simpa using hc.mul hχ

/-- A function `C²` on the plane that vanishes to fourth order has zero strain at the origin.
Proof: it is `o(|x|²)`, so its second derivatives tend to zero at the origin
(`Boussinesq.IsSmoothToBoundary.tendsto_jets_of_isLittleO` of PDEAtlas). -/
theorem streamStrain_eq_zero_of_isBigO {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 2 f)
    (h : f =O[𝓝 0] fun x ↦ ‖x‖ ^ 4) : streamStrain f = 0 := by
  have hs : Boussinesq.IsSmoothToBoundary 2 f := Boussinesq.IsSmoothToBoundary.of_contDiff hf
  have ho : f =o[𝓝[upperHalfPlane] 0] fun x ↦ ‖x‖ ^ 2 :=
    (h.trans_isLittleO (isLittleO_norm_pow_norm_pow (by norm_num : 2 < 4))).mono
      nhdsWithin_le_nhds
  obtain ⟨-, -, h2⟩ := hs.tendsto_jets_of_isLittleO ho
  rw [streamStrain, mixedDerivAtOrigin, originLimit_eq_of_tendsto (h2 1 0), neg_zero]

/-- The compact quartic contributes no strain at the origin. -/
theorem streamStrain_modeErrorCorrector : streamStrain modeErrorCorrector = 0 :=
  streamStrain_eq_zero_of_isBigO (contDiff_modeErrorCorrector.of_le (by simp))
    (isBigO_localizedQuartic contDiff_modeErrorCutoff.continuous)

/-- The jets at the origin of a sum of states with `C²` components are the sums of the jets. -/
private theorem originJet_add {G₁ G₂ : PerturbationState}
    (h₁ : ∀ j, ContDiff ℝ 2 (G₁.component j)) (h₂ : ∀ j, ContDiff ℝ 2 (G₂.component j)) :
    (G₁ + G₂).originJet = G₁.originJet + G₂.originJet := by
  have e : ∀ f g : ℝ^2 → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 2 g → ∀ a b : Fin 2,
      originLimit (∂[a] (∂[b] (f + g))) =
        originLimit (∂[a] (∂[b] f)) + originLimit (∂[a] (∂[b] g)) := by
    intro f g hf hg a b
    rw [originLimit_partialDeriv_partialDeriv (show ContDiff ℝ 2 (f + g) from hf.add hg),
      originLimit_partialDeriv_partialDeriv hf,
      originLimit_partialDeriv_partialDeriv hg]
    exact congrFun (iteratedPartialDeriv_add_of_contDiff [a, b] (hf.of_le (by simp))
      (hg.of_le (by simp))) 0
  funext j
  fin_cases j
  · exact e _ _ (h₁ 0) (h₂ 0) 0 1
  · exact e _ _ (h₁ 1) (h₂ 1) 0 1
  · exact e _ _ (h₁ 2) (h₂ 2) 0 0

/-- The components of the second correction are smooth. -/
theorem contDiff_secondCorrection (a : Fin 3 → ℝ) (j : Fin 3) :
    ContDiff ℝ 2 ((secondCorrection a).component j) := by
  have hκ : ContDiff ℝ 2 modeErrorCutoff := contDiff_modeErrorCutoff.of_le (by simp)
  have h0 : ContDiff ℝ 2 (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 2 (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  fin_cases j
  · exact contDiff_const.mul contDiff_laplacian_modeErrorCorrector
  · exact contDiff_const.mul ((h0.mul h1).mul hκ)
  · exact contDiff_const.mul (((h0.pow 2).div_const 2).mul hκ)

section GenericCutoff

variable {κ : ℝ^2 → ℝ}

/-- The product rule for a coordinate times a function: `∂ⱼ(xᵢ g) = δᵢⱼ g + xᵢ ∂ⱼg`. -/
private theorem partialDeriv_coord_mul_apply {g : ℝ^2 → ℝ} {x : ℝ^2}
    (hg : DifferentiableAt ℝ g x) (i j : Fin 2) :
    (∂[j] (fun y ↦ y i * g y)) x = (if j = i then 1 else 0) * g x + x i * (∂[j] g) x := by
  have hd : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y i) x :=
    (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).differentiableAt
  rw [PDE.partialDeriv_mul hd hg, partialDeriv_coord]

/-- `∂ₓ∂ᵧΔ((x y³/6) κ)(0) = 1` for a smooth cutoff with `κ(0) = 1`. Proof:
`∂ₓΔ((x y³/6) κ) = y + O(|x|²)` (`PDE.partialDeriv_laplacian_localizedQuartic_sub_isBigO`), so
its `y`-derivative at the origin is `1`, and the derivatives commute. -/
private theorem jet_quartic_zero (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hκ0 : κ 0 = 1) :
    (∂[0] (∂[1] (laplacian fun y : ℝ^2 ↦ y 0 * y 1 ^ 3 / 6 * κ y))) 0 = 1 := by
  set χ := laplacian fun y : ℝ^2 ↦ y 0 * y 1 ^ 3 / 6 * κ y with hχ
  have hq : ContDiff ℝ (⊤ : ℕ∞) fun y : ℝ^2 ↦ y 0 * y 1 ^ 3 / 6 * κ y :=
    ((((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).mul
      (((EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).pow 3)).div_const 6).mul hκ
  have sχ : ContDiff ℝ 2 χ := hq.coordinate_laplacian (by simp)
  have s0 : ContDiff ℝ 1 (∂[0] χ) := contDiff_partialDeriv (n := 1) sχ 0
  have h := PDE.partialDeriv_laplacian_localizedQuartic_sub_isBigO hκ hκ0
  have hv : VanishesToOrder 2 fun x ↦ (∂[0] χ) x - x 1 := h.mono nhdsWithin_le_nhds
  have hd1 : DifferentiableAt ℝ (fun x : ℝ^2 ↦ x 1) 0 :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hd0 : DifferentiableAt ℝ (∂[0] χ) 0 := (s0.differentiable (by norm_num)) 0
  have h1 := (hv.eq_zero_of_two (hd0.sub hd1)).2 1
  rw [PDE.partialDeriv_sub hd0 hd1, partialDeriv_coord] at h1
  rw [partialDeriv_partialDeriv_comm 0 1 (sχ.of_le le_rfl) 0]
  simpa [sub_eq_zero] using h1

/-- `∂ₓ∂ᵧ(x y κ)(0) = 1` for a smooth cutoff with `κ(0) = 1`. Proof: the product rule twice. -/
private theorem jet_xy_mul_zero (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hκ0 : κ 0 = 1) :
    (∂[0] (∂[1] fun x : ℝ^2 ↦ x 0 * x 1 * κ x)) 0 = 1 := by
  set h : ℝ^2 → ℝ := fun y ↦ y 1 * κ y with hh
  have sh : ContDiff ℝ (⊤ : ℕ∞) h :=
    ((EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).mul hκ
  have e1 : (fun x : ℝ^2 ↦ x 0 * x 1 * κ x) = fun x ↦ x 0 * h x := by
    funext x
    simp only [hh]
    ring
  have e2 : ∂[1] (fun x : ℝ^2 ↦ x 0 * h x) = fun x ↦ x 0 * (∂[1] h) x := by
    funext x
    rw [partialDeriv_coord_mul_apply ((sh.differentiable (by simp)) x)]
    simp
  have sh1 : ContDiff ℝ (⊤ : ℕ∞) (∂[1] h) := sh.partialDeriv (k := (⊤ : ℕ∞)) 1
  rw [e1, e2, partialDeriv_coord_mul_apply ((sh1.differentiable (by simp)) 0), hh,
    partialDeriv_coord_mul_apply ((hκ.differentiable (by simp)) 0), hκ0]
  simp

/-- `∂ₓ²((x²/2) κ)(0) = 1` for a smooth cutoff with `κ(0) = 1`. Proof: the product rule twice. -/
private theorem jet_sq_half_mul_zero (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hκ0 : κ 0 = 1) :
    (∂[0] (∂[0] fun x : ℝ^2 ↦ x 0 ^ 2 / 2 * κ x)) 0 = 1 := by
  set h : ℝ^2 → ℝ := fun y ↦ y 0 / 2 * κ y with hh
  have sh : ContDiff ℝ (⊤ : ℕ∞) h :=
    (((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).div_const 2).mul hκ
  have e1 : (fun x : ℝ^2 ↦ x 0 ^ 2 / 2 * κ x) = fun x ↦ x 0 * h x := by
    funext x
    simp only [hh]
    ring
  have e2 : ∂[0] (fun x : ℝ^2 ↦ x 0 * h x) = fun x ↦ h x + x 0 * (∂[0] h) x := by
    funext x
    rw [partialDeriv_coord_mul_apply ((sh.differentiable (by simp)) x)]
    simp
  have sh0 : ContDiff ℝ (⊤ : ℕ∞) (∂[0] h) := sh.partialDeriv (k := (⊤ : ℕ∞)) 0
  have hh' : h = fun y ↦ y 0 * (κ y / 2) := by
    funext y
    simp only [hh]
    ring
  have hx0 : DifferentiableAt ℝ (fun x : ℝ^2 ↦ x 0) 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hd : DifferentiableAt ℝ (fun x : ℝ^2 ↦ x 0 * (∂[0] h) x) 0 :=
    hx0.mul ((sh0.differentiable (by simp)) 0)
  rw [e1, e2, PDE.partialDeriv_add ((sh.differentiable (by simp)) 0) hd,
    partialDeriv_coord_mul_apply ((sh0.differentiable (by simp)) 0), hh',
    partialDeriv_coord_mul_apply (((hκ.div_const 2).differentiable (by simp)) 0), hκ0]
  norm_num

end GenericCutoff

/-- **The jets of the second correction** `a ∘ χ_·2` at the origin are its amplitudes `a`:
`∂ₓ∂ᵧχ₁₂(0) = ∂ₓ∂ᵧχ₂₂(0) = ∂ₓ²χ₃₂(0) = 1`, Part II (3.17). Proof: the components are smooth, so
the jets are the second derivatives at the origin, which the product rule gives. -/
theorem originJet_secondCorrection (a : Fin 3 → ℝ) : (secondCorrection a).originJet = a := by
  have c := contDiff_secondCorrection a
  have e : ∀ (j : Fin 3) (b : Fin 2) (f : ℝ^2 → ℝ), ContDiff ℝ 2 f →
      (secondCorrection a).component j = (fun x ↦ a j * f x) →
      originLimit (∂[0] (∂[b] ((secondCorrection a).component j))) = a j * (∂[0] (∂[b] f)) 0 := by
    intro j b f hf hj
    rw [originLimit_partialDeriv_partialDeriv (c j), hj]
    change (∂[0] (∂[b] fun x ↦ a j * f x)) 0 = _
    rw [partialDeriv_const_mul_fun, partialDeriv_const_mul_fun]
  have hκ : ContDiff ℝ 2 modeErrorCutoff := contDiff_modeErrorCutoff.of_le (by simp)
  have h0 : ContDiff ℝ 2 (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 2 (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  funext j
  fin_cases j
  · refine (e 0 1 _ contDiff_laplacian_modeErrorCorrector rfl).trans ?_
    rw [show (∂[0] (∂[1] (laplacian modeErrorCorrector))) 0 = 1 from
      jet_quartic_zero contDiff_modeErrorCutoff modeErrorCutoff_zero]
    exact mul_one _
  · refine (e 1 1 _ ((h0.mul h1).mul hκ) rfl).trans ?_
    rw [jet_xy_mul_zero contDiff_modeErrorCutoff modeErrorCutoff_zero]
    exact mul_one _
  · refine (e 2 0 _ (((h0.pow 2).div_const 2).mul hκ) rfl).trans ?_
    rw [jet_sq_half_mul_zero contDiff_modeErrorCutoff modeErrorCutoff_zero]
    exact mul_one _

namespace FiniteRankData

variable (D : FiniteRankData)

/-- Before the stopping time `F̂_m(t)` is the first correction of the computed part plus the second
correction. -/
theorem solution_eq_of_lt {m : D.Mode} {t : ℝ} (h : t < D.stoppingTime m) :
    D.solution m t = (D.computedRaw m t).firstCorrection + secondCorrection (D.amplitude m t) := by
  simp only [solution, h, ↓reduceIte, raw, tail]

/-- After the stopping time `F̂_m(t)` is the second correction. -/
theorem solution_eq_of_le {m : D.Mode} {t : ℝ} (h : D.stoppingTime m ≤ t) :
    D.solution m t = secondCorrection (D.amplitude m t) := by
  simp only [solution, not_lt.2 h, ↓reduceIte, tail, zero_add]

/-- After the stopping time the jets of `F̂_m(t)` at the origin are the amplitudes. -/
theorem originJet_solution_of_le {m : D.Mode} {t : ℝ} (h : D.stoppingTime m ≤ t) :
    (D.solution m t).originJet = D.amplitude m t := by
  rw [D.solution_eq_of_le h, originJet_secondCorrection]

/-- The stream of the correction has no strain: `c_ω(a₁ φ₂) = 0`, Part II (3.18), since
`(x y³/6) κ_* κ_* = O(|x|⁴)`. -/
theorem streamStrain_tailStream (m : D.Mode) (t : ℝ) : streamStrain (D.tailStream m t) = 0 := by
  have e : D.tailStream m t = fun x ↦ -D.amplitude m t 0 * modeErrorCorrector x := by
    funext x
    simp only [tailStream]
    ring
  rw [e]
  refine streamStrain_eq_zero_of_isBigO
    (contDiff_const.mul (contDiff_modeErrorCorrector.of_le (by simp))) ?_
  exact (isBigO_localizedQuartic contDiff_modeErrorCutoff.continuous).const_mul_left _

/-- Before the stopping time the strain of the stream of `F̂_m(t)` is that of its numerical part,
`c_ω(Ŵ^{(1)} + a₁ χ₁₂) = c_ω(Ŵ^{(1)})` (Part II, Section 3.5), when the stream of `F̂_m(t)` is
`C²` on the closed upper half-plane. Proof: the linearity of the strain and
`streamStrain_tailStream`. -/
theorem streamStrain_solutionStream_of_lt {m : D.Mode} {t : ℝ} (h : t < D.stoppingTime m)
    (hψ : ContDiffOn ℝ 2 (D.solutionStream m t) {x | 0 ≤ x 1}) :
    streamStrain (D.solutionStream m t) = streamStrain (D.rawStream m t) := by
  have hs : D.solutionStream m t = D.rawStream m t + D.tailStream m t := by
    simp only [solutionStream, h, ↓reduceIte]
  have ht : ContDiff ℝ 2 (D.tailStream m t) := by
    have e : D.tailStream m t = fun x ↦ -(D.amplitude m t 0 * modeErrorCorrector x) := by
      funext x
      simp only [tailStream]
    rw [e]
    exact (contDiff_const.mul (contDiff_modeErrorCorrector.of_le (by simp))).neg
  have hr : D.rawStream m t =
      ∑ k : Fin 2, (![1, -1] : Fin 2 → ℝ) k • ![D.solutionStream m t, D.tailStream m t] k := by
    rw [Fin.sum_univ_two, hs]
    funext x
    simp
  rw [hr, streamStrain_sum_smul _ _ _ fun k _ ↦ by
    fin_cases k
    · exact hψ
    · exact ht.contDiffOn]
  simp [Fin.sum_univ_two, streamStrain_tailStream]

/-- After the stopping time the stream of `F̂_m(t)` has no strain. -/
theorem streamStrain_solutionStream_of_le {m : D.Mode} {t : ℝ} (h : D.stoppingTime m ≤ t) :
    streamStrain (D.solutionStream m t) = 0 := by
  simp only [solutionStream, not_lt.2 h, ↓reduceIte, zero_add, streamStrain_tailStream]

end FiniteRankData

namespace SpaceTimeSpec

variable {P : FrozenProfile} {D : FiniteRankData} {b : SpaceTimeBudget D}

/-- Before the stopping time the components of the computed part are `C²`. Proof: each is the
component of `F̂_m(t)`, which is `C⁴` (`SpaceTimeSpec.regular`), minus the second correction plus
a multiple of a corrector of the first, which are smooth. -/
private theorem contDiff_computedRaw (h : SpaceTimeSpec P D b) {m : D.Mode} {t : ℝ} (ht : 0 ≤ t)
    (hT : t < D.stoppingTime m) :
    ContDiff ℝ 2 (D.computedRaw m t).omega ∧ ContDiff ℝ 2 (D.computedRaw m t).eta ∧
      ContDiff ℝ 2 (D.computedRaw m t).xi := by
  set W := D.computedRaw m t
  set a := D.amplitude m t
  have hs := D.solution_eq_of_lt hT
  have hr : ∀ j, ContDiff ℝ 2 ((D.solution m t).component j) := fun j ↦
    (h.regular m t j ht).1.of_le (by norm_num)
  have hS : ContDiff ℝ 2 (laplacian streamCorrector) :=
    contDiff_streamCorrector.coordinate_laplacian (by simp)
  have hE : ContDiff ℝ 2 etaCorrector := contDiff_etaCorrector.of_le (by simp)
  have hκ : ContDiff ℝ 2 modeErrorCutoff := contDiff_modeErrorCutoff.of_le (by simp)
  have h0 : ContDiff ℝ 2 (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 2 (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  refine ⟨?_, ?_, ?_⟩
  · have e : W.omega = fun x ↦ (D.solution m t).omega x + xDerivAtOrigin W.omega *
        laplacian streamCorrector x - a 0 * laplacian modeErrorCorrector x := by
      funext x
      rw [hs]
      simp only [PerturbationState.add_omega, Pi.add_apply, PerturbationState.firstCorrection,
        secondCorrection]
      ring
    rw [e]
    exact ((hr 0).add (contDiff_const.mul hS)).sub
      (contDiff_const.mul contDiff_laplacian_modeErrorCorrector)
  · have e : W.eta = fun x ↦ (D.solution m t).eta x + xDerivAtOrigin W.eta * etaCorrector x -
        a 1 * (x 0 * x 1 * modeErrorCutoff x) := by
      funext x
      rw [hs]
      simp only [PerturbationState.add_eta, Pi.add_apply, PerturbationState.firstCorrection,
        secondCorrection]
      ring
    rw [e]
    exact ((hr 1).add (contDiff_const.mul hE)).sub (contDiff_const.mul ((h0.mul h1).mul hκ))
  · have e : W.xi = fun x ↦ (D.solution m t).xi x - a 2 * (x 0 ^ 2 / 2 * modeErrorCutoff x) := by
      funext x
      rw [hs]
      simp only [PerturbationState.add_xi, Pi.add_apply, PerturbationState.firstCorrection,
        secondCorrection]
      ring
    rw [e]
    exact (hr 2).sub (contDiff_const.mul (((h0.pow 2).div_const 2).mul hκ))

/-- **Part I (4.22a), symmetry**: the components `ω̂` and `η̂` of `F̂_m(t)` are odd in `x₁`. Proof:
before the stopping time `F̂_m(t)` is the sum of the two corrections of the computed part, which is
odd by `SpaceTimeSpec.computedRaw_parity`, and the correctors are odd; after it, the second
correction alone. -/
theorem odd (h : SpaceTimeSpec P D b) (m : D.Mode) (t : ℝ) (ht : 0 ≤ t) :
    IsTangentiallyOdd (D.solution m t).omega ∧ IsTangentiallyOdd (D.solution m t).eta := by
  obtain ⟨hω₂, hη₂, -, -⟩ := secondCorrection_parity (D.amplitude m t)
  rcases lt_or_ge t (D.stoppingTime m) with hT | hT
  · obtain ⟨hω, hη, -, -⟩ := h.computedRaw_parity m t ht hT
    rw [D.solution_eq_of_lt hT]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [PerturbationState.add_omega, Pi.add_apply, PerturbationState.firstCorrection,
        hω x hx, laplacian_streamCorrector_coordinateReflection, hω₂ x hx]
      ring
    · simp only [PerturbationState.add_eta, Pi.add_apply, PerturbationState.firstCorrection,
        hη x hx, hη₂ x hx, etaCorrector, modeErrorCutoff_coordinateReflection,
        coordinateReflection_apply_same]
      ring
  · rw [D.solution_eq_of_le hT]
    exact ⟨hω₂, hη₂⟩

/-- **Part I (4.22a), symmetry**: the component `ξ̂` of `F̂_m(t)` is even in `x₁` and vanishes on
the vertical axis. Proof: as for `SpaceTimeSpec.odd`; the first correction does not change `ξ`. -/
theorem even (h : SpaceTimeSpec P D b) (m : D.Mode) (t : ℝ) (ht : 0 ≤ t) :
    IsTangentiallyEven (D.solution m t).xi ∧
      ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → (D.solution m t).xi x = 0 := by
  obtain ⟨-, -, hξ₂, ha₂⟩ := secondCorrection_parity (D.amplitude m t)
  rcases lt_or_ge t (D.stoppingTime m) with hT | hT
  · obtain ⟨-, -, hξ, ha⟩ := h.computedRaw_parity m t ht hT
    rw [D.solution_eq_of_lt hT]
    refine ⟨fun x hx ↦ ?_, fun x hx0 hx1 ↦ ?_⟩
    · simp only [PerturbationState.add_xi, Pi.add_apply, PerturbationState.firstCorrection,
        hξ x hx, hξ₂ x hx]
    · simp only [PerturbationState.add_xi, Pi.add_apply, PerturbationState.firstCorrection,
        ha x hx0 hx1, ha₂ x hx0 hx1, add_zero]
  · rw [D.solution_eq_of_le hT]
    exact ⟨hξ₂, ha₂⟩

/-- **Part I (4.22a), vanishing**: each component of `F̂_m(t)` vanishes to second order at the
origin, `F̂_m(t) = O(|x|²)`. Proof: before the stopping time the first correction of the computed
part, which is `C²` and has the parity of `SpaceTimeSpec.computedRaw_parity`, vanishes to second
order, since its value and first derivatives vanish at the origin; the second correction is
`O(|x|²)` at every time. -/
theorem vanishes (h : SpaceTimeSpec P D b) (m : D.Mode) (t : ℝ) (j : Fin 3) (ht : 0 ≤ t) :
    VanishesToOrder 2 ((D.solution m t).component j) := by
  have h₂ := secondCorrection_vanishes (D.amplitude m t) j
  rcases lt_or_ge t (D.stoppingTime m) with hT | hT
  · obtain ⟨hω, hη, hξ, ha⟩ := h.computedRaw_parity m t ht hT
    obtain ⟨cω, cη, cξ⟩ := contDiff_computedRaw h ht hT
    have h₁ := PerturbationState.firstCorrection_vanishes cω cη cξ hω hη hξ ha j
    rw [D.solution_eq_of_lt hT]
    have := h₁.add h₂
    fin_cases j <;> exact this
  · rw [D.solution_eq_of_le hT]
    exact h₂

/-- Before the stopping time the jets of `F̂_m(t)` at the origin are those of its numerical part
plus the amplitudes, `D²F̂_m(t) = D²Ŵ^{(1)}(t) + a_m(t)`. Proof: the components of the two
corrections are `C²` (the first is `F̂_m(t)` minus the second, which is smooth), so the jets add,
and those of the second correction are its amplitudes (`originJet_secondCorrection`). -/
theorem originJet_solution_of_lt (h : SpaceTimeSpec P D b) {m : D.Mode} {t : ℝ} (ht : 0 ≤ t)
    (hT : t < D.stoppingTime m) :
    (D.solution m t).originJet = (D.raw m t).originJet + D.amplitude m t := by
  have hs := D.solution_eq_of_lt hT
  have hraw : D.raw m t = (D.computedRaw m t).firstCorrection := by
    simp only [FiniteRankData.raw]
  have h₂ := contDiff_secondCorrection (D.amplitude m t)
  have h₁ : ∀ j, ContDiff ℝ 2 ((D.computedRaw m t).firstCorrection.component j) := by
    intro j
    have e : (D.computedRaw m t).firstCorrection.component j =
        (D.solution m t).component j - (secondCorrection (D.amplitude m t)).component j := by
      rw [hs]
      funext x
      fin_cases j <;> simp
    rw [e]
    exact ((h.regular m t j ht).1.of_le (by norm_num)).sub (h₂ j)
  rw [hs, originJet_add h₁ h₂, originJet_secondCorrection, hraw]

end SpaceTimeSpec

namespace SpaceTimeCertificates

variable {P : FrozenProfile} {D : FiniteRankData} {sd : ℝ} {b : SpaceTimeBudget D}

/-- **Part I (4.22b) at time zero, the jets**: `F̂_m(0)` has the jets at the origin of the range
of its mode, `D²F̂_m(0) = D²F̄_m(0)`. Proof: the stopping time is positive, so the jets of `F̂_m(0)`
are those of the first correction plus the amplitudes (`SpaceTimeSpec.originJet_solution_of_lt`),
which at time zero are `D²F̄_m(0) - D²F̂_m^{(1)}(0)` (`SpaceTimeCertificates.amplitude_zero`). -/
theorem originJet_solution_zero (h : SpaceTimeCertificates P D sd b) (m : D.Mode) :
    (D.solution m 0).originJet = (D.range P m).originJet := by
  rw [h.originJet_solution_of_lt le_rfl (h.stoppingTime_pos m), h.amplitude_zero m]
  simp only [FiniteRankData.raw]
  abel

/-- **Part I (4.22b) at time zero for a mode whose range has no jets**: if `D²F̄_m(0) = 0`, then
`F̂_m(0) = O(|x|³)`. The ranges of the velocity modes have no jets
(`FrozenProfile.Spec.originJet_modeRange_eq_zero`). Proof: `F̂_m(0)` is `C⁴`, has the symmetry
of the perturbation and vanishes to second order (4.22a), so each component is its quadratic
jet at the origin plus `O(|x|³)` (`PerturbationState.hasQuadraticJet`), and its jets are those of
`F̄_m` (`originJet_solution_zero`), which vanish. -/
theorem vanishesToOrder_solution_zero (h : SpaceTimeCertificates P D sd b) {m : D.Mode}
    (h0 : (D.range P m).originJet = 0) (j : Fin 3) :
    VanishesToOrder 3 ((D.solution m 0).component j) := by
  set G := D.solution m 0
  have hC4 : ∀ j, ContDiff ℝ 4 (G.component j) := fun j ↦ (h.regular m 0 j le_rfl).1
  have hHU : UniqueDiffWithinAt ℝ {x : ℝ^2 | 0 ≤ x 1} 0 :=
    PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1 0 (by simp)
  have hpw0 : ∀ j, partialDerivWithin 0 (G.component j) {x | 0 ≤ x 1} 0 = 0 := fun j ↦ by
    have hd := (hC4 j).differentiable (by norm_num) 0
    rw [hd.partialDerivWithin_eq 0 hHU]
    exact ((h.vanishes m 0 j le_rfl).eq_zero_of_two hd).2 0
  obtain ⟨hω, hη⟩ := h.odd m 0 le_rfl
  obtain ⟨hξ, hξa⟩ := h.even m 0 le_rfl
  have hjet := PerturbationState.hasQuadraticJet (G := G)
    (fun j ↦ ((hC4 j).of_le (by norm_num)).contDiffOn) hω hη hξ hξa (hpw0 0) (hpw0 1) j
  rw [show G.originJet = 0 from (h.originJet_solution_zero m).trans h0] at hjet
  simpa using hjet.value

end SpaceTimeCertificates

end Boussinesq.BoundaryBlowup
