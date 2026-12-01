/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialSharpSymbol
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Assembly
import PDE.Analysis.Order.MinMax
import PDE.Analysis.Scalar.Inequalities
import PDE.Analysis.Scalar.Sums

/-!
# The sharp pointwise bound of the stretch term, summed over the modes

At a point the stretch term couples each mode to the modes shifted by the harmonics of the given
field. The main result is `Breakdown.CertCell.Assembly.Internal.Sharp.point_bound`: if the strain
and the vorticity gradient of the field are bounded on the circle through the point, the double sum
of `Re ⟨X_ι, T_α X_{ι-α}⟩` is at least minus the sum of the losses `pointLoss`. Here `X` is any
family of mode vectors with summable squares.
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharp` uses it for the sharp stage and
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretch` for the exterior of the mesh.

## Motivation

At a point of the half plane the stretch term couples each mode of a field to the modes
shifted by the harmonics of the given field. The sharp stage and the treatment of the
exterior of the mesh need a lower bound of the whole double sum by a sum of losses of the
single modes, with the constant `√(7/2)`. This module proves it. It serves the cell layer
(question `unforced`), in the potential stage of the assembly and in the exterior part.

## The idea

The vorticity gradient of the given field at the point splits into its mean over time and
angle and the rest, the wave part. The mean part couples each mode to itself, and its form
at a mode is bounded with the bound `g₀` of the mean; this gives the term
`√(7/2) g₀ |g| |a|` of the loss. The rest of the coupling is, at each time and angle, a
matrix built from the modes of the strain and of the wave part (`waveSymbol`). At each time
and angle the sharp bound of the stretch form, with the strain bound `λ` and the bound `g_w`
of the wave part, and Young's inequality with the length `ℓ` give that this matrix is
bounded below, as a quadratic form, by minus a loss matrix (`symbol_point`). A lower bound
of the matrix at all times and angles passes to the double sum over the modes with its
coefficients. The bounds `λ` and `g_w` may depend on the mode; the proof uses their infima
for the symbol. The sums over infinitely many modes converge because the squares of the
modes are summable.

## Main results

* **general lemma** `Breakdown.CertCell.Assembly.Internal.Sharp.point_bound`: let `m ≥ 1`, let `S`
  be a finite set of harmonics and `H` the set of labels with harmonics in `S`. Let the
  frame gradient and the frame second derivative of the field `W` at the point `y₀` be the
  sums over `S` of their modes times phases, and let the second derivative be symmetric.
  Let `λ_ι` bound the strain form on the circle through `y₀`, `g₀_ι` the mean of the
  vorticity gradient as an operator, and `g_w_ι` the vorticity gradient minus its mean, all
  bounded by `C`, with `g₀_ι, g_w_ι ≥ 0` and `ℓ > 0`. Then for every family `X` of mode
  vectors with summable squares,
  `-∑' ι, pointLoss (λ_ι) (g₀_ι) (g_w_ι) ℓ (X ι) ≤ ∑' ι, ∑ α ∈ H, Re ⟨X_ι, T_α X_{ι-α}⟩`,
  where `T_α` is `tripleMatrix` at the modes `α` of the gradient and second derivative.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.Sharp.symbol_point`: under the same
  expansions, with one strain bound and one bound of the wave part, at every time and angle
  the quadratic form of the symbol is at least minus the form of the loss matrix with
  coefficients `λ`, `(√(7/2)/2) K ℓ` and `(√(7/2)/2) K/ℓ`.
* **definition** `Breakdown.CertCell.Assembly.Internal.Sharp.pointLoss`: the loss
  `λ |curl g|² + √(7/2) g₀ |g| |a| + (√(7/2)/2) g_w (ℓ |g|² + |a|²/ℓ)` of a mode vector.
* **definition** `Breakdown.CertCell.Assembly.Internal.Sharp.meanSecondDeriv`,
  `Breakdown.CertCell.Assembly.Internal.Sharp.waveSecondDeriv`,
  `Breakdown.CertCell.Assembly.Internal.Sharp.waveSymbol`: the real part of the zero mode of
  the second derivative, the modes with the zero mode removed, and the matrices of the
  stretch form at the modes of the gradient and of this wave part.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.Sharp.mean_real`: under the expansion of
  the second derivative, the zero mode of the vorticity gradient is the real matrix
  `curlGradReal` of the mean second derivative.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.Sharp.curl_le`,
  `Breakdown.CertCell.Assembly.Internal.Sharp.grad_le`,
  `Breakdown.CertCell.Assembly.Internal.Sharp.vel_le`: the squares of the curl, of the
  gradient part and of the velocity part of `U` are at most fixed constants times `|U|²`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.Sharp.summable_of_cnorm`,
  `Breakdown.CertCell.Assembly.Internal.Sharp.summable_shift_sesq`: a family bounded by a
  constant times the squares of a square summable family is summable; so are the real parts
  of `⟨X_ι, M X_{ι-α}⟩`.

There are 6 further lemmas: `labelHarmonic_zero_iff`, `sum_drop_zero`, `loss_bound`,
`cnormSq_nonneg'`, `tripleMatrix_zero_zero` and `sesq12_zero_matrix`.

## Relations

The bound at one time and angle is `Breakdown.CertCell.Assembly.Internal.Sharp.triple_lower`
and the passage from the symbol to the double sum is
`Breakdown.CertCell.Assembly.Internal.Sharp.symbolForm_lower`, both reached through
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharpSymbol`. The theorem
`Breakdown.CertCell.Assembly.Internal.Sharp.point_bound` is used by
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharp` for the sharp stage and by
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretch` for the exterior of the mesh;
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharpLeaf` uses the loss and the three
bounds of the parts.

## What stays open

Nothing: the bound is proved for every field with the stated expansions and bounds. That the
given field of a cell system has them is a hypothesis elsewhere.
-/

open PDE.Analysis

@[expose] public section

open scoped ComplexConjugate
open Filter Topology Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

namespace Sharp

open Bridge Bridge.Internal.MeanStretch Coercive.StretchInternal Coercive.Internal.ModeRotation CellCalculus

theorem loss_bound (M : Matrix (Fin 12) (Fin 12) ℂ) (U : Fin 12 → ℂ) :
    |(sesq12 M U U).re| ≤ 2 * (∑ i, ∑ j, ‖M i j‖) * cnormSq U := by
  have h := re_sesq_le M U U
  linarith

theorem curl_le (U : Fin 12 → ℂ) : cnormSq (curlOfGrad (gradOf U)) ≤ 2 * (∑ i, ∑ j, ‖curlPairMatrix i j‖) * cnormSq U := by
  rw [← re_sesq12_curlPairMatrix]
  exact (le_abs_self _).trans (loss_bound _ _)

theorem grad_le (U : Fin 12 → ℂ) : cnormSq (gradOf U) ≤ 2 * (∑ i, ∑ j, ‖gradDiag i j‖) * cnormSq U := by
  rw [← re_sesq12_gradDiag]
  exact (le_abs_self _).trans (loss_bound _ _)

theorem vel_le (U : Fin 12 → ℂ) : cnormSq (velOf U) ≤ 2 * (∑ i, ∑ j, ‖velDiag i j‖) * cnormSq U := by
  rw [← re_sesq12_velDiag]
  exact (le_abs_self _).trans (loss_bound _ _)

def meanSecondDeriv (S : Finset (ℤ × ℤ)) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (y0 : Space) :
    Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun a b c => if (0 : ℤ × ℤ) ∈ S then (modeSecondDeriv 0 HW 0 y0 (a, b, c)).re else 0

def waveSecondDeriv (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (β : ℤ × ℤ) (y0 : Space) :
    Fin 3 × Fin 3 × Fin 3 → ℂ :=
  if β = 0 then 0 else modeSecondDeriv β HW 0 y0

def waveSymbol (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (y0 : Space) : ℤ × ℤ → Matrix (Fin 12) (Fin 12) ℂ :=
  fun β => tripleMatrix (modeGrad β (gradField W) 0 y0) (waveSecondDeriv HW β y0)

/-- At every time and angle, the wave symbol is bounded below by minus the loss matrix, as a
quadratic form. The loss matrix has coefficients `lamS`, `(1/2) √(7/2) KS ℓ` and
`(1/2) √(7/2) KS / ℓ`, where `lamS` bounds the strain form on the circle through `y0` and `KS`
bounds the vorticity gradient minus the frame map of its mean, and the gradient and second
derivative of `W` have their expansions in phases at `y0`. The proof is `symbol_lower` applied to
the frame gradient and to the frame second derivative minus its mean, with the hypotheses moved to
the rotating frame by `strain_frame` and `wave_frame`. -/
theorem symbol_point (S : Finset (ℤ × ℤ)) (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (y0 : Space)
    (hE1 : ∀ τ φ a b, ((fibGrad (gradField W) y0 τ φ a b : ℝ) : ℂ)
      = ∑ β ∈ S, phase β τ φ * modeGrad β (gradField W) 0 y0 (a, b))
    (hE2 : ∀ τ φ a b c, ((frameSecondDeriv HW y0 τ φ a b c : ℝ) : ℂ) = ∑ β ∈ S, phase β τ φ * modeSecondDeriv β HW 0 y0 (a, b, c))
    (hV : ∀ τ φ j l, fibGrad (fun σ y => CoerciveWeak.vortGradMap (HW σ y)) y0 τ φ j l
      = curlGradReal (frameSecondDeriv HW y0 τ φ) j l)
    (hsym : ∀ σ y u w, HW σ y u w = HW σ y w u) (x0 : Fin 3 → Fin 3 → ℝ)
    (hx0 : ∀ a c, x0 a c = curlGradReal (meanSecondDeriv S HW y0) a c) (lamS KS ℓ : ℝ) (hℓ : 0 < ℓ) (hKS0 : 0 ≤ KS)
    (hstrain : ∀ τ φ (u : Space), inner ℝ u (gradField W τ (axialRot φ y0) u) ≤ lamS * ‖u‖ ^ 2)
    (hwave : ∀ τ φ (u : Space), ‖CoerciveWeak.vortGradMap (HW τ (axialRot φ y0)) u
      - CellMatField.frameMap φ x0 u‖ ≤ KS * ‖u‖)
    (σ θ : ℝ) (U : Fin 12 → ℂ) :
    -(sesq12 (lossMatrix lamS ((1 / 2) * Real.sqrt (7 / 2) * KS * ℓ) ((1 / 2) * Real.sqrt (7 / 2) * KS / ℓ)) U U).re
      ≤ (sesq12 (symbolAt S (waveSymbol W HW y0) σ θ) U U).re := by
  unfold symbolAt waveSymbol
  refine symbol_lower S (fun β => wavePhase β σ θ) (fun β => modeGrad β (gradField W) 0 y0) (fun β => waveSecondDeriv HW β y0)
    (fibGrad (gradField W) y0 σ θ) (fun a b c => frameSecondDeriv HW y0 σ θ a b c - meanSecondDeriv S HW y0 a b c)
    ?_ ?_ lamS KS ℓ ?_ ?_ hKS0 ?_ hℓ U
  · funext ij
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hE1 σ θ ij.1 ij.2]
    rfl
  · funext ijl
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, waveSecondDeriv]
    have e : ∀ β, (if β = 0 then (0 : Fin 3 × Fin 3 × Fin 3 → ℂ) else modeSecondDeriv β HW 0 y0) ijl
        = if β = 0 then 0 else modeSecondDeriv β HW 0 y0 ijl := by
      intro β; split_ifs <;> rfl
    simp only [e]
    rw [sum_mul_ite_zero_eq_sum_sub S (fun β => wavePhase β σ θ) (fun β => modeSecondDeriv β HW 0 y0 ijl)]
    have e2 : ∑ β ∈ S, wavePhase β σ θ * modeSecondDeriv β HW 0 y0 ijl
        = ((frameSecondDeriv HW y0 σ θ ijl.1 ijl.2.1 ijl.2.2 : ℝ) : ℂ) := by
      rw [hE2 σ θ ijl.1 ijl.2.1 ijl.2.2]
      rfl
    rw [e2, wavePhase_zero, one_mul]
    unfold meanSecondDeriv
    split_ifs with h0
    · rw [modeSecondDeriv_zero_real HW y0 ijl.1 ijl.2.1 ijl.2.2]
      simp only [Complex.ofReal_re]
      push_cast
      ring
    · push_cast
      ring
  · exact strain_frame _ θ lamS (hstrain σ θ)
  · refine curlGradReal_trace _ fun b k a => ?_
    simp only [meanSecondDeriv]
    rw [frameSecondDeriv_symm HW hsym, modeSecondDeriv_symm 0 HW hsym]
  · intro x
    have e : curlGradReal (fun a b c => frameSecondDeriv HW y0 σ θ a b c - meanSecondDeriv S HW y0 a b c)
        = fun a c => axialRot (-θ) (CoerciveWeak.vortGradMap (HW σ (axialRot θ y0)) (axialRot θ (unitVector c))) a
          - x0 a c := by
      funext a c
      rw [curlGradReal_sub, hx0, ← hV]
      rfl
    rw [e]
    exact wave_frame _ θ KS x0 hKS0 (hwave σ θ) x

/-- The loss `λ |curl g|² + √(7/2) g₀ |g| |a| + (√(7/2)/2) g_w (ℓ |g|² + |a|²/ℓ)` of a mode vector
`U`. Here `g = gradOf U` is its gradient part, `a = velOf U` its velocity part, and `λ`, `g₀`, `g_w`
are the arguments `lam`, `g0`, `gw`. -/
def pointLoss (lam g0 gw ℓ : ℝ) (U : Fin 12 → ℂ) : ℝ :=
  lam * cnormSq (curlOfGrad (gradOf U))
    + Real.sqrt (7 / 2) * g0 * Real.sqrt (cnormSq (gradOf U)) * Real.sqrt (cnormSq (velOf U))
    + (1 / 2) * Real.sqrt (7 / 2) * gw * (ℓ * cnormSq (gradOf U) + cnormSq (velOf U) / ℓ)

theorem summable_of_cnorm {X : ℤ × ℤ → Fin 12 → ℂ} (hX : Summable fun ι => cnormSq (X ι)) (f : ℤ × ℤ → ℝ) (C : ℝ)
    (hf : ∀ ι, |f ι| ≤ C * cnormSq (X ι)) : Summable f :=
  Summable.of_norm_bounded (hX.mul_left C) fun ι => by rw [Real.norm_eq_abs]; exact hf ι

theorem summable_shift_sesq {X : ℤ × ℤ → Fin 12 → ℂ} (hX : Summable fun ι => cnormSq (X ι))
    (M : Matrix (Fin 12) (Fin 12) ℂ) (α : ℤ × ℤ) :
    Summable fun ι => (sesq12 M (X ι) (X (ι - α))).re := by
  have hXs : Summable fun ι => cnormSq (X (ι - α)) := by
    have h := hX.comp_injective (sub_left_injective (b := α))
    exact h
  refine Summable.of_norm_bounded ((hX.add hXs).mul_left (∑ i, ∑ j, ‖M i j‖)) fun ι => ?_
  rw [Real.norm_eq_abs]
  exact re_sesq_le _ _ _

theorem tripleMatrix_zero_zero : tripleMatrix 0 0 = 0 := by
  ext i j
  show (pairForm 0 0 (slotL (Pi.single j 1)) (slotL (Pi.single i 1))
      + pairForm 0 0 (slotL (Pi.single i 1)) (slotL (Pi.single j 1))) / 2 = 0
  rw [pairForm_zero_W, pairForm_zero_W]
  simp

/-- Under two hypotheses at a point `y0`, the zero mode of the vorticity gradient of `HW` is the
real matrix `curlGradReal (meanSecondDeriv S HW y0)`. The first writes `frameSecondDeriv HW y0 τ φ`
as the sum over `β ∈ S` of `phase β τ φ` times `modeSecondDeriv β HW 0 y0`. The second says that
`fibGrad` of the vorticity gradient `CoerciveWeak.vortGradMap (HW σ y)` at `y0` equals
`curlGradReal (frameSecondDeriv HW y0 τ φ)`. -/
theorem mean_real (S : Finset (ℤ × ℤ)) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (y0 : Space)
    (hE2 : ∀ τ φ a b c, ((frameSecondDeriv HW y0 τ φ a b c : ℝ) : ℂ) = ∑ β ∈ S, phase β τ φ * modeSecondDeriv β HW 0 y0 (a, b, c))
    (hV : ∀ τ φ j l, fibGrad (fun σ y => CoerciveWeak.vortGradMap (HW σ y)) y0 τ φ j l
      = curlGradReal (frameSecondDeriv HW y0 τ φ) j l) (a c : Fin 3) :
    modeGrad 0 (fun σ y => CoerciveWeak.vortGradMap (HW σ y)) 0 y0 (a, c)
      = ((curlGradReal (meanSecondDeriv S HW y0) a c : ℝ) : ℂ) := by
  rw [mean_vort_identity S HW y0 hE2 hV a c]
  unfold curlGradReal meanSecondDeriv
  push_cast
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [← modeSecondDeriv_zero_real]
  · simp

/-- The stretch double sum over the modes is at least minus the sum of their losses `pointLoss`.
Here `m ≥ 1`, `H` is the set of labels with harmonics in `S`, the gradient and second derivative of
`W` expand in phases over `S` at `y0`, the bounds `lamι`, `g0ι`, `gwι` of the strain form, of the
mean vorticity gradient and of its wave part are at most `C`, and `X` has summable squares. The
proof splits each coupling matrix into `waveSymbol` and the zero mode of the second derivative,
bounds the first sum by `symbol_point` at the infima of the bounds and `symbolForm_lower`, and the
second by `mean_lower`. -/
theorem point_bound (m : ℕ) (hm : 1 ≤ m) (S H : Finset (ℤ × ℤ)) (hH : ∀ α, α ∈ H ↔ labelHarmonic m α ∈ S)
    (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (y0 : Space)
    (hE1 : ∀ τ φ a b, ((fibGrad (gradField W) y0 τ φ a b : ℝ) : ℂ)
      = ∑ β ∈ S, phase β τ φ * modeGrad β (gradField W) 0 y0 (a, b))
    (hE2 : ∀ τ φ a b c, ((frameSecondDeriv HW y0 τ φ a b c : ℝ) : ℂ) = ∑ β ∈ S, phase β τ φ * modeSecondDeriv β HW 0 y0 (a, b, c))
    (hV : ∀ τ φ j l, fibGrad (fun σ y => CoerciveWeak.vortGradMap (HW σ y)) y0 τ φ j l
      = curlGradReal (frameSecondDeriv HW y0 τ φ) j l)
    (hsym : ∀ σ y u w, HW σ y u w = HW σ y w u)
    (lamι g0ι gwι : ℤ × ℤ → ℝ) (ℓ C : ℝ) (hℓ : 0 < ℓ)
    (hstrain : ∀ ι τ φ (u : Space), inner ℝ u (gradField W τ (axialRot φ y0) u) ≤ lamι ι * ‖u‖ ^ 2)
    (hmean : ∀ ι, opBound (fun a b => modeGrad 0 (fun σ y => CoerciveWeak.vortGradMap (HW σ y)) 0 y0 (a, b)) (g0ι ι))
    (hwave : ∀ ι τ φ (u : Space), ‖CoerciveWeak.vortGradMap (HW τ (axialRot φ y0)) u
      - CellMatField.frameMap φ (fun a b => (modeGrad 0 (fun σ y => CoerciveWeak.vortGradMap (HW σ y)) 0 y0 (a, b)).re) u‖
        ≤ gwι ι * ‖u‖)
    (hg0 : ∀ ι, 0 ≤ g0ι ι) (hgw : ∀ ι, 0 ≤ gwι ι) (hC : ∀ ι, |lamι ι| ≤ C ∧ g0ι ι ≤ C ∧ gwι ι ≤ C)
    (X : ℤ × ℤ → Fin 12 → ℂ) (hX : Summable fun ι => cnormSq (X ι)) :
    -(∑' ι, pointLoss (lamι ι) (g0ι ι) (gwι ι) ℓ (X ι))
      ≤ ∑' ι, ∑ α ∈ H, (sesq12 (tripleMatrix (modeGrad (labelHarmonic m α) (gradField W) 0 y0)
          (modeSecondDeriv (labelHarmonic m α) HW 0 y0)) (X ι) (X (ι - α))).re := by
  -- Let `x0` be the zero mode of the vorticity gradient at `y0`, which is real (`hreal`). It equals
  -- `curlGradReal (meanSecondDeriv S HW y0)` (`hx0`).
  set x0 : Fin 3 → Fin 3 → ℝ := fun a b => (modeGrad 0 (fun σ y => CoerciveWeak.vortGradMap (HW σ y)) 0 y0 (a, b)).re
    with hx0def
  have hreal : ∀ a c, modeGrad 0 (fun σ y => CoerciveWeak.vortGradMap (HW σ y)) 0 y0 (a, c) = ((x0 a c : ℝ) : ℂ) := by
    intro a c
    rw [hx0def]
    simp only
    rw [mean_real S HW y0 hE2 hV a c, Complex.ofReal_re]
  have hx0 : ∀ a c, x0 a c = curlGradReal (meanSecondDeriv S HW y0) a c := by
    intro a c
    rw [hx0def]
    simp only
    rw [mean_real S HW y0 hE2 hV a c, Complex.ofReal_re]
  -- Let `lamS`, `KS` be the infima of `lamι ι`, `gwι ι`. With them `symbol_point` bounds the wave
  -- symbol below at every time and angle (`hpt`).
  set lamS := ⨅ ι, lamι ι with hlamS
  set KS := ⨅ ι, gwι ι with hKS
  have hKS0 : 0 ≤ KS := le_ciInf hgw
  have hlamle : ∀ ι, lamS ≤ lamι ι := fun ι =>
    ciInf_le ⟨-C, by rintro _ ⟨j, rfl⟩; exact neg_le_of_abs_le (hC j).1⟩ ι
  have hKle : ∀ ι, KS ≤ gwι ι := fun ι => ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact hgw j⟩ ι
  have hpt := fun σ θ U => symbol_point S W HW y0 hE1 hE2 hV hsym x0 hx0 lamS KS ℓ hℓ hKS0
    (fun τ φ u => le_iInf_mul_of_forall_le (sq_nonneg _) fun ι => hstrain ι τ φ u)
    (fun τ φ u => le_iInf_mul_of_forall_le (norm_nonneg _) fun ι => hwave ι τ φ u) σ θ U
  have h0 : ∀ α, α ∈ ({0} : Finset (ℤ × ℤ)) ↔ labelHarmonic m α ∈ ({0} : Finset (ℤ × ℤ)) := by
    intro α
    simp only [Finset.mem_singleton]
    exact (TorusMean.labelHarmonic_eq_zero_iff hm α).symm
  -- Let `N` be the loss matrix. By `symbolForm_lower` the double sum with `waveSymbol` is at least
  -- minus the sum of `(sesq12 N (X ι) (X ι)).re` (`T`).
  set N := lossMatrix lamS ((1 / 2) * Real.sqrt (7 / 2) * KS * ℓ) ((1 / 2) * Real.sqrt (7 / 2) * KS / ℓ) with hN
  have T := symbolForm_lower m S H hH h0 (waveSymbol W HW y0) N hpt X hX
  -- Each coupling matrix is `waveSymbol` plus the zero mode of the second derivative, so the inner
  -- sum over `H` is `A ι + Bm ι` (`hsplit`).
  set A : ℤ × ℤ → ℝ := fun ι => ∑ α ∈ H, (sesq12 (waveSymbol W HW y0 (labelHarmonic m α)) (X ι) (X (ι - α))).re
    with hA
  set Bm : ℤ × ℤ → ℝ := fun ι => if (0 : ℤ × ℤ) ∈ H then
    (sesq12 (tripleMatrix 0 (modeSecondDeriv 0 HW 0 y0)) (X ι) (X ι)).re else 0 with hBm
  have hsplit : ∀ ι, ∑ α ∈ H, (sesq12 (tripleMatrix (modeGrad (labelHarmonic m α) (gradField W) 0 y0)
      (modeSecondDeriv (labelHarmonic m α) HW 0 y0)) (X ι) (X (ι - α))).re = A ι + Bm ι := by
    intro ι
    have e1 : ∀ α, tripleMatrix (modeGrad (labelHarmonic m α) (gradField W) 0 y0) (modeSecondDeriv (labelHarmonic m α) HW 0 y0)
        = waveSymbol W HW y0 (labelHarmonic m α)
          + tripleMatrix 0 (if α = 0 then modeSecondDeriv 0 HW 0 y0 else 0) := by
      intro α
      unfold waveSymbol
      rw [← tripleMatrix_split]
      congr 1
      unfold waveSecondDeriv
      by_cases hα : α = 0
      · subst hα
        have : labelHarmonic m 0 = 0 := (TorusMean.labelHarmonic_eq_zero_iff hm 0).mpr rfl
        simp [this]
      · have : labelHarmonic m α ≠ 0 := fun h => hα ((TorusMean.labelHarmonic_eq_zero_iff hm α).mp h)
        simp [this, hα]
    simp only [e1, sesq12_add, Complex.add_re, Finset.sum_add_distrib]
    congr 1
    rw [hBm]
    simp only
    have e2 : ∀ α ∈ H, (sesq12 (tripleMatrix 0 (if α = 0 then modeSecondDeriv 0 HW 0 y0 else 0)) (X ι) (X (ι - α))).re
        = if α = 0 then (sesq12 (tripleMatrix 0 (modeSecondDeriv 0 HW 0 y0)) (X ι) (X ι)).re else 0 := by
      intro α _
      by_cases hα : α = 0
      · subst hα; simp
      · simp [hα, tripleMatrix_zero_zero, sesq12_zero_mat]
    rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq' H (0 : ℤ × ℤ)]
  -- Both `A` and `Bm` are summable, so the right side is the sum of `A` plus the sum of `Bm`.
  have hAs : Summable A := summable_sum fun α _ => summable_shift_sesq hX _ α
  have hBs : Summable Bm := by
    rw [hBm]
    by_cases h0H : (0 : ℤ × ℤ) ∈ H
    · simp only [h0H, ite_true]
      have := summable_shift_sesq hX (tripleMatrix 0 (modeSecondDeriv 0 HW 0 y0)) 0
      simpa using this
    · simp only [h0H, ite_false]
      exact summable_zero
  rw [tsum_congr hsplit, hAs.tsum_add hBs]
  -- The loss splits too: `L1` has the terms with `lamι` and `gwι`, `L2` the one with `g0ι`. Both
  -- are summable, bounded by a multiple of `cnormSq (X ι)`.
  set c1 := 2 * (∑ i, ∑ j, ‖curlPairMatrix i j‖)
  set c2 := 2 * (∑ i, ∑ j, ‖gradDiag i j‖)
  set c3 := 2 * (∑ i, ∑ j, ‖velDiag i j‖)
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := by positivity
  set L1 : ℤ × ℤ → ℝ := fun ι => lamι ι * cnormSq (curlOfGrad (gradOf (X ι)))
    + (1 / 2) * Real.sqrt (7 / 2) * gwι ι * (ℓ * cnormSq (gradOf (X ι)) + cnormSq (velOf (X ι)) / ℓ) with hL1
  set L2 : ℤ × ℤ → ℝ := fun ι => Real.sqrt (7 / 2) * g0ι ι * Real.sqrt (cnormSq (gradOf (X ι)))
    * Real.sqrt (cnormSq (velOf (X ι))) with hL2
  have hsq7 : 0 ≤ Real.sqrt (7 / 2) := Real.sqrt_nonneg _
  have hCnn : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
  have hL2nn : ∀ ι, 0 ≤ L2 ι := fun ι => by
    simp only [hL2]
    have := hg0 ι
    positivity
  have hL2le : ∀ ι, L2 ι ≤ Real.sqrt (7 / 2) * C * ((1 / 2) * (c2 + c3)) * cnormSq (X ι) := by
    intro ι
    simp only [hL2]
    have hs := sqrt_mul_sqrt_le_half_mul_add (cnormSq (velOf (X ι))) (cnormSq (gradOf (X ι))) 1
      (cnorm_nonneg _) (cnorm_nonneg _) one_pos
    have hg := grad_le (X ι)
    have hv := vel_le (X ι)
    have hX0 := cnorm_nonneg (X ι)
    have hsq : Real.sqrt (cnormSq (gradOf (X ι))) * Real.sqrt (cnormSq (velOf (X ι)))
        ≤ (1 / 2) * (c2 + c3) * cnormSq (X ι) := by
      rw [mul_comm]
      refine hs.trans ?_
      simp only [one_mul, div_one]
      nlinarith
    have h1 : Real.sqrt (7 / 2) * g0ι ι ≤ Real.sqrt (7 / 2) * C := mul_le_mul_of_nonneg_left (hC ι).2.1 hsq7
    have h2 : 0 ≤ Real.sqrt (cnormSq (gradOf (X ι))) * Real.sqrt (cnormSq (velOf (X ι))) := by positivity
    have h3 : 0 ≤ Real.sqrt (7 / 2) * g0ι ι := mul_nonneg hsq7 (hg0 ι)
    calc Real.sqrt (7 / 2) * g0ι ι * Real.sqrt (cnormSq (gradOf (X ι))) * Real.sqrt (cnormSq (velOf (X ι)))
        = (Real.sqrt (7 / 2) * g0ι ι) * (Real.sqrt (cnormSq (gradOf (X ι))) * Real.sqrt (cnormSq (velOf (X ι)))) := by
          ring
      _ ≤ (Real.sqrt (7 / 2) * C) * ((1 / 2) * (c2 + c3) * cnormSq (X ι)) := mul_le_mul h1 hsq h2 (by positivity)
      _ = _ := by ring
  have hL2s : Summable L2 := summable_of_cnorm hX L2 _ fun ι => by
    rw [abs_of_nonneg (hL2nn ι)]; exact hL2le ι
  have hL1s : Summable L1 := by
    refine summable_of_cnorm hX L1 (C * c1 + (1 / 2) * Real.sqrt (7 / 2) * C * (ℓ * c2 + c3 / ℓ)) fun ι => ?_
    simp only [hL1]
    have hcu := curl_le (X ι)
    have hg := grad_le (X ι)
    have hv := vel_le (X ι)
    have hX0 := cnorm_nonneg (X ι)
    have hcn := cnorm_nonneg (curlOfGrad (gradOf (X ι)))
    have hgn := cnorm_nonneg (gradOf (X ι))
    have hvn := cnorm_nonneg (velOf (X ι))
    have hw := hgw ι
    have hwC := (hC ι).2.2
    have hlC := (hC ι).1
    have t1 : |lamι ι * cnormSq (curlOfGrad (gradOf (X ι)))| ≤ C * c1 * cnormSq (X ι) := by
      rw [abs_mul, abs_of_nonneg hcn]
      calc |lamι ι| * cnormSq (curlOfGrad (gradOf (X ι))) ≤ C * (c1 * cnormSq (X ι)) :=
            mul_le_mul hlC hcu hcn hCnn
        _ = C * c1 * cnormSq (X ι) := by ring
    have t2n : 0 ≤ (1 / 2) * Real.sqrt (7 / 2) * gwι ι * (ℓ * cnormSq (gradOf (X ι)) + cnormSq (velOf (X ι)) / ℓ) := by
      positivity
    have t2 : (1 / 2) * Real.sqrt (7 / 2) * gwι ι * (ℓ * cnormSq (gradOf (X ι)) + cnormSq (velOf (X ι)) / ℓ)
        ≤ (1 / 2) * Real.sqrt (7 / 2) * C * (ℓ * c2 + c3 / ℓ) * cnormSq (X ι) := by
      have i1 : ℓ * cnormSq (gradOf (X ι)) + cnormSq (velOf (X ι)) / ℓ ≤ (ℓ * c2 + c3 / ℓ) * cnormSq (X ι) := by
        have := mul_le_mul_of_nonneg_left hg hℓ.le
        have := div_le_div_of_nonneg_right hv hℓ.le
        have e : (ℓ * c2 + c3 / ℓ) * cnormSq (X ι) = ℓ * (c2 * cnormSq (X ι)) + c3 * cnormSq (X ι) / ℓ := by ring
        rw [e]; linarith
      have i2 : (1 / 2) * Real.sqrt (7 / 2) * gwι ι ≤ (1 / 2) * Real.sqrt (7 / 2) * C :=
        mul_le_mul_of_nonneg_left hwC (by positivity)
      calc (1 / 2) * Real.sqrt (7 / 2) * gwι ι * (ℓ * cnormSq (gradOf (X ι)) + cnormSq (velOf (X ι)) / ℓ)
          ≤ (1 / 2) * Real.sqrt (7 / 2) * C * ((ℓ * c2 + c3 / ℓ) * cnormSq (X ι)) :=
            mul_le_mul i2 i1 (by positivity) (by positivity)
        _ = _ := by ring
    calc |lamι ι * cnormSq (curlOfGrad (gradOf (X ι)))
          + (1 / 2) * Real.sqrt (7 / 2) * gwι ι * (ℓ * cnormSq (gradOf (X ι)) + cnormSq (velOf (X ι)) / ℓ)|
        ≤ |lamι ι * cnormSq (curlOfGrad (gradOf (X ι)))|
          + |(1 / 2) * Real.sqrt (7 / 2) * gwι ι * (ℓ * cnormSq (gradOf (X ι)) + cnormSq (velOf (X ι)) / ℓ)| :=
          abs_add_le _ _
      _ ≤ C * c1 * cnormSq (X ι) + (1 / 2) * Real.sqrt (7 / 2) * C * (ℓ * c2 + c3 / ℓ) * cnormSq (X ι) := by
          rw [abs_of_nonneg t2n]; linarith
      _ = _ := by ring
  have hLsplit : ∀ ι, pointLoss (lamι ι) (g0ι ι) (gwι ι) ℓ (X ι) = L1 ι + L2 ι := by
    intro ι; simp only [pointLoss, hL1, hL2]; ring
  rw [tsum_congr hLsplit, hL1s.tsum_add hL2s]
  have hNs : Summable fun ι => (sesq12 N (X ι) (X ι)).re := by
    have := summable_shift_sesq hX N 0
    simpa using this
  -- The sum of `(sesq12 N (X ι) (X ι)).re` is at most the sum of `L1`, because `lamS ≤ lamι ι` and
  -- `KS ≤ gwι ι` (`hNL`).
  have hNL : ∑' ι, (sesq12 N (X ι) (X ι)).re ≤ ∑' ι, L1 ι := by
    refine hNs.tsum_le_tsum (fun ι => ?_) hL1s
    rw [hN, re_sesq12_lossMatrix]
    simp only [hL1]
    have hcn := cnorm_nonneg (curlOfGrad (gradOf (X ι)))
    have hgn := cnorm_nonneg (gradOf (X ι))
    have hvn := cnorm_nonneg (velOf (X ι))
    have a1 := mul_le_mul_of_nonneg_right (hlamle ι) hcn
    have a2 : (1 / 2) * Real.sqrt (7 / 2) * KS ≤ (1 / 2) * Real.sqrt (7 / 2) * gwι ι :=
      mul_le_mul_of_nonneg_left (hKle ι) (by positivity)
    have a3 : 0 ≤ ℓ * cnormSq (gradOf (X ι)) + cnormSq (velOf (X ι)) / ℓ := by positivity
    have a4 := mul_le_mul_of_nonneg_right a2 a3
    have e : (1 / 2) * Real.sqrt (7 / 2) * KS * ℓ * cnormSq (gradOf (X ι))
        + (1 / 2) * Real.sqrt (7 / 2) * KS / ℓ * cnormSq (velOf (X ι))
        = (1 / 2) * Real.sqrt (7 / 2) * KS * (ℓ * cnormSq (gradOf (X ι)) + cnormSq (velOf (X ι)) / ℓ) := by
      field_simp
    linarith
  -- Minus the sum of `L2` is at most the sum of `Bm` (`hBL`). This is `mean_lower` with the bound
  -- `g0ι ι` of the hypothesis `hmean`.
  have hBL : -(∑' ι, L2 ι) ≤ ∑' ι, Bm ι := by
    rw [← tsum_neg]
    refine hL2s.neg.tsum_le_tsum (fun ι => ?_) hBs
    rw [hBm]
    simp only
    split_ifs with h0H
    · have h0S : (0 : ℤ × ℤ) ∈ S := by
        have := (hH 0).mp h0H
        rwa [(TorusMean.labelHarmonic_eq_zero_iff hm 0).mpr rfl] at this
      have hh : modeSecondDeriv 0 HW 0 y0 = fun ijl => ((meanSecondDeriv S HW y0 ijl.1 ijl.2.1 ijl.2.2 : ℝ) : ℂ) := by
        funext ijl
        simp only [meanSecondDeriv, h0S, ite_true]
        exact modeSecondDeriv_zero_real HW y0 ijl.1 ijl.2.1 ijl.2.2
      have htr := curlGradReal_trace (meanSecondDeriv S HW y0) fun b k a => by
        simp only [meanSecondDeriv]; rw [modeSecondDeriv_symm 0 HW hsym]
      have hK : ∀ x : Fin 3 → ℝ, ∑ j : Fin 3, matVec (curlGradReal (meanSecondDeriv S HW y0)) x j ^ 2
          ≤ g0ι ι ^ 2 * ∑ m : Fin 3, x m ^ 2 := by
        intro x
        have hop := hmean ι (fun b => ((x b : ℝ) : ℂ))
        simp only [hreal] at hop
        have e1 : ∀ a, ‖∑ b : Fin 3, ((x0 a b : ℝ) : ℂ) * ((x b : ℝ) : ℂ)‖ ^ 2
            = matVec (curlGradReal (meanSecondDeriv S HW y0)) x a ^ 2 := by
          intro a
          have : ∑ b : Fin 3, ((x0 a b : ℝ) : ℂ) * ((x b : ℝ) : ℂ) = ((matVec x0 x a : ℝ) : ℂ) := by
            unfold matVec; push_cast; rfl
          rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          congr 2
          funext a' c'
          exact hx0 a' c'
        have e2 : ∀ b, ‖((x b : ℝ) : ℂ)‖ ^ 2 = x b ^ 2 := fun b => by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp only [e1, e2] at hop
        exact hop
      have hml := mean_lower (modeSecondDeriv 0 HW 0 y0) (meanSecondDeriv S HW y0) hh (g0ι ι) htr (hg0 ι) hK (X ι)
      simp only [hL2]
      linarith [mul_comm (Real.sqrt (cnormSq (velOf (X ι)))) (Real.sqrt (cnormSq (gradOf (X ι))))]
    · have := hL2nn ι
      linarith
  -- The three bounds `T`, `hNL` and `hBL` give the claim.
  linarith [T, hNL, hBL]

end Sharp

end Internal

end Assembly

end CertCell

end Breakdown
