/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Defs

/-!
# Statements for kernels: the fractional heat kernel and homogeneous multipliers

## Motivation

The decay of a rotating profile is proved with two tools of harmonic analysis: bounds at each
point for the kernel of the fractional heat flow with the projection and one derivative, and
the fact that a homogeneous multiplier applied to a decaying function gains decay. This
module defines the objects and states the steps. It serves the step "a weak rotating profile
is a profile" of the analogue with fractional dissipation (question `unforced`).

## The idea

Both tools use a dyadic decomposition in frequency. A ring cutoff is a smooth function `θ`
with values in `[0, 1]`, supported in `1/2 < |ξ| < 2`, with `∑ₗ θ(2⁻ˡ ξ) = 1` for `ξ ≠ 0`. A
smooth symbol supported in a ring has a kernel that decays faster than every power, with
bounds that depend only on bounds of the derivatives of the symbol. The pieces of a kernel are
rescaled copies of such kernels, and sums of the form `∑ₗ 2^{a l} (1 + 2ˡ r)^{-N}` are at most
`C r⁻ᵃ`.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.FracCert.IsRingCutoff`, `Breakdown.FracCert.RingCutoffStatement`: the
  class of ring cutoffs, and the existence of one.
* **definition** `Breakdown.FracCert.DyadicSumStatement`,
  `Breakdown.FracCert.PieceKernelStatement`: the bound of the dyadic sum for `0 < a < N`; the
  decay of the inverse Fourier transform of a smooth symbol supported in `1/4 ≤ |ξ| ≤ 4`.
* **definition** `Breakdown.FracCert.projDivSymbol`, `Breakdown.FracCert.projDivKernel`: the
  symbol `2πi ξₖ (δᵢⱼ - ξᵢ ξⱼ/|ξ|²) exp(-t (2π|ξ|)^{2α})` and its inverse Fourier transform.
* **definition** `Breakdown.FracCert.KernelDecayStatement`,
  `Breakdown.FracCert.KernelScalingStatement`: the kernel is smooth for `t > 0` with
  `‖∇ⁿK_t(x)‖ ≤ C (t^{1/(2α)} + |x|)^{-(4+n)}`; its scaling in `t`, its reality and its norms in
  `L¹` and `L^{3/2}`.
* **definition** `Breakdown.FracCert.IsHomogeneousSymbol`, `Breakdown.FracCert.IsWeightedSmooth`,
  `Breakdown.FracCert.IsTransformOf`, `Breakdown.FracCert.HasMomentsInL1`: a symbol that is
  smooth away from zero and homogeneous of degree `d`; a smooth `f` with
  `(1 + |y|)^{β+i} ‖∇ⁱf(y)‖ ≤ C`; `F` is the Fourier transform of `f` for pairings with Schwartz
  functions; all moments of `G` are integrable.
* **definition** `Breakdown.FracCert.kernelConv`, `Breakdown.FracCert.dyadicKernel`: the
  convolution `∫ k(z) f(x - z) dz`, and the rescaled kernel `2^{(3+d) l} K(2ˡ z)` of the symbol
  `θ σ`.
* **definition** `Breakdown.FracCert.DyadicSplitStatement`,
  `Breakdown.FracCert.DyadicPieceBoundStatement`: the multiplier is the sum of its dyadic
  pieces, with all derivatives; the bound of one piece for `|x| ≥ 2`.
* **definition** `Breakdown.FracCert.HomogeneousMultiplierStatement`: for `d ≥ 0` and
  `0 < β < 3`, a homogeneous multiplier of degree `d` sends `IsWeightedSmooth f β` to
  `IsWeightedSmooth` with the exponent `β + d`.
* **general lemma** `Breakdown.FracCert.kernel_measurable`, in the last section of the file: basic
  facts that several modules use. Each has its own docstring.

## Relations

The module imports only `NavierStokes.Unforced.Defs`. The propositions are proved in
`NavierStokes.Unforced.FracCert.KernelRingCutoff`, `NavierStokes.Unforced.FracCert.KernelDyadicSum`,
`NavierStokes.Unforced.FracCert.KernelPiece`, `NavierStokes.Unforced.FracCert.KernelDecay`,
`NavierStokes.Unforced.FracCert.KernelScaling`, `NavierStokes.Unforced.FracCert.KernelDyadicSplit`,
`NavierStokes.Unforced.FracCert.KernelExports` and
`NavierStokes.Unforced.FracCert.KernelMultiplier`. The modules `Decay*` and `FarField*` of the
folder use them.

## What stays open

Apart from the basic lemmas of the last section, nothing is claimed here: the rest only defines and
states. -/

@[expose] public section

open scoped ContDiff
open MeasureTheory Real

noncomputable section

namespace Breakdown.FracCert

def IsRingCutoff (θ : Space → ℝ) : Prop :=
  ContDiff ℝ ∞ θ ∧ (∀ ξ, 0 ≤ θ ξ ∧ θ ξ ≤ 1) ∧
    (∀ ξ, θ ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) ∧
    ∀ ξ : Space, ξ ≠ 0 → HasSum (fun l : ℤ => θ (((2 : ℝ) ^ (-(l : ℝ))) • ξ)) 1

def RingCutoffStatement : Prop := ∃ θ : Space → ℝ, IsRingCutoff θ

def DyadicSumStatement : Prop :=
  ∀ a N : ℝ, 0 < a → a < N → ∃ C : ℝ, ∀ r : ℝ, 0 < r →
    Summable (fun l : ℤ => (2 : ℝ) ^ (a * l) * (1 + (2 : ℝ) ^ (l : ℝ) * r) ^ (-N)) ∧
    ∑' l : ℤ, (2 : ℝ) ^ (a * l) * (1 + (2 : ℝ) ^ (l : ℝ) * r) ^ (-N) ≤ C * r ^ (-a)

def PieceKernelStatement : Prop :=
  ∀ N j : ℕ, ∃ C : ℝ, ∀ (m : Space → ℂ) (B : ℝ), ContDiff ℝ ∞ m →
    (∀ ξ, m ξ ≠ 0 → 1 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4) →
    (∀ i ≤ N + j + 4, ∀ ξ, ‖iteratedFDeriv ℝ i m ξ‖ ≤ B) →
    ContDiff ℝ ∞ (FourierTransform.fourierInv m) ∧
    ∀ x, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ j (FourierTransform.fourierInv m) x‖ ≤ C * B

def projDivSymbol (α t : ℝ) (i j k : Fin 3) (ξ : Space) : ℂ :=
  ((2 * π * ξ k : ℝ) : ℂ) * Complex.I *
    (((if i = j then (1 : ℝ) else 0) - ξ i * ξ j / ‖ξ‖ ^ 2 : ℝ) : ℂ) *
    ((Real.exp (-(t * (2 * π * ‖ξ‖) ^ (2 * α))) : ℝ) : ℂ)

def projDivKernel (α t : ℝ) (i j k : Fin 3) (x : Space) : ℂ :=
  FourierTransform.fourierInv (projDivSymbol α t i j k) x

def KernelDecayStatement : Prop :=
  ∀ α : ℝ, 0 < α → ∀ i j k : Fin 3,
    (∀ t : ℝ, 0 < t → ContDiff ℝ ∞ (projDivKernel α t i j k)) ∧
    ∀ n : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x : Space,
      ‖iteratedFDeriv ℝ n (projDivKernel α t i j k) x‖ ≤
        C * (t ^ (1 / (2 * α)) + ‖x‖) ^ (-(4 + n : ℝ))

def KernelScalingStatement : Prop :=
  ∀ α : ℝ, 0 < α → ∀ i j k : Fin 3, ∀ t : ℝ, 0 < t →
    (∀ x : Space, projDivKernel α t i j k x =
      ((t ^ (-(2 / α)) : ℝ) : ℂ) * projDivKernel α 1 i j k ((t ^ (-(1 / (2 * α)))) • x)) ∧
    (∀ x : Space, (projDivKernel α t i j k x).im = 0) ∧
    Integrable (projDivKernel α t i j k) ∧
    (∫ x, ‖projDivKernel α t i j k x‖) = t ^ (-(1 / (2 * α))) * ∫ x, ‖projDivKernel α 1 i j k x‖ ∧
    MemLp (projDivKernel α t i j k) (3 / 2) ∧
    (eLpNorm (projDivKernel α t i j k) (3 / 2) volume).toReal =
      t ^ (-(1 / α)) * (eLpNorm (projDivKernel α 1 i j k) (3 / 2) volume).toReal

def IsHomogeneousSymbol (σ : Space → ℂ) (d : ℝ) : Prop :=
  ContDiffOn ℝ ∞ σ {ξ | ξ ≠ 0} ∧
    ∀ c : ℝ, 0 < c → ∀ ξ : Space, ξ ≠ 0 → σ (c • ξ) = ((c ^ d : ℝ) : ℂ) * σ ξ

def IsWeightedSmooth (f : Space → ℂ) (β : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ i : ℕ, ∃ C : ℝ, ∀ y : Space, (1 + ‖y‖) ^ (β + i) * ‖iteratedFDeriv ℝ i f y‖ ≤ C

def IsTransformOf (F f : Space → ℂ) : Prop :=
  LocallyIntegrable F volume ∧ ∀ φ : SchwartzMap Space ℂ,
    (∫ x, f x * FourierTransform.fourier (φ : Space → ℂ) x) = ∫ ξ, F ξ * φ ξ

def HasMomentsInL1 (G : Space → ℂ) : Prop :=
  AEStronglyMeasurable G volume ∧ ∀ n : ℕ, Integrable (fun ξ => ‖ξ‖ ^ n * ‖G ξ‖)

def kernelConv (k f : Space → ℂ) (x : Space) : ℂ := ∫ z, k z * f (x - z)

def dyadicKernel (σ : Space → ℂ) (θ : Space → ℝ) (d : ℝ) (l : ℤ) (z : Space) : ℂ :=
  (((2 : ℝ) ^ ((3 + d) * l) : ℝ) : ℂ) *
    FourierTransform.fourierInv (fun ξ => (θ ξ : ℂ) * σ ξ) (((2 : ℝ) ^ (l : ℝ)) • z)

def DyadicSplitStatement : Prop :=
  ∀ (σ : Space → ℂ) (d β : ℝ) (θ : Space → ℝ), 0 ≤ d → 0 < β → β < 3 →
    IsHomogeneousSymbol σ d → IsRingCutoff θ →
    ∀ f F : Space → ℂ, IsWeightedSmooth f β → IsTransformOf F f →
    HasMomentsInL1 (fun ξ => σ ξ * F ξ) →
    ContDiff ℝ ∞ (FourierTransform.fourierInv (fun ξ => σ ξ * F ξ)) ∧
    ∀ (n : ℕ) (x : Space), HasSum
      (fun l : ℤ => iteratedFDeriv ℝ n (kernelConv (dyadicKernel σ θ d l) f) x)
      (iteratedFDeriv ℝ n (FourierTransform.fourierInv (fun ξ => σ ξ * F ξ)) x)

def DyadicPieceBoundStatement : Prop :=
  ∀ (σ : Space → ℂ) (d β : ℝ) (θ : Space → ℝ), 0 ≤ d → 0 < β → β < 3 →
    IsHomogeneousSymbol σ d → IsRingCutoff θ →
    ∀ f : Space → ℂ, IsWeightedSmooth f β → ∀ n : ℕ, ∃ C : ℝ, ∀ (l : ℤ) (x : Space), 2 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ n (kernelConv (dyadicKernel σ θ d l) f) x‖ ≤
        C * (if (2 : ℝ) ^ (l : ℝ) * ‖x‖ ≤ 1 then (2 : ℝ) ^ ((d + n + β) * l)
          else (2 : ℝ) ^ ((d - 2 * (⌈d⌉₊ + 1)) * l) * ‖x‖ ^ (-(β + n + 2 * (⌈d⌉₊ + 1)))
            + (2 : ℝ) ^ ((d - 1 - ⌈d⌉₊) * l) * ‖x‖ ^ (-(1 + β + ⌈d⌉₊ + n)))

def HomogeneousMultiplierStatement : Prop :=
  ∀ (σ : Space → ℂ) (d β : ℝ), 0 ≤ d → 0 < β → β < 3 → IsHomogeneousSymbol σ d →
    ∀ f F : Space → ℂ, IsWeightedSmooth f β → IsTransformOf F f →
    HasMomentsInL1 (fun ξ => σ ξ * F ξ) →
    IsWeightedSmooth (FourierTransform.fourierInv (fun ξ => σ ξ * F ξ)) (β + d)

end Breakdown.FracCert

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FracCert

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal ContDiff FourierTransform in
/-- For every real `α` and all indices `i`, `j`, `k`, the kernel is jointly measurable in time and
space: `(t, x) ↦ projDivKernel α t i j k x` is measurable on `ℝ × ℝ³`. The kernel is the
integral over `ξ` of a function that is measurable in `(t, x, ξ)`. -/
theorem kernel_measurable (α : ℝ) (i j k : Fin 3) :
    Measurable (fun p : ℝ × Space => projDivKernel α p.1 i j k p.2) := by
  simp only [projDivKernel, Real.fourierInv_eq']
  refine (StronglyMeasurable.integral_prod_right ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  unfold projDivSymbol
  fun_prop

end Breakdown.FracCert
