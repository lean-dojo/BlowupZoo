/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Assembly
public import NavierStokes.Unforced.FreqTr.FieldOp
public import NavierStokes.Unforced.FreqTr.Heat
public import NavierStokes.Unforced.FreqTr.Dilation
public import NavierStokes.Unforced.FreqTr.DilationCont
public import NavierStokes.Unforced.FreqTr.Rotation
public import NavierStokes.Unforced.FreqTr.GradCompat
public import NavierStokes.Unforced.FreqTr.FreqTrConjSym
public import NavierStokes.Unforced.FreqTr.EmbedMem
public import NavierStokes.Unforced.FreqTr.EmbedNorm
public import NavierStokes.Unforced.FreqTr.EmbedNeZero
public import NavierStokes.Unforced.FreqTr.EmbedRot
public import NavierStokes.Unforced.FreqTr.EmbedDilate
public import NavierStokes.Unforced.FreqTr.EmbedNegSsp
public import NavierStokes.Unforced.FreqTr.GradSixDecay
public import NavierStokes.Unforced.FreqTr.NiceDense
public import NavierStokes.Unforced.FreqTr.NiceApprox
public import NavierStokes.Unforced.FreqTr.TestDense
public import NavierStokes.Unforced.FreqTr.TestSpan
public import NavierStokes.Unforced.FreqTr.VelocityExists
public import NavierStokes.Unforced.FreqTr.VelocityDecay
public import NavierStokes.Unforced.FreqTr.PartialDecay
public import NavierStokes.Unforced.FreqTr.VelocityInvert
public import NavierStokes.Unforced.FreqTr.Trilinear
public import NavierStokes.Unforced.FreqTr.Phi
public import NavierStokes.Unforced.FreqTr.BilinExists
public import NavierStokes.Unforced.FreqTr.BilinShift
public import NavierStokes.Unforced.FreqTr.BilinCont
public import NavierStokes.Unforced.FreqTr.VelocityRotate
public import NavierStokes.Unforced.FreqTr.BilinDilate
public import NavierStokes.Unforced.FreqTr.BilinRotate
public import NavierStokes.Unforced.FreqTr.BilinTestFormula
public import NavierStokes.Unforced.FreqTr.FreqTrL1
public import NavierStokes.Unforced.FreqTr.BilinCompact
public import NavierStokes.Unforced.FreqTr.PairingEmbed
public import NavierStokes.Unforced.FreqTr.PairingByParts
public import NavierStokes.Unforced.FreqTr.Advection
public import NavierStokes.Unforced.FreqTr.WeakInX
public import NavierStokes.Unforced.FreqTr.MildOfWeak
public import NavierStokes.Unforced.FreqTr.VelocityInjective
public import NavierStokes.Unforced.FreqTr.H1Consistency
public import NavierStokes.Unforced.FreqTr.BilinH1
public import PDE.Analysis.Complex.Definitions

/-!
# The realization of the Navier–Stokes equations on the Fourier side

Each proof module of this folder proves one property of the model from others as hypotheses, and
here we compose them so that every property holds without hypotheses. The result is
`Breakdown.Freq.realization`, a realization of the Navier–Stokes equations on `X` with the operators
`heatX`, `bilinX` and `dilX`, the rotations `rotX`, the embedding `embedX` and the dense subspace
`testSpan`. `NavierStokes.Unforced.Uniqueness.Space`, `NavierStokes.Unforced.Torus.Main` and
`NavierStokes.Unforced.Weak.OrbitBreakdown` work with this realization.

## Motivation

Does the model on the Fourier side satisfy every axiom of a realization
(`Breakdown.Realization`)? Each proof module of the folder proves one property from other
properties passed as hypotheses. This module feeds them into each other, so that every
property holds without hypotheses, and builds the realization. Step 1 of the chain (from a
profile to an orbit; question `unforced`) and all later steps work with this realization.
Every headline chain reaches the module.

## The idea

The module is an assembly without analysis of its own. The order is: the operators given by
multipliers (`FieldOpRealized`), the heat flow, the dilation and the rotations; the embedding
of fields (membership in `X`, norm, linearity, Laplacian); the density of test fields; the
velocity map and its properties; the trilinear bound and the bounds of `phiX`; the bilinear
term (existence, bound, shift, continuity, dilation, rotation, compactness on test symbols);
the weak formulation in `X`; and the passage from weak to mild solutions. The definition
`realization` then fills the fields of `Breakdown.Realization` through
`Breakdown.Freq.realizationOf`.

## Main results

* **construction** `Breakdown.Freq.realization`: a realization of the equations on the space
  `X`: the framework with `heatX`, `bilinX` and `dilX`, the rotations `rotX`, the embedding
  `embedX` and the dense subspace `testSpan`. No hypothesis.
* **all** `Breakdown.Freq.heat_holds`,
  `Breakdown.Freq.dilation_holds`, `Breakdown.Freq.dilationCont_holds`,
  `Breakdown.Freq.rotation_holds`: the statements on the operators.
* **all** `Breakdown.Freq.embedMem_holds`, `Breakdown.Freq.embedNormLinear_holds`,
  `Breakdown.Freq.embedNegSsp_holds`: the statements on the embedding of decay fields.
* **all** `Breakdown.Freq.testDense_holds`, `Breakdown.Freq.testSpan_holds`: symbols of test
  fields are dense in `X` and in the graph of `-Δ`, and every element of `testSpan` is the
  symbol of a test field.
* **all** `Breakdown.Freq.velocity_holds`, `Breakdown.Freq.velocityDecay_holds`,
  `Breakdown.Freq.velocityInverts_holds`, `Breakdown.Freq.velocityCov_holds`,
  `Breakdown.Freq.velocityInjective_holds`: the velocity map exists, gives back a decay
  field, inverts `(-Δ)^{1/2}` on symbols, follows rotations and dilations, and is injective.
* **all** `Breakdown.Freq.partial_holds`, `Breakdown.Freq.trilinear_holds`,
  `Breakdown.Freq.phi_holds`: the derivatives, the trilinear bound and the bounds of `phiX`.
* **all** `Breakdown.Freq.bilin_holds`, `Breakdown.Freq.bilinShift_holds`,
  `Breakdown.Freq.bilinCont_holds`, `Breakdown.Freq.bilinDilate_holds`,
  `Breakdown.Freq.bilinRotate_holds`, `Breakdown.Freq.bilinCompact_holds`,
  `Breakdown.Freq.bilinTestFormula_holds`, `Breakdown.Freq.bilinH1Formula_holds`: the
  statements on the bilinear term.
* **all** `Breakdown.Freq.weak_holds`, `Breakdown.Freq.mild_holds`,
  `Breakdown.Freq.h1Consistency_holds`: the weak formulation in `X`, the passage from weak to
  mild solutions, and the consistency for smooth fields of class `H¹`.
* **general lemma** `Breakdown.Freq.dilX_inv_cancel`, in the last section of the file: basic facts
  that several modules use. Each has its own docstring.

## Relations

The module imports all proof modules of the folder and `NavierStokes.Unforced.FreqTr.Assembly`.
It is imported by 59 modules. `NavierStokes.Unforced.Uniqueness.Space` uses
`Breakdown.Freq.realization` for the statement on `ℝ³`, `NavierStokes.Unforced.Torus.Main` for
the torus, `NavierStokes.Unforced.Weak.OrbitBreakdown` for weak profiles, and the folder
`CertTorus` states its propositions about orbits of this realization. The module uses
`Breakdown.Freq.fieldOpRealized` of `NavierStokes.Unforced.FreqTr.FieldOp` for the statement
`FieldOpRealized`.

## What stays open

Nothing: all statements of the folder are closed here without hypotheses. The realization is
an object of analysis; that an orbit of its self-similar flow exists is the content of the
hypotheses of the headline theorems, which this module does not touch.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Freq

/-- The heat flow `heatX` is a strongly continuous semigroup of self-adjoint contractions of `X`.
This is `HeatSemigroup` without hypotheses: `heatX 0 = id`, `heatX (s + t) = heatX s ∘ heatX t` and
`‖heatX t‖ ≤ 1` for `s, t ≥ 0`, `t ↦ heatX t x` is continuous on `[0, ∞)`, `heatX t` is
self-adjoint, and `heatX t` is the restriction of `heatL2 t` to `X`. The proof is `heatSemigroup`
applied to `fieldOpRealized`. -/
theorem heat_holds : HeatSemigroup := heatSemigroup fieldOpRealized

/-- The dilation `dilX` has the norm rule `‖dilX μ x‖ = μ^(1/4) ‖x‖` and the group law. This is
`DilationAlgebra` without hypotheses, for `μ, ν > 0` and `t ≥ 0`: also `dilX 1 = id`,
`dilX (μ * ν) = dilX μ ∘ dilX ν`, `dilX μ ∘ heatX (μ * t) = heatX t ∘ dilX μ`, and `dilX μ` is the
restriction of `dilL2 μ` to `X`. The proof is `dilationAlgebra` applied to `fieldOpRealized` and
`heat_holds`. -/
theorem dilation_holds : DilationAlgebra := dilationAlgebra fieldOpRealized heat_holds

theorem dilationCont_holds : DilationContinuous := dilationContinuous fieldOpRealized dilation_holds

/-- The rotations `rotX R` of `X` commute with the heat flow and with the dilation. This is
`RotationAlgebra` without hypotheses: for every linear isometry `R` of `ℝ³`, `rotX R x` is
`rotL2 R x` in `L²`, `rotX R (heatX t x) = heatX t (rotX R x)` and
`rotX R (dilX μ x) = dilX μ (rotX R x)`. The proof is `rotationAlgebra` applied to
`fieldOpRealized`, `dilation_holds` and `heat_holds`. -/
theorem rotation_holds : RotationAlgebra := rotationAlgebra fieldOpRealized dilation_holds heat_holds

theorem embedMem_holds : EmbedMem :=
  embedMem fieldOpRealized gradCompatible (freqTrConjSym fieldOpRealized)

/-- On decay fields the embedding `embedX` is linear and has the norm `‖∇f‖_{L²}`. These are
`EmbedNorm` and `EmbedLinear` without hypotheses: `‖embedX f‖² = ∫ ∑ᵢ ‖∂ᵢf‖²`, and `embedX` respects
sums, differences and real multiples of decay fields. The proof is `embedNormLinear` applied to
`fieldOpRealized`, `gradCompatible` and `embedMem_holds`. -/
theorem embedNormLinear_holds : EmbedNorm ∧ EmbedLinear :=
  embedNormLinear fieldOpRealized gradCompatible embedMem_holds

theorem embedNegSsp_holds : EmbedNegSsp := embedNegSsp fieldOpRealized embedMem_holds

/-- The embedded test fields are dense in `X` and in the graph of `-Δ`. These are `TestDense`, that
`testSpan` is dense in `X`, and `TestDenseGraph`: if `χ` and `ψ = 4π²|ξ|² χ` are in `X`, then for
every `ε > 0` some test field `φ` has `‖embedX φ - χ‖ < ε` and `‖embedX (negSsp φ) - ψ‖ < ε`. The
proof is `testDenseGraphDense` applied to `fieldOpRealized`, to `niceDense`, and to `niceApprox`
with the statements on the embedding. -/
theorem testDense_holds : TestDenseGraph ∧ TestDense :=
  testDenseGraphDense fieldOpRealized (niceDense fieldOpRealized)
    (niceApprox fieldOpRealized embedMem_holds embedNormLinear_holds.1 embedNormLinear_holds.2
      embedNegSsp_holds)

theorem testSpan_holds : TestSpanSpec := testSpanSpec embedNormLinear_holds.2

/-- The operator `velocity` exists: a continuous linear map from `X` to `L⁶` that inverts `embedX`
on test fields. This is `VelocityExists` without hypotheses: some `V` satisfies `VelocitySpec V`,
that is `V (embedX φ) = toLpOrZero 6 φ` for every test field `φ`. The proof is `velocityExists`
applied to the density of `testSpan`, to `testSpan_holds`, to the linearity and the norm of the
embedding, and to the Sobolev inequality `gradSixDecay`. -/
theorem velocity_holds : VelocityExists :=
  velocityExists testDense_holds.2 testSpan_holds embedNormLinear_holds.2 embedNormLinear_holds.1
    gradSixDecay

theorem velocityDecay_holds : VelocityDecay :=
  velocityDecay velocity_holds testDense_holds.1 testDense_holds.2 testSpan_holds
    embedNormLinear_holds.2 embedNormLinear_holds.1 gradSixDecay embedMem_holds

theorem partial_holds : PartialDecay ∧ PartialNormLe :=
  partialDecayNorm fieldOpRealized gradCompatible embedMem_holds

/-- If `h = 2π|ξ| g` for `g`, `h` in `X`, the velocity of `h` is the inverse Fourier transform of
`g`. This is `VelocityInvertsHalfSsp` without hypotheses: `IsHalfSspOf g h` gives
`velocity h = toPhys g` almost everywhere, where `toPhys` is the real part of the inverse transform.
The proof is `velocityInvertsHalfSsp` applied to `velocity_holds`, the density of `testSpan`,
`testSpan_holds`, `embedMem_holds`, the linearity of the embedding, `fieldOpRealized` and
`gradCompatible`. -/
theorem velocityInverts_holds : VelocityInvertsHalfSsp :=
  velocityInvertsHalfSsp velocity_holds testDense_holds.2 testSpan_holds embedMem_holds
    embedNormLinear_holds.2 fieldOpRealized gradCompatible

/-- The trilinear estimate `|T(u, v, w)| ≤ C ‖u‖ ‖v‖ (‖w‖_{L²} ‖w‖_{L⁶})^(1/2)`. This is
`TrilinearBound` without hypotheses, for `u`, `v` in `X` and `w` in `L²` and `L⁶`, with
`T = trilinear`, and it includes that the integrand of `T` is integrable. The proof is
`trilinearBound` applied to `partial_holds.2`, the bound `∑ⱼ ‖partialX j h‖² ≤ ‖h‖²`. -/
theorem trilinear_holds : TrilinearBound := trilinearBound partial_holds.2

theorem phi_holds : PhiBounds ∧ PhiVelocity :=
  phiBoundsVelocity fieldOpRealized heat_holds velocityInverts_holds

/-- The bilinear term exists and has the bound `‖bilinX τ u v‖ ≤ C τ^(-3/4) ‖u‖ ‖v‖` for `τ > 0`.
These are `BilinExists`, that for every `τ > 0` some bounded bilinear map satisfies `BilinSpec τ`,
and `BilinBound`, with one constant `C ≥ 0`. The proof is `bilinExistsBound` applied to
`trilinear_holds` and to `phi_holds.1`, the bounds of `phiX`. -/
theorem bilin_holds : BilinExists ∧ BilinBound := bilinExistsBound trilinear_holds phi_holds.1

theorem bilinShift_holds : BilinShift := bilinShift bilin_holds.1 heat_holds fieldOpRealized

theorem bilinCont_holds : BilinContinuous :=
  bilinContinuous bilin_holds.1 bilin_holds.2 trilinear_holds phi_holds.1 phi_holds.2
    fieldOpRealized heat_holds

theorem velocityCov_holds : VelocityRotate ∧ VelocityDilate :=
  velocityRotateDilate velocity_holds testDense_holds.2 testSpan_holds
    (embedRot fieldOpRealized rotation_holds embedMem_holds gradCompatible)
    (embedDilate fieldOpRealized dilation_holds embedMem_holds) rotation_holds dilation_holds
    embedNormLinear_holds.2

/-- The bilinear term follows the dilation: `μ • dilX μ (bilinX (μ * τ) u v) = bilinX τ (dilX μ u)
(dilX μ v)`. This is `BilinDilate` without hypotheses, for `μ, τ > 0` and `u`, `v` in `X`. The proof
is `bilinDilate` applied to `bilin_holds.1`, `dilation_holds`, `fieldOpRealized`, the rule
`velocityCov_holds.2` for the velocity under dilation, `trilinear_holds` and `heat_holds`. -/
theorem bilinDilate_holds : BilinDilate :=
  bilinDilate bilin_holds.1 dilation_holds fieldOpRealized velocityCov_holds.2 trilinear_holds
    heat_holds

theorem bilinRotate_holds : BilinRotate :=
  bilinRotate bilin_holds.1 rotation_holds fieldOpRealized velocityCov_holds.1 trilinear_holds

/-- Compactness: for `x` in `testSpan` and `τ > 0` the operator `bilinX τ x` on `X` is compact. This
is `BilinCompact` without hypotheses. The proof is `bilinCompact` applied to the test formula from
`bilinTestFormula`, to the first part of `freqTrL1L2`, to `testSpan_holds` and `fieldOpRealized`,
and to three statements that `bilinCompact` does not use. -/
theorem bilinCompact_holds : BilinCompact :=
  bilinCompact (bilinTestFormula bilin_holds.1 velocity_holds fieldOpRealized trilinear_holds
    partial_holds.2) freqTrL1L2.1 testSpan_holds fieldOpRealized velocity_holds partial_holds.2
    embedNormLinear_holds.2

theorem weak_holds : WeakInX :=
  weakInX (pairingEmbed embedNormLinear_holds.1 embedNormLinear_holds.2) pairingByParts
    (advectionTrilinear velocityDecay_holds partial_holds.1) trilinear_holds embedNormLinear_holds.2

/-- A weak solution with decay is mild: after embedding it is a mild solution in `X`. This is
`MildOfWeak` without hypotheses: if `IsWeakSolution v a b` with `a < b`, then `t ↦ embedX (v t)`
satisfies `IsMildX` on `[a, b]`. The proof is `mildOfWeak` applied to `weak_holds`, to the two parts
of `testDense_holds`, to `fieldOpRealized` and to twelve further statements that this file closes.
-/
theorem mild_holds : MildOfWeak :=
  mildOfWeak weak_holds testDense_holds.1 testDense_holds.2 fieldOpRealized heat_holds
    bilin_holds.1 bilin_holds.2 bilinCont_holds bilinShift_holds phi_holds.2 phi_holds.1
    trilinear_holds velocityInverts_holds velocity_holds embedNegSsp_holds embedNormLinear_holds.2

/-- The realization of the Navier–Stokes equations on the space `X` of symbols, with no hypothesis.
Its framework has the heat flow `heatX`, the bilinear term `bilinX` and the dilation `dilX`, its
rotations are `rotX`, its embedding is `embedX` and its dense subspace is `testSpan`. It is
`realizationOf` applied to the statements that this file closes, and
`NavierStokes.Unforced.Uniqueness.Space`, `NavierStokes.Unforced.Torus.Main` and
`NavierStokes.Unforced.Weak.OrbitBreakdown` work with it. -/
def realization : Realization X :=
  realizationOf heat_holds dilation_holds dilationCont_holds bilin_holds.2 bilinCont_holds
    bilinShift_holds bilinDilate_holds testDense_holds.2 bilinCompact_holds rotation_holds
    bilinRotate_holds embedNormLinear_holds.2 embedNormLinear_holds.1
    (embedNeZero embedNormLinear_holds.1)
    (embedRot fieldOpRealized rotation_holds embedMem_holds gradCompatible)
    (embedDilate fieldOpRealized dilation_holds embedMem_holds) mild_holds testSpan_holds

theorem velocityInjective_holds : VelocityInjective :=
  velocityInjective velocity_holds testDense_holds.2 testSpan_holds embedMem_holds fieldOpRealized
    gradCompatible embedNormLinear_holds.2

theorem bilinTestFormula_holds : BilinTestFormula :=
  bilinTestFormula bilin_holds.1 velocity_holds fieldOpRealized trilinear_holds partial_holds.2

theorem h1Consistency_holds : H1Consistency :=
  h1Consistency fieldOpRealized (freqTrConjSym fieldOpRealized) velocityInverts_holds

theorem bilinH1Formula_holds : BilinH1Formula :=
  bilinH1Formula bilin_holds.1 h1Consistency_holds fieldOpRealized trilinear_holds

end Breakdown.Freq

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Freq

open MeasureTheory Set Real Filter in
open scoped ENNReal Topology in
/-- For `μ > 0` and every `v` in the symbol space `X`, `dilX μ (dilX μ⁻¹ v) = v`. The dilations
satisfy `dilX (μ * ν) = (dilX μ).comp (dilX ν)` for positive `μ`, `ν`, and `dilX 1` is the
identity. -/
theorem dilX_inv_cancel {μ : ℝ} (hμ : 0 < μ) (v : X) : dilX μ (dilX μ⁻¹ v) = v := by
  have h := dilation_holds.2.2.1 μ μ⁻¹ hμ (inv_pos.mpr hμ)
  rw [mul_inv_cancel₀ hμ.ne', dilation_holds.2.1] at h
  simpa using (congrArg (fun T : X →L[ℝ] X => T v) h).symm

end Breakdown.Freq
