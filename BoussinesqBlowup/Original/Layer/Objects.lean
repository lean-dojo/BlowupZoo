/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Kit.LinPropagator
public import BoussinesqBlowup.Analysis.PolynomialTransport.Truncation
public import BoussinesqBlowup.Analysis.Presentation
public import BoussinesqBlowup.Analysis.SeedProfiles
public import CAS.CEGA
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Objects of the layer construction

The basic objects of Section 4 of the paper, the construction of one layer on a background. The
profiles of a layer (`Profiles`), the parameters `LayerParams` with the orders and scales derived
from β (`m0`, `M`, `N`, `ell`, `thetaSeed`, `thetaPark`), the `Background` with its gradients at the
origin, the transported polynomial phase (`IsTransportedPhase`), the amplitude coefficients `aCoef`,
`bCoef` with their generator `ampGen`, and the kinematic recipe `RecipeKin` that bundles phase, flow
propagator and amplitude propagator.

The pieces of a layer are coefficient presentations `Pres2`, moved in time by the solution operator
`solOp` and summed by the Duhamel integral `duhamel`. The records `Hab`, `HabSel`, `S4Hyp` and
`GaugeHyp` are the hypotheses of Lemma 4.4 and Proposition 4.9, and `parA`, `psiK`, `uK` build the
local expansion of the Biot-Savart velocity that Lemma 4.2 compares with the true one.

The flow and amplitude propagators of a recipe are propagators of linear equations in the sense of
`IsLinPropagator` (`BoussinesqBlowup.Kit.LinPropagator`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

/-- The quarter turn counterclockwise, `perp v = (-v₁, v₀)`. -/
@[expose] def perp (v : R2) : R2 := (-(v 1)) • e 0 + (v 0) • e 1

/-- The quarter turn is skew: `⟨v^⊥, w⟩ = -⟨v, w^⊥⟩`. -/
theorem inner_perp_left (v w : R2) : inner ℝ (perp v) w = -inner ℝ v (perp w) := by
  simp only [perp, EuclideanSpace.inner_eq_star_dotProduct, e]
  simp [Fin.sum_univ_two, dotProduct]

/-- Rotating twice by a right angle is `-1`: `(v^⊥)^⊥ = -v`. -/
theorem perp_perp (v : R2) : perp (perp v) = -v := by
  ext i
  fin_cases i <;> simp [perp, e]

/-- The quarter turn in coordinates: `(a e₀ + b e₁)^⊥ = -b e₀ + a e₁`. -/
theorem perp_smul_e_add_smul_e (a b : ℝ) :
    perp (a • e 0 + b • e 1 : R2) = (-b) • e 0 + a • e 1 := by
  ext i
  fin_cases i <;> simp [perp, e]

/-- The first frame vector `(cos ψ, sin ψ)` of the frame turned by the angle `ψ`. -/
@[expose] def frameE1 (ψ : ℝ) : R2 := (Real.cos ψ) • e 0 + (Real.sin ψ) • e 1

/-- The second frame vector `(-sin ψ, cos ψ)` of the frame turned by the angle `ψ`. -/
@[expose] def frameE2 (ψ : ℝ) : R2 := (-(Real.sin ψ)) • e 0 + (Real.cos ψ) • e 1

/-- The ramp profile `w_b` that switches a layer on: smooth, zero on `(-∞, 0]`, one on `[1, ∞)`,
with slope in `[0, 2]`. -/
structure IsRampProfile (w : ℝ → ℝ) : Prop where
  /-- The ramp is smooth. -/
  smooth : ContDiff ℝ ∞ w
  /-- The ramp vanishes for `s ≤ 0`. -/
  zero : ∀ s ≤ 0, w s = 0
  /-- The ramp equals one for `s ≥ 1`. -/
  one : ∀ s, 1 ≤ s → w s = 1
  /-- The slope of the ramp lies in `[0, 2]` everywhere. -/
  deriv_range : ∀ s, 0 ≤ deriv w s ∧ deriv w s ≤ 2

/-- The core cutoff `χ₀`: smooth, compactly supported, even and equal to one on the closed disc of
radius 2. It cuts off the base layer of the tower. -/
structure IsCoreCutoff (χ : R2 → ℝ) : Prop where
  /-- The cutoff is smooth. -/
  smooth : ContDiff ℝ ∞ χ
  /-- The cutoff has compact support. -/
  compact : HasCompactSupport χ
  /-- The cutoff is even. -/
  even : ∀ x, χ (-x) = χ x
  /-- The cutoff equals one on the closed disc of radius 2. -/
  one_on_core : ∀ x : R2, ‖x‖ ≤ 2 → χ x = 1

/-- The corrector bump `χ_c`: smooth, compactly supported, even and of integral one. A multiple of
it corrects the vorticity of a layer to zero mean. -/
structure IsCorrectorBump (χ : R2 → ℝ) : Prop where
  /-- The bump is smooth. -/
  smooth : ContDiff ℝ ∞ χ
  /-- The bump has compact support. -/
  compact : HasCompactSupport χ
  /-- The bump is even. -/
  even : ∀ x, χ (-x) = χ x
  /-- The bump has integral one over the plane. -/
  integral_one : ∫ x, χ x = 1

/-- The steering profile `H` of the stirrer: smooth, compactly supported, radial, and equal to
`|x|^2 / 2` on the closed disc of radius 2, so that near the origin the stirrer is a rigid
rotation. -/
structure IsSteeringProfile (H : R2 → ℝ) : Prop where
  /-- The profile is smooth. -/
  smooth : ContDiff ℝ ∞ H
  /-- The profile has compact support. -/
  compact : HasCompactSupport H
  /-- The profile depends only on `|x|`. -/
  radial : ∀ x y : R2, ‖x‖ = ‖y‖ → H x = H y
  /-- The profile equals `|x|^2 / 2` on the closed disc of radius 2. -/
  core : ∀ x : R2, ‖x‖ ≤ 2 → H x = ‖x‖ ^ 2 / 2

/-- The five fixed profiles of the construction, chosen once for all layers: seed envelope, ramp,
core cutoff, corrector bump and steering profile, each with its defining properties. -/
structure Profiles where
  /-- The seed envelope, equal to one near the origin and supported in the unit ball. -/
  f : R2 → ℝ
  /-- The ramp profile that switches a layer on. -/
  wb : ℝ → ℝ
  /-- The core cutoff of the base layer. -/
  χ0 : R2 → ℝ
  /-- The bump that carries the zero mean correction of the vorticity. -/
  χc : R2 → ℝ
  /-- The steering profile of the stirrer. -/
  H : R2 → ℝ
  /-- `f` is a seed profile: smooth, with values in `[0, 1]`, one on the disc of radius `1/2`,
  supported in the unit ball, and even in each coordinate. -/
  hf : Analysis.IsSeedProfile f
  /-- `wb` is a ramp profile. -/
  hw : IsRampProfile wb
  /-- `χ0` is a core cutoff. -/
  hχ : IsCoreCutoff χ0
  /-- `χc` is a corrector bump. -/
  hχc : IsCorrectorBump χc
  /-- `H` is a steering profile. -/
  hH : IsSteeringProfile H

/-- The parameters of one layer: the exponent β, at most `1/80`, which fixes every order and scale,
the log-gain Λ of the stage, which fixes the frequency, and the two numbers `steer` and `aPrev` that
give the tilt `ψ₀ = steer * aPrev^(-1/3)`. -/
structure LayerParams where
  /-- The exponent of the layer. -/
  β : ℝ
  /-- The logarithm of the growth factor the layer gains during its stage. -/
  Λ : ℝ
  /-- The steering factor in the tilt `ψ₀`. -/
  steer : ℝ
  /-- The second number in the tilt, which enters as `aPrev^(-1/3)`. -/
  aPrev : ℝ
  /-- β is positive. -/
  β_pos : 0 < β
  /-- β is at most `1/80`. -/
  β_le : β ≤ 1 / 80
  /-- `aPrev` is positive. -/
  aPrev_pos : 0 < aPrev

namespace LayerParams

/-- The number `m₀ = ⌊1/(8β)⌋ - 10` of derivatives in which the force of the layer is small, a
subtraction in the natural numbers that stops at zero. -/
@[expose] def m0 (p : LayerParams) : ℕ := Nat.floor (1 / (8 * p.β)) - 10
/-- The degree `M = ⌈1/β^2⌉` of the phase polynomial, also the number of pieces of the layer. -/
@[expose] def M (p : LayerParams) : ℕ := Nat.ceil (1 / p.β ^ 2)
/-- The frequency `N = exp(Λ / (m₀ + β))` of the layer. -/
@[expose] def N (p : LayerParams) : ℝ := Real.exp (p.Λ / (p.m0 + p.β))
/-- The envelope radius `ℓ = N^(-2β)`. -/
@[expose] def ell (p : LayerParams) : ℝ := p.N ^ (-(2 * p.β))
/-- The seed amplitude `N^(-1 - m₀)` at which the layer is planted. -/
@[expose] def thetaSeed (p : LayerParams) : ℝ := p.N ^ (-(1 : ℝ) - p.m0)
/-- The parked amplitude `N^(-1 + β)` at which the layer stops, `e^Λ` times the seed amplitude. -/
@[expose] def thetaPark (p : LayerParams) : ℝ := p.N ^ (-1 + p.β)

/-- The frequency of a layer is positive. -/
theorem N_pos (p : LayerParams) : 0 < p.N := by
  unfold LayerParams.N; exact Real.exp_pos _

/-- The envelope radius of a layer is positive. -/
theorem ell_pos (p : LayerParams) : 0 < p.ell := by
  unfold LayerParams.ell; exact Real.rpow_pos_of_pos p.N_pos _

/-- The seed amplitude of a layer is positive. -/
theorem thetaSeed_pos (p : LayerParams) : 0 < p.thetaSeed := by
  unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos p.N_pos _

/-- The parked amplitude of a layer is positive. -/
theorem thetaPark_pos (p : LayerParams) : 0 < p.thetaPark := by
  unfold LayerParams.thetaPark; exact Real.rpow_pos_of_pos p.N_pos _

/-- The tilt `ψ₀ = steer * aPrev^(-1/3)` of the stage. -/
@[expose] def psi0 (p : LayerParams) : ℝ := p.steer * p.aPrev ^ (-(1 / 3 : ℝ))
/-- The deformation bound `γ* = 10 / ψ₀` on the linear flow of the background. -/
@[expose] def gammaStar (p : LayerParams) : ℝ := 10 / p.psi0
/-- The gauge `(log N)^C` that bounds every constant of the background. -/
@[expose] def gauge (p : LayerParams) (C : ℝ) : ℝ := Real.log p.N ^ C

end LayerParams

/-- The background on which a layer is built: velocity `U`, temperature `Th` and vorticity `Om` on
the time interval `[tIn, τ]`, with a frame angle and a flag that picks the initial direction of the
wave vector. -/
structure Background where
  /-- The start time of the stage. -/
  tIn : ℝ
  /-- The end time of the stage. -/
  τ : ℝ
  /-- The stirrer angle as a function of time, which the construction of the layer does not read. -/
  ψ : ℝ → ℝ
  /-- The background velocity field. -/
  U : ℝ → R2 → R2
  /-- The background temperature. -/
  Th : ℝ → R2 → ℝ
  /-- The background vorticity. -/
  Om : ℝ → R2 → ℝ
  /-- The frame angle α, whose frame vectors are `e₁' = (cos α, sin α)` and
  `e₂' = (-sin α, cos α)`. -/
  frame : ℝ
  /-- The flag that picks the initial wave direction `e₁' - Xin • e₂'`. -/
  Xin : ℝ
  /-- The flag is `0` or `1`. -/
  hXin : Xin = 0 ∨ Xin = 1

namespace Background

/-- The temperature gradient `G(t) = ∇Th(t, 0)` of the background at the origin. -/
@[expose] def G (B : Background) (t : ℝ) : R2 := (pd 0 (B.Th t) 0) • e 0 + (pd 1 (B.Th t) 0) • e 1
/-- The velocity gradient `D(t) = DU(t, 0)` of the background at the origin. -/
@[expose] def D (B : Background) (t : ℝ) : R2 →L[ℝ] R2 := fderiv ℝ (B.U t) 0
/-- The flat value `A_flat = |G(tIn)|`, the size of the temperature gradient when the layer
starts. -/
@[expose] def Aflat (B : Background) : ℝ := ‖B.G B.tIn‖
/-- The growth rate `σ = √(κ A_flat)` of a layer on this background. -/
@[expose] def sigma (B : Background) (κ : ℝ) : ℝ := Real.sqrt (κ * B.Aflat)
/-- The vorticity scale `ν = N √(κ / A_flat)`, the ratio between the vorticity and temperature
amplitudes of a layer of frequency `N`. -/
@[expose] def nu (B : Background) (κ N : ℝ) : ℝ := N * Real.sqrt (κ / B.Aflat)

/-- The vorticity scale `ν = N * √(κ / A)` is nonnegative when `0 ≤ N`. -/
theorem nu_nonneg (B : Background) (κ : ℝ) {N : ℝ} (hN : 0 ≤ N) : 0 ≤ B.nu κ N :=
  mul_nonneg hN (Real.sqrt_nonneg _)

/-- The degree `M` Taylor polynomial at the origin of the velocity at time `t`. -/
@[expose] def PMU (B : Background) (M : ℕ) (t : ℝ) : R2 → R2 := Analysis.taylorTruncVec M (B.U t)
/-- The degree `M` Taylor polynomial at the origin of the temperature at time `t`. -/
@[expose] def PMTh (B : Background) (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (B.Th t)
/-- The degree `M` Taylor polynomial at the origin of the vorticity at time `t`. -/
@[expose] def PMOm (B : Background) (M : ℕ) (t : ℝ) : R2 → ℝ := Analysis.taylorTrunc M (B.Om t)
/-- The first frame vector of the background frame. -/
@[expose] def e1' (B : Background) : R2 := frameE1 B.frame
/-- The second frame vector of the background frame. -/
@[expose] def e2' (B : Background) : R2 := frameE2 B.frame
/-- The initial direction of the wave vector, `e₁' - Xin • e₂'`, so either `e₁'` or `e₁' - e₂'`. -/
@[expose] def seedDir (B : Background) : R2 := B.e1' - B.Xin • B.e2'

/-- Both coordinates of the initial direction `e₁' - Xin • e₂'` are at most `2` in absolute
value. -/
theorem abs_seedDir_le (B : Background) : |B.seedDir 0| ≤ 2 ∧ |B.seedDir 1| ≤ 2 := by
  obtain ⟨hc1, hc2⟩ := abs_le.mp (Real.abs_cos_le_one B.frame)
  obtain ⟨hs1, hs2⟩ := abs_le.mp (Real.abs_sin_le_one B.frame)
  rcases B.hXin with hX | hX <;>
  · constructor <;>
    · simp only [Fin.isValue, seedDir, e1', frameE1, e, hX, e2', frameE2, neg_smul, smul_add,
        smul_neg, zero_smul, neg_zero, add_zero, sub_zero, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true,
        PiLp.single_eq_of_ne, mul_zero, one_ne_zero, zero_add, one_smul, PiLp.sub_apply,
        PiLp.neg_apply, sub_neg_eq_add]
      rw [abs_le]
      constructor <;> linarith

/-- Well-formedness of a background: a nonempty interval, `U` and `Th` smooth on `[tIn, τ] × ℝ²`
and ψ smooth on `[tIn, τ]`, `U` and `Th` odd, `Om` the curl of `U`, and `U` divergence free. -/
structure WellFormed (B : Background) : Prop where
  /-- The stage has positive length. -/
  tIn_lt : B.tIn < B.τ
  /-- The velocity is jointly smooth in time and space on the stage. -/
  smoothU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2) (Icc B.tIn B.τ ×ˢ univ)
  /-- The temperature is jointly smooth in time and space on the stage. -/
  smoothTh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2) (Icc B.tIn B.τ ×ˢ univ)
  /-- The stirrer angle is smooth on the stage. -/
  smoothψ : ContDiffOn ℝ ∞ B.ψ (Icc B.tIn B.τ)
  /-- The velocity is odd in space, so the origin never moves. -/
  oddU : ∀ t ∈ Icc B.tIn B.τ, ∀ x, B.U t (-x) = -B.U t x
  /-- The temperature is odd in space. -/
  oddTh : ∀ t ∈ Icc B.tIn B.τ, ∀ x, B.Th t (-x) = -B.Th t x
  /-- The vorticity is the curl of the velocity. -/
  Om_eq : ∀ t ∈ Icc B.tIn B.τ, ∀ x, B.Om t x = curl2 (B.U t) x
  /-- The velocity is divergence free. -/
  divFree : ∀ t ∈ Icc B.tIn B.τ, ∀ x, div2 (B.U t) x = 0

end Background

/-- Hypotheses on a phase function `X` at one time: odd, a polynomial of degree `M`, gradient at the
origin between `2^(-1/2)` and `γ`, and close to its linear part on the ball of radius `2ℓ'`, with
constant `CX`. -/
structure HX (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) : Prop where
  /-- The phase is odd. -/
  odd : ∀ x, X (-x) = -X x
  /-- The phase is a polynomial of degree at most `M`. -/
  poly : ∃ G : Analysis.Poly M, ∀ x, X x = Analysis.Poly.eval G x
  /-- The gradient at the origin has length at least `2^(-1/2)`. -/
  grad_lower : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ gradSize X 0
  /-- The gradient at the origin has length at most `γ`. -/
  grad_upper : gradSize X 0 ≤ γ
  /-- For `j ≤ M + 2`, the `C^j` norm on the ball of radius `2ℓ'` of the phase minus its linear
  Taylor part is at most `CX ℓ'^(3 - j)`, with the exponent cut off at zero. -/
  nonlin : ∀ j ≤ M + 2,
    Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j (fun x ↦ X x - Analysis.taylorTrunc 1 X x) ≤
      ENNReal.ofReal (CX * ℓ' ^ (max (3 - j) 0))
  /-- On the ball of radius `2ℓ'` the derivative differs from the derivative at the origin by at
  most `CX ℓ'^2`. -/
  grad_dev : ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'), ‖fderiv ℝ X x - fderiv ℝ X 0‖ ≤ CX * ℓ' ^ 2

/-- The largest radius allowed by `PhaseHyp`, `min 1 √((2^(-1/2) - 1/3) / CX)`. Below it the
gradient bound of `HX` keeps `|∇X| ≥ 1/3` on the ball of radius `2ℓ'`. The argument `γ` is
unused. -/
@[expose] def ell0' (_γ CX : ℝ) : ℝ := min 1 (Real.sqrt (((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / 3) / CX))

/-- A presentation of a piece of a layer: coefficient families for the temperature part and for the
vorticity part, indexed by harmonic, slot, time and position. -/
structure Pres2 where
  /-- The temperature coefficients, realized with sines. -/
  th : Analysis.Pres
  /-- The vorticity coefficients, realized with cosines. -/
  om : Analysis.Pres

namespace Pres2

/-- The phase `N l X(t, x) + q π/2` of harmonic `l` in slot `q`. -/
@[expose] def phase (X : ℝ → R2 → ℝ) (N : ℝ) (l : ℕ) (q : Fin 2) (t : ℝ) (x : R2) : ℝ :=
  N * l * X t x + Analysis.slotPhase q

/-- The temperature realized by a presentation, `∑ g_{l,q}(t, x) sin(N l X(t, x) + q π/2)` over
harmonics `l ≤ L` and slots `q`. -/
@[expose] def realTh (X : ℝ → R2 → ℝ) (N : ℝ) (P : Pres2) (t : ℝ) (x : R2) : ℝ :=
  ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2, P.th.g l q t x * Real.sin (phase X N l q t x)

/-- The vorticity realized by a presentation, the same sum as `realTh` with cosines. -/
@[expose] def realOm (X : ℝ → R2 → ℝ) (N : ℝ) (P : Pres2) (t : ℝ) (x : R2) : ℝ :=
  ∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2, P.om.g l q t x * Real.cos (phase X N l q t x)

/-- The zero presentation. -/
@[expose] def zero : Pres2 := ⟨Analysis.Pres.zero, Analysis.Pres.zero⟩
/-- The sum of two presentations, coefficient by coefficient. -/
@[expose]
def add (P Q : Pres2) : Pres2 := ⟨Analysis.Pres.add P.th Q.th, Analysis.Pres.add P.om Q.om⟩
/-- The negative of a presentation. -/
@[expose] def neg (P : Pres2) : Pres2 := ⟨Analysis.Pres.neg P.th, Analysis.Pres.neg P.om⟩
/-- Multiplies every coefficient of a presentation by `w(t)`, a function of time only. -/
@[expose] def smulTime (w : ℝ → ℝ) (P : Pres2) : Pres2 :=
  ⟨Analysis.Pres.smulFun (fun t _ ↦ w t) P.th, Analysis.Pres.smulFun (fun t _ ↦ w t) P.om⟩

end Pres2

/-- The initial phase polynomial, the degree `M` jet of the linear form `⟨seedDir, x⟩`. -/
@[expose] def phaseDatum (B : Background) (M : ℕ) : Analysis.Poly M :=
  Analysis.jet M (Analysis.linForm B.seedDir)

/-- `Xt` is the transported phase of degree `M`: it solves the truncated transport equation
`d/dt X = jet_M(-jet_M U · ∇X)` on the stage and starts at `phaseDatum`. -/
structure IsTransportedPhase (B : Background) (M : ℕ) (Xt : ℝ → Analysis.Poly M) : Prop where
  /-- The phase polynomials solve the truncated transport equation with both orders `M` on the
  stage. -/
  solves : Analysis.SolvesTrunc M M B.U (Icc B.tIn B.τ) Xt
  /-- At the start time the phase is the linear form `⟨seedDir, x⟩`. -/
  datum : Xt B.tIn = phaseDatum B M

/-- The generator of the amplitude system, the linear map `(v₀, v₁) ↦ (a v₁, b v₀)`, with matrix `a`
above and `b` below the diagonal. -/
@[expose] def ampGen (a b : ℝ) : R2 →L[ℝ] R2 :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (a • e 0) +
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (b • e 1)

/-- The unit-frequency wave vector at time `t`, the linear part of the phase polynomial. -/
@[expose] def xiN {M : ℕ} (Xt : ℝ → Analysis.Poly M) (t : ℝ) : R2 := Analysis.Poly.linVec (Xt t)

/-- The coefficient `a = -⟨ξ^⊥, G⟩ / (|ξ|^2 A_flat)` of the amplitude system, with `ξ = xiN` and `G`
the background temperature gradient. -/
@[expose] def aCoef {M : ℕ} (B : Background) (Xt : ℝ → Analysis.Poly M) (t : ℝ) : ℝ :=
  -(inner ℝ (perp (xiN Xt t)) (B.G t)) / (‖xiN Xt t‖ ^ 2 * B.Aflat)

/-- The coefficient `b = ξ₀` of the amplitude system, the horizontal component of the wave
vector. -/
@[expose] def bCoef {M : ℕ} (Xt : ℝ → Analysis.Poly M) (t : ℝ) : ℝ := xiN Xt t 0

/-- The kinematic recipe of a layer: the transported phase polynomials, the propagator Φ of the
linear flow `x' = D(t) x`, and the amplitude propagator `R̂` of `σ • ampGen a b`, all on the stage
of the background. -/
structure RecipeKin (κ : ℝ) (M : ℕ) (B : Background) where
  /-- The phase polynomials, one for each time. -/
  Xt : ℝ → Analysis.Poly M
  /-- The two-time propagator of the background's linear flow. -/
  Phi : ℝ → ℝ → (R2 →L[ℝ] R2)
  /-- The two-time propagator of the amplitude system. -/
  Rhat : ℝ → ℝ → (R2 →L[ℝ] R2)
  /-- The phase polynomials form the transported phase. -/
  phase : IsTransportedPhase B M Xt
  /-- `Phi` is the propagator of `D(t)` on the stage. -/
  flow : IsLinPropagator (fun t ↦ B.D t) (Icc B.tIn B.τ) Phi
  /-- `Rhat` is the propagator of `σ • ampGen (a t) (b t)` on the stage. -/
  prop : IsLinPropagator (fun t ↦ B.sigma κ • ampGen (aCoef B Xt t) (bCoef Xt t))
    (Icc B.tIn B.τ) Rhat

namespace RecipeKin

variable {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)

/-- The phase at time `t` as a function on the plane. -/
@[expose] def X (t : ℝ) (x : R2) : ℝ := Analysis.Poly.eval (R.Xt t) x
/-- The unit-frequency wave vector at time `t`. -/
@[expose] def xiN (t : ℝ) : R2 := Layer.xiN R.Xt t
/-- The coefficient `a` of the amplitude system at time `t`. -/
@[expose] def a (t : ℝ) : ℝ := aCoef B R.Xt t
/-- The coefficient `b` of the amplitude system at time `t`. -/
@[expose] def b (t : ℝ) : ℝ := bCoef R.Xt t
/-- The point at time `s` that the linear flow carries to `x` at time `t`, that is `Φ(s, t) x`. -/
@[expose] def backLabel (t s : ℝ) (x : R2) : R2 := R.Phi s t x
/-- The growth of the layer, the first entry of `R̂(t, tIn) e₀`. -/
@[expose] def growth (t : ℝ) : ℝ := R.Rhat t B.tIn (e 0) 0
/-- The scaled vorticity of the layer, the second entry of `R̂(t, tIn) e₀`. -/
@[expose] def whatD (t : ℝ) : ℝ := R.Rhat t B.tIn (e 0) 1
/-- The truncation error of the phase equation: the advection of the phase by the degree `M` Taylor
polynomial of `U`, minus its own degree `M` Taylor polynomial. -/
@[expose] def RX (t : ℝ) (x : R2) : ℝ :=
  advect (B.PMU M t) (R.X t) x - Analysis.taylorTrunc M (advect (B.PMU M t) (R.X t)) x
/-- The temperature amplitude `Θ(t) = w(t) θ_seed growth(t)` of the layer for the ramp `w`. -/
@[expose] def Theta (w : ℝ → ℝ) (thetaSeed : ℝ) (t : ℝ) : ℝ := w t * thetaSeed * R.growth t
/-- The vorticity amplitude `Ω(t) = ν w(t) θ_seed whatD(t)` of the layer for the ramp `w`. -/
@[expose] def Omega (N : ℝ) (w : ℝ → ℝ) (thetaSeed : ℝ) (t : ℝ) : ℝ :=
  B.nu κ N * (w t * thetaSeed * R.whatD t)
/-- The wave vector `ξ = N ξ_N` at frequency `N`. -/
@[expose] def xi (N : ℝ) (t : ℝ) : R2 := N • R.xiN t
/-- The predicted size `|Θ| |ξ|` of the temperature gradient of the layer at the origin. -/
@[expose]
def Agrad (N : ℝ) (w : ℝ → ℝ) (thetaSeed : ℝ) (t : ℝ) : ℝ := |R.Theta w thetaSeed t| * ‖R.xi N t‖

end RecipeKin

/-- Evolves one pair of coefficients from time `s` to time `t`: the envelopes are read at the back
label `Φ(s, t) x`, the vorticity is divided by `νl`, the pair is mixed by `R̂(t, s)`, and the
vorticity is scaled back by `νl`. -/
@[expose] def solOpPair {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (νl : ℝ)
    (gθ gω : R2 → ℝ) (s t : ℝ) : (R2 → ℝ) × (R2 → ℝ) :=
  (fun x ↦ R.Rhat t s ((gθ (R.backLabel t s x)) • e 0 + (gω (R.backLabel t s x) / νl) • e 1) 0,
   fun x ↦ νl * R.Rhat t s ((gθ (R.backLabel t s x)) • e 0 + (gω (R.backLabel t s x) / νl) • e 1) 1)

/-- The solution operator: evolves every harmonic of a presentation, taken at time `s`, to every
time `t` by `solOpPair` with vorticity scale `ν l` for harmonic `l`. -/
@[expose] def solOp {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (N : ℝ) (s : ℝ)
    (P : Pres2) : Pres2 :=
  ⟨⟨max P.th.L P.om.L, fun l q t x ↦
      (solOpPair R (B.nu κ N * l) (P.th.coef l q s) (P.om.coef l q s) s t).1 x⟩,
   ⟨max P.th.L P.om.L, fun l q t x ↦
      (solOpPair R (B.nu κ N * l) (P.th.coef l q s) (P.om.coef l q s) s t).2 x⟩⟩

/-- The Duhamel integral of a source presentation `H`, whose coefficients at time `t` are
`∫_{tIn}^t solOp(s)(H(s))(t) ds`. -/
@[expose]
def duhamel {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (N : ℝ) (H : Pres2) : Pres2 :=
  ⟨⟨max H.th.L H.om.L, fun l q t x ↦ ∫ s in B.tIn..t, (solOp R N s H).th.g l q t x⟩,
   ⟨max H.th.L H.om.L, fun l q t x ↦ ∫ s in B.tIn..t, (solOp R N s H).om.g l q t x⟩⟩

/-- The constants that describe a background and its recipe: the propagator constant `CR'`, the
Taylor base `P`, the bound `Tera` on the length of the stage and the phase constant `CX`. -/
structure S4Const where
  /-- The constant in the relative bound on the amplitude propagator. -/
  CR' : ℝ
  /-- The base of the Taylor bounds, the `k`-th derivatives of the background being at most
  `P^(k+1)`. -/
  P : ℝ
  /-- A bound on the length of the stage. -/
  Tera : ℝ
  /-- The constant of the phase hypotheses `HX`. -/
  CX : ℝ
  /-- `CR'` is positive. -/
  CR'_pos : 0 < CR'
  /-- `P` is at least one. -/
  P_one : 1 ≤ P
  /-- `Tera` is positive. -/
  Tera_pos : 0 < Tera
  /-- `CX` is positive. -/
  CX_pos : 0 < CX

/-- The shape of a stage in terms of the amplitude coefficients `a`, `b` and the first column of
`R̂`, the hypotheses of Lemma 4.4. The crossing time `tv`, the landing time `T` and the end `th` of
the hold split the stage into a growth phase, a slow phase, a hold and a tail, with the tilt `ψ0`
and a ratio `ρnext` in the bounds. -/
structure Hab {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (ψ0 ρnext tv T th : ℝ) : Prop where
  /-- `tIn < tv < T ≤ th ≤ τ`. -/
  times : B.tIn < tv ∧ tv < T ∧ T ≤ th ∧ th ≤ B.τ
  /-- The crossing comes after the burn-in time `tIn + 2/σ`. -/
  burnin_le : B.tIn + 2 / B.sigma κ ≤ tv
  /-- `0 < ψ0 ≤ 0.01`. -/
  psi0_range : 0 < ψ0 ∧ ψ0 ≤ 0.01
  /-- The growth rate σ is positive. -/
  sigma_pos : 0 < B.sigma κ
  /-- `ρnext ≥ 42`. -/
  rho_ge : 42 ≤ ρnext
  /-- `36 ρnext^(-1/2) / ψ0 + 0.018 ψ0 ≤ (log 2) / 2`. -/
  smallness : 36 * ρnext ^ (-(1 / 2 : ℝ)) / ψ0 + 0.018 * ψ0 ≤ Real.log 2 / 2
  /-- `a` and `b` are continuous on the stage. -/
  cont : ContinuousOn R.a (Icc B.tIn B.τ) ∧ ContinuousOn R.b (Icc B.tIn B.τ)
  /-- `a > 0` on the stage. -/
  a_pos : ∀ t ∈ Icc B.tIn B.τ, 0 < R.a t
  /-- `a ≤ 1.32` on the stage. -/
  a_le : ∀ t ∈ Icc B.tIn B.τ, R.a t ≤ 1.32
  /-- The growth is positive on the stage. -/
  growth_pos : ∀ t ∈ Icc B.tIn B.τ, 0 < R.growth t
  /-- `a > 0` up to the crossing. -/
  h1_a : ∀ t ∈ Icc B.tIn tv, 0 < R.a t
  /-- `b > 0` before the crossing and `b(tv) = 0`. -/
  h1_b : (∀ t ∈ Ico B.tIn tv, 0 < R.b t) ∧ R.b tv = 0
  /-- Up to the crossing `whatD ≤ (0.32 / ψ0) growth`. -/
  h1_sup : ∀ t ∈ Icc B.tIn tv, R.whatD t ≤ (0.32 / ψ0) * R.growth t
  /-- From the burn-in time to the crossing `whatD ≥ 0.619 growth`. -/
  h1_inf : ∀ t ∈ Icc (B.tIn + 2 / B.sigma κ) tv, 0.619 * R.growth t ≤ R.whatD t
  /-- During the burn-in `a ≤ 3/2` and `|b| ≤ 3/2`. -/
  h1' : ∀ t ∈ Icc B.tIn (B.tIn + 2 / B.sigma κ), R.a t ≤ 3 / 2 ∧ |R.b t| ≤ 3 / 2
  /-- `b ≤ 0` on the slow phase `[tv, T]`. -/
  h2_sign : ∀ t ∈ Icc tv T, R.b t ≤ 0
  /-- On the slow phase `a ≤ 1.3 ψ0^2` and `|b| ≤ 0.36`. -/
  h2_size : ∀ t ∈ Icc tv T, R.a t ≤ 1.3 * ψ0 ^ 2 ∧ |R.b t| ≤ 0.36
  /-- The slow duration `σ ψ0 (T - tv)` is at most `1.60`. -/
  h2_dur : B.sigma κ * ψ0 * (T - tv) ≤ 1.60
  /-- `b = 0` on the hold `[T, th]`, so the vorticity amplitude is held. -/
  h3_b : ∀ t ∈ Icc T th, R.b t = 0
  /-- `σ ∫_T^th a ≤ 0.107 ψ0^2`. -/
  h3_a : B.sigma κ * ∫ t in T..th, R.a t ≤ 0.107 * ψ0 ^ 2
  /-- `σ ∫_th^τ |b| ≤ 36 ρnext^(-1/2) / ψ0` on the tail. -/
  h4_b : B.sigma κ * ∫ t in th..B.τ, |R.b t| ≤ 36 * ρnext ^ (-(1 / 2 : ℝ)) / ψ0
  /-- `σ ∫_th^τ √(a |b|) ≤ 2.5 ρnext^(-1/4)` on the tail. -/
  h4_ab : B.sigma κ * ∫ t in th..B.τ, Real.sqrt (R.a t * |R.b t|) ≤ 2.5 * ρnext ^ (-(1 / 4 : ℝ))
  /-- `σ ∫_T^τ a ≤ 0.018 ψ0` after the landing. -/
  h4_a : B.sigma κ * ∫ t in T..B.τ, R.a t ≤ 0.018 * ψ0
  /-- `σ ∫_th^τ a |whatD| / |growth| ≤ 0.08 ψ0 ρnext^(-1/2)` on the tail. -/
  h4_feed : B.sigma κ * ∫ t in th..B.τ, R.a t * (|R.whatD t| / |R.growth t|) ≤
    0.08 * ψ0 * ρnext ^ (-(1 / 2 : ℝ))

/-- The landing selection of a stage, a hypothesis of Lemma 4.4 and Proposition 4.9: the growth is
monotone on `[tv, T]`, `whatD` is positive on `[tv, T)` and vanishes at the landing time `T`. -/
structure HabSel {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (tv T : ℝ) : Prop where
  /-- The growth is monotone on `[tv, T]`. -/
  mono : MonotoneOn R.growth (Icc tv T)
  /-- The scaled vorticity is positive before the landing. -/
  pos : ∀ t ∈ Ico tv T, 0 < R.whatD t
  /-- The scaled vorticity vanishes at the landing time, so the layer parks there. -/
  parks : R.whatD T = 0

/-- The quantitative hypotheses of Proposition 4.9 on a background and its recipe, with the
constants `K`. -/
structure S4Hyp {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (p : LayerParams)
    (K : S4Const) : Prop where
  /-- The background is well formed. -/
  wf : B.WellFormed
  /-- Relative propagator bound: `‖R̂(t, s)‖ growth(s) ≤ CR' growth(t)` for `s ≤ t` in the stage. -/
  propagator : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, s ≤ t →
    ‖R.Rhat t s‖ * R.growth s ≤ K.CR' * R.growth t
  /-- The linear flow deforms by at most `γ*`: `‖Φ(t, s)‖ ≤ γ*`. -/
  deform : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ,
    ‖R.Phi t s‖ ≤ p.gammaStar
  /-- The unit-frequency wave vector has length between `2^(-1/2)` and `6.5 / ψ₀`. -/
  stretch : ∀ t ∈ Icc B.tIn B.τ,
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧ ‖R.xiN t‖ ≤ 6.5 / p.psi0
  /-- At every time the phase satisfies `HX` with degree `M`, gradient bound `γ*`, constant `CX` and
  radius `γ* ℓ`. -/
  phaseHX : ∀ t ∈ Icc B.tIn B.τ, HX (R.X t) M p.gammaStar K.CX (p.gammaStar * p.ell)
  /-- Each component of `U` has `C^k` norm at most `P^(k+1)` on the ball of radius 2, for
  `k ≤ m₀ + 2 + (M + 1)(2M + 2)`. -/
  taylorU : ∀ t ∈ Icc B.tIn B.τ, ∀ i : Fin 2, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ B.U t x i) ≤ ENNReal.ofReal (K.P ^ (k + 1))
  /-- `Th` has `C^k` norm at most `P^(k+1)` on the ball of radius 2, for
  `k ≤ m₀ + 2 + (M + 1)(2M + 2)`. -/
  taylorTh : ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k (B.Th t) ≤ ENNReal.ofReal (K.P ^ (k + 1))
  /-- The stage has length at most `Tera`. -/
  eraLength : B.τ - B.tIn ≤ K.Tera

/-- The growth of a layer is `1` at its entry time, where the propagator `R̂` is the identity. -/
theorem RecipeKin.growth_tIn {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (h : B.tIn ≤ B.τ) : R.growth B.tIn = 1 := by
  change R.Rhat B.tIn B.tIn (e 0) 0 = 1
  rw [R.prop.init B.tIn ⟨le_rfl, h⟩]; simp [e]

/-- Under the stage hypotheses the growth is nonnegative on the stage: the propagator bound from the
entry time gives `‖R̂(t, tIn)‖ ≤ CR' growth(t)`, and `CR' > 0`. -/
theorem S4Hyp.growth_nonneg {κ : ℝ} {M : ℕ} {B : Background} {R : RecipeKin κ M B}
    {p : LayerParams} {K : S4Const} (hS : S4Hyp R p K) {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) :
    0 ≤ R.growth t := by
  have h := hS.propagator B.tIn (left_mem_Icc.2 hS.wf.tIn_lt.le) t ht ht.1
  rw [R.growth_tIn hS.wf.tIn_lt.le, mul_one] at h
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) K.CR'_pos

/-- The gauge hypotheses of Proposition 4.9: `N ≥ e`, `0 < ψ₀ ≤ 0.01`, and the constants `K`, the
bound `γ*`, the flat value, κ and its inverse and the previous frequency `Nprev` all at most the
gauge `(log N)^C`, with `A_flat` and `Nprev` at least one. -/
structure GaugeHyp (κ : ℝ) (p : LayerParams) (B : Background) (K : S4Const)
    (Nprev C : ℝ) : Prop where
  /-- The frequency is at least `e`. -/
  N_ge : Real.exp 1 ≤ p.N
  /-- The tilt is at most `0.01`. -/
  psi0_le : p.psi0 ≤ 0.01
  /-- `CR'` is below the gauge. -/
  CR' : K.CR' ≤ p.gauge C
  /-- `P` is below the gauge. -/
  P : K.P ≤ p.gauge C
  /-- `Tera` is below the gauge. -/
  Tera : K.Tera ≤ p.gauge C
  /-- `CX` is below the gauge. -/
  CX : K.CX ≤ p.gauge C
  /-- `γ*` is below the gauge. -/
  gammaStar : p.gammaStar ≤ p.gauge C
  /-- The tilt is positive. -/
  psi0_pos : 0 < p.psi0
  /-- `1 ≤ A_flat ≤ (log N)^C`. -/
  Aflat : 1 ≤ B.Aflat ∧ B.Aflat ≤ p.gauge C
  /-- `κ` is positive and both `κ` and `κ⁻¹` are below the gauge. -/
  kappa : 0 < κ ∧ κ ≤ p.gauge C ∧ (p.gauge C)⁻¹ ≤ κ
  /-- `1 ≤ Nprev ≤ (log N)^C`. -/
  Nprev : 1 ≤ Nprev ∧ Nprev ≤ p.gauge C

/-- Under the gauge hypotheses, `1 ≤ log N`. -/
theorem GaugeHyp.one_le_log_N {κ : ℝ} {p : LayerParams} {B : Background} {K : S4Const} {Nprev C : ℝ}
    (hG : GaugeHyp κ p B K Nprev C) : 1 ≤ Real.log p.N := by
  have := Real.log_le_log (Real.exp_pos 1) hG.N_ge
  rwa [Real.log_exp] at this

/-- Under the gauge hypotheses, the deformation bound `γ* = 10 / ψ₀` is at least `1`. -/
theorem GaugeHyp.one_le_gammaStar {κ : ℝ} {p : LayerParams} {B : Background}
    {K : S4Const} {Nprev C : ℝ}
    (hG : GaugeHyp κ p B K Nprev C) : 1 ≤ p.gammaStar := by
  unfold LayerParams.gammaStar
  rw [le_div_iff₀ hG.psi0_pos]; linarith [hG.psi0_le]

/-- The partial derivative `∂ᵢ` of a complex-valued function on the plane. -/
@[expose] def pdC (i : Fin 2) (a : R2 → ℂ) (x : R2) : ℂ := fderiv ℝ a x (e i)
/-- The Laplacian of a complex-valued function on the plane. -/
@[expose] def lapC (a : R2 → ℂ) (x : R2) : ℂ := pdC 0 (pdC 0 a) x + pdC 1 (pdC 1 a) x
/-- The Laplacian of a real function on the plane. -/
@[expose] def lap (g : R2 → ℝ) (x : R2) : ℝ := pd 0 (pd 0 g) x + pd 1 (pd 1 g) x
/-- The squared gradient `|∇φ|^2`. -/
@[expose] def gradSq (φ : R2 → ℝ) (x : R2) : ℝ := pd 0 φ x ^ 2 + pd 1 φ x ^ 2

/-- The operator `T a = Δa + 2iN ∇φ · ∇a + iN a Δφ`, the part of `e^(-iNφ) Δ(a e^(iNφ))` other than
`-N^2 |∇φ|^2 a`. -/
@[expose] def parT (N : ℝ) (φl : R2 → ℝ) (a : R2 → ℂ) (x : R2) : ℂ :=
  lapC a x + 2 * Complex.I * N * ((pd 0 φl x : ℂ) * pdC 0 a x + (pd 1 φl x : ℂ) * pdC 1 a x)
    + Complex.I * N * a x * (lap φl x : ℂ)

/-- The terms of the local inversion of the Laplacian on a packet: `a₀ = -g / (N^2 |∇φ|^2)` and
`a_(k+1) = T a_k / (N^2 |∇φ|^2)` with `T = parT`. -/
@[expose] def parA (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ) : ℕ → R2 → ℂ
  | 0 => fun x ↦ -((g x : ℂ) / ((N ^ 2 * gradSq φl x : ℝ) : ℂ))
  | k + 1 => fun x ↦ parT N φl (parA N φl g k) x / ((N ^ 2 * gradSq φl x : ℝ) : ℂ)

/-- The partial sum `a₀ + ... + a_K` of the expansion `parA`. -/
@[expose] def parAK (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) : ℂ :=
  ∑ k ∈ Finset.range (K + 1), parA N φl g k x

/-- The approximate stream function `Re(A_K e^(i(Nφ + ϑ)))` of the packet `g cos(Nφ + ϑ)`, with
`A_K` the partial sum `parAK`. -/
@[expose] def psiK (N : ℝ) (φl : R2 → ℝ) (ϑ : ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) : ℝ :=
  (parAK N φl g K x * Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ))).re

/-- The local expansion of the Biot-Savart velocity of a packet, the rotated gradient of `psiK`. -/
@[expose] def uK (N : ℝ) (φl : R2 → ℝ) (ϑ : ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) : R2 :=
  perpGrad (psiK N φl ϑ g K) x

/-- The remainder of the expansion, `Re(e^(i(Nφ + ϑ)) N^2 |∇φ|^2 a_(K+1))`, by which the Laplacian
of `psiK` differs from the packet. -/
@[expose] def rK (N : ℝ) (φl : R2 → ℝ) (ϑ : ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) : ℝ :=
  (Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ)) * ((N ^ 2 * gradSq φl x : ℝ) : ℂ)
    * parA N φl g (K + 1) x).re

/-- The frozen plane-wave velocity of harmonic `l`, `(g sin Φ / |lξ|^2) perp(lξ)`, for wave vector
`ξ`, phase `Φ` and vorticity envelope `g`. -/
@[expose] def uFr (ξ : R2) (l : ℕ) (Φ : R2 → ℝ) (g : R2 → ℝ) (x : R2) : R2 :=
  (g x * Real.sin (Φ x) / ‖(l : ℝ) • ξ‖ ^ 2) • perp ((l : ℝ) • ξ)

/-- The approximate velocity of the vorticity of a presentation: the expansion `uK` with `M + 1`
terms, summed over harmonics and slots with phase `l X(t)`. -/
@[expose] def uMfun (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres) (t : ℝ) (x : R2) : R2 :=
  ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
    uK N (fun y ↦ l * X t y) (Analysis.slotPhase q) (P.g l q t) M x

/-- A recipe on a background restricts to a background with the same start, frame and seed flag
whose velocity and temperature agree up to its end time, which is no later than the original one.
The restricted recipe has the same phase and propagators. -/
theorem recipeKin_restrict {κ : ℝ} {M : ℕ} (B B' : Background) (htIn : B'.tIn = B.tIn)
    (hτ : B'.τ ∈ Icc B.tIn B.τ)
    (hframe : B'.frame = B.frame) (hXin : B'.Xin = B.Xin)
    (hU : ∀ t ∈ Icc B.tIn B'.τ, B'.U t = B.U t) (hTh : ∀ t ∈ Icc B.tIn B'.τ, B'.Th t = B.Th t)
    (R : RecipeKin κ M B) :
    ∃ R' : RecipeKin κ M B', R'.Xt = R.Xt ∧ R'.Phi = R.Phi ∧ R'.Rhat = R.Rhat := by
  have hsub : Icc B'.tIn B'.τ ⊆ Icc B.tIn B.τ := by rw [htIn]; exact Icc_subset_Icc le_rfl hτ.2
  have hsub' : ∀ t ∈ Icc B'.tIn B'.τ, t ∈ Icc B.tIn B'.τ := fun t ht ↦ ⟨htIn ▸ ht.1, ht.2⟩
  have hG : ∀ t ∈ Icc B.tIn B'.τ, B'.G t = B.G t := fun t ht ↦ by unfold Background.G; rw [hTh t ht]
  have hD : ∀ t ∈ Icc B.tIn B'.τ, B'.D t = B.D t := fun t ht ↦ by unfold Background.D; rw [hU t ht]
  have hA : B'.Aflat = B.Aflat := by unfold Background.Aflat; rw [htIn, hG _ ⟨le_rfl, hτ.1⟩]
  have hσ : B'.sigma κ = B.sigma κ := by unfold Background.sigma; rw [hA]
  have hseed : B'.seedDir = B.seedDir := by
    unfold Background.seedDir Background.e1' Background.e2'; rw [hframe, hXin]
  have hfield : ∀ t ∈ Icc B'.tIn B'.τ, Analysis.truncField M M B'.U t =
      Analysis.truncField M M B.U t := by
    intro t ht
    funext G
    simp only [Analysis.truncField, hU t (hsub' t ht)]
  have hgen : ∀ t ∈ Icc B'.tIn B'.τ,
      B'.sigma κ • ampGen (aCoef B' R.Xt t) (bCoef R.Xt t) =
        B.sigma κ • ampGen (aCoef B R.Xt t) (bCoef R.Xt t) := by
    intro t ht
    unfold aCoef
    rw [hσ, hG t (hsub' t ht), hA]
  refine ⟨⟨R.Xt, R.Phi, R.Rhat, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl, rfl, rfl⟩
  · intro t ht
    rw [hfield t ht]
    exact (R.phase.solves t (hsub ht)).mono hsub
  · rw [htIn]
    change R.Xt B.tIn = Analysis.jet M (Analysis.linForm B'.seedDir)
    rw [hseed]
    exact R.phase.datum
  · intro s hs
    exact R.flow.init s (hsub hs)
  · intro s hs t ht
    rw [hD t (hsub' t ht)]
    exact (R.flow.eqn s (hsub hs) t (hsub ht)).mono hsub
  · intro s hs
    exact R.prop.init s (hsub hs)
  · intro s hs t ht
    have h := (R.prop.eqn s (hsub hs) t (hsub ht)).mono hsub
    rw [← hgen t ht] at h
    exact h

/-- Differentiation under the integral sign in time: if `H(·, x)` has time derivative `H'(·, x)` on
`[a, b]`, `H'` is jointly continuous on `[a, b] × K`, and both vanish off the compact set `K` and
are integrable, then `d/dt ∫ H(t, x) dx = ∫ H'(t, x) dx`. Used for the time derivative of the zero
mean correction of the vorticity. -/
theorem corrector_small_aux_paramInt {a b : ℝ} (H H' : ℝ → R2 → ℝ) (K' : Set R2) (hK : IsCompact K')
    (hH'c : ContinuousOn (fun p : ℝ × R2 ↦ H' p.1 p.2) (Icc a b ×ˢ K'))
    (hd : ∀ x, ∀ τ ∈ Icc a b, HasDerivWithinAt (fun σ ↦ H σ x) (H' τ x) (Icc a b) τ)
    (hz : ∀ τ ∈ Icc a b, ∀ x ∉ K', H τ x = 0) (hz' : ∀ τ ∈ Icc a b, ∀ x ∉ K', H' τ x = 0)
    (hint : ∀ τ ∈ Icc a b, Integrable (H τ) volume)
    (hint' : ∀ τ ∈ Icc a b, Integrable (H' τ) volume) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ ∫ x, H τ x) (∫ x, H' t x) (Icc a b) t := by
  intro t ht
  have hK2 : IsCompact (Icc a b ×ˢ K') := isCompact_Icc.prod hK
  have hU := Metric.uniformContinuousOn_iff.1 (hK2.uniformContinuousOn_of_continuous hH'c)
  set V : ℝ := volume.real K' with hV
  have hV0 : 0 ≤ V := MeasureTheory.measureReal_nonneg
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδ'⟩ := hU (c / (V + 1)) (div_pos hc (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun τ hτd hτ ↦ ?_⟩
  set ε := c / (V + 1) with hε
  have hsub : uIcc t τ ⊆ Icc a b := uIcc_subset_Icc ht hτ
  have hpt : ∀ x, ‖H τ x - H t x - (τ - t) * H' t x‖ ≤ K'.indicator (fun _ ↦ ε * |τ - t|) x := by
    intro x
    by_cases hx : x ∈ K'
    · rw [Set.indicator_of_mem hx]
      have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun σ ↦ H σ x - σ * H' t x) (f' := fun σ ↦ H' σ x - H' t x) (s := uIcc t τ)
        (x := t) (y := τ) (C := ε)
        (fun σ hσ ↦ (((hd x σ (hsub hσ)).mono hsub).sub
          ((hasDerivWithinAt_id σ _).mul_const (H' t x))).congr_deriv (by rw [one_mul]))
        (fun σ hσ ↦ by
          have hσt : dist σ t < δ := by
            refine lt_of_le_of_lt ?_ hτd
            rw [Real.dist_eq, Real.dist_eq]
            exact abs_sub_left_of_mem_uIcc hσ
          have := hδ' (σ, x) ⟨hsub hσ, hx⟩ (t, x) ⟨ht, hx⟩ (by cas)
          rw [Real.dist_eq] at this
          exact this.le)
        (convex_uIcc t τ) left_mem_uIcc right_mem_uIcc
      have hrw : H τ x - H t x - (τ - t) * H' t x = (H τ x - τ * H' t x) -
          (H t x - t * H' t x) := by ring
      rw [hrw]
      simpa [Real.norm_eq_abs] using key
    · rw [Set.indicator_of_notMem hx, hz τ hτ x hx, hz t ht x hx, hz' t ht x hx]
      simp
  have hI : (∫ x, H τ x) - (∫ x, H t x) - (τ - t) * (∫ x, H' t x)
      = ∫ x, (H τ x - H t x - (τ - t) * H' t x) := by
    rw [integral_sub (f := fun x ↦ H τ x - H t x) (g := fun x ↦ (τ - t) * H' t x)
      ((hint τ hτ).sub (hint t ht)) ((hint' t ht).const_mul _),
        integral_sub (hint τ hτ) (hint t ht),
      integral_const_mul]
  have hgi : Integrable (K'.indicator fun _ ↦ ε * |τ - t|) volume :=
    (continuousOn_const.integrableOn_compact hK).integrable_indicator hK.measurableSet
  have hbound := norm_integral_le_of_norm_le hgi (Filter.Eventually.of_forall hpt)
  rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul, ← hV] at hbound
  rw [smul_eq_mul, hI]
  refine hbound.trans ?_
  rw [Real.norm_eq_abs, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [hε, ← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

/-- For `F` of class `C^1` on `[a, b] × ℝ²`, each time slice `σ ↦ F(σ, x)` has derivative the time
direction of the derivative of `F`, and this derivative is continuous on `[a, b] × ℝ²`. -/
theorem corrector_small_aux_slice {a b : ℝ} (hab : a < b) {F : ℝ × R2 → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ)) :
    (∀ x : R2, ∀ τ ∈ Icc a b, HasDerivWithinAt (fun σ ↦ F (σ, x))
      (fderivWithin ℝ F (Icc a b ×ˢ univ) (τ, x) ((1 : ℝ), (0 : R2))) (Icc a b) τ) ∧
    ContinuousOn (fun p : ℝ × R2 ↦ fderivWithin ℝ F (Icc a b ×ˢ univ) p ((1 : ℝ), (0 : R2)))
      (Icc a b ×ˢ univ) := by
  have hS : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  constructor
  · intro x τ hτ
    have h1 := (hF.differentiableOn one_ne_zero (τ, x) ⟨hτ, mem_univ _⟩).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun σ : ℝ ↦ (σ, x)) ((1 : ℝ), (0 : R2)) (Icc a b) τ :=
      (hasDerivWithinAt_id τ _).prodMk (hasDerivWithinAt_const τ _ x)
    exact h1.comp_hasDerivWithinAt τ h2 (fun σ hσ ↦ Set.mk_mem_prod hσ (mem_univ _))
  · exact (hF.continuousOn_fderivWithin hS le_rfl).clm_apply continuousOn_const

end Layer
end BoussinesqBlowup
