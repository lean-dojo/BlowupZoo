/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Schedule
public import AffineCore.Design.Statement.Protocol.Mat2
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Init

/-!
# The skeleton readout

A `SkeletonReadout` is the record of every quantity the protocol produces along the stages: the
stirring angle `psi` and its rate, the flow maps `M j` and their inverses, the covectors `zeta j`,
the angles `phi j`, the amplitudes `Theta j` and `Omega j`, the kick strengths `lam j`, the stage
times `tIn`, `tA`, `tOne`, `tB`, the blowup time `Tstar` and the gradient scales `sigma`.

The namespace `SkeletonReadout` derives from it what the later statements read: directions and
tilts, the amplitudes `Aamp` and `Bamp`, the stage rates `Gam` and `Lam` with the kick range
`lamMax`, the time ramps, the gradient `Gbelow` and strain `Dbelow` of the layers below a stage, the
coefficients `acoef` and `bcoef` of the layer laws, the phase windows `Gwin`, `Blwin`, `Swin`,
`Wwin`, `Iwin`, and the prescribed horizontal covector component `Zsteer` of the steer phase. These
are the readout versions of the protocol readings, indexed by stage number instead of by `Fin m`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

/-- The quantities read off the protocol along the whole staircase, indexed by stage `j` and time
`t`. Stage `0` is the base, and the fields of a stage `j ≥ 1` describe its layer. -/
structure SkeletonReadout where

  /-- The stirring angle `ψ(t)` of the base. -/
  psi : ℝ → ℝ

  /-- The stirring rate `ψ'(t)`, the angular speed of the rigid rotation on the core. -/
  psidot : ℝ → ℝ

  /-- The flow map `M j t` of layer `j`. -/
  M : ℕ → ℝ → Mat2

  /-- The inverse flow map of layer `j`. -/
  Minv : ℕ → ℝ → Mat2

  /-- The covector `ζ j t` of layer `j`, whose phase is `N_j ⟨ζ, x⟩`. -/
  zeta : ℕ → ℝ → R2

  /-- The angle of the direction of `ζ j t`. -/
  phi : ℕ → ℝ → ℝ

  /-- The temperature amplitude `Θ j t` of layer `j`. -/
  Theta : ℕ → ℝ → ℝ

  /-- The vorticity amplitude `Ω j t` of layer `j`. -/
  Omega : ℕ → ℝ → ℝ

  /-- The fixed unit vector `p j` chosen at planting, with `ζ = M^{-T} p`. -/
  p : ℕ → R2

  /-- The kick strength `λ j` of stage `j`, the least root of its landing function. -/
  lam : ℕ → ℝ

  /-- The planting time of stage `j`. -/
  tIn : ℕ → ℝ

  /-- The time at which the growing amplitude of stage `j` reaches its target. -/
  tA : ℕ → ℝ

  /-- The end `t_a + 1/Γ` of the blend phase of stage `j`. -/
  tOne : ℕ → ℝ

  /-- The landing time of stage `j`, the end of its steer phase. -/
  tB : ℕ → ℝ

  /-- The end time of the staircase, in the protocol readout the supremum of the planting times. -/
  Tstar : ℝ

  /-- The gradient scale `σ j`, in the protocol readout the square root of the size of the core
  gradient when stage `j` lands. -/
  sigma : ℕ → ℝ

namespace SkeletonReadout

/-- The logarithm `log ‖ζ j t‖` of the covector length of layer `j`. -/
@[expose] def rho (S : SkeletonReadout) (j : ℕ) (t : ℝ) : ℝ := Real.log ‖S.zeta j t‖

/-- The unit direction of layer `j`: `(-sin ψ, cos ψ)` for the base `j = 0` and the unit vector at
the angle `φ j t` for a layer. -/
@[expose] def ehat (S : SkeletonReadout) (j : ℕ) (t : ℝ) : R2 :=
  if j = 0 then Mat2.unitAt (-S.psi t) else Mat2.unitAt (S.phi j t)

/-- The angle of `ehat j t`, equal to `-ψ` for the base and to `φ j t` for a layer. -/
@[expose]
def tilt (S : SkeletonReadout) (j : ℕ) (t : ℝ) : ℝ := if j = 0 then -S.psi t else S.phi j t

/-- The direction `ehat j t` is the unit vector at the angle `tilt j t`. -/
theorem ehat_eq_unitAt_tilt (S : SkeletonReadout) (j : ℕ) (t : ℝ) :
    S.ehat j t = Mat2.unitAt (S.tilt j t) := by
  unfold SkeletonReadout.ehat SkeletonReadout.tilt
  split_ifs <;> rfl

/-- The positive amplitude `-Θ j t` of layer `j`. -/
@[expose] def Pamp (S : SkeletonReadout) (j : ℕ) (t : ℝ) : ℝ := -S.Theta j t

/-- The gradient amplitude of stage `j`: `A₀` for the base and `N_j ‖ζ j t‖ (-Θ j t)` for a layer,
the size of the temperature gradient the layer contributes on the core. -/
@[expose] def Aamp (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  if j = 0 then P.A0 else N P N1 j * ‖S.zeta j t‖ * S.Pamp j t

/-- The ratio `Ω j t / Θ j t` of the two amplitudes of layer `j`. -/
@[expose] def slope (S : SkeletonReadout) (j : ℕ) (t : ℝ) : ℝ := S.Omega j t / S.Theta j t

/-- The stream function amplitude `Ω j t / (N_j^2 ‖ζ j t‖^2)` of layer `j`. -/
@[expose] def Bamp (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  S.Omega j t / (N P N1 j ^ 2 * ‖S.zeta j t‖ ^ 2)

/-- The log gain `(k_m + 5 + β) log N_m` of stage `m`, written as a function of the schedule. -/
@[expose] def L (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) : ℝ := logGain P N1 k m

/-- The planting tilt of stage `m`: `s_*` for the first stage and `L σ_{m-2} / σ_{m-1}`
afterwards. -/
@[expose] def sTilt (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) : ℝ :=
  stageTilt P m (logGain P N1 k m) (S.sigma (m - 2)) (S.sigma (m - 1))

/-- The growth rate `Γ_m = σ_{m-1} sin s_m` of stage `m`, which sets its clock `Γ_m (t - t_in)`. -/
@[expose] def Gam (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) : ℝ :=
  stageRate P m (logGain P N1 k m) (S.sigma (m - 2)) (S.sigma (m - 1))

/-- The steering rate `Λ_m` of stage `m`: `Λ₁` for the first stage and the log gain afterwards. -/
@[expose]
def Lam (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) : ℝ := steerRate P m (logGain P N1 k m)

/-- The largest kick strength searched at stage `m`, `c_Λ Λ_m sin s_m` in each case. -/
@[expose] def lamMax (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) : ℝ :=
  steerRange P m (logGain P N1 k m) (S.sigma (m - 2)) (S.sigma (m - 1))

/-- The tilt amplitude of stage `m`: `c_Λ Λ₁ s_*` for the first stage and `L s_m` afterwards. -/
@[expose] def varpi (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) : ℝ :=
  tiltAmplitude P m (logGain P N1 k m) (S.sigma (m - 2)) (S.sigma (m - 1))

/-- The time ramp of layer `j`: `1` for the base and `η(Γ_j (t - t_in j))` for a layer, which
switches the layer on after its planting time. -/
@[expose]
def ramp (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) (t : ℝ) : ℝ :=
  if j = 0 then 1 else P.eta (S.Gam P N1 k j * (t - S.tIn j))

/-- The blend ramp `η(Γ_m (t - t_a m))` of stage `m`, which runs from `0` to `1` during the blend
phase. -/
@[expose]
def etaBlend (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (t : ℝ) : ℝ :=
  P.eta (S.Gam P N1 k m * (t - S.tA m))

/-- The temperature gradient on the core made by the base and the layers `j < m`: minus the sum of
their ramped amplitudes `Aamp` times their directions `ehat`. -/
@[expose]
def Gbelow (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (t : ℝ) : R2 :=
  -∑ j ∈ Finset.range m, (S.ramp P N1 k j t * S.Aamp P N1 j t) • S.ehat j t

/-- The velocity gradient on the core made by the rotation and the layers `1 ≤ j < m`: `ψ' R` plus
the shears `Ω_j ehat_j^⊥ ⊗ ehat_j` of the older layers, each times the ramp of its layer. -/
@[expose] def Dbelow (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (t : ℝ) :
    Mat2 :=
  S.psidot t • Mat2.rotGen +
    ∑ j ∈ Finset.Ico 1 m, (S.ramp P N1 k j t * S.Omega j t) •
      Mat2.outer (Mat2.perp (S.ehat j t)) (S.ehat j t)

/-- The coefficient `a` of the law `Θ' = a Ω` of layer `j`, `-⟨ζ^⊥, Gbelow⟩ / (N_j ‖ζ‖^2)`. -/
@[expose]
def acoef (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) (t : ℝ) : ℝ :=
  -(inner ℝ (Mat2.perp (S.zeta j t)) (S.Gbelow P N1 k j t)) / (N P N1 j * ‖S.zeta j t‖ ^ 2)

/-- The coefficient `b = N_j ζ_0` of the law `Ω' = b Θ` of layer `j`. -/
@[expose] def bcoef (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  N P N1 j * (S.zeta j t) 0

/-- The angle between the direction of layer `m` and that of layer `m - 1`. -/
@[expose] def vartheta (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ := S.tilt m t - S.tilt (m - 1) t

/-- The angle `tilt k - tilt i` from the direction of layer `i` to that of layer `k`. -/
@[expose] def thetaPair (S : SkeletonReadout) (i k : ℕ) (t : ℝ) : ℝ := S.tilt k t - S.tilt i t

/-- The effective unstable gradient felt by layer `m`: the sum over `i < m` of the ramped amplitudes
`Aamp i` times `sin` of the angle from layer `i` to layer `m`. -/
@[expose]
def calG (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, S.ramp P N1 k i t * S.Aamp P N1 i t * Real.sin (S.thetaPair i m t)

/-- The sum over the older layers `1 ≤ i < kk` of their ramped vorticities times `sin^2` of their
angle to layer `kk`, the strain those layers exert on it. -/
@[expose]
def SigmaK (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (kk : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 kk, S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i kk t) ^ 2

/-- The normalised coefficient `calG / (‖ζ_m‖ σ_{m-1})` of stage `m`. -/
@[expose]
def ahat (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (t : ℝ) : ℝ :=
  S.calG P N1 k m t / (‖S.zeta m t‖ * S.sigma (m - 1))

/-- The normalised coefficient `σ_{m-1} ζ_0` of stage `m`. -/
@[expose] def bhat (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ := S.sigma (m - 1) * (S.zeta m t) 0

/-- The normalised vorticity amplitude `σ_{m-1} Ω_m / N_m` of stage `m`. -/
@[expose] def OmegaHat (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  S.sigma (m - 1) * S.Omega m t / N P N1 m

/-- The pair `(Θ, OmegaHat)` of layer `l` as a vector of `R2`. -/
@[expose] def Ytop (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (l : ℕ) (t : ℝ) : R2 :=
  S.Theta l t • e 0 + S.OmegaHat P N1 l t • e 1

/-- The growth window `[t_in, t_a]` of stage `l`. -/
@[expose] def Gwin (S : SkeletonReadout) (l : ℕ) : Set ℝ := Icc (S.tIn l) (S.tA l)

/-- The blend window `[t_a, t_1]` of stage `l`. -/
@[expose] def Blwin (S : SkeletonReadout) (l : ℕ) : Set ℝ := Icc (S.tA l) (S.tOne l)

/-- The steer window `[t_1, t_b]` of stage `l`. -/
@[expose] def Swin (S : SkeletonReadout) (l : ℕ) : Set ℝ := Icc (S.tOne l) (S.tB l)

/-- The whole window `[t_in, t_b]` of stage `l`. -/
@[expose] def Wwin (S : SkeletonReadout) (l : ℕ) : Set ℝ := Icc (S.tIn l) (S.tB l)

/-- The life `[t_in j, T_*)` of layer `j`, from its planting to the blowup time. -/
@[expose] def Iwin (S : SkeletonReadout) (j : ℕ) : Set ℝ := Ico (S.tIn j) S.Tstar

/-- The stirring rate that holds the horizontal component `ζ_j 0` constant against the shears of the
layers `1 ≤ i < j`. During the growth phase of stage `m` the stirring runs at `feedback (m - 1)`,
which keeps the last landed layer flat. -/
@[expose]
def feedback (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) (t : ℝ) : ℝ :=
  -(∑ i ∈ Finset.Ico 1 j,
      S.ramp P N1 k i t * S.Omega i t * (S.ehat i t) 0 * inner ℝ (Mat2.perp (S.ehat i t))
        (S.zeta j t)) /
    (S.zeta j t) 1

/-- The prescribed horizontal component of `ζ_m` during the steer for kick strength `λ`: its value
at `t_1` times `1 - η(Γ(t - t_1))`, minus the kick `λ ‖ζ(t_1)‖ η₂(Λ(Γ(t - t_1) - 1))`. -/
@[expose] def ZsteerAt (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (lamb t : ℝ) : ℝ :=
  (S.zeta m (S.tOne m)) 0 * (1 - P.eta (S.Gam P N1 k m * (t - S.tOne m))) -
    lamb * ‖S.zeta m (S.tOne m)‖ *
      P.eta2 (SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m * (t - S.tOne m - (S.Gam P N1 k m)⁻¹))

/-- The time derivative of `ZsteerAt` in `t`. -/
@[expose]
def ZdotAt (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (lamb t : ℝ) : ℝ :=
  -((S.zeta m (S.tOne m)) 0 * S.Gam P N1 k m * deriv P.eta (S.Gam P N1 k m * (t - S.tOne m))) -
    lamb * ‖S.zeta m (S.tOne m)‖ * (SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m) *
      deriv P.eta2 (SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m *
        (t - S.tOne m - (S.Gam P N1 k m)⁻¹))

/-- The prescribed horizontal covector component of stage `m` at the chosen kick `λ_m`. -/
@[expose]
def Zsteer (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (t : ℝ) : ℝ :=
  S.ZsteerAt P N1 k m (S.lam m) t

/-- The time derivative of `Zsteer` at the chosen kick `λ_m`. -/
@[expose]
def Zdot (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (t : ℝ) : ℝ :=
  S.ZdotAt P N1 k m (S.lam m) t

end SkeletonReadout

end AffineCore
