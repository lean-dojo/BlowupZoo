/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave

public import BoussinesqBlowup.Original.Evolution.Tower
import BoussinesqBlowup.Original.ReducedSystem.Dressed.OverTiltFlow
import BoussinesqBlowup.Original.TowerEstimates.Reduced
import BoussinesqBlowup.Original.Layer.TimeRates.Core.RecipeRows
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.RingTheory.PiTensorProduct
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The steering laws of a stage and their regularity

Defines the steering laws of the phases of a stage: `lawW` that cancels the shear of the older
layers on the parent's wave vector, `lawV` for the over-tilt and `lawH` for the hold, with the
phase data `PhaseData` they read, the frame `frameOf` and the history `historyOf`. The laws are
bounded and Lipschitz on the region (`lawW_reg`, `lawV_reg`, `lawH_reg`), with constants uniform
over an admissible `PhaseBox`. It also shows that the history reads the run (`historyOf_reads`),
defines the crossing `Crossed` and proves that the child coefficient is continuous in a partial
run (`childC_continuousOn`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer ReducedSystem

/-- The data that the over-tilt and hold laws of a stage read: the tilt size, the slow clock rate,
the manoeuvre start, the crossing time and slope, the hump length and the clamping floors and
ceiling. -/
structure PhaseData where
  /-- The tilt size `ψ₀` of the child. -/
  psi0 : ℝ
  /-- The slow clock rate `ϖ`. -/
  varpi : ℝ
  /-- The start of the manoeuvre. -/
  manStart : ℝ
  /-- The crossing time in real time. -/
  tCross : ℝ
  /-- The slope of the over-tilt at the crossing. -/
  sigv : ℝ
  /-- The hump length `D`. -/
  D : ℝ
  /-- The floor of the clamped coefficient. -/
  Cfloor : ℝ
  /-- The ceiling of the clamped coefficient. -/
  Chi : ℝ
  /-- The floor of the level used in the denominators. -/
  levFloor : ℝ

/-- A box of admissible phase data: intervals for the tilt size, the slow rate, the crossing slope
and the hump length, the horizon `Tera`, the clamping constants and a bound on the crossing time. -/
structure PhaseBox where
  /-- Lower end of the tilt size interval. -/
  psiLo : ℝ
  /-- Upper end of the tilt size interval. -/
  psiHi : ℝ
  /-- Lower end of the slow rate interval. -/
  varpiLo : ℝ
  /-- Upper end of the slow rate interval. -/
  varpiHi : ℝ
  /-- The horizon of the stage. -/
  Tera : ℝ
  /-- Lower end of the crossing slope interval. -/
  sigLo : ℝ
  /-- Upper end of the crossing slope interval. -/
  sigHi : ℝ
  /-- Lower end of the hump length interval. -/
  Dlo : ℝ
  /-- Upper end of the hump length interval. -/
  Dhi : ℝ
  /-- The floor of the clamped coefficient. -/
  Cfloor : ℝ
  /-- The ceiling of the clamped coefficient. -/
  Chi : ℝ
  /-- The floor of the level. -/
  levFloor : ℝ
  /-- An upper bound on the crossing time. -/
  TcrossHi : ℝ

/-- The sign and order conditions that make a phase box usable: positive lower ends, tilt at most
`1`, hump length at least `ReducedSystem.u0`, ordered intervals and room for the crossing after the
horizon. -/
structure PhaseBox.Valid (B : PhaseBox) : Prop where
  /-- The tilt size is bounded below by a positive number. -/
  psi : 0 < B.psiLo
  /-- The tilt size is at most `1`. -/
  psiHi : B.psiHi ≤ 1
  /-- The slow rate is bounded below by a positive number. -/
  varpi : 0 < B.varpiLo
  /-- The hump length is bounded below by a positive number. -/
  D : 0 < B.Dlo
  /-- The hump length is at least `ReducedSystem.u0`. -/
  Du0 : ReducedSystem.u0 ≤ B.Dlo
  /-- The coefficient floor is positive. -/
  C : 0 < B.Cfloor
  /-- The coefficient floor is below the ceiling. -/
  CC : B.Cfloor ≤ B.Chi
  /-- The level floor is positive. -/
  lev : 0 < B.levFloor
  /-- The horizon is nonnegative. -/
  T : 0 ≤ B.Tera
  /-- The slope interval is ordered. -/
  sig : B.sigLo ≤ B.sigHi
  /-- The slow rate interval is ordered. -/
  varpiLoHi : B.varpiLo ≤ B.varpiHi
  /-- The crossing bound leaves room `1 / ϖ_lo` after the horizon. -/
  Tx : B.Tera + 1 / B.varpiLo ≤ B.TcrossHi

/-- The phase data lies in the box: tilt size, slow rate, crossing slope and hump length in their
intervals, manoeuvre start in `[0, Tera]`, crossing time in `[0, TcrossHi]`, and the same clamping
constants. -/
structure PhaseData.InBox (pd : PhaseData) (B : PhaseBox) : Prop where
  /-- The tilt size is in its interval. -/
  psi : B.psiLo ≤ pd.psi0 ∧ pd.psi0 ≤ B.psiHi
  /-- The slow rate is in its interval. -/
  varpi : B.varpiLo ≤ pd.varpi ∧ pd.varpi ≤ B.varpiHi
  /-- The manoeuvre starts in `[0, Tera]`. -/
  man : pd.manStart ∈ Icc 0 B.Tera
  /-- The crossing time is in `[0, TcrossHi]`. -/
  cross : pd.tCross ∈ Icc 0 B.TcrossHi
  /-- The crossing slope is in its interval. -/
  sig : B.sigLo ≤ pd.sigv ∧ pd.sigv ≤ B.sigHi
  /-- The hump length is in its interval. -/
  D : B.Dlo ≤ pd.D ∧ pd.D ≤ B.Dhi
  /-- The coefficient floor is the box's. -/
  Cfloor : pd.Cfloor = B.Cfloor
  /-- The coefficient ceiling is the box's. -/
  Chi : pd.Chi = B.Chi
  /-- The level floor is the box's. -/
  lev : pd.levFloor = B.levFloor

variable (F : Frame)

/-- The sum of the site gradients of the layers older than the parent, layers `0` to `k - 1`. -/
@[expose] def sumOlder (J : Fin (F.k + 1) → (R2 →L[ℝ] R2)) : R2 →L[ℝ] R2 :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (F.k + 1) ↦ i.val < F.k), J i

/-- The sum of the site gradients of all layers. -/
@[expose] def sumAll (J : Fin (F.k + 1) → (R2 →L[ℝ] R2)) : R2 →L[ℝ] R2 := ∑ i, J i

/-- The wave vector of the child, the linear part of the newest phase. -/
@[expose] def childXi (z : E F) : R2 := Analysis.Poly.linVec (z.2.2 (Fin.last F.k)).1

/-- The wave vector of the parent: the linear part of the phase of layer `k - 1`, or the frame
vector `e₂(ψ)` of the base when `k = 0`. -/
@[expose] def parentXi (z : E F) : R2 :=
  if h : F.k = 0 then frameE2 z.1 else Analysis.Poly.linVec (z.2.2 ⟨F.k - 1, by omega⟩).1

/-- The stirrer rate that cancels the shear of the older layers in a direction `n(z)`: `n · S n^⊥`
with `S` the sum of the older site gradients. -/
@[expose] def lawWdir (nOf : E F → R2) : SteeringLaw F :=
  fun _ z J ↦ inner ℝ (nOf z) (sumOlder F J (perp (nOf z)))

/-- The window law: the stirrer turns at the rate `η · S η^⊥ / |η|^2` that cancels the shear of the
older layers on the parent's wave vector `η`. -/
@[expose] def lawW : SteeringLaw F := fun t z J ↦ lawWdir F (parentXi F) t z J / ‖parentXi F z‖ ^ 2

/-- The growth of the parent read from the state, the first entry of its propagator applied to `e₀`,
and `1` when `k = 0`. -/
@[expose]
def growthOf (z : E F) : ℝ := if h : F.k = 0 then 1 else ((z.2.2 ⟨F.k - 1, by omega⟩).2.2 (e 0)) 0

/-- The size of the parent's temperature gradient read from the state:
`|sgnAmp θ_seed growth| ‖N η‖` for the parent layer, and the base amplitude `A₀` when `k = 0`. -/
@[expose] def AgradOf (z : E F) : ℝ :=
  if F.k = 0 then F.base.A0 else
  |Tower.TowerData.sgnAmp * (F.P F.k).thetaSeed * growthOf F z| * ‖(F.P F.k).N • parentXi F z‖

/-- The level `ξ^⊥ · η` of the child wave vector against the parent's. -/
@[expose] def level (z : E F) : ℝ := inner ℝ (perp (childXi F z)) (parentXi F z)

/-- The child coefficient `C = ψ₀ (ξ · η) / (ξ^⊥ · η)`, read from the state. -/
@[expose] def Cof (ψ₀ : ℝ) (z : E F) : ℝ := ψ₀ * inner ℝ (childXi F z) (parentXi F z) / level F z

/-- The rate of change of the child coefficient along the tower equation, computed from the state
and the site gradients, with the level clamped below by `lam`. -/
@[expose] def Cdot (ψ₀ lam : ℝ) (z : E F) (J : Fin (F.k + 1) → (R2 →L[ℝ] R2)) : ℝ :=
  let ξ := childXi F z
  let η := parentXi F z
  let Nm := inner ℝ ξ η
  let Lv := max (level F z) lam
  let Nd := -inner ℝ ξ (sumAll F J η) - inner ℝ (sumOlder F J ξ) η
  let Ld := inner ℝ ξ (sumAll F J (perp η)) - inner ℝ (sumOlder F J (perp ξ)) η
  ψ₀ * ((Nd * Lv - Nm * Ld) / Lv ^ 2)

/-- The derivative of the flat over-tilt control in its slow-time argument. -/
@[expose] def dPu (pd : PhaseData) (u C : ℝ) : ℝ :=
  deriv (fun u' ↦ ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u' C) u

/-- The derivative of the flat over-tilt control in its coefficient argument. -/
@[expose] def dPC (pd : PhaseData) (u C : ℝ) : ℝ :=
  deriv (fun C' ↦ ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u C') C

/-- The derivative of the hold control in its coefficient argument. -/
@[expose] def dHold (pd : PhaseData) (C : ℝ) : ℝ := deriv (fun C' ↦ holdControl pd.psi0 C') C

/-- The child coefficient with the level clamped below by `levFloor` and the result clamped to
`[Cfloor, Chi]`. -/
@[expose] def clampC (pd : PhaseData) (z : E F) : ℝ :=
  min (max (pd.psi0 * inner ℝ (childXi F z) (parentXi F z) /
    max (level F z) pd.levFloor) pd.Cfloor) pd.Chi

/-- The over-tilt law: the window law plus `ϖ ψ₀` times the rate at which the flat over-tilt control
changes along the slow clock and through the moving coefficient. -/
@[expose] def lawV (pd : PhaseData) : SteeringLaw F := fun t z J ↦
  lawW F t z J + pd.varpi * pd.psi0 *
    (dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) +
      dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) * Cdot F pd.psi0 pd.levFloor
        z J / pd.varpi)

/-- The hold law: the window law plus `ψ₀` times the rate at which the hold control changes through
the moving coefficient. -/
@[expose] def lawH (pd : PhaseData) : SteeringLaw F := fun t z J ↦
  lawW F t z J + pd.psi0 * dHold pd (clampC F pd z) * Cdot F pd.psi0 pd.levFloor z J

/-- Placeholder layer parameters for the child in the frame of a stage, which keep only its
exponent: `βnext` when `0 < βnext ≤ 1/80` and `1/80` otherwise, with log-gain `Λ = 0` and
`steer = aPrev = 1`. -/
@[expose] def pNorm (βnext : ℝ) : LayerParams :=
  if h : 0 < βnext ∧ βnext ≤ 1 / 80 then ⟨βnext, 0, 1, 1, h.1, h.2, one_pos⟩
  else ⟨1 / 80, 0, 1, 1, by norm_num, le_rfl, one_pos⟩

/-- The layer parameters of the frame of stage `k`: those of `T` up to layer `k`, and `pNorm βnext`
for the child. -/
@[expose] def Pnorm {κ : ℝ} {Pr : Profiles} (T : Tower.TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (m : ℕ) : LayerParams :=
  if m ≤ k then T.P m else pNorm βnext

/-- The frame of stage `k` built from the tower `T`: its parameters, base, start times and frames up
to layer `k + 1`, and the horizon. -/
@[expose] def frameOf {κ : ℝ} {Pr : Profiles} (T : Tower.TowerData κ Pr) (k : ℕ)
    (βnext horizon : ℝ) : Frame :=
  ⟨k, Pnorm T k βnext, T.base, fun m ↦ T.tIn (min m (k + 1)), fun m ↦
    T.frameAt (min m (k + 1)), horizon⟩

/-- The path of tower states recorded by a run `T'`: stirrer angle, base vorticity and, for each
layer, the jet of its phase, its flow and its propagator, frozen at the layer's start before it
begins. -/
@[expose]
def historyOf {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ) (βnext horizon : ℝ) :
    ℝ → E (frameOf T k βnext horizon) :=
  fun s ↦ (T'.ψ s, T'.Om0 s, fun i ↦
    (Analysis.jet (Pnorm T k βnext (i.val + 1)).M (T'.X (i.val + 1) (max s (T.tIn (i.val + 1)))),
      T'.Phi (i.val + 1) (max s (T.tIn (i.val + 1))) (T.tIn (i.val + 1)),
      T'.Rhat (i.val + 1) (max s (T.tIn (i.val + 1))) (T.tIn (i.val + 1))))

/-- The phase data of stage `k` of a run, for crossing slow time `sv`, slope `σv`, hump length `D`
and the clamping constants. -/
@[expose] def phaseDataOf {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr) (k : ℕ)
    (sv σv D Cfloor Chi levFloor : ℝ) : PhaseData :=
  ⟨T'.psi0 (k + 1), T'.varpiS k, T'.manStart (k + 1), T'.ofSlow k sv, σv, D, Cfloor, Chi, levFloor⟩

/-- Bounded Lipschitz functions are closed under subtraction. -/
theorem lawW_reg_aux_bl_sub {α : Type*} [NormedAddCommGroup α] {S : Set α} {f g : α → ℝ}
    {Bf Lf Bg Lg : ℝ}
    (h0 : 0 ≤ Bf ∧ 0 ≤ Lf ∧ 0 ≤ Bg ∧ 0 ≤ Lg)
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖)
    (hgB : ∀ w ∈ S, |g w| ≤ Bg) (hgL : ∀ w ∈ S, ∀ w' ∈ S, |g w - g w'| ≤ Lg * ‖w - w'‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ S, |f w - g w| ≤ B) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |(f w - g w) - (f w' - g w')| ≤ L * ‖w - w'‖ := by
  refine ⟨Bf + Bg, Lf + Lg, by linarith, by linarith,
    fun w hw ↦ (abs_sub _ _).trans (add_le_add (hfB w hw) (hgB w hw)), fun w hw w' hw' ↦ ?_⟩
  calc |(f w - g w) - (f w' - g w')| = |(f w - f w') - (g w - g w')| := by ring_nf
    _ ≤ |f w - f w'| + |g w - g w'| := abs_sub _ _
    _ ≤ Lf * ‖w - w'‖ + Lg * ‖w - w'‖ := add_le_add (hfL w hw w' hw') (hgL w hw w' hw')
    _ = (Lf + Lg) * ‖w - w'‖ := by ring

/-- Negation keeps a bound and a Lipschitz constant. -/
theorem lawW_reg_aux_bl_neg {α : Type*} [NormedAddCommGroup α] {S : Set α} {f : α → ℝ} {Bf Lf : ℝ}
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖) :
    (∀ w ∈ S, |-f w| ≤ Bf) ∧ ∀ w ∈ S, ∀ w' ∈ S, |(-f w) - (-f w')| ≤ Lf * ‖w - w'‖ :=
  ⟨fun w hw ↦ by rw [abs_neg]; exact hfB w hw,
    fun w hw w' hw' ↦ by
      rw [show (-f w) - (-f w') = -(f w - f w') by ring, abs_neg]; exact hfL w hw w' hw'⟩

/-- If `f` and `g` are bounded by `Bf` and `Bg` and Lipschitz with constants `Lf` and `Lg` on `S`,
then `f * g` is bounded by `Bf * Bg` and Lipschitz with constant `Bf * Lg + Bg * Lf`. -/
theorem bound_lipschitz_mul {α : Type*} [NormedAddCommGroup α] {S : Set α} {f g : α → ℝ}
    {Bf Lf Bg Lg : ℝ}
    (hBf : 0 ≤ Bf)
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖)
    (hgB : ∀ w ∈ S, |g w| ≤ Bg) (hgL : ∀ w ∈ S, ∀ w' ∈ S, |g w - g w'| ≤ Lg * ‖w - w'‖) :
    (∀ w ∈ S, |f w * g w| ≤ Bf * Bg) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |f w * g w - f w' * g w'| ≤ (Bf * Lg + Bg * Lf) * ‖w - w'‖ := by
  refine ⟨fun w hw ↦ by rw [abs_mul]; exact mul_le_mul (hfB w hw) (hgB w hw) (abs_nonneg _) hBf,
    fun w hw w' hw' ↦ ?_⟩
  have hLf : 0 ≤ Lf * ‖w - w'‖ := (abs_nonneg _).trans (hfL w hw w' hw')
  have h : f w * g w - f w' * g w' = f w * (g w - g w') + (f w - f w') * g w' := by ring
  rw [h]
  calc |f w * (g w - g w') + (f w - f w') * g w'| ≤ |f w| * |g w - g w'| + |f w -
        f w'| * |g w'| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ Bf * (Lg * ‖w - w'‖) + Lf * ‖w - w'‖ * Bg :=
        add_le_add (mul_le_mul (hfB w hw) (hgL w hw w' hw') (abs_nonneg _) hBf)
          (mul_le_mul (hfL w hw w' hw') (hgB w' hw') (abs_nonneg _) hLf)
    _ = (Bf * Lg + Bg * Lf) * ‖w - w'‖ := by ring

/-- Bounded Lipschitz functions are closed under multiplication. -/
theorem lawW_reg_aux_bl_mul {α : Type*} [NormedAddCommGroup α] {S : Set α} {f g : α → ℝ}
    {Bf Lf Bg Lg : ℝ}
    (h0 : 0 ≤ Bf ∧ 0 ≤ Lf ∧ 0 ≤ Bg ∧ 0 ≤ Lg)
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖)
    (hgB : ∀ w ∈ S, |g w| ≤ Bg) (hgL : ∀ w ∈ S, ∀ w' ∈ S, |g w - g w'| ≤ Lg * ‖w - w'‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ S, |f w * g w| ≤ B) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |f w * g w - f w' * g w'| ≤ L * ‖w - w'‖ := by
  obtain ⟨hBf, hLf, hBg, hLg⟩ := h0
  exact ⟨Bf * Bg, Bf * Lg + Bg * Lf, by positivity, by positivity,
      bound_lipschitz_mul hBf hfB hfL hgB hgL⟩

/-- The inner product of two bounded Lipschitz vector functions is bounded and Lipschitz. -/
theorem lawW_reg_aux_bl_inner {α : Type*} [NormedAddCommGroup α] {γ : Type*} [NormedAddCommGroup γ]
    [InnerProductSpace ℝ γ] {S : Set α} {u v : α → γ} {Bu Lu Bv Lv : ℝ}
    (h0 : 0 ≤ Bu ∧ 0 ≤ Lu ∧ 0 ≤ Bv ∧ 0 ≤ Lv)
    (huB : ∀ w ∈ S, ‖u w‖ ≤ Bu) (huL : ∀ w ∈ S, ∀ w' ∈ S, ‖u w - u w'‖ ≤ Lu * ‖w - w'‖)
    (hvB : ∀ w ∈ S, ‖v w‖ ≤ Bv) (hvL : ∀ w ∈ S, ∀ w' ∈ S, ‖v w - v w'‖ ≤ Lv * ‖w - w'‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ S, |inner ℝ (u w) (v w)| ≤ B) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |inner ℝ (u w) (v w) - inner ℝ (u w') (v w')| ≤ L * ‖w - w'‖ := by
  obtain ⟨hBu, hLu, hBv, hLv⟩ := h0
  refine ⟨Bu * Bv, Bu * Lv + Bv * Lu, by positivity, by positivity,
    fun w hw ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (huB w hw) (hvB w hw) (norm_nonneg _) hBu),
    fun w hw w' hw' ↦ ?_⟩
  have h : inner ℝ (u w) (v w) - inner ℝ (u w') (v w') =
      inner ℝ (u w) (v w - v w') + inner ℝ (u w - u w') (v w') := by
    rw [inner_sub_right, inner_sub_left]; ring
  rw [h]
  calc |inner ℝ (u w) (v w - v w') + inner ℝ (u w - u w') (v w')|
      ≤ ‖u w‖ * ‖v w - v w'‖ + ‖u w - u w'‖ * ‖v w'‖ :=
        (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
          (abs_real_inner_le_norm _ _))
    _ ≤ Bu * (Lv * ‖w - w'‖) + Lu * ‖w - w'‖ * Bv :=
        add_le_add (mul_le_mul (huB w hw) (hvL w hw w' hw') (norm_nonneg _) hBu)
          (mul_le_mul (huL w hw w' hw') (hvB w' hw') (norm_nonneg _) (by positivity))
    _ = (Bu * Lv + Bv * Lu) * ‖w - w'‖ := by ring

/-- A bounded Lipschitz family of linear maps applied to a bounded Lipschitz vector is bounded and
Lipschitz. -/
theorem lawW_reg_aux_bl_clm {α : Type*} [NormedAddCommGroup α] {γ : Type*} [NormedAddCommGroup γ]
    [NormedSpace ℝ γ]
    {S : Set α} {A : α → (γ →L[ℝ] γ)} {v : α → γ} {BA LA Bv Lv : ℝ}
    (h0 : 0 ≤ BA ∧ 0 ≤ LA ∧ 0 ≤ Bv ∧ 0 ≤ Lv)
    (hAB : ∀ w ∈ S, ‖A w‖ ≤ BA) (hAL : ∀ w ∈ S, ∀ w' ∈ S, ‖A w - A w'‖ ≤ LA * ‖w - w'‖)
    (hvB : ∀ w ∈ S, ‖v w‖ ≤ Bv) (hvL : ∀ w ∈ S, ∀ w' ∈ S, ‖v w - v w'‖ ≤ Lv * ‖w - w'‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ S, ‖A w (v w)‖ ≤ B) ∧
      ∀ w ∈ S, ∀ w' ∈ S, ‖A w (v w) - A w' (v w')‖ ≤ L * ‖w - w'‖ := by
  obtain ⟨hBA, hLA, hBv, hLv⟩ := h0
  refine ⟨BA * Bv, BA * Lv + Bv * LA, by positivity, by positivity,
    fun w hw ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hAB w hw) (hvB w hw) (norm_nonneg _) hBA),
    fun w hw w' hw' ↦ ?_⟩
  have h : A w (v w) - A w' (v w') = A w (v w - v w') + (A w - A w') (v w') := by norm_num
  rw [h]
  calc ‖A w (v w - v w') + (A w - A w') (v w')‖ ≤ ‖A w‖ * ‖v w - v w'‖ + ‖A w - A w'‖ * ‖v w'‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
          (ContinuousLinearMap.le_opNorm _ _))
    _ ≤ BA * (Lv * ‖w - w'‖) + LA * ‖w - w'‖ * Bv :=
        add_le_add (mul_le_mul (hAB w hw) (hvL w hw w' hw') (norm_nonneg _) hBA)
          (mul_le_mul (hAL w hw w' hw') (hvB w' hw') (norm_nonneg _) (by positivity))
    _ = (BA * Lv + Bv * LA) * ‖w - w'‖ := by ring

/-- The maximum of a bounded Lipschitz function with a constant is bounded and Lipschitz. -/
theorem lawW_reg_aux_bl_max_const {α : Type*} [NormedAddCommGroup α] {S : Set α} {f : α → ℝ}
    {Bf Lf : ℝ} (c : ℝ)
    (h0 : 0 ≤ Bf ∧ 0 ≤ Lf)
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ S, |max (f w) c| ≤ B) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |max (f w) c - max (f w') c| ≤ L * ‖w - w'‖ := by
  refine ⟨Bf + |c|, Lf, by linarith [abs_nonneg c, h0.1], h0.2, fun w hw ↦ ?_,
    fun w hw w' hw' ↦ (abs_max_sub_max_le_abs _ _ _).trans (hfL w hw w' hw')⟩
  rcases le_total (f w) c with h | h
  · rw [max_eq_right h]; linarith [abs_nonneg (f w), hfB w hw]
  · rw [max_eq_left h]; linarith [abs_nonneg c, hfB w hw]

/-- The inverse of a Lipschitz function bounded below by `lam > 0` is bounded and Lipschitz. -/
theorem lawW_reg_aux_bl_inv {α : Type*} [NormedAddCommGroup α] {S : Set α} {f : α → ℝ} {Lf lam : ℝ}
    (hlam : 0 < lam)
    (hLf : 0 ≤ Lf) (hfl : ∀ w ∈ S, lam ≤ f w)
    (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ S, |(f w)⁻¹| ≤ B) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |(f w)⁻¹ - (f w')⁻¹| ≤ L * ‖w - w'‖ := by
  refine ⟨lam⁻¹, Lf / lam ^ 2, by positivity, by positivity, fun w hw ↦ ?_, fun w hw w' hw' ↦ ?_⟩
  · have hf : 0 < f w := hlam.trans_le (hfl w hw)
    rw [abs_of_pos (inv_pos.2 hf)]; exact inv_anti₀ hlam (hfl w hw)
  · have hf : 0 < f w := hlam.trans_le (hfl w hw)
    have hf' : 0 < f w' := hlam.trans_le (hfl w' hw')
    rw [inv_sub_inv hf.ne' hf'.ne', abs_div, abs_mul, abs_of_pos hf, abs_of_pos hf', abs_sub_comm,
      div_le_iff₀ (mul_pos hf hf')]
    calc |f w - f w'| ≤ Lf * ‖w - w'‖ := hfL w hw w' hw'
      _ = Lf / lam ^ 2 * ‖w - w'‖ * (lam * lam) := by field_simp
      _ ≤ Lf / lam ^ 2 * ‖w - w'‖ * (f w * f w') :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hfl w hw) (hfl w' hw') hlam.le hf.le)
            (by positivity)

/-- The frame vector `e₂(ψ)` is `2`-Lipschitz in `ψ`. -/
theorem lawW_reg_aux_frameE2_lip (a b : ℝ) : ‖frameE2 a - frameE2 b‖ ≤ 2 * |a - b| := by
  refine (BoussinesqBlowup.norm_le_abs_add_abs _).trans ?_
  have h1 : |Real.sin a - Real.sin b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul a b
  have h2 : |Real.cos a - Real.cos b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b
  simp only [Fin.isValue, frameE2, e, neg_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq, zero_ne_one,
      not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero, sub_neg_eq_add, one_ne_zero,
      neg_zero, zero_add, ge_iff_le]
  rw [show |-Real.sin a + Real.sin b| = |Real.sin a - Real.sin b| by rw [← abs_neg]; ring_nf]
  linarith

/-- Each coordinate of a tower state (angle, phase, flow, propagator) is `1`-Lipschitz in the state.
-/
theorem lawW_reg_aux_comp_lip (z z' : E F) (i : Fin (F.k + 1)) :
    |z.1 - z'.1| ≤ ‖z - z'‖ ∧ ‖(z.2.2 i).1 - (z'.2.2 i).1‖ ≤ ‖z - z'‖ ∧
      ‖(z.2.2 i).2.1 - (z'.2.2 i).2.1‖ ≤ ‖z - z'‖ ∧
        ‖(z.2.2 i).2.2 - (z'.2.2 i).2.2‖ ≤ ‖z - z'‖ := by
  have h0 : ‖(z - z').1‖ ≤ ‖z - z'‖ := norm_fst_le _
  have h2 : ‖(z - z').2.2‖ ≤ ‖z - z'‖ := (norm_snd_le _).trans (norm_snd_le _)
  have hi : ‖(z - z').2.2 i‖ ≤ ‖z - z'‖ := (norm_le_pi_norm _ i).trans h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Real.norm_eq_abs] using h0
  · exact (norm_fst_le _).trans (by simpa using hi)
  · exact ((norm_fst_le _).trans (norm_snd_le _)).trans (by simpa using hi)
  · exact ((norm_snd_le _).trans (norm_snd_le _)).trans (by simpa using hi)

/-- The child wave vector is bounded by `2R` on the region and `2`-Lipschitz in the state. -/
theorem lawW_reg_aux_childXi {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} :
    (∀ z ∈ Region F R γ c r₀, ‖childXi F z‖ ≤ 2 * R) ∧
      ∀ z z' : E F, ‖childXi F z - childXi F z'‖ ≤ 2 * ‖z - z'‖ := by
  refine ⟨fun z hz ↦ (timeRows_xi_aux_linVec _).trans (by linarith [(hz.2.2 (Fin.last F.k)).1]),
    fun z z' ↦ ?_⟩
  unfold childXi
  exact (Evolution.linVec_sub_le _ _).1.trans
      (mul_le_mul_of_nonneg_left (lawW_reg_aux_comp_lip F z z' _).2.1
    (by norm_num))

/-- The parent wave vector is bounded by `2R + 1` on the region and `2`-Lipschitz in the state. -/
theorem lawW_reg_aux_parentXi {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} (hR : 0 ≤ R) :
    (∀ z ∈ Region F R γ c r₀, ‖parentXi F z‖ ≤ 2 * R + 1) ∧
      ∀ z z' : E F, ‖parentXi F z - parentXi F z'‖ ≤ 2 * ‖z - z'‖ := by
  by_cases hk : F.k = 0
  · refine ⟨fun z _ ↦ ?_, fun z z' ↦ ?_⟩
    · simp only [parentXi, hk, dite_true];
          rw [TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2]; linarith
    · simp only [parentXi, hk, dite_true]
      exact (lawW_reg_aux_frameE2_lip _ _).trans
          (mul_le_mul_of_nonneg_left (lawW_reg_aux_comp_lip F z z' 0).1
        (by norm_num))
  · refine ⟨fun z hz ↦ ?_, fun z z' ↦ ?_⟩
    · simp only [parentXi, hk, dite_false]
      exact (timeRows_xi_aux_linVec _).trans (by linarith [(hz.2.2 ⟨F.k - 1, by omega⟩).1])
    · simp only [parentXi, hk, dite_false]
      exact (Evolution.linVec_sub_le _ _).1.trans (mul_le_mul_of_nonneg_left
        (lawW_reg_aux_comp_lip F z z' _).2.1 (by norm_num))

/-- A partial sum of site gradients is bounded by `(k + 1) ‖J‖`, and the difference of two such sums
is the sum of the differences. -/
theorem lawW_reg_aux_sumJ (s : Finset (Fin (F.k + 1))) (J J' : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
    ‖∑ i ∈ s, J i‖ ≤ (F.k + 1) * ‖J‖ ∧ (∑ i ∈ s, J i) - (∑ i ∈ s, J' i) = ∑ i ∈ s, (J - J') i := by
  refine ⟨?_, by rw [← Finset.sum_sub_distrib]; rfl⟩
  calc ‖∑ i ∈ s, J i‖ ≤ ∑ i ∈ s, ‖J i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, ‖J‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm J i
    _ = s.card * ‖J‖ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (F.k + 1) * ‖J‖ := by
        have : (s.card : ℝ) ≤ F.k + 1 := by
          have := s.card_le_univ; simp only [Fintype.card_fin] at this; exact_mod_cast this
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

/-- All the quantities the laws read (wave vectors, level, sums of site gradients) are bounded and
Lipschitz on the region times the ball of radius `RJ`. -/
private theorem lawW_reg_aux_reads {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} {RJ : ℝ} (hR : 0 ≤ R) :
    let S : Set (E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
      Region F R γ c r₀ ×ˢ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ
    (∀ w ∈ S, ‖childXi F w.1‖ ≤ 2 * R + 1) ∧
    (∀ w ∈ S, ∀ w' ∈ S, ‖childXi F w.1 - childXi F w'.1‖ ≤ 2 * ‖w - w'‖) ∧
    (∀ w ∈ S, ‖parentXi F w.1‖ ≤ 2 * R + 1) ∧
    (∀ w ∈ S, ∀ w' ∈ S, ‖parentXi F w.1 - parentXi F w'.1‖ ≤ 2 * ‖w - w'‖) ∧
    (∀ w ∈ S, ‖perp (childXi F w.1)‖ ≤ 2 * R + 1) ∧
      (∀ w ∈ S, ∀ w' ∈ S, ‖perp (childXi F w.1) - perp (childXi F w'.1)‖ ≤ 2 * ‖w - w'‖) ∧
    (∀ w ∈ S, ‖perp (parentXi F w.1)‖ ≤ 2 * R + 1) ∧
      (∀ w ∈ S, ∀ w' ∈ S, ‖perp (parentXi F w.1) - perp (parentXi F w'.1)‖ ≤ 2 * ‖w - w'‖) ∧
    (∀ w ∈ S, ‖sumAll F w.2‖ ≤ (F.k + 1) * RJ) ∧
      (∀ w ∈ S, ∀ w' ∈ S, ‖sumAll F w.2 - sumAll F w'.2‖ ≤ (F.k + 1) * ‖w - w'‖) ∧
    (∀ w ∈ S, ‖sumOlder F w.2‖ ≤ (F.k + 1) * RJ) ∧
      (∀ w ∈ S, ∀ w' ∈ S, ‖sumOlder F w.2 - sumOlder F w'.2‖ ≤ (F.k + 1) * ‖w - w'‖) := by
  intro S
  have hz : ∀ w ∈ S, ∀ w' ∈ S, ‖w.1 - w'.1‖ ≤ ‖w - w'‖ := fun w _ w' _ ↦ norm_fst_le (w - w')
  have hJ : ∀ w ∈ S, ∀ w' ∈ S, ‖w.2 - w'.2‖ ≤ ‖w - w'‖ := fun w _ w' _ ↦ norm_snd_le (w - w')
  have hJb : ∀ w ∈ S, ‖w.2‖ ≤ RJ := fun w hw ↦ mem_closedBall_zero_iff.mp hw.2
  obtain ⟨hcB, hcL⟩ := lawW_reg_aux_childXi F (R := R) (γ := γ) (c := c) (r₀ := r₀)
  obtain ⟨hpB, hpL⟩ := lawW_reg_aux_parentXi F (R := R) (γ := γ) (c := c) (r₀ := r₀) hR
  have e1 : ∀ w ∈ S, ‖childXi F w.1‖ ≤ 2 * R + 1 := fun w hw ↦ (hcB w.1 hw.1).trans (by linarith)
  have e2 : ∀ w ∈ S, ∀ w' ∈ S, ‖childXi F w.1 - childXi F w'.1‖ ≤ 2 * ‖w - w'‖ := fun w hw w' hw' ↦
    (hcL w.1 w'.1).trans (mul_le_mul_of_nonneg_left (hz w hw w' hw') (by norm_num))
  have e3 : ∀ w ∈ S, ‖parentXi F w.1‖ ≤ 2 * R + 1 := fun w hw ↦ hpB w.1 hw.1
  have e4 : ∀ w ∈ S, ∀ w' ∈ S, ‖parentXi F w.1 - parentXi F w'.1‖ ≤ 2 * ‖w - w'‖ :=
    fun w hw w' hw' ↦
    (hpL w.1 w'.1).trans (mul_le_mul_of_nonneg_left (hz w hw w' hw') (by norm_num))
  refine ⟨e1, e2, e3, e4, fun w hw ↦ by rw [Tower.frame2D_facts_aux_norm_perp]; exact e1 w hw,
    fun w hw w' hw' ↦ by
      rw [reg_uFrPres_lip_aux_perp_sub, Tower.frame2D_facts_aux_norm_perp]; exact e2 w hw w' hw',
    fun w hw ↦ by rw [Tower.frame2D_facts_aux_norm_perp]; exact e3 w hw,
    fun w hw w' hw' ↦ by
      rw [reg_uFrPres_lip_aux_perp_sub, Tower.frame2D_facts_aux_norm_perp]; exact e4 w hw w' hw',
    fun w hw ↦ ?_, fun w hw w' hw' ↦ ?_, fun w hw ↦ ?_, fun w hw w' hw' ↦ ?_⟩
  · exact (lawW_reg_aux_sumJ F _ w.2 w.2).1.trans
        (mul_le_mul_of_nonneg_left (hJb w hw) (by positivity))
  · unfold sumAll
    rw [(lawW_reg_aux_sumJ F Finset.univ w.2 w'.2).2]
    exact (lawW_reg_aux_sumJ F _ (w.2 - w'.2) (w.2 - w'.2)).1.trans
      (mul_le_mul_of_nonneg_left (hJ w hw w' hw') (by positivity))
  · exact (lawW_reg_aux_sumJ F _ w.2 w.2).1.trans
        (mul_le_mul_of_nonneg_left (hJb w hw) (by positivity))
  · unfold sumOlder
    rw [(lawW_reg_aux_sumJ F _ w.2 w'.2).2]
    exact (lawW_reg_aux_sumJ F _ (w.2 - w'.2) (w.2 - w'.2)).1.trans
      (mul_le_mul_of_nonneg_left (hJ w hw w' hw') (by positivity))

/-- On the region the parent wave vector has length at least `min c 1`. -/
theorem lawW_reg_aux_parentXi_low {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} :
    ∀ z ∈ Region F R γ c r₀, min c 1 ≤ ‖parentXi F z‖ := by
  intro z hz
  by_cases hk : F.k = 0
  · simp only [parentXi, hk, dite_true];
        rw [TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2];
        exact min_le_right _ _
  · simp only [parentXi, hk, dite_false]; exact (min_le_left _ _).trans
        (hz.2.2 ⟨F.k - 1, by omega⟩).2.2.2.2.2.2.2.2.1

/-- A time-independent law that is bounded by `B` and `L`-Lipschitz in state and site gradients on
the region satisfies `LawReg`. -/
theorem lawW_reg_aux_pack (φ : SteeringLaw F) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (RJ B L : ℝ) (hL : 0 ≤ L)
    (hind : ∀ t t' z J, φ t z J = φ t' z J)
    (hB : ∀ z ∈ Region F R γ c r₀,
      ∀ J ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ, ∀ t, |φ t z J| ≤ B)
    (hLip : ∀ z ∈ Region F R γ c r₀, ∀ z' ∈ Region F R γ c r₀,
      ∀ J ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ,
      ∀ J' ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ, ∀ t,
      |φ t z J - φ t z' J'| ≤ L * (‖z - z'‖ + ‖J - J'‖)) :
    LawReg F φ T R γ c r₀ RJ L B := by
  refine ⟨?_, fun t _ z hz J hJ ↦ hB z hz J hJ t, fun t _ z hz z' hz' J hJ J' hJ' ↦
      hLip z hz z' hz' J hJ J' hJ' t⟩
  rw [Metric.continuousOn_iff]
  intro w hw ε hε
  refine ⟨ε / (2 * L + 1), by positivity, fun w' hw' hd ↦ ?_⟩
  rw [Real.dist_eq, hind w'.1 w.1]
  have h1 := hLip w'.2.1 hw'.2.1 w.2.1 hw.2.1 w'.2.2 hw'.2.2 w.2.2 hw.2.2 w.1
  have hz : ‖w'.2.1 - w.2.1‖ ≤ dist w' w := by
    rw [dist_eq_norm]; exact (norm_fst_le _).trans (norm_snd_le (w' - w))
  have hJ : ‖w'.2.2 - w.2.2‖ ≤ dist w' w := by
    rw [dist_eq_norm]; exact (norm_snd_le _).trans (norm_snd_le (w' - w))
  calc |φ w.1 w'.2.1 w'.2.2 - φ w.1 w.2.1 w.2.2| ≤ L * (‖w'.2.1 - w.2.1‖ + ‖w'.2.2 - w.2.2‖) := h1
    _ ≤ L * (2 * dist w' w) := mul_le_mul_of_nonneg_left (by linarith) hL
    _ < ε := by
        have : L * (2 * dist w' w) ≤ (2 * L + 1) * dist w' w := by
          nlinarith [dist_nonneg (x := w') (y := w)]
        refine this.trans_lt ?_
        rwa [lt_div_iff₀ (by positivity), mul_comm] at hd

/-- The window law is regular: bounded and Lipschitz on the region (`LawReg`) with some constants
`Lφ` and `Mφ`. -/
theorem lawW_reg (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) (hR : 0 ≤ R) (hc : 0 < c) {RJ : ℝ}
    (hRJ : 0 ≤ RJ) :
    ∃ Lφ Mφ : ℝ, 0 ≤ Lφ ∧ 0 ≤ Mφ ∧ LawReg F (lawW F) T R γ c r₀ RJ Lφ Mφ := by
  obtain ⟨cB, cL, pB, pL, pcB, pcL, ppB, ppL, aB, aL, oB, oL⟩ :=
    lawW_reg_aux_reads F (R := R) (γ := γ) (c := c) (r₀ := r₀) hR
  set S : Set (E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
    Region F R γ c r₀ ×ˢ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ
  have hX : 0 ≤ 2 * R + 1 := by positivity
  have hk : (0 : ℝ) ≤ F.k + 1 := by positivity
  obtain ⟨B1, L1, hB1, hL1, s0B, s0L⟩ :=
    lawW_reg_aux_bl_clm (S := S) ⟨by positivity, hk, hX, by norm_num⟩ oB oL ppB ppL
  obtain ⟨Bn, Ln, hBn, hLn, nB, nL⟩ :=
    lawW_reg_aux_bl_inner (S := S) ⟨hX, by norm_num, hB1, hL1⟩ pB pL s0B s0L
  have gB : ∀ w ∈ S, |‖parentXi F w.1‖| ≤ 2 * R + 1 := fun w hw ↦ by rw [abs_norm]; exact pB w hw
  have gL : ∀ w ∈ S, ∀ w' ∈ S, |‖parentXi F w.1‖ - ‖parentXi F w'.1‖| ≤ 2 * ‖w - w'‖ :=
    fun w hw w' hw' ↦
    (abs_norm_sub_norm_le _ _).trans (pL w hw w' hw')
  obtain ⟨Bd, Ld, _, hLd, _, dL⟩ :=
    lawW_reg_aux_bl_mul (S := S) ⟨hX, by norm_num, hX, by norm_num⟩ gB gL gB gL
  have hm : 0 < min c 1 := lt_min hc one_pos
  have dlow : ∀ w ∈ S, (min c 1) ^ 2 ≤ ‖parentXi F w.1‖ * ‖parentXi F w.1‖ := fun w hw ↦ by
    rw [sq]; have h := lawW_reg_aux_parentXi_low F (R := R) (γ := γ) (c := c) (r₀ := r₀) w.1 hw.1
    exact mul_le_mul h h hm.le (norm_nonneg _)
  obtain ⟨Bi, Li, hBi, hLi, iB, iL⟩ := lawW_reg_aux_bl_inv (S := S) (pow_pos hm 2) hLd dlow dL
  obtain ⟨B, L, hB, hL, fB, fL⟩ := lawW_reg_aux_bl_mul (S := S) ⟨hBn, hLn, hBi, hLi⟩ nB nL iB iL
  have hφ : ∀ t z J, lawW F t z J =
      inner ℝ (parentXi F z) ((sumOlder F J) (perp (parentXi F z))) *
        (‖parentXi F z‖ * ‖parentXi F z‖)⁻¹ := by
    intro t z J; simp only [lawW, lawWdir, div_eq_mul_inv, sq]
  refine ⟨L, B, hL, hB, lawW_reg_aux_pack F (lawW F) T R γ c r₀ RJ B L hL (fun _ _ _ _ ↦ rfl)
    (fun z hz J hJ t ↦ ?_) (fun z hz z' hz' J hJ J' hJ' t ↦ ?_)⟩
  · rw [hφ]; exact fB (z, J) ⟨hz, hJ⟩
  · rw [hφ, hφ]
    refine (fL (z, J) ⟨hz, hJ⟩ (z', J') ⟨hz', hJ'⟩).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [Prod.mk_sub_mk, Prod.norm_def (z - z', J - J')]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- The flat over-tilt control is smooth in all five arguments where `ψ₀`, `cos ψ₀`, the hump length
and the coefficient do not vanish. -/
theorem flatOverTiltControl_contDiffOn5 :
    ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} := by
  have hψ : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ w.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
        contDiff_fst.contDiffOn
  have hσ : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ w.2.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hD : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ w.2.2.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hu : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ w.2.2.2.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have hC : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ w.2.2.2.2)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have htan : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ Real.tan w.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    fun w hw ↦ ((Real.contDiffAt_tan.2 hw.2.1).comp_contDiffWithinAt w (hψ w hw)).mono
      (subset_refl _)
  have hS : ∀ {g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ},
      ContDiffOn ℝ ∞ g
        {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} →
      ContDiffOn ℝ ∞ (fun w ↦ flatStep (g w))
        {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    fun hg ↦ flatStep_contDiff.comp_contDiffOn hg
  have hb : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ bProfile w.2.1 w.2.2.1 w.2.2.2.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} := by
    unfold bProfile
    exact (hσ.mul hu).mul ((contDiffOn_const.sub (hu.div hD fun w hw ↦ hw.2.2.1)).pow 2)
  have hh : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ flatHump w.2.1 w.2.2.1 w.2.2.2.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} := by
    unfold flatHump
    exact hb.mul (contDiffOn_const.sub (hS (((hu.sub hD).add contDiffOn_const).div_const _)))
  have hβ : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      flatBeta w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} := by
    unfold flatBeta
    exact ((((hC.mul htan).div hψ fun w hw ↦ hw.1)).mul
        (contDiffOn_const.sub (hS (hu.div_const _)))).add
      ((contDiffOn_const.add hh).mul (hS (hu.div_const _)))
  unfold flatOverTiltControl
  exact (contDiff_arctan.comp_contDiffOn ((hψ.mul hβ).div hC fun w hw ↦ hw.2.2.2)).div hψ
      fun w hw ↦ hw.1

/-- The partial derivatives of the flat over-tilt control in the slow time and in the coefficient
are slices of its five-variable derivative. -/
theorem flatOverTiltControl_deriv_slices5 {ψ₀ σv D u C : ℝ} (hψ : ψ₀ ≠ 0)
    (hcos : Real.cos ψ₀ ≠ 0) (hD : D ≠ 0)
    (hC : C ≠ 0) :
    deriv (fun u' ↦ flatOverTiltControl ψ₀ σv D u' C) u =
      fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
        (ψ₀, σv, D, u, C) (0, 0, 0, 1, 0) ∧
    deriv (fun C' ↦ flatOverTiltControl ψ₀ σv D u C') C =
      fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
        (ψ₀, σv, D, u, C) (0, 0, 0, 0, 1) := by
  have hΩ :
      IsOpen {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      ((isOpen_ne_fun (Real.continuous_cos.comp continuous_fst) continuous_const).inter
        ((isOpen_ne_fun (continuous_fst.comp (continuous_snd.comp continuous_snd))
          continuous_const).inter
          (isOpen_ne_fun (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))
            continuous_const)))
  have hw : ((ψ₀, σv, D, u, C) : ℝ × ℝ × ℝ × ℝ × ℝ) ∈
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
        ⟨hψ, hcos, hD, hC⟩
  have hfd := ((flatOverTiltControl_contDiffOn5.differentiableOn (by simp)) _ hw).differentiableAt
    (hΩ.mem_nhds hw) |>.hasFDerivAt
  refine ⟨?_, ?_⟩
  · have ha : HasDerivAt (fun u' : ℝ ↦ ((ψ₀, σv, D, u', C) : ℝ × ℝ × ℝ × ℝ × ℝ))
        ((0, 0, 0, 1, 0) : ℝ × ℝ × ℝ × ℝ × ℝ) u :=
      (hasDerivAt_const u ψ₀).prodMk ((hasDerivAt_const u σv).prodMk ((hasDerivAt_const u D).prodMk
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u C))))
    exact (hfd.comp_hasDerivAt u ha).deriv
  · have ha : HasDerivAt (fun C' : ℝ ↦ ((ψ₀, σv, D, u, C') : ℝ × ℝ × ℝ × ℝ × ℝ))
        ((0, 0, 0, 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ) C :=
      (hasDerivAt_const C ψ₀).prodMk ((hasDerivAt_const C σv).prodMk ((hasDerivAt_const C D).prodMk
        ((hasDerivAt_const C u).prodMk (hasDerivAt_id C))))
    exact (hfd.comp_hasDerivAt C ha).deriv

/-- A `C^1` function on an open set is bounded and Lipschitz on any compact convex subset. -/
theorem flatOverTiltControl_box_bounds_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {Ω K : Set E}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω) (hK : IsCompact K) (hKc : Convex ℝ K) (hKΩ : K ⊆ Ω) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ K, |F w| ≤ B) ∧ ∀ w ∈ K, ∀ w' ∈ K, |F w - F w'| ≤
      L * ‖w - w'‖ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hKΩ)
  obtain ⟨L, hL⟩ :=
    hK.exists_bound_of_continuousOn ((hF.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hKΩ)
  refine ⟨max B 0, max L 0, le_max_right _ _, le_max_right _ _, fun w hw ↦ ?_, fun w hw w' hw' ↦ ?_⟩
  · have h := hB w hw; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  · have hf : ∀ x ∈ K, HasFDerivWithinAt F (fderiv ℝ F x) K x := fun x hx ↦
      (((hF.differentiableOn one_ne_zero) x (hKΩ hx)).differentiableAt
        (hΩ.mem_nhds (hKΩ hx))).hasFDerivAt
        |>.hasFDerivWithinAt
    have h := hKc.norm_image_sub_le_of_norm_hasFDerivWithin_le hf
      (fun x hx ↦ (hL x hx).trans (le_max_left L 0)) hw' hw
    rw [Real.norm_eq_abs] at h
    exact h

/-- The set where `ψ₀`, `cos ψ₀`, the hump length and the coefficient are nonzero is open. -/
theorem flatOverTiltControl_box_bounds_aux_open :
    IsOpen {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun (Real.continuous_cos.comp continuous_fst) continuous_const).inter
      ((isOpen_ne_fun (continuous_fst.comp (continuous_snd.comp continuous_snd))
        continuous_const).inter
        (isOpen_ne_fun (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
          continuous_const)))

/-- Two parameter points that differ only in slow time and coefficient are at distance at most
`|u - u'| + |C - C'|`. -/
private theorem flatOverTiltControl_box_bounds_aux_norm (ψ₀ σv D u u' C C' : ℝ) :
    ‖((ψ₀, σv, D, u, C) : ℝ × ℝ × ℝ × ℝ × ℝ) - (ψ₀, σv, D, u', C')‖ ≤ |u - u'| + |C - C'| := by
  norm_num

/-- On a compact box of parameters, the flat over-tilt control and its two partial derivatives are
bounded by `B` and Lipschitz with constant `L` in the slow time and the coefficient. -/
theorem flatOverTiltControl_box_bounds (ψlo ψhi σlo σhi Dlo Dhi ulo uhi Clo Chi : ℝ)
    (hψlo : 0 < ψlo) (hψhi : ψhi ≤ 1)
    (hDlo : 0 < Dlo) (hClo : 0 < Clo) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ ψ₀ ∈ Icc ψlo ψhi, ∀ σv ∈ Icc σlo σhi, ∀ D ∈ Icc Dlo Dhi,
      ∀ u ∈ Icc ulo uhi, ∀ u' ∈ Icc ulo uhi, ∀ C ∈ Icc Clo Chi, ∀ C' ∈ Icc Clo Chi,
      (|flatOverTiltControl ψ₀ σv D u C| ≤ B ∧
        |deriv (fun x ↦ flatOverTiltControl ψ₀ σv D x C) u| ≤ B ∧
        |deriv (fun x ↦ flatOverTiltControl ψ₀ σv D u x) C| ≤ B) ∧
      (|flatOverTiltControl ψ₀ σv D u C - flatOverTiltControl ψ₀ σv D u' C'| ≤
            L * (|u - u'| + |C - C'|) ∧
        |deriv (fun x ↦ flatOverTiltControl ψ₀ σv D x C) u -
            deriv (fun x ↦ flatOverTiltControl ψ₀ σv D x C') u'| ≤
          L * (|u - u'| + |C - C'|) ∧
        |deriv (fun x ↦ flatOverTiltControl ψ₀ σv D u x) C -
            deriv (fun x ↦ flatOverTiltControl ψ₀ σv D u' x) C'| ≤
          L * (|u - u'| + |C - C'|)) := by
  have hΩ := flatOverTiltControl_box_bounds_aux_open
  have hG := flatOverTiltControl_contDiffOn5
  have hK :
      IsCompact (Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi)))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hKc :
      Convex ℝ (Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi)))) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod
      ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))))
  have hcos : ∀ x ∈ Icc ψlo ψhi, Real.cos x ≠ 0 := fun x hx ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, hx.1],
      by linarith [Real.pi_gt_three, hx.2]⟩).ne'
  have hKΩ : Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi))) ⊆
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
        fun w hw ↦
    ⟨(hψlo.trans_le hw.1.1).ne', hcos w.1 hw.1, (hDlo.trans_le hw.2.2.1.1).ne',
      (hClo.trans_le hw.2.2.2.2.1).ne'⟩
  have hGu : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) w ((0, 0, 0, 1, 0) :
        ℝ × ℝ × ℝ × ℝ × ℝ))
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (hG.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hGC : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) w ((0, 0, 0, 0, 1) :
        ℝ × ℝ × ℝ × ℝ × ℝ))
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (hG.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  obtain ⟨B₀, L₀, hB₀0, hL₀0, hB₀, hL₀⟩ :=
    flatOverTiltControl_box_bounds_aux hΩ (hG.of_le (by simp)) hK hKc hKΩ
  obtain ⟨B₁, L₁, _, hL₁0, hB₁, hL₁⟩ :=
    flatOverTiltControl_box_bounds_aux hΩ (hGu.of_le (by simp)) hK hKc hKΩ
  obtain ⟨B₂, L₂, _, hL₂0, hB₂, hL₂⟩ :=
    flatOverTiltControl_box_bounds_aux hΩ (hGC.of_le (by simp)) hK hKc hKΩ
  refine ⟨max B₀ (max B₁ B₂), max L₀ (max L₁ L₂), by positivity, by positivity, ?_⟩
  intro ψ₀ hψ σv hσ D hD u hu u' hu' C hC C' hC'
  have hw : ((ψ₀, σv, D, u, C) : ℝ × ℝ × ℝ × ℝ × ℝ) ∈
      Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi))) :=
        ⟨hψ, hσ, hD, hu, hC⟩
  have hw' : ((ψ₀, σv, D, u', C') : ℝ × ℝ × ℝ × ℝ × ℝ) ∈
      Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi))) :=
        ⟨hψ, hσ, hD, hu', hC'⟩
  have hψne : ψ₀ ≠ 0 := (hψlo.trans_le hψ.1).ne'
  have hDne : D ≠ 0 := (hDlo.trans_le hD.1).ne'
  have hCne : C ≠ 0 := (hClo.trans_le hC.1).ne'
  have hC'ne : C' ≠ 0 := (hClo.trans_le hC'.1).ne'
  obtain ⟨su, sC⟩ := flatOverTiltControl_deriv_slices5 (σv := σv)
      (u := u) hψne (hcos ψ₀ hψ) hDne hCne
  obtain ⟨su', sC'⟩ := flatOverTiltControl_deriv_slices5 (σv := σv)
      (u := u') hψne (hcos ψ₀ hψ) hDne hC'ne
  have hn := flatOverTiltControl_box_bounds_aux_norm ψ₀ σv D u u' C C'
  have hsum : 0 ≤ |u - u'| + |C - C'| := by positivity
  refine ⟨⟨(hB₀ _ hw).trans (le_max_left _ _), ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [su]; exact (hB₁ _ hw).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [sC]; exact (hB₂ _ hw).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hL₀ _ hw _ hw').trans ((mul_le_mul_of_nonneg_left hn hL₀0).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum))
  · rw [su, su']
    exact (hL₁ _ hw _ hw').trans ((mul_le_mul_of_nonneg_left hn hL₁0).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hsum))
  · rw [sC, sC']
    exact (hL₂ _ hw _ hw').trans ((mul_le_mul_of_nonneg_left hn hL₂0).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hsum))

/-- The hold control is smooth where `ψ₀` and the coefficient do not vanish. -/
theorem holdControl_contDiffOn2 :
    ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ holdControl w.1 w.2) {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} := by
  unfold holdControl
  exact (contDiff_arctan.comp_contDiffOn (contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn
    fun _ ↦ And.right)).div contDiff_fst.contDiffOn fun w hw ↦ hw.1

/-- The derivative of the hold control in the coefficient is a slice of its two-variable derivative.
-/
private theorem holdControl_deriv_slice {ψ₀ C : ℝ} (hψ : ψ₀ ≠ 0) (hC : C ≠ 0) :
    deriv (fun C' ↦ holdControl ψ₀ C') C =
      fderiv ℝ (fun w : ℝ × ℝ ↦ holdControl w.1 w.2) (ψ₀, C) (0, 1) := by
  have hΩ : IsOpen {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  have hw : ((ψ₀, C) : ℝ × ℝ) ∈ {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} := ⟨hψ, hC⟩
  have hfd := ((holdControl_contDiffOn2.differentiableOn (by simp)) _ hw).differentiableAt
      (hΩ.mem_nhds hw)
    |>.hasFDerivAt
  have ha : HasDerivAt (fun C' : ℝ ↦ ((ψ₀, C') : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) C :=
    (hasDerivAt_const C ψ₀).prodMk (hasDerivAt_id C)
  exact (hfd.comp_hasDerivAt C ha).deriv

/-- On a compact box, the derivative of the hold control in the coefficient is bounded and
Lipschitz. -/
theorem holdControl_box_bounds (ψlo ψhi Clo Chi : ℝ) (hψlo : 0 < ψlo) (hClo : 0 < Clo) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ ψ₀ ∈ Icc ψlo ψhi, ∀ C ∈ Icc Clo Chi, ∀ C' ∈ Icc Clo Chi,
      |deriv (fun x ↦ holdControl ψ₀ x) C| ≤ B ∧
      |deriv (fun x ↦ holdControl ψ₀ x) C - deriv (fun x ↦ holdControl ψ₀ x) C'| ≤
          L * |C - C'| := by
  have hΩ : IsOpen {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  have hG := holdControl_contDiffOn2
  have hK : IsCompact (Icc ψlo ψhi ×ˢ Icc Clo Chi) := isCompact_Icc.prod isCompact_Icc
  have hKc : Convex ℝ (Icc ψlo ψhi ×ˢ Icc Clo Chi) := (convex_Icc _ _).prod (convex_Icc _ _)
  have hKΩ : Icc ψlo ψhi ×ˢ Icc Clo Chi ⊆ {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} := fun w hw ↦
    ⟨(hψlo.trans_le hw.1.1).ne', (hClo.trans_le hw.2.1).ne'⟩
  have hGC : ContDiffOn ℝ ∞ (fun w ↦
      fderiv ℝ (fun w : ℝ × ℝ ↦ holdControl w.1 w.2) w ((0, 1) : ℝ × ℝ))
      {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} :=
        (hG.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  obtain ⟨B, L, hB0, hL0, hB, hL⟩ :=
    flatOverTiltControl_box_bounds_aux hΩ (hGC.of_le (by simp)) hK hKc hKΩ
  refine ⟨B, L, hB0, hL0, fun ψ₀ hψ C hC C' hC' ↦ ?_⟩
  have hψne : ψ₀ ≠ 0 := (hψlo.trans_le hψ.1).ne'
  have hCne : C ≠ 0 := (hClo.trans_le hC.1).ne'
  have hC'ne : C' ≠ 0 := (hClo.trans_le hC'.1).ne'
  rw [holdControl_deriv_slice hψne hCne, holdControl_deriv_slice hψne hC'ne]
  refine ⟨hB _ ⟨hψ, hC⟩, (hL _ ⟨hψ, hC⟩ _ ⟨hψ, hC'⟩).trans (mul_le_mul_of_nonneg_left ?_ hL0)⟩
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs, max_le_iff]
  exact ⟨abs_nonneg _, le_rfl⟩

/-- The closed loop quantities are regular: `Cdot` is bounded and Lipschitz on the region, and the
clamped coefficient lies in `[Cfl, Chi]` and is Lipschitz, uniformly in `|ψ₀| ≤ Ψ`. -/
theorem lawV_reg_aux_closedLoop {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} {RJ lam Ψ : ℝ}
    (Cfl Chi : ℝ) (hR : 0 ≤ R)
    (hRJ : 0 ≤ RJ) (hlam : 0 < lam) (hCC : Cfl ≤ Chi) (hΨ : 0 ≤ Ψ) :
    ∃ Bcd Lcd Lcl : ℝ, 0 ≤ Bcd ∧ 0 ≤ Lcd ∧ 0 ≤ Lcl ∧ ∀ (ψ₀ : ℝ), |ψ₀| ≤ Ψ →
      (∀ z ∈ Region F R γ c r₀, ∀ J ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ,
        |Cdot F ψ₀ lam z J| ≤ Bcd ∧
        min (max (ψ₀ * inner ℝ (childXi F z) (parentXi F z) / max (level F z) lam) Cfl) Chi ∈
            Icc Cfl Chi) ∧
      ∀ z ∈ Region F R γ c r₀, ∀ z' ∈ Region F R γ c r₀,
        ∀ J ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ,
            ∀ J' ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ,
        |Cdot F ψ₀ lam z J - Cdot F ψ₀ lam z' J'| ≤ Lcd * (‖z - z'‖ + ‖J - J'‖) ∧
        |min (max (ψ₀ * inner ℝ (childXi F z) (parentXi F z) / max (level F z) lam) Cfl) Chi -
          min (max (ψ₀ * inner ℝ (childXi F z') (parentXi F z') / max (level F z') lam) Cfl) Chi| ≤
          Lcl * (‖z - z'‖ + ‖J - J'‖) := by
  obtain ⟨cB, cL, pB, pL, pcB, pcL, ppB, ppL, aB, aL, oB, oL⟩ :=
    lawW_reg_aux_reads F (R := R) (γ := γ) (c := c) (r₀ := r₀) hR
  set S : Set (E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
    Region F R γ c r₀ ×ˢ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ
  have hX : 0 ≤ 2 * R + 1 := by positivity
  have hk : (0 : ℝ) ≤ F.k + 1 := by positivity
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  obtain ⟨BNm, LNm, hBNm, hLNm, NmB, NmL⟩ :=
    lawW_reg_aux_bl_inner (S := S) ⟨hX, h2, hX, h2⟩ cB cL pB pL
  obtain ⟨Blv, Llv, hBlv, hLlv, lvB, lvL⟩ :=
    lawW_reg_aux_bl_inner (S := S) ⟨hX, h2, hX, h2⟩ pcB pcL pB pL
  obtain ⟨BLv, LLv, hBLv, hLLv, LvB, LvL⟩ :=
    lawW_reg_aux_bl_max_const (S := S) lam ⟨hBlv, hLlv⟩ lvB lvL
  have Lvlow : ∀ w ∈ S, lam ≤ max (inner ℝ (perp (childXi F w.1)) (parentXi F w.1)) lam :=
    fun w _ ↦ le_max_right _ _
  obtain ⟨Biv, Liv, hBiv, hLiv, ivB, ivL⟩ := lawW_reg_aux_bl_inv (S := S) hlam hLLv Lvlow LvL
  obtain ⟨B1, L1, hB1, hL1, s1B, s1L⟩ :=
    lawW_reg_aux_bl_clm (S := S) ⟨by positivity, hk, hX, h2⟩ aB aL pB pL
  obtain ⟨B2, L2, hB2, hL2, s0B, s0L⟩ :=
    lawW_reg_aux_bl_clm (S := S) ⟨by positivity, hk, hX, h2⟩ oB oL cB cL
  obtain ⟨B3, L3, hB3, hL3, s1pB, s1pL⟩ :=
    lawW_reg_aux_bl_clm (S := S) ⟨by positivity, hk, hX, h2⟩ aB aL ppB ppL
  obtain ⟨B4, L4, hB4, hL4, s0pB, s0pL⟩ :=
    lawW_reg_aux_bl_clm (S := S) ⟨by positivity, hk, hX, h2⟩ oB oL pcB pcL
  obtain ⟨B5, L5, hB5, hL5, n1B, n1L⟩ :=
    lawW_reg_aux_bl_inner (S := S) ⟨hX, h2, hB1, hL1⟩ cB cL s1B s1L
  obtain ⟨B6, L6, hB6, hL6, n2B, n2L⟩ :=
    lawW_reg_aux_bl_inner (S := S) ⟨hB2, hL2, hX, h2⟩ s0B s0L pB pL
  obtain ⟨B7, L7, hB7, hL7, l1B, l1L⟩ :=
    lawW_reg_aux_bl_inner (S := S) ⟨hX, h2, hB3, hL3⟩ cB cL s1pB s1pL
  obtain ⟨B8, L8, hB8, hL8, l2B, l2L⟩ :=
    lawW_reg_aux_bl_inner (S := S) ⟨hB4, hL4, hX, h2⟩ s0pB s0pL pB pL
  obtain ⟨nn1B, nn1L⟩ := lawW_reg_aux_bl_neg (S := S) n1B n1L
  obtain ⟨BNd, LNd, hBNd, hLNd, NdB, NdL⟩ :=
    lawW_reg_aux_bl_sub (S := S) ⟨hB5, hL5, hB6, hL6⟩ nn1B nn1L n2B n2L
  obtain ⟨BLd, LLd, hBLd, hLLd, LdB, LdL⟩ :=
    lawW_reg_aux_bl_sub (S := S) ⟨hB7, hL7, hB8, hL8⟩ l1B l1L l2B l2L
  obtain ⟨Bm1, Lm1, hBm1, hLm1, m1B, m1L⟩ :=
    lawW_reg_aux_bl_mul (S := S) ⟨hBNd, hLNd, hBLv, hLLv⟩ NdB NdL LvB LvL
  obtain ⟨Bm2, Lm2, hBm2, hLm2, m2B, m2L⟩ :=
    lawW_reg_aux_bl_mul (S := S) ⟨hBNm, hLNm, hBLd, hLLd⟩ NmB NmL LdB LdL
  obtain ⟨Bnu, Lnu, hBnu, hLnu, nuB, nuL⟩ :=
    lawW_reg_aux_bl_sub (S := S) ⟨hBm1, hLm1, hBm2, hLm2⟩ m1B m1L m2B m2L
  obtain ⟨Bq1, Lq1, hBq1, hLq1, q1B, q1L⟩ :=
    lawW_reg_aux_bl_mul (S := S) ⟨hBnu, hLnu, hBiv, hLiv⟩ nuB nuL ivB ivL
  obtain ⟨Bq, Lq, hBq, hLq, qB, qL⟩ :=
    lawW_reg_aux_bl_mul (S := S) ⟨hBq1, hLq1, hBiv, hLiv⟩ q1B q1L ivB ivL
  obtain ⟨Br, Lr, _, hLr, _, rL⟩ :=
    lawW_reg_aux_bl_mul (S := S) ⟨hBNm, hLNm, hBiv, hLiv⟩ NmB NmL ivB ivL
  have hn : ∀ (z z' : E F) (J J' : Fin (F.k + 1) → (R2 →L[ℝ] R2)),
      ‖((z, J) : E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) - (z', J')‖ ≤ ‖z - z'‖ + ‖J - J'‖ := by
    norm_num
  have hCd : ∀ (ψ₀ : ℝ) (z : E F) (J : Fin (F.k + 1) → (R2 →L[ℝ] R2)), Cdot F ψ₀ lam z J =
      ψ₀ * (((-inner ℝ (childXi F z) ((sumAll F J) (parentXi F z)) -
        inner ℝ ((sumOlder F J) (childXi F z)) (parentXi F z)) *
        max (inner ℝ (perp (childXi F z)) (parentXi F z)) lam -
        inner ℝ (childXi F z) (parentXi F z) *
          (inner ℝ (childXi F z) ((sumAll F J) (perp (parentXi F z))) -
            inner ℝ ((sumOlder F J) (perp (childXi F z))) (parentXi F z))) *
        (max (inner ℝ (perp (childXi F z)) (parentXi F z)) lam)⁻¹ *
        (max (inner ℝ (perp (childXi F z)) (parentXi F z)) lam)⁻¹) := by
    intro ψ₀ z J
    simp only [Cdot, level, div_eq_mul_inv, sq, mul_inv]
    ring
  have hcl : ∀ (ψ₀ : ℝ) (z : E F), ψ₀ * inner ℝ (childXi F z) (parentXi F z) / max (level F z) lam =
      ψ₀ * (inner ℝ (childXi F z) (parentXi F z) *
        (max (inner ℝ (perp (childXi F z)) (parentXi F z)) lam)⁻¹) := by
    intro ψ₀ z; simp only [level, div_eq_mul_inv, mul_assoc]
  refine ⟨Ψ * Bq, Ψ * Lq, Ψ * Lr, by positivity, by positivity, by positivity, fun ψ₀ hψ ↦ ⟨?_, ?_⟩⟩
  · intro z hz J hJ
    have hw : ((z, J) : E F × _) ∈ S := ⟨hz, hJ⟩
    have hq := qB (z, J) hw
    dsimp only at hq
    refine ⟨?_, ?_, ?_⟩
    · rw [hCd, abs_mul]; exact mul_le_mul hψ hq (abs_nonneg _) hΨ
    · exact le_min (le_max_right _ _) hCC
    · exact min_le_right _ _
  · intro z hz z' hz' J hJ J' hJ'
    have hw : ((z, J) : E F × _) ∈ S := ⟨hz, hJ⟩
    have hw' : ((z', J') : E F × _) ∈ S := ⟨hz', hJ'⟩
    have hq := qL (z, J) hw (z', J') hw'
    have hr := rL (z, J) hw (z', J') hw'
    have hn' := hn z z' J J'
    dsimp only at hq hr
    have hq' := hq.trans (mul_le_mul_of_nonneg_left hn' hLq)
    have hr' := hr.trans (mul_le_mul_of_nonneg_left hn' hLr)
    refine ⟨?_, ?_⟩
    · rw [hCd, hCd, ← mul_sub, abs_mul]
      exact (mul_le_mul hψ hq' (abs_nonneg _) hΨ).trans (le_of_eq (mul_assoc _ _ _).symm)
    · refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [hcl, hcl, ← mul_sub, abs_mul]
      exact (mul_le_mul hψ hr' (abs_nonneg _) hΨ).trans (le_of_eq (mul_assoc _ _ _).symm)

/-- The over-tilt law is regular, with constants that are uniform over all phase data in an
admissible box. -/
theorem lawV_reg (B : PhaseBox) (hB : B.Valid) (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hR : 0 ≤ R) (hc : 0 < c)
    {RJ : ℝ} (hRJ : 0 ≤ RJ) :
    ∃ Lφ Mφ : ℝ, 0 ≤ Lφ ∧ 0 ≤ Mφ ∧ ∀ pd : PhaseData, pd.InBox B →
    LawReg F (lawV F pd) B.Tera R γ c r₀ RJ Lφ Mφ := by
  have hΨ0 : 0 ≤ |B.psiHi| := abs_nonneg _
  have hΦ0 : 0 ≤ |B.varpiHi| := abs_nonneg _
  obtain ⟨Lw, Mw, hLw, hMw, hW⟩ := lawW_reg F B.Tera R γ c r₀ hR hc hRJ
  obtain ⟨Bcd, Lcd, Lcl, hBcd, hLcd, hLcl, hCL⟩ :=
    lawV_reg_aux_closedLoop F (R := R) (γ := γ) (c := c) (r₀ := r₀) (RJ := RJ) (lam := B.levFloor)
      (Ψ := |B.psiHi|)
      B.Cfloor B.Chi hR hRJ hB.lev hB.CC hΨ0
  obtain ⟨BP, LP, hBP, hLP, hP⟩ :=
    flatOverTiltControl_box_bounds B.psiLo B.psiHi B.sigLo B.sigHi B.Dlo B.Dhi
    (-(|B.varpiHi| * |B.TcrossHi|)) (|B.varpiHi| * |B.Tera|) B.Cfloor B.Chi hB.psi
      hB.psiHi hB.D hB.C
  refine ⟨Lw + (|B.varpiHi| * |B.psiHi| * (LP * Lcl) + |B.psiHi| * (BP * Lcd + Bcd * (LP * Lcl))),
    Mw + (|B.varpiHi| * |B.psiHi| * BP + |B.psiHi| * (BP * Bcd)), by positivity, by positivity,
      fun pd hpd ↦ ?_⟩
  have hψ : |pd.psi0| ≤ |B.psiHi| :=
    abs_le_abs hpd.psi.2 (by linarith [hB.psi, hpd.psi.1, hpd.psi.2])
  have hϖ : |pd.varpi| ≤ |B.varpiHi| :=
    abs_le_abs hpd.varpi.2 (by linarith [hB.varpi, hpd.varpi.1, hpd.varpi.2])
  have hϖ0 : pd.varpi ≠ 0 := (hB.varpi.trans_le hpd.varpi.1).ne'
  have hψI : pd.psi0 ∈ Icc B.psiLo B.psiHi := hpd.psi
  have hσI : pd.sigv ∈ Icc B.sigLo B.sigHi := hpd.sig
  have hDI : pd.D ∈ Icc B.Dlo B.Dhi := hpd.D
  obtain ⟨hB1, hL1⟩ := hCL pd.psi0 hψ
  have hcl : ∀ z, clampC F pd z =
      min (max (pd.psi0 * inner ℝ (childXi F z) (parentXi F z) /
        max (level F z) B.levFloor) B.Cfloor) B.Chi := by
    intro z; simp only [clampC, hpd.lev, hpd.Cfloor, hpd.Chi]
  have hu : ∀ t ∈ Icc 0 B.Tera, pd.varpi * (t - pd.tCross) ∈
      Icc (-(|B.varpiHi| * |B.TcrossHi|)) (|B.varpiHi| * |B.Tera|) := by
    intro t ht
    have hϖ0 : 0 ≤ pd.varpi := (hB.varpi.trans_le hpd.varpi.1).le
    have hϖ1 : pd.varpi ≤ |B.varpiHi| := hpd.varpi.2.trans (le_abs_self _)
    constructor
    · have h1 : pd.varpi * pd.tCross ≤ |B.varpiHi| * |B.TcrossHi| :=
        mul_le_mul hϖ1 (hpd.cross.2.trans (le_abs_self _)) hpd.cross.1 (abs_nonneg _)
      nlinarith [ht.1, hϖ0]
    · have h1 : pd.varpi * t ≤ |B.varpiHi| * |B.Tera| :=
        mul_le_mul hϖ1 (ht.2.trans (le_abs_self _)) ht.1 (abs_nonneg _)
      nlinarith [hpd.cross.1, hϖ0]
  have hut : ∀ t ∈ Icc 0 B.Tera, ∀ t' ∈ Icc 0 B.Tera,
      |pd.varpi * (t - pd.tCross) - pd.varpi * (t' - pd.tCross)| ≤ |B.varpiHi| * |t - t'| := by
    intro t _ t' _; rw [← mul_sub, abs_mul, show t - pd.tCross - (t' - pd.tCross) = t - t' by ring]
    exact mul_le_mul_of_nonneg_right hϖ (abs_nonneg _)
  have hE : ∀ t z J, lawV F pd t z J = lawW F t z J +
      (pd.varpi * pd.psi0 * dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) +
        pd.psi0 * (dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) *
          Cdot F pd.psi0 pd.levFloor z J)) := by
    intro t z J; unfold lawV; field_simp
  have hPt : ∀ t ∈ Icc 0 B.Tera, ∀ t' ∈ Icc 0 B.Tera, ∀ z ∈ Region F R γ c r₀,
      ∀ z' ∈ Region F R γ c r₀,
      ∀ J ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ,
        ∀ J' ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ,
      (|dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z)| ≤ BP ∧
        |dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z)| ≤ BP) ∧
      |dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) -
          dPu pd (pd.varpi * (t' - pd.tCross)) (clampC F pd z')| ≤
        LP * (|B.varpiHi| * |t - t'| + Lcl * (‖z - z'‖ + ‖J - J'‖)) ∧
      |dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) -
          dPC pd (pd.varpi * (t' - pd.tCross)) (clampC F pd z')| ≤
        LP * (|B.varpiHi| * |t - t'| + Lcl * (‖z - z'‖ + ‖J - J'‖)) := by
    intro t ht t' ht' z hz z' hz' J hJ J' hJ'
    have hm := (hB1 z hz J hJ).2; have hm' := (hB1 z' hz' J' hJ').2
    rw [← hcl] at hm hm'
    obtain ⟨⟨-, hb1, hb2⟩, -, hl1, hl2⟩ :=
      hP pd.psi0 hψI pd.sigv hσI pd.D hDI _ (hu t ht) _ (hu t' ht')
      (clampC F pd z) hm (clampC F pd z') hm'
    have hcc : |clampC F pd z - clampC F pd z'| ≤ Lcl * (‖z - z'‖ + ‖J - J'‖) := by cas
    have hsum : |pd.varpi * (t - pd.tCross) - pd.varpi * (t' - pd.tCross)| + |clampC F pd z -
        clampC F pd z'| ≤
        |B.varpiHi| * |t - t'| + Lcl * (‖z - z'‖ + ‖J - J'‖) := add_le_add (hut t ht t' ht') hcc
    unfold dPu dPC
    exact ⟨⟨hb1, hb2⟩, hl1.trans (mul_le_mul_of_nonneg_left hsum hLP),
        hl2.trans (mul_le_mul_of_nonneg_left hsum hLP)⟩
  refine ⟨?_, fun t ht z hz J hJ ↦ ?_, fun t ht z hz z' hz' J hJ J' hJ' ↦ ?_⟩
  · rw [Metric.continuousOn_iff]
    intro w hw ε hε
    set Lt : ℝ := Lw + (|B.varpiHi| * |B.psiHi| * (LP * (|B.varpiHi| + Lcl)) +
      |B.psiHi| * (BP * Lcd + Bcd * (LP * (|B.varpiHi| + Lcl)))) with hLt
    refine ⟨ε / (3 * Lt + 1), by positivity, fun w' hw' hd ↦ ?_⟩
    have ht : w.1 ∈ Icc 0 B.Tera := hw.1
    have ht' : w'.1 ∈ Icc 0 B.Tera := hw'.1
    have hdz : ‖w'.2.1 - w.2.1‖ ≤ dist w' w := by
      rw [dist_eq_norm]; exact (norm_fst_le _).trans (norm_snd_le (w' - w))
    have hdJ : ‖w'.2.2 - w.2.2‖ ≤ dist w' w := by
      rw [dist_eq_norm]; exact (norm_snd_le _).trans (norm_snd_le (w' - w))
    have hdt : |w'.1 - w.1| ≤ dist w' w := by
      rw [dist_eq_norm]; exact (by simpa [Real.norm_eq_abs] using norm_fst_le (w' - w))
    have h1 := hW.lip w.1 ht w'.2.1 hw'.2.1 w.2.1 hw.2.1 w'.2.2 hw'.2.2 w.2.2 hw.2.2
    have hWt : lawW F w'.1 w'.2.1 w'.2.2 = lawW F w.1 w'.2.1 w'.2.2 := rfl
    obtain ⟨⟨hb1, hb2⟩, hl1, hl2⟩ :=
      hPt w'.1 ht' w.1 ht w'.2.1 hw'.2.1 w.2.1 hw.2.1 w'.2.2 hw'.2.2 w.2.2 hw.2.2
    obtain ⟨hCd, -⟩ := hB1 w.2.1 hw.2.1 w.2.2 hw.2.2
    obtain ⟨hCd', -⟩ := hB1 w'.2.1 hw'.2.1 w'.2.2 hw'.2.2
    have hLcd' := (hL1 w'.2.1 hw'.2.1 w.2.1 hw.2.1 w'.2.2 hw'.2.2 w.2.2 hw.2.2).1
    rw [Real.dist_eq, hE, hE, hWt]
    rw [← hpd.lev] at hCd hCd' hLcd'
    set a := dPu pd (pd.varpi * (w'.1 - pd.tCross)) (clampC F pd w'.2.1)
    set a₀ := dPu pd (pd.varpi * (w.1 - pd.tCross)) (clampC F pd w.2.1)
    set b := dPC pd (pd.varpi * (w'.1 - pd.tCross)) (clampC F pd w'.2.1)
    set b₀ := dPC pd (pd.varpi * (w.1 - pd.tCross)) (clampC F pd w.2.1)
    set d := Cdot F pd.psi0 pd.levFloor w'.2.1 w'.2.2
    set d₀ := Cdot F pd.psi0 pd.levFloor w.2.1 w.2.2
    have hsplit : lawW F w.1 w'.2.1 w'.2.2 + (pd.varpi * pd.psi0 * a + pd.psi0 * (b * d)) -
        (lawW F w.1 w.2.1 w.2.2 + (pd.varpi * pd.psi0 * a₀ + pd.psi0 * (b₀ * d₀))) =
        (lawW F w.1 w'.2.1 w'.2.2 - lawW F w.1 w.2.1 w.2.2) +
        (pd.varpi * pd.psi0 * (a - a₀) + pd.psi0 * (b * (d - d₀) + (b - b₀) * d₀)) := by ring
    rw [hsplit]
    have hδ : 0 ≤ dist w' w := dist_nonneg
    have hτ3 : |w'.1 - w.1| ≤ 3 * dist w' w := hdt.trans (by linarith only [hδ])
    have hs3 : ‖w'.2.1 - w.2.1‖ + ‖w'.2.2 - w.2.2‖ ≤ 3 * dist w' w :=
      (add_le_add hdz hdJ).trans (by linarith only [hδ])
    have hex : |pd.varpi * pd.psi0 * (a - a₀) + pd.psi0 * (b * (d - d₀) + (b - b₀) * d₀)| ≤
        |B.varpiHi| * |B.psiHi| *
            (LP * (|B.varpiHi| * |w'.1 - w.1| + Lcl * (‖w'.2.1 - w.2.1‖ + ‖w'.2.2 - w.2.2‖))) +
        |B.psiHi| * (BP * (Lcd * (‖w'.2.1 - w.2.1‖ + ‖w'.2.2 - w.2.2‖)) +
          LP * (|B.varpiHi| * |w'.1 - w.1| + Lcl * (‖w'.2.1 - w.2.1‖ + ‖w'.2.2 - w.2.2‖)) *
            Bcd) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul hϖ hψ (abs_nonneg _) hΦ0) hl1 (abs_nonneg _) (by positivity)
      · rw [abs_mul]
        refine mul_le_mul hψ ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hΨ0
        · rw [abs_mul]; exact mul_le_mul hb2 hLcd' (abs_nonneg _) hBP
        · rw [abs_mul]; exact mul_le_mul hl2 hCd (abs_nonneg _) (by positivity)
    calc _ ≤ |lawW F w.1 w'.2.1 w'.2.2 - lawW F w.1 w.2.1 w.2.2| +
          |pd.varpi * pd.psi0 * (a - a₀) + pd.psi0 * (b * (d - d₀) + (b - b₀) * d₀)| :=
            abs_add_le _ _
      _ ≤ Lw * (‖w'.2.1 - w.2.1‖ + ‖w'.2.2 - w.2.2‖) + _ := add_le_add h1 hex
      _ ≤ Lw * (3 * dist w' w) +
          (|B.varpiHi| * |B.psiHi| *
            (LP * (|B.varpiHi| * (3 * dist w' w) + Lcl * (3 * dist w' w))) +
          |B.psiHi| * (BP * (Lcd * (3 * dist w' w)) +
            LP * (|B.varpiHi| * (3 * dist w' w) + Lcl * (3 * dist w' w)) * Bcd)) := by gcongr
      _ = Lt * (3 * dist w' w) := by rw [hLt]; ring
      _ < ε := by
          have : Lt * (3 * dist w' w) ≤ (3 * Lt + 1) * dist w' w := by linarith
          refine this.trans_lt ?_
          rwa [lt_div_iff₀ (by positivity), mul_comm] at hd
  · obtain ⟨⟨hb1, hb2⟩, -, -⟩ := hPt t ht t ht z hz z hz J hJ J hJ
    obtain ⟨hCd, -⟩ := hB1 z hz J hJ
    rw [hE]
    refine (abs_add_le _ _).trans (add_le_add (hW.bound t ht z hz J hJ) ?_)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul hϖ hψ (abs_nonneg _) hΦ0) hb1
          (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul, hpd.lev]
      exact mul_le_mul hψ (mul_le_mul hb2 hCd (abs_nonneg _) hBP) (by positivity) hΨ0
  · obtain ⟨⟨hb1, hb2⟩, hl1, hl2⟩ := hPt t ht t ht z hz z' hz' J hJ J' hJ'
    obtain ⟨hCd, -⟩ := hB1 z hz J hJ
    obtain ⟨hCd', -⟩ := hB1 z' hz' J' hJ'
    have hLcd' := (hL1 z hz z' hz' J hJ J' hJ').1
    rw [sub_self, abs_zero, mul_zero, zero_add] at hl1 hl2
    rw [hE, hE]
    rw [← hpd.lev] at hCd hCd' hLcd'
    set a := dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z)
    set a' := dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z')
    set b := dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z)
    set b' := dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z')
    set d := Cdot F pd.psi0 pd.levFloor z J
    set d' := Cdot F pd.psi0 pd.levFloor z' J'
    have hsplit : lawW F t z J + (pd.varpi * pd.psi0 * a + pd.psi0 * (b * d)) -
        (lawW F t z' J' + (pd.varpi * pd.psi0 * a' + pd.psi0 * (b' * d'))) =
        (lawW F t z J - lawW F t z' J') +
          (pd.varpi * pd.psi0 * (a - a') + pd.psi0 * (b * (d - d') + (b - b') * d')) := by
      linarith
    rw [hsplit, add_mul]
    refine (abs_add_le _ _).trans (add_le_add (hW.lip t ht z hz z' hz' J hJ J' hJ') ?_)
    have hex : |pd.varpi * pd.psi0 * (a - a') + pd.psi0 * (b * (d - d') + (b - b') * d')| ≤
        |B.varpiHi| * |B.psiHi| * (LP * (Lcl * (‖z - z'‖ + ‖J - J'‖))) +
        |B.psiHi| * (BP * (Lcd * (‖z - z'‖ + ‖J - J'‖)) +
            LP * (Lcl * (‖z - z'‖ + ‖J - J'‖)) * Bcd) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul hϖ hψ (abs_nonneg _) hΦ0) hl1 (abs_nonneg _) (by positivity)
      · rw [abs_mul]
        refine mul_le_mul hψ ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hΨ0
        · rw [abs_mul]; exact mul_le_mul hb2 hLcd' (abs_nonneg _) hBP
        · rw [abs_mul]; exact mul_le_mul hl2 hCd' (abs_nonneg _) (by positivity)
    refine hex.trans (le_of_eq ?_)
    ring

/-- The hold law is regular, with constants that are uniform over all phase data in an admissible
box. -/
theorem lawH_reg (B : PhaseBox) (hB : B.Valid) (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hR : 0 ≤ R) (hc : 0 < c)
    {RJ : ℝ} (hRJ : 0 ≤ RJ) :
    ∃ Lφ Mφ : ℝ, 0 ≤ Lφ ∧ 0 ≤ Mφ ∧ ∀ pd : PhaseData, pd.InBox B →
    LawReg F (lawH F pd) B.Tera R γ c r₀ RJ Lφ Mφ := by
  have hΨ0 : 0 ≤ |B.psiHi| := abs_nonneg _
  obtain ⟨Lw, Mw, hLw, hMw, hW⟩ := lawW_reg F B.Tera R γ c r₀ hR hc hRJ
  obtain ⟨Bcd, Lcd, Lcl, hBcd, hLcd, hLcl, hCL⟩ :=
    lawV_reg_aux_closedLoop F (R := R) (γ := γ) (c := c) (r₀ := r₀) (RJ := RJ) (lam := B.levFloor)
      (Ψ := |B.psiHi|)
      B.Cfloor B.Chi hR hRJ hB.lev hB.CC hΨ0
  obtain ⟨Bh, Lh, hBh, hLh, hH⟩ := holdControl_box_bounds B.psiLo B.psiHi B.Cfloor B.Chi hB.psi hB.C
  refine ⟨Lw + |B.psiHi| * (Bh * Lcd + Bcd * (Lh * Lcl)), Mw + |B.psiHi| * Bh * Bcd,
      by positivity, by positivity,
    fun pd hpd ↦ ?_⟩
  have hψ : |pd.psi0| ≤ |B.psiHi| :=
    abs_le_abs hpd.psi.2 (by linarith [hB.psi, hpd.psi.1, hpd.psi.2])
  have hψI : pd.psi0 ∈ Icc B.psiLo B.psiHi := hpd.psi
  obtain ⟨hB1, hL1⟩ := hCL pd.psi0 hψ
  have hcl : ∀ z, clampC F pd z =
      min (max (pd.psi0 * inner ℝ (childXi F z) (parentXi F z) /
        max (level F z) B.levFloor) B.Cfloor) B.Chi := by
    intro z; simp only [clampC, hpd.lev, hpd.Cfloor, hpd.Chi]
  have hE : LawReg F (fun _ z J ↦
      pd.psi0 * dHold pd (clampC F pd z) * Cdot F pd.psi0 pd.levFloor z J) B.Tera R γ c r₀
      RJ (|B.psiHi| * (Bh * Lcd + Bcd * (Lh * Lcl))) (|B.psiHi| * Bh * Bcd) := by
    refine lawW_reg_aux_pack F _ B.Tera R γ c r₀ RJ _ _ (by positivity) (fun _ _ _ _ ↦ rfl) ?_ ?_
    · intro z hz J hJ _
      obtain ⟨hCd, hmem⟩ := hB1 z hz J hJ
      have hd :=
        (hH pd.psi0 hψI (clampC F pd z) (by rw [hcl]; exact hmem) (clampC F pd z)
            (by rw [hcl]; exact hmem)).1
      rw [abs_mul, abs_mul, hpd.lev]
      unfold dHold at hd ⊢
      exact mul_le_mul (mul_le_mul hψ hd (abs_nonneg _) hΨ0) hCd (abs_nonneg _) (by positivity)
    · intro z hz z' hz' J hJ J' hJ' _
      obtain ⟨hCd, hmem⟩ := hB1 z hz J hJ
      obtain ⟨hCd', hmem'⟩ := hB1 z' hz' J' hJ'
      obtain ⟨hLcd', hLcl'⟩ := hL1 z hz z' hz' J hJ J' hJ'
      have hd := hH pd.psi0 hψI (clampC F pd z) (by rw [hcl]; exact hmem) (clampC F pd z')
          (by rw [hcl]; exact hmem')
      unfold dHold
      rw [hpd.lev]
      set a := deriv (fun C' ↦ holdControl pd.psi0 C') (clampC F pd z)
      set a' := deriv (fun C' ↦ holdControl pd.psi0 C') (clampC F pd z')
      set b := Cdot F pd.psi0 B.levFloor z J
      set b' := Cdot F pd.psi0 B.levFloor z' J'
      have hsplit : pd.psi0 * a * b - pd.psi0 * a' * b' =
          pd.psi0 * (a * (b - b') + (a - a') * b') := by ring
      rw [hsplit, abs_mul]
      have h1 : |a * (b - b') + (a - a') * b'| ≤ Bh * (Lcd * (‖z - z'‖ + ‖J - J'‖)) +
          Lh * (Lcl * (‖z - z'‖ + ‖J - J'‖)) * Bcd := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        refine add_le_add (mul_le_mul hd.1 hLcd' (abs_nonneg _) hBh)
            (mul_le_mul ?_ hCd' (abs_nonneg _) (by positivity))
        refine hd.2.trans (mul_le_mul_of_nonneg_left ?_ hLh)
        rw [hcl, hcl]; exact hLcl'
      calc |pd.psi0| * |a * (b - b') + (a - a') * b'|
          ≤ |B.psiHi| * (Bh * (Lcd * (‖z - z'‖ + ‖J - J'‖)) +
            Lh * (Lcl * (‖z - z'‖ + ‖J - J'‖)) * Bcd) :=
            mul_le_mul hψ h1 (abs_nonneg _) hΨ0
        _ = |B.psiHi| * (Bh * Lcd + Bcd * (Lh * Lcl)) * (‖z - z'‖ + ‖J - J'‖) := by ring
  refine ⟨?_, fun t ht z hz J hJ ↦ ?_, fun t ht z hz z' hz' J hJ J' hJ' ↦ ?_⟩
  · exact hW.cont.add hE.cont
  · have h1 := hW.bound t ht z hz J hJ; have h2 := hE.bound t ht z hz J hJ
    unfold lawH
    calc _ ≤ |lawW F t z J| + |pd.psi0 * dHold pd (clampC F pd z) * Cdot F pd.psi0 pd.levFloor z
          J| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  · have h1 := hW.lip t ht z hz z' hz' J hJ J' hJ'; have h2 := hE.lip t ht z hz z' hz' J hJ J' hJ'
    unfold lawH
    rw [show ∀ a b a' b' : ℝ, (a + b) - (a' + b') =
        (a - a') + (b - b') from fun _ _ _ _ ↦ by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- When the level is above its floor and the coefficient between floor and ceiling, the clamped
coefficient is the coefficient `Cof`. -/
theorem clampC_eq (pd : PhaseData) (z : E F) (hlev : pd.levFloor ≤ level F z)
    (hC : pd.Cfloor ≤ Cof F pd.psi0 z)
    (hC' : Cof F pd.psi0 z ≤ pd.Chi) : clampC F pd z = Cof F pd.psi0 z := by
  unfold clampC
  rw [max_eq_left hlev]
  unfold Cof at hC hC' ⊢
  rw [max_eq_left hC, min_eq_left hC']

/-- The linear part of the jet of `g` is its gradient at the origin. -/
theorem historyOf_reads_aux_linVec_jet {M : ℕ} (hM : 1 ≤ M) (g : R2 → ℝ) :
    Analysis.Poly.linVec (Analysis.jet M g) = (pd 0 g 0) • e 0 + (pd 1 g 0) • e 1 := by
  ext i
  fin_cases i <;>
    simp [Analysis.Poly.linVec, Analysis.Poly.coeff, Analysis.jet, Analysis.mixedPartial,
      iteratedPartialDeriv_word,
      PDE.partialDeriv, pd, e, hM]

/-- The linear part of layer `i` of the recorded history is the wave vector of layer `i + 1` of the
run, frozen before its start. -/
theorem historyOf_reads_aux_layer {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext horizon s : ℝ)
    (i : Fin (k + 1)) :
    Analysis.Poly.linVec ((historyOf T T' k βnext horizon s).2.2 i).1 =
      T'.xiN (i.val + 1) (max s (T.tIn (i.val + 1))) := by
  have hM : 1 ≤ (Pnorm T k βnext (i.val + 1)).M := reg_solOp_size_aux_M _
  change Analysis.Poly.linVec (Analysis.jet (Pnorm T k βnext (i.val + 1)).M
      (T'.X (i.val + 1) (max s (T.tIn (i.val + 1))))) = _
  rw [historyOf_reads_aux_linVec_jet hM]
  simp [Tower.TowerData.xiN]

/-- Once the child and parent have started, the history reads the run: its child and parent wave
vectors are those of `T'`, its level is `ξ_{k+1}^⊥ · ξ_k`, and its `Cof` is the child coefficient of
`T'`. -/
theorem historyOf_reads {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext horizon s : ℝ)
    (hs : T.tIn (k + 1) ≤ s) (hs' : T.tIn k ≤ s) :
    childXi (frameOf T k βnext horizon) (historyOf T T' k βnext horizon s) = T'.xiN (k + 1) s ∧
    parentXi (frameOf T k βnext horizon) (historyOf T T' k βnext horizon s) = T'.xiN k s ∧
    level (frameOf T k βnext horizon) (historyOf T T' k βnext horizon s) =
      inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s) ∧
    Cof (frameOf T k βnext horizon) (T'.psi0 (k + 1)) (historyOf T T' k βnext horizon s) =
      T'.childC k s := by
  have h1 : childXi (frameOf T k βnext horizon) (historyOf T T' k βnext horizon s) =
      T'.xiN (k + 1) s := by
    change Analysis.Poly.linVec ((historyOf T T' k βnext horizon s).2.2 (Fin.last k)).1 = _
    rw [historyOf_reads_aux_layer, Fin.val_last, max_eq_left hs]
  have h2 : parentXi (frameOf T k βnext horizon) (historyOf T T' k βnext horizon s) =
      T'.xiN k s := by
    by_cases hk : k = 0
    · subst hk
      change frameE2 (T'.ψ s) = _
      simp [Tower.TowerData.xiN]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hdif : parentXi (frameOf T k βnext horizon) (historyOf T T' k βnext horizon s) =
          Analysis.Poly.linVec ((historyOf T T' k βnext horizon s).2.2 ⟨k - 1,
            by change k - 1 < k + 1; omega⟩).1 := by
        unfold parentXi
        rw [dite_eq_right (show ¬ (frameOf T k βnext horizon).k = 0 from hk)]
        rfl
      have hl : Analysis.Poly.linVec ((historyOf T T' k βnext horizon s).2.2
          ⟨k - 1, by change k - 1 < k + 1; omega⟩).1 =
          T'.xiN (k - 1 + 1) (max s (T.tIn (k - 1 + 1))) :=
        historyOf_reads_aux_layer T T' k βnext horizon s ⟨k - 1, by omega⟩
      rw [hdif, hl]
      simp only [Nat.sub_add_cancel hk1, max_eq_left hs']
  refine ⟨h1, h2, by rw [level, h1, h2], ?_⟩
  rw [Cof, level, h1, h2]
  unfold Tower.TowerData.childC
  by_cases hη : T'.xiN k s = 0
  · simp [hη]
  · have hc : (‖T'.xiN k s‖)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hη)
    rw [inner_smul_right, inner_smul_right, mul_div_assoc, mul_div_assoc, mul_div_mul_left _ _ hc]

/-- The over-tilt of child `k` first reaches `1` at slow time `sv > 0`: it is below `1` before `sv`
and equal to `1` at `sv`. -/
@[expose]
def Crossed {κ : ℝ} {Pr : Profiles} (T'' : Tower.TowerData κ Pr) (k : ℕ) (sv : ℝ) : Prop :=
  0 < sv ∧
    (∀ s ∈ Ico 0 sv, overTilt (T''.psi0 (k + 1)) (flatControl s)
      (T''.childC k (T''.ofSlow k s)) < 1) ∧
    overTilt (T''.psi0 (k + 1)) (flatControl sv) (T''.childC k (T''.ofSlow k sv)) = 1

/-- In a partial run the wave vector of each layer `m ≤ k + 1` is continuous from its start to `t₁`.
-/
theorem childC_continuousOn_aux_xiN {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr)
    (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁)
    (m : ℕ) (hm1 : 1 ≤ m)
    (hm : m ≤ k + 1) : ContinuousOn (T'.xiN m) (Icc (T'.tIn m) t₁) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hkin⟩ := hrun
  obtain ⟨R, hR, -⟩ := hkin m hm1 hm
  have hM : 1 ≤ (T'.P m).M := reg_solOp_size_aux_M _
  have hXt : ContinuousOn R.Xt (Icc (T'.tIn m) t₁) :=
    fun t ht ↦ (R.phase.solves t ht).continuousWithinAt
  have heq : ∀ t ∈ Icc (T'.tIn m) t₁, T'.xiN m t = Analysis.Poly.linVec (R.Xt t) := by
    intro t ht
    have hX : T'.X m t = Analysis.Poly.eval (R.Xt t) := by
      funext x; exact (hR.X_eq t ht x).symm
    have hm0 : m ≠ 0 := by omega
    conv_rhs => rw [← Analysis.D3_1_jet_eval (T'.P m).M (R.Xt t)]
    rw [historyOf_reads_aux_linVec_jet hM]
    simp [Tower.TowerData.xiN, hm0, hX]
  exact ((Evolution.reg_uFrPres_pkg_aux_linVec_cont _).comp_continuousOn hXt).congr heq

/-- In a partial run the child coefficient is continuous on `[T.t k, t]` as long as the level of
child and parent does not vanish there. -/
theorem childC_continuousOn {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁)
    (hmono : T.t (k - 1) ≤ T.t k)
    (t : ℝ) (ht : t ∈ Icc (T.t k) t₁)
    (hlev : ∀ t' ∈ Icc (T.t k) t, inner ℝ (perp (T'.xiN (k + 1) t')) (T'.xiN k t') ≠ 0) :
    ContinuousOn (T'.childC k) (Icc (T.t k) t) := by
  have hA := hrun.1
  have ht1 : T'.tIn (k + 1) = T.t k := by
    change T'.t (k + 1 - 1) = T.t k; rw [Nat.add_sub_cancel]; exact (hA.times k le_rfl).1
  have ht0 : T'.tIn k ≤ T.t k := by
    change T'.t (k - 1) ≤ T.t k; rw [(hA.times (k - 1) (Nat.sub_le k 1)).1]; exact hmono
  have hsub1 : Icc (T.t k) t ⊆ Icc (T'.tIn (k + 1)) t₁ := by
    rw [ht1]; exact Icc_subset_Icc_right ht.2
  have hsub0 : Icc (T.t k) t ⊆ Icc (T'.tIn k) t₁ := Icc_subset_Icc ht0 ht.2
  have h1 : ContinuousOn (T'.xiN (k + 1)) (Icc (T.t k) t) :=
    (childC_continuousOn_aux_xiN T T' k βnext c t₁ hrun (k + 1) (by omega) le_rfl).mono hsub1
  have h0 : ContinuousOn (T'.xiN k) (Icc (T.t k) t) :=
    (childC_continuousOn_aux_xiN T T' k βnext c t₁ hrun k hk (by omega)).mono hsub0
  have hne : ∀ t' ∈ Icc (T.t k) t, T'.xiN k t' ≠ 0 :=
    fun t' ht' h ↦ hlev t' ht' (by rw [h, inner_zero_right])
  have hn : ContinuousOn (fun t' ↦ (‖T'.xiN k t'‖)⁻¹ • T'.xiN k t') (Icc (T.t k) t) :=
    ((h0.norm.inv₀ fun t' ht' ↦ (norm_ne_zero_iff.mpr (hne t' ht')))).smul h0
  have hden : ∀ t' ∈ Icc (T.t k) t,
      inner ℝ (perp (T'.xiN (k + 1) t')) ((‖T'.xiN k t'‖)⁻¹ • T'.xiN k t') ≠ 0 := by
    intro t' ht'
    rw [inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hne t' ht'))) (hlev t' ht')
  unfold Tower.TowerData.childC
  exact ((continuousOn_const.mul (h1.inner hn)).div
    ((Tower.frame2D_facts_aux_perp_continuous.comp_continuousOn h1).inner hn) hden)

end Tower
end Evolution
end BoussinesqBlowup
