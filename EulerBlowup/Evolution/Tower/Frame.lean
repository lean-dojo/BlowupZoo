/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import PDE.FDeriv.PartialDeriv.Support.Iterated

import EulerBlowup.Geometry.Objects
import EulerBlowup.Geometry.Merid
import EulerBlowup.Layer.Phase
public import EulerBlowup.TowerData.Base
import BoussinesqBlowup.Evolution.Tower
public import BoussinesqBlowup.Evolution.TowerTimeSmooth
import EulerBlowup.Layer.Amplitude
public import BoussinesqBlowup.Layer.Regularity.RawCongr
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Set.Finite.List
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The frame and the state of the ring tower

The data of the ring tower: backgrounds with a moving centre (`BgR`), the frame of a stage, the
read-outs of the state (phases, nodes, Jacobians, conjugation factors) and the velocity of the
stirrer. We also prove that the axisymmetric velocity operator keeps the smooth families of the
recipe smooth (`smoothFam_Kop`, `smoothFamN_Kop`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution PDE

/-- A ring background: a planar background together with a moving node `xc` and its velocity
`xcdot`. -/
structure BgR (g : RingGeom) extends Layer.Background where
  /-- The node path, the point of the half-plane the layer sits at. -/
  xc : ℝ → R2
  /-- The node velocity. -/
  xcdot : ℝ → R2

namespace BgR
variable {g : RingGeom} (B : BgR g)

/-- The distance to the axis of the node. -/
@[expose] def rc (t : ℝ) : ℝ := g.rad (B.xc t)

/-- The drift rate `μ = ẋ_r / r_c` of the node's distance to the axis. -/
@[expose] def mu (t : ℝ) : ℝ := (B.xcdot t) 1 / B.rc t

end BgR

/-- Regular ring data on `[tIn, τ]`: regular planar data, nodes allowed, continuous and bounded node
velocity, smooth background, `r₀ ≤ R₀`, an identity-based cocycle `Rhat`, and continuous bounded
jets of order `M + 1`. -/
structure RegDataR (Pr : Profiles) (p : LayerParams) (κc : ℝ) {g : RingGeom} (B : BgR g)
    (D : Evolution.KinData p.M)
    (τ R γ c r₀ : ℝ) : Prop where
  /-- The planar data are regular in the sense of `Evolution.RegData`. -/
  planar : Evolution.RegData Pr p κc B.toBackground D τ R γ c r₀
  /-- The node stays in the allowed region. -/
  node_ok : ∀ t ∈ Icc B.tIn τ, g.NodeOK (B.xc t)
  /-- The node path is continuous. -/
  xc_cont : ContinuousOn B.xc (Icc B.tIn τ)
  /-- The node velocity is continuous. -/
  xcdot_cont : ContinuousOn B.xcdot (Icc B.tIn τ)
  /-- The node velocity is bounded by `R`. -/
  xcdot_bd : ∀ t ∈ Icc B.tIn τ, ‖B.xcdot t‖ ≤ R
  /-- The background swirl and vorticity are smooth, and the velocity is smooth on the core disc. -/
  smooth_bg : ∀ t ∈ Icc B.tIn τ, ContDiff ℝ ∞ (B.Th t) ∧ ContDiff ℝ ∞ (B.Om t) ∧
    ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ B.U t x i) (Metric.ball (0 : R2) g.R₀)
  /-- The radius `r₀` is at most the core radius `R₀`. -/
  r₀_le : r₀ ≤ g.R₀
  /-- `Rhat s s` is the identity. -/
  Rhat_id : ∀ s ∈ Icc B.tIn τ, D.Rhat s s = ContinuousLinearMap.id ℝ R2
  /-- `Rhat` is a cocycle. -/
  Rhat_cocycle : ∀ t ∈ Icc B.tIn τ, ∀ s ∈ Icc B.tIn τ, ∀ σ ∈ Icc B.tIn τ, D.Rhat t σ =
    (D.Rhat t s).comp (D.Rhat s σ)
  /-- The top-order swirl jets are continuous in time. -/
  jTh_hi_cont : ∀ a b : ℕ, a + b = p.M + 1 →
    ContinuousOn (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ)
  /-- The top-order swirl jets are bounded by `R`. -/
  jTh_hi_bd : ∀ t ∈ Icc B.tIn τ, ∀ a b : ℕ, a + b = p.M + 1 → |B.toBackground.jTh a b t| ≤ R

/-- Two ring data are `δ`-close up to `τ`: close planar data, nodes and node velocities within `δ`,
and top-order jets within `δ`. -/
structure DataCloseR {M : ℕ} {g : RingGeom} (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData M)
    (τ δ : ℝ) : Prop where
  /-- The planar data are `δ`-close. -/
  planar : Evolution.DataClose B₁.toBackground B₂.toBackground D₁ D₂ τ δ
  /-- The nodes are within `δ`. -/
  xc : ∀ t ∈ Icc B₁.tIn τ, ‖B₁.xc t - B₂.xc t‖ ≤ δ
  /-- The node velocities are within `δ`. -/
  xcdot : ∀ t ∈ Icc B₁.tIn τ, ‖B₁.xcdot t - B₂.xcdot t‖ ≤ δ
  /-- The top-order swirl jets are within `δ`. -/
  jTh_hi : ∀ s ∈ Icc B₁.tIn τ, ∀ a b : ℕ, a + b = M + 1 →
    |B₁.toBackground.jTh a b s - B₂.toBackground.jTh a b s| ≤ δ

/-- Two ring data agree up to `t`: backgrounds, kinematic data, nodes and node velocities. -/
@[expose] def DataAgreeR {M : ℕ} {g : RingGeom} (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData M)
    (t : ℝ) : Prop :=
  Evolution.BgAgree B₁.toBackground B₂.toBackground t ∧ Evolution.KinAgree B₁.tIn D₁ D₂ t ∧
    (∀ s ∈ Icc B₁.tIn t, B₁.xc s = B₂.xc s ∧ B₁.xcdot s = B₂.xcdot s)

/-- The kinematic modulus between `s` and `t`: the change of the phase jet plus the deviations of
the two propagators from the identity. -/
@[expose] def kinTmod {M : ℕ} (D : Evolution.KinData M) (s t : ℝ) : ℝ :=
  ‖D.Xt t - D.Xt s‖ + ‖D.Phi s t - ContinuousLinearMap.id ℝ R2‖ + ‖D.Rhat t s -
    ContinuousLinearMap.id ℝ R2‖

/-- The recipe operations that the ring tower field is built from: layer swirl and vorticity,
dressing coefficients, with causality, regularity, size, Lipschitz and time-Lipschitz bounds. -/
structure RingRecipeOps (g : RingGeom) (Pr : Profiles) (κc : ℝ) where
  /-- The layer swirl on given background and data. -/
  Gam : (p : LayerParams) → BgR g → Evolution.KinData p.M → ℝ → ℝ → R2 → ℝ
  /-- The layer vorticity. -/
  om : (p : LayerParams) → BgR g → Evolution.KinData p.M → ℝ → ℝ → R2 → ℝ
  /-- The dressing coefficient `a`. -/
  ad : (p : LayerParams) → BgR g → Evolution.KinData p.M → ℝ → ℝ
  /-- The dressing coefficient `b`. -/
  bd : (p : LayerParams) → BgR g → Evolution.KinData p.M → ℝ → ℝ
  /-- The outputs at time `t` only depend on the data up to `t`. -/
  causal : ∀ (p : LayerParams) (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (Nprev t : ℝ),
    B₁.tIn =
    B₂.tIn → B₁.tIn ≤ t →
    DataAgreeR B₁ B₂ D₁ D₂ t →
      Gam p B₁ D₁ Nprev t = Gam p B₂ D₂ Nprev t ∧ om p B₁ D₁ Nprev t = om p B₂ D₂ Nprev t ∧
        ad p B₁ D₁ t = ad p B₂ D₂ t ∧ bd p B₁ D₁ t = bd p B₂ D₂ t
  /-- On regular data the layer is a smooth family, with the swirl supported in the disc of radius
  `γ ℓ` and the vorticity there or in the corrector disc. -/
  pkg : ∀ (p : LayerParams) (B : BgR g) (D : Evolution.KinData p.M) (Nprev τ R γ c r₀ : ℝ),
    RegDataR Pr p κc B D τ R γ c r₀ →
      Evolution.SmoothFam (Icc B.tIn τ) univ (Gam p B D Nprev) ∧
      Evolution.SmoothFam (Icc B.tIn τ) univ (om p B D Nprev) ∧
        ∀ t ∈ Icc B.tIn τ, tsupport (Gam p B D Nprev t) ⊆ Metric.closedBall (0 : R2) (γ * p.ell) ∧
          tsupport (om p B D Nprev t) ⊆ Metric.closedBall (0 : R2) (γ * p.ell) ∪
            Metric.closedBall (0 : R2) (g.R₀ / 2)
  /-- On regular data the outputs are bounded in `C^n`. -/
  size : ∀ (p : LayerParams) (Nprev T R γ c r₀ : ℝ) (n : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
    RegDataR Pr p κc B D τ R γ c r₀ →
      ContinuousOn (ad p B D) (Icc B.tIn τ) ∧ ContinuousOn (bd p B D) (Icc B.tIn τ) ∧
      ∀ t ∈ Icc B.tIn τ, Analysis.cnorm n (Gam p B D Nprev t) ≤ ENNReal.ofReal C ∧
        Analysis.cnorm n (om p B D Nprev t) ≤ ENNReal.ofReal C ∧ |ad p B D t| ≤ C ∧ |bd p B D t| ≤ C
  /-- On `δ`-close regular data the outputs differ by at most `Lc δ`. -/
  lip : ∀ (p : LayerParams) (Nprev T R γ c r₀ : ℝ) (n : ℕ), ∃ Lc : ℝ, 0 ≤ Lc ∧
    ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T → B₁.tIn = B₂.tIn →
      B₁.Aflat = B₂.Aflat → RegDataR Pr p κc B₁ D₁ τ R γ c r₀ → RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ → ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ Gam p B₁ D₁ Nprev t x - Gam p B₂ D₂ Nprev t x) ≤
          ENNReal.ofReal (Lc * δ) ∧
        Analysis.cnorm n (fun x ↦ om p B₁ D₁ Nprev t x - om p B₂ D₂ Nprev t x) ≤
          ENNReal.ofReal (Lc * δ) ∧
        |ad p B₁ D₁ t - ad p B₂ D₂ t| ≤ Lc * δ ∧ |bd p B₁ D₁ t - bd p B₂ D₂ t| ≤ Lc * δ
  /-- With the same kinematic data, backgrounds that agree up to `s` and are `δ`-close give layers
  within `Lv (t - s) δ`. -/
  vlip : ∀ (p : LayerParams) (Nprev T R γ c r₀ : ℝ) (n : ℕ), ∃ Lv : ℝ, 0 ≤ Lv ∧
    ∀ (B₁ B₂ : BgR g) (D : Evolution.KinData p.M) (τ s : ℝ), τ - B₁.tIn ≤ T →
            B₁.tIn = B₂.tIn → B₁.tIn ≤ s →
      B₁.Aflat = B₂.Aflat → RegDataR Pr p κc B₁ D τ R γ c r₀ → RegDataR Pr p κc B₂ D τ R γ c r₀ →
      DataAgreeR B₁ B₂ D D s → ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D D τ δ → ∀ t ∈ Icc s τ,
        Analysis.cnorm n (fun x ↦ Gam p B₁ D Nprev t x - Gam p B₂ D Nprev t x) ≤
            ENNReal.ofReal (Lv * (t - s) * δ) ∧
        Analysis.cnorm n (fun x ↦ om p B₁ D Nprev t x - om p B₂ D Nprev t x) ≤
            ENNReal.ofReal (Lv * (t - s) * δ)
  /-- The layer moves in time by at most `Ct (|t - s| + kinTmod)`. -/
  tlip : ∀ (p : LayerParams) (Nprev T R γ c r₀ : ℝ) (n : ℕ), ∃ Ct : ℝ, 0 ≤ Ct ∧
    ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
            RegDataR Pr p κc B D τ R γ c r₀ →
      ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n (fun x ↦ Gam p B D Nprev t x - Gam p B D Nprev s x) ≤
            ENNReal.ofReal (Ct * (|t - s| + kinTmod D s t)) ∧
        Analysis.cnorm n (fun x ↦ om p B D Nprev t x - om p B D Nprev s x) ≤
            ENNReal.ofReal (Ct * (|t - s| + kinTmod D s t))

/-- The frame of a stage of the ring tower: the number of layers, their parameters, the base and
ring base parameters, entry times, frame angles and the horizon. -/
structure Frame (g : RingGeom) where
  /-- The index of the parent layer: the stage has layers `0, ..., k + 1`. -/
  k : ℕ
  /-- The parameters of each layer. -/
  P : ℕ → LayerParams
  /-- The planar base parameters. -/
  base : Tower.BaseParams
  /-- The ring base parameters. -/
  rbase : Tower.RingBaseParams g
  /-- The entry time of each layer. -/
  tIn : ℕ → ℝ
  /-- The frame angle of each layer. -/
  frame : ℕ → ℝ
  /-- The time horizon of the stage. -/
  horizon : ℝ

/-- The state space of the ring tower system: ψ, the base vorticity amplitude, the base phase
offset, the centre, the nodes, and for each layer its phase jet, Jacobian and amplitude
propagator. -/
abbrev E {g : RingGeom} (F : Frame g) : Type :=
  ℝ × ℝ × ℝ × R2 × (Fin (F.k + 2) → R2) ×
    ((i : Fin (F.k + 1)) → Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))

variable {g : RingGeom} (F : Frame g)

/-- The stirrer angle ψ of the state at time `s`. -/
@[expose] def ψOf (Z : ℝ → E F) (s : ℝ) : ℝ := (Z s).1

/-- The base vorticity amplitude of the state. -/
@[expose] def Om0Of (Z : ℝ → E F) (s : ℝ) : ℝ := (Z s).2.1

/-- The base phase offset of the state. -/
@[expose] def cOf (Z : ℝ → E F) (s : ℝ) : ℝ := (Z s).2.2.1

/-- The centre of the state. -/
@[expose] def xcOf (Z : ℝ → E F) (s : ℝ) : R2 := (Z s).2.2.2.1

/-- Node `j` of the state. -/
@[expose] def nodeOf (Z : ℝ → E F) (j : Fin (F.k + 2)) (s : ℝ) : R2 := (Z s).2.2.2.2.1 j

/-- The phase jet of layer `i + 1` in the state. -/
@[expose] def XtOf (Z : ℝ → E F) (i : Fin (F.k + 1)) (s : ℝ) : Analysis.Poly (F.P (i.val + 1)).M :=
  ((Z s).2.2.2.2.2 i).1

/-- The Jacobian of layer `i + 1` in the state. -/
@[expose] def YOf (Z : ℝ → E F) (i : Fin (F.k + 1)) (s : ℝ) : R2 →L[ℝ] R2 := ((Z s).2.2.2.2.2 i).2.1

/-- The amplitude propagator of layer `i + 1` in the state. -/
@[expose]
def YROf (Z : ℝ → E F) (i : Fin (F.k + 1)) (s : ℝ) : R2 →L[ℝ] R2 := ((Z s).2.2.2.2.2 i).2.2

/-- Node `n` of the state, with node 0 for indices out of range. -/
@[expose] def nodeN (Z : ℝ → E F) (n : ℕ) (s : ℝ) : R2 :=
  if h : n < F.k + 2 then nodeOf F Z ⟨n, h⟩ s else nodeOf F Z ⟨0, by omega⟩ s

/-- The centre of a path of states is continuous on every set where the path is. -/
theorem continuousOn_xcOf {Z : ℝ → E F} {I : Set ℝ} (hZ : ContinuousOn Z I) :
    ContinuousOn (xcOf F Z) I :=
  (continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd))).comp_continuousOn hZ

/-- Every node of a path of states is continuous on every set where the path is. -/
theorem continuousOn_nodeN {Z : ℝ → E F} {I : Set ℝ} (hZ : ContinuousOn Z I) (n : ℕ) :
    ContinuousOn (nodeN F Z n) I := by
  unfold nodeN nodeOf
  split <;>
  exact ((continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp continuous_snd))))).comp_continuousOn hZ

/-- The conjugation factor of layer `n`: the ratio of its node's distance to the axis now and at
birth. -/
@[expose] def conjFactor (Z : ℝ → E F) (n : ℕ) (t : ℝ) : ℝ :=
  g.rad (nodeN F Z n t) / g.rad (nodeN F Z n (F.tIn n))

/-- The diagonal map `diag(1, c)` with `c` the conjugation factor. -/
@[expose] def conjDiag (Z : ℝ → E F) (n : ℕ) (u : ℝ) : R2 →L[ℝ] R2 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) + (EuclideanSpace.proj (1 : Fin 2)).smulRight
    (conjFactor F Z n u • e 1)

/-- The inverse diagonal map `diag(1, 1/c)`. -/
@[expose] def conjDiagInv (Z : ℝ → E F) (n : ℕ) (u : ℝ) : R2 →L[ℝ] R2 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) + (EuclideanSpace.proj (1 : Fin 2)).smulRight
    ((conjFactor F Z n u)⁻¹ • e 1)

/-- The kinematic data of layer `i + 1` read from a state path: its phase jet, the two-time flow of
its Jacobian, and its amplitude propagator conjugated by the conjugation factor. -/
@[expose] def kinOf (Z : ℝ → E F) (i : Fin (F.k + 1)) : Evolution.KinData (F.P (i.val + 1)).M :=
  ⟨XtOf F Z i, fun s t ↦ (YOf F Z i s).comp (Ring.inverse (YOf F Z i t)),
    fun t s ↦ (conjDiag F Z (i.val + 1) t).comp
      (((YROf F Z i t).comp (Ring.inverse (YROf F Z i s))).comp (conjDiagInv F Z (i.val + 1) s))⟩

variable (Kop : (R2 → ℝ) → R2 → R2)

/-- The ring stirrer velocity at rate `υ` around a centre at distance `rc` from the axis: the stream
velocity of `-(υ rc η(|y|) |y|² / 2)`. -/
@[expose] def vSt (υ rc : ℝ) (x : R2) : R2 :=
  -((rc + x 1)⁻¹ • perpGrad (fun y ↦ -(υ * rc * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) x)

/-- The vorticity of the stirrer. -/
@[expose] def omSt (υ rc : ℝ) (x : R2) : ℝ := curl2 (vSt F υ rc) x

/-- The gradient of the unit-rate stirrer velocity. -/
@[expose] def vStGrad (rc : ℝ) (x : R2) : R2 →L[ℝ] R2 := fderiv ℝ (vSt F 1 rc) x

/-- The stirrer velocity of a state path, centred at its centre. -/
@[expose] def vStAt (Z : ℝ → E F) (υ : ℝ → ℝ) (s : ℝ) (y : R2) : R2 :=
  vSt F (υ s) (g.rad (xcOf F Z s)) (y - xcOf F Z s)

/-- The stirrer vorticity of a state path. -/
@[expose] def omStAt (Z : ℝ → E F) (υ : ℝ → ℝ) (s : ℝ) (y : R2) : ℝ :=
  omSt F (υ s) (g.rad (xcOf F Z s)) (y - xcOf F Z s)

/-- Admissible centre weights: values in `[0, 1]`, smooth, with bounded derivatives of every
order. -/
structure CentreWeightOK (cw : ℕ → ℝ → ℝ) : Prop where
  /-- Each weight lies in `[0, 1]`. -/
  mem : ∀ (i : ℕ) (t : ℝ), 0 ≤ cw i t ∧ cw i t ≤ 1
  /-- Each weight is smooth. -/
  smooth : ∀ i : ℕ, ContDiff ℝ ∞ (cw i)
  /-- Each derivative of each weight is bounded. -/
  rows : ∀ i j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |iteratedDeriv j (cw i) t| ≤ C

/-- The stirrer velocity vanishes at the centre. -/
theorem vStAt_centre (Z : ℝ → E F) (υ : ℝ → ℝ) (s : ℝ) : vStAt F Z υ s (xcOf F Z s) = 0 := by
  unfold vStAt vSt
  rw [sub_self]
  have hpg : perpGrad (fun y : R2 ↦
      -(υ s * g.rad (xcOf F Z s) * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) 0 = 0 := by
    have hR := g.R₀_pos
    have hev :
        (fun y : R2 ↦ -(υ s * g.rad (xcOf F Z s) * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) =ᶠ[𝓝 (0 : R2)]
        fun y ↦ -(υ s * g.rad (xcOf F Z s) * ‖y‖ ^ 2 / 2) := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) (show 0 < g.R₀ / 2 by positivity)] with y hy
      rw [F.rbase.η_one ‖y‖ (le_of_lt (mem_ball_zero_iff.mp hy))]; ring
    have h1 : HasFDerivAt (fun y : R2 ↦ ‖y‖ ^ 2) (0 : R2 →L[ℝ] ℝ) 0 := by
      have := (hasStrictFDerivAt_norm_sq (0 : R2)).hasFDerivAt
      simpa using this
    have h2 : HasFDerivAt (fun y : R2 ↦ -(υ s * g.rad (xcOf F Z s) * ‖y‖ ^ 2 / 2))
        (0 : R2 →L[ℝ] ℝ) 0 := by
      have h3 := h1.const_mul (-(υ s * g.rad (xcOf F Z s) / 2))
      rw [smul_zero] at h3
      have hfun : (fun y : R2 ↦ -(υ s * g.rad (xcOf F Z s) * ‖y‖ ^ 2 / 2)) =
          fun y : R2 ↦ -(υ s * g.rad (xcOf F Z s) / 2) * ‖y‖ ^ 2 := by grind
      rw [hfun]; exact h3
    have hfd : fderiv ℝ (fun y : R2 ↦
        -(υ s * g.rad (xcOf F Z s) * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) 0 = 0 := by
      rw [hev.fderiv_eq, h2.fderiv]
    unfold perpGrad pd
    rw [hfd]
    simp
  rw [hpg, smul_zero, neg_zero]

/-- The wave vector of layer `i + 1`, the linear part of its phase jet. -/
@[expose]
def xiOf (Z : ℝ → E F) (i : Fin (F.k + 1)) (t : ℝ) : R2 := Analysis.Poly.linVec (XtOf F Z i t)

/-- The core disc around an allowed node lies in the disc of radius `3 R₀ / 2`, which is inside the
ring radius. -/
theorem cnorm_Kop_le_aux_disc (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc) :
    Metric.closedBall xc g.R₀ ⊆ Metric.closedBall (0 : R2) (3 * g.R₀ / 2) ∧
    3 * g.R₀ / 2 < g.r₀ := by
  have h1 : ‖xc‖ ≤ g.R₀ / 2 := hxc
  refine ⟨fun x hx ↦ ?_, by linarith [g.R₀_le, g.r₀_pos]⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  calc ‖x‖ = ‖(x - xc) + xc‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - xc‖ + ‖xc‖ := norm_add_le _ _
    _ ≤ g.R₀ + g.R₀ / 2 := add_le_add hx h1
    _ = 3 * g.R₀ / 2 := by ring

/-- `C^j` bound for the velocity law on sources supported in the core disc around a node, away from
the axis. -/
theorem cnorm_Kop_le (hK : Ring3D.KaxiFacts g.r₀ Kop) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (xc : R2), g.NodeOK xc →
    ∀ (f : R2 → ℝ) (b : ℝ), 0 ≤ b → ContDiff ℝ ∞ f →
      tsupport f ⊆ Metric.closedBall xc g.R₀ ∩ {x | g.r₀ / 2 ≤ g.rad x} →
      Analysis.cnorm j f ≤ ENNReal.ofReal b →
      ∀ i : Fin 2, Analysis.cnormOn g.halfPlane j (fun x ↦ Kop f x i) ≤ ENNReal.ofReal (C * b) := by
  have hR : 3 * g.R₀ / 2 < g.r₀ := by linarith [g.R₀_le, g.r₀_pos]
  obtain ⟨C, hC⟩ := hK.cbound (3 * g.R₀ / 2) hR j
  refine ⟨(C : ℝ), C.coe_nonneg, ?_⟩
  intro xc hxc f b _ hf hsupp hfb i
  obtain ⟨hdisc, -⟩ := cnorm_Kop_le_aux_disc g xc hxc
  have hsub : tsupport f ⊆ Metric.closedBall (0 : R2) (3 * g.R₀ / 2) :=
    (hsupp.trans Set.inter_subset_left).trans hdisc
  have hcpt : HasCompactSupport f :=
    IsCompact.of_isClosed_subset (isCompact_closedBall xc g.R₀) (isClosed_tsupport f)
      (hsupp.trans Set.inter_subset_left)
  have hssi : IsSmoothSupportedIn (Metric.closedBall (0 : R2) (3 * g.R₀ / 2)) f := ⟨hf, hcpt, hsub⟩
  have h1 := hC f hssi i
  rw [cnorm_eq_cm24] at h1
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  gcongr

/-- The ring half-plane is open. -/
private theorem smoothFam_Kop_aux_open (g : RingGeom) : IsOpen g.halfPlane :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous

/-- Points at distance at least `r₀ / 2` from the axis lie in the half-plane. -/
theorem smoothFam_Kop_aux_half (g : RingGeom) : {x : R2 | g.r₀ / 2 ≤ g.rad x} ⊆ g.halfPlane := by
  intro x hx
  have h1 : g.r₀ / 2 ≤ g.r₀ + x 1 := hx
  change -g.r₀ < x 1
  linarith [g.r₀_pos]

/-- A smooth source supported in the core disc around a node and away from the axis is
admissible. -/
theorem smoothFam_Kop_aux_adm (g : RingGeom) (xc : R2) {u : R2 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hsupp : tsupport u ⊆ Metric.closedBall xc g.R₀ ∩ {x | g.r₀ / 2 ≤ g.rad x}) :
      Ring3D.AdmSrc g.r₀ u :=
  ⟨hu, IsCompact.of_isClosed_subset (isCompact_closedBall xc g.R₀) (isClosed_tsupport u)
      (hsupp.trans Set.inter_subset_left),
    (hsupp.trans Set.inter_subset_right).trans (smoothFam_Kop_aux_half g)⟩

/-- The velocity law is additive on admissible sources. -/
theorem smoothFam_Kop_aux_sub {g : RingGeom} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    {u v : R2 → ℝ} (hu : Ring3D.AdmSrc g.r₀ u) (hv : Ring3D.AdmSrc g.r₀ v) (i : Fin 2) :
    (fun x ↦ Kop (fun y ↦ u y - v y) x i) = fun x ↦ Kop u x i - Kop v x i := by
  have h1 := hK.linear u v 1 (-1) hu hv
  have h2 : (fun y ↦ u y - v y) = (1 : ℝ) • u + (-1 : ℝ) • v := by
    funext y; simp [sub_eq_add_neg]
  funext x
  rw [h2, h1]
  simp [sub_eq_add_neg]

/-- A jointly continuous family vanishing outside a compact set is uniformly continuous in the
parameter. -/
private theorem smoothFamN_Kop_aux_unifV {α : Type*} [TopologicalSpace α] {V : Type*}
    [NormedAddCommGroup V] {P : Set α}
    {F : α → R2 → V} {Kc : Set R2} (hKc : IsCompact Kc)
    (hcont : ContinuousOn (fun q : α × R2 ↦ F q.1 q.2) (P ×ˢ univ))
    (hzero : ∀ p ∈ P, ∀ x, x ∉ Kc → F p x = 0) {p₀ : α} (hp₀ : p₀ ∈ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[P] p₀, ∀ x, ‖F p x - F p₀ x‖ ≤ ε := by
  have key : ∀ y ∈ Kc, ∀ᶠ z : α × R2 in 𝓝 (p₀, y), z.1 ∈ P → ‖F z.1 z.2 - F p₀ z.2‖ ≤ ε := by
    intro y _
    have h1 : ContinuousWithinAt (fun q : α × R2 ↦ F q.1 q.2) (P ×ˢ univ) (p₀, y) :=
      hcont (p₀, y) ⟨hp₀, trivial⟩
    have h1' : ∀ᶠ z : α × R2 in 𝓝 (p₀, y), z ∈ P ×ˢ (univ : Set R2) →
        dist (F z.1 z.2) (F p₀ y) < ε / 2 :=
      eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp h1.tendsto (ε / 2) (by positivity))
    have h2 : ContinuousWithinAt (fun x : R2 ↦ F p₀ x) univ y := by
      have hc : ContinuousWithinAt (fun x : R2 ↦ ((p₀, x) : α × R2)) univ y :=
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
      exact h1.comp hc (fun x _ ↦ ⟨hp₀, trivial⟩)
    have h2' : ∀ᶠ x : R2 in 𝓝 y, dist (F p₀ x) (F p₀ y) < ε / 2 := by
      have := Metric.tendsto_nhds.mp h2.tendsto (ε / 2) (by positivity)
      rwa [nhdsWithin_univ] at this
    have h2'' : ∀ᶠ z : α × R2 in 𝓝 (p₀, y), dist (F p₀ z.2) (F p₀ y) < ε / 2 :=
      (continuous_snd.tendsto (p₀, y)).eventually h2'
    filter_upwards [h1', h2''] with z hz1 hz2 hzP
    have d1 := hz1 ⟨hzP, trivial⟩
    rw [dist_eq_norm] at d1 hz2
    have : ‖F z.1 z.2 - F p₀ z.2‖ ≤ ‖F z.1 z.2 - F p₀ y‖ + ‖F p₀ z.2 - F p₀ y‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (F z.1 z.2) (F p₀ y) (F p₀ z.2)
      rwa [norm_sub_rev (F p₀ y) (F p₀ z.2)] at this
    linarith
  have h := hKc.eventually_forall_of_forall_eventually (P := fun a b ↦ a ∈ P →
      ‖F a b - F p₀ b‖ ≤ ε) key
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [h] with p hp hpP x
  by_cases hx : x ∈ Kc
  · exact hp x hx hpP
  · rw [hzero p hpP x hx, hzero p₀ hp₀ x hx, sub_zero, norm_zero]; exact hε.le

/-- The scalar version of `smoothFamN_Kop_aux_unifV`. -/
private theorem smoothFam_Kop_aux_unif {α : Type*} [TopologicalSpace α] {P : Set α}
    {F : α → R2 → ℝ} {Kc : Set R2}
    (hKc : IsCompact Kc) (hcont : ContinuousOn (fun q : α × R2 ↦ F q.1 q.2) (P ×ˢ univ))
    (hzero : ∀ p ∈ P, ∀ x, x ∉ Kc → F p x = 0) {p₀ : α} (hp₀ : p₀ ∈ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[P] p₀, ∀ x, |F p x - F p₀ x| ≤ ε := by
  simpa only [Real.norm_eq_abs] using smoothFamN_Kop_aux_unifV hKc hcont hzero hp₀ hε

/-- The velocity law maps smooth families of sources supported in the core disc around a node to
smooth families on the half-plane. -/
theorem smoothFam_Kop (hK : Ring3D.KaxiFacts g.r₀ Kop) {α : Type*} [TopologicalSpace α] {P : Set α}
    {f : α → R2 → ℝ}
    (xc : R2) (hxc : g.NodeOK xc) (hf : Evolution.SmoothFam P univ f)
    (hsupp : ∀ p ∈ P, tsupport (f p) ⊆ Metric.closedBall xc g.R₀ ∩ {x | g.r₀ / 2 ≤ g.rad x})
    (i : Fin 2) :
    Evolution.SmoothFam P g.halfPlane (fun p x ↦ Kop (f p) x i) := by
  have hH : IsOpen g.halfPlane := smoothFam_Kop_aux_open g
  have hsm : ∀ p ∈ P, ContDiff ℝ ∞ (f p) := fun p hp ↦ contDiffOn_univ.1 (hf.smooth p hp)
  have hadm : ∀ p ∈ P, Ring3D.AdmSrc g.r₀ (f p) :=
    fun p hp ↦ smoothFam_Kop_aux_adm g xc (hsm p hp) (hsupp p hp)
  have hKs : ∀ p ∈ P, ContDiffOn ℝ ∞ (fun x ↦ Kop (f p) x i) g.halfPlane := fun p hp ↦
    ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hK.smooth (f p) (hadm p hp)))
  refine ⟨hKs, fun w ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := cnorm_Kop_le Kop hK w.length
  obtain ⟨T, hT⟩ : ∃ T : Finset (List (Fin 2)), ∀ w' : List (Fin 2), w'.length ≤
      w.length → w' ∈ T :=
    ⟨(List.finite_length_le (Fin 2) w.length).toFinset, fun w' hw' ↦ by simpa using hw'⟩
  intro q₀ hq₀
  obtain ⟨hp₀, hx₀⟩ := Set.mem_prod.mp hq₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hA : ∀ᶠ x in 𝓝[g.halfPlane] q₀.2,
      dist (iteratedPartialDeriv w (fun y ↦ Kop (f q₀.1) y i) x)
        (iteratedPartialDeriv w (fun y ↦ Kop (f q₀.1) y i) q₀.2) < ε / 2 := by
    have hc : ContinuousOn (iteratedPartialDeriv w (fun y ↦ Kop (f q₀.1) y i)) g.halfPlane :=
      (Evolution.cnormOn_add_le_aux_smooth hH (hKs q₀.1 hp₀) w).continuousOn
    exact Metric.tendsto_nhds.mp (hc q₀.2 hx₀).tendsto (ε / 2) (by positivity)
  set δ : ℝ := ε / (2 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hCδ : C * δ < ε / 2 := by
    rw [hδ]
    have : C * (ε / (2 * (C + 1))) = (ε / 2) * (C / (C + 1)) := by field_simp
    rw [this]
    have h1 : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    calc (ε / 2) * (C / (C + 1)) < (ε / 2) * 1 := by gcongr
      _ = ε / 2 := mul_one _
  have hBw : ∀ w' ∈ T, ∀ᶠ p in 𝓝[P] q₀.1, ∀ x, |iteratedPartialDeriv w' (f p) x -
      iteratedPartialDeriv w' (f q₀.1) x| ≤ δ := by
    intro w' _
    refine smoothFam_Kop_aux_unif (Kc := Metric.closedBall xc g.R₀) (isCompact_closedBall xc g.R₀)
        (hf.joint w') ?_ hp₀ hδ0
    intro p hp x hx
    exact image_eq_zero_of_notMem_tsupport fun h ↦
      hx
        (((tsupport_iteratedPartialDeriv_subset w' _).trans
          ((hsupp p hp).trans Set.inter_subset_left)) h)
  have hB := (Filter.eventually_all_finset T).mpr hBw
  have hB' : ∀ᶠ p in 𝓝[P] q₀.1, ∀ x ∈ g.halfPlane,
      |iteratedPartialDeriv w (fun y ↦ Kop (f p) y i) x -
          iteratedPartialDeriv w (fun y ↦ Kop (f q₀.1) y i) x| ≤ C * δ := by
    filter_upwards [hB, self_mem_nhdsWithin] with p hp hpP x hx
    have hdiff : ContDiff ℝ ∞ (fun y ↦ f p y - f q₀.1 y) := (hsm p hpP).sub (hsm q₀.1 hp₀)
    have hdsupp : tsupport (fun y ↦ f p y - f q₀.1 y) ⊆ Metric.closedBall xc g.R₀ ∩
        {x | g.r₀ / 2 ≤ g.rad x} :=
      (reg_uLayer_aux2 _ _).trans (Set.union_subset (hsupp p hpP) (hsupp q₀.1 hp₀))
    have hcn : Analysis.cnorm w.length (fun y ↦ f p y - f q₀.1 y) ≤ ENNReal.ofReal δ := by
      rw [← Analysis.cnormOn_univ]
      refine Analysis.cnormOn_le_of_forall fun w' hw' x _ ↦ ?_
      rw [Evolution.cnormOn_sub_le_aux_eq isOpen_univ (hsm p hpP).contDiffOn
          (hsm q₀.1 hp₀).contDiffOn w' (Set.mem_univ x)]
      exact hp w' (hT w' hw') x
    have hKb := hC xc hxc _ δ hδ0.le hdiff hdsupp hcn i
    rw [smoothFam_Kop_aux_sub hK
        (smoothFam_Kop_aux_adm g xc (hsm p hpP) (hsupp p hpP)) (hadm q₀.1 hp₀) i] at hKb
    have h1 := Evolution.abs_iterPartial_le_of_cnormOn (by positivity) hKb w le_rfl x hx
    rwa [Evolution.cnormOn_sub_le_aux_eq hH (hKs p hpP) (hKs q₀.1 hp₀) w hx] at h1
  have hq : q₀ = (q₀.1, q₀.2) := rfl
  rw [hq, nhdsWithin_prod_eq]
  filter_upwards [hB'.prod_inl (𝓝[g.halfPlane] q₀.2), hA.prod_inr (𝓝[P] q₀.1),
    (eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[g.halfPlane] q₀.2, x ∈ g.halfPlane).prod_inr (𝓝[P] q₀.1)]
    with q h1 h2 h3
  rw [Real.dist_eq] at h2 ⊢
  have e1 := h1 q.2 h3
  calc |iteratedPartialDeriv w (fun y ↦ Kop (f q.1) y i) q.2 -
        iteratedPartialDeriv w (fun y ↦ Kop (f q₀.1) y i) q₀.2|
      ≤ |iteratedPartialDeriv w (fun y ↦ Kop (f q.1) y i) q.2 -
        iteratedPartialDeriv w (fun y ↦ Kop (f q₀.1) y i) q.2| +
        |iteratedPartialDeriv w (fun y ↦ Kop (f q₀.1) y i) q.2 -
            iteratedPartialDeriv w (fun y ↦ Kop (f q₀.1) y i) q₀.2| :=
        abs_sub_le _ _ _
    _ < C * δ + ε / 2 := add_lt_add_of_le_of_lt e1 h2
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- The parameter derivative of a family vanishes outside the closed set where the family
vanishes. -/
private theorem smoothFamN_Kop_aux_fderiv_zero {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {S : Set α}
    {Kc : Set R2} (hKc : IsClosed Kc) {g : α → R2 → ℝ} (hz : ∀ p ∈ S, ∀ y, y ∉ Kc → g p y = 0)
    {p : α} (hp : p ∈ S) {y : R2} (hy : y ∉ Kc) :
    fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ) (p, y) = 0 := by
  have hev : (fun z : α × R2 ↦ g z.1 z.2) =ᶠ[𝓝[S ×ˢ univ] (p, y)] fun _ ↦ (0 : ℝ) := by
    have hn : (univ : Set α) ×ˢ Kcᶜ ∈ 𝓝 (p, y) :=
      (isOpen_univ.prod hKc.isOpen_compl).mem_nhds ⟨trivial, hy⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with z hzK hzS
    exact hz z.1 hzS.1 z.2 hzK.2
  rw [hev.fderivWithin_eq (hz p hp y hy)]
  exact fderivWithin_const_apply _

/-- Uniform first-order expansion in the parameter of a family vanishing outside a compact set. -/
private theorem smoothFamN_Kop_aux_unifdiff {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {S : Set α} (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S) {Kc : Set R2} (hKc : IsCompact Kc)
    {g : α → R2 → ℝ} (hg : ContDiffOn ℝ 1 (fun q : α × R2 ↦ g q.1 q.2) (S ×ˢ univ))
    (hz : ∀ p ∈ S, ∀ y, y ∉ Kc → g p y = 0) {p : α} (hp : p ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝[S] p, ∀ y, |g q y - g p y -
      fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ) (p, y) (q - p, 0)| ≤ ε * ‖q - p‖ := by
  have hT : UniqueDiffOn ℝ (S ×ˢ (univ : Set R2)) := hU.prod uniqueDiffOn_univ
  set D := fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ)
  have hDc : ContinuousOn D (S ×ˢ univ) := hg.continuousOn_fderivWithin hT le_rfl
  have hDc' : ContinuousOn (fun q : α × R2 ↦ D (q.1, q.2)) (S ×ˢ univ) := by simpa using hDc
  have hDz : ∀ q ∈ S, ∀ y, y ∉ Kc → D (q, y) = 0 := fun q hq y hy ↦
    smoothFamN_Kop_aux_fderiv_zero hKc.isClosed hz hq hy
  have hdiff : ∀ z ∈ S ×ˢ (univ : Set R2),
      HasFDerivWithinAt (fun z : α × R2 ↦ g z.1 z.2) (D z) (S ×ˢ univ) z :=
    fun z hz ↦ ((hg.differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have hev := smoothFamN_Kop_aux_unifV (F := fun q y ↦ D (q, y)) hKc hDc' hDz hp hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun q hq y ↦ ?_⟩
  obtain ⟨hqb, hqS⟩ := hq
  set T : Set α := S ∩ Metric.ball p δ
  have hTc : Convex ℝ T := hS.inter (convex_ball p δ)
  have hpT : p ∈ T := ⟨hp, Metric.mem_ball_self hδ⟩
  have hqT : q ∈ T := ⟨hqS, hqb⟩
  have hf : ∀ z ∈ T, HasFDerivWithinAt (fun z : α ↦ g z y)
      ((D (z, y)).comp (ContinuousLinearMap.inl ℝ α R2)) T z := by
    intro z hz
    have h1 := hdiff (z, y) ⟨hz.1, trivial⟩
    have h2 : HasFDerivWithinAt (fun z : α ↦ ((z, y) : α × R2))
        (ContinuousLinearMap.inl ℝ α R2) S z :=
      (hasFDerivWithinAt_id z S).prodMk (hasFDerivWithinAt_const y z S)
    exact (h1.comp z h2 (fun z' hz' ↦ Set.mk_mem_prod hz' (Set.mem_univ _))).mono
        Set.inter_subset_left
  have hbound : ∀ z ∈ T, ‖(D (z, y)).comp (ContinuousLinearMap.inl ℝ α R2) -
      (D (p, y)).comp (ContinuousLinearMap.inl ℝ α R2)‖ ≤ ε := by
    intro z hz
    have hzε : ‖D (z, y) - D (p, y)‖ ≤ ε := (hball ⟨hz.2, hz.1⟩) y
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun h ↦ ?_
    rw [← ContinuousLinearMap.sub_comp]
    calc ‖((D (z, y) - D (p, y)).comp (ContinuousLinearMap.inl ℝ α R2)) h‖
        = ‖(D (z, y) - D (p, y)) (h, 0)‖ := rfl
      _ ≤ ‖D (z, y) - D (p, y)‖ * ‖((h, (0 : R2)) : α × R2)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖h‖ := by
          rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg h)]
          exact mul_le_mul_of_nonneg_right hzε (norm_nonneg h)
  have hmv := hTc.norm_image_sub_le_of_norm_hasFDerivWithin_le' hf hbound hpT hqT
  rw [Real.norm_eq_abs] at hmv
  exact hmv

/-- The derivative of a planar function in direction `v` through its partials. -/
private theorem smoothFamN_Kop_aux_fderiv_apply (φ : R2 → ℝ) (y v : R2) :
    fderiv ℝ φ y v = ∑ a : Fin 2, v a * iteratedPartialDeriv [a] φ y :=
  fderiv_apply_eq_sum_smul_partialDeriv φ y v

/-- Iterated partials vanish outside a closed set where the function vanishes. -/
theorem smoothFamN_Kop_aux_iter_zero {Kc : Set R2} (hKc : IsClosed Kc) {φ : R2 → ℝ}
    (hz : ∀ y, y ∉ Kc → φ y = 0) (w : List (Fin 2)) : ∀ y, y ∉ Kc →
    iteratedPartialDeriv w φ y = 0 := by
  have hts : tsupport φ ⊆ Kc := closure_minimal (Function.support_subset_iff'.mpr hz) hKc
  intro y hy
  exact image_eq_zero_of_notMem_tsupport fun h ↦
      hy (hts ((tsupport_iteratedPartialDeriv_subset w _) h))

/-- Iterated partials compose by appending words. -/
private theorem smoothFamN_Kop_aux_iter_append (φ : R2 → ℝ) (w w' : List (Fin 2)) :
    iteratedPartialDeriv w (iteratedPartialDeriv w' φ) = iteratedPartialDeriv (w ++ w') φ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ∂[a] (iteratedPartialDeriv w (iteratedPartialDeriv w' φ)) =
        ∂[a] (iteratedPartialDeriv (w ++ w') φ)
    rw [ih]

/-- The parameter derivative of a family is differentiable in space with the parameter derivatives
of the partials. -/
private theorem smoothFamN_Kop_aux_hasFDerivAt_D {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α]
    {S : Set α} (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S) {Kc : Set R2} (hKc : IsCompact Kc)
    {g : α → R2 → ℝ} (hsm : ∀ p ∈ S, ContDiff ℝ ∞ (g p))
    (hg : ContDiffOn ℝ 1 (fun q : α × R2 ↦ g q.1 q.2) (S ×ˢ univ))
    (hga : ∀ a : Fin 2, ContDiffOn ℝ 1 (fun q : α × R2 ↦
      iteratedPartialDeriv [a] (g q.1) q.2) (S ×ˢ univ))
    (hz : ∀ p ∈ S, ∀ y, y ∉ Kc → g p y = 0) {p q : α} (hp : p ∈ S) (hq : q ∈ S) (y : R2) :
    HasFDerivAt (fun y ↦ fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ) (p, y) (q - p, 0))
      (∑ a : Fin 2, (fderivWithin ℝ (fun z : α × R2 ↦ iteratedPartialDeriv [a] (g z.1) z.2)
        (S ×ˢ univ) (p, y) (q - p, 0)) •
        (EuclideanSpace.proj a : R2 →L[ℝ] ℝ)) y := by
  set k := q - p
  set D := fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ)
  set Da := fun a : Fin 2 ↦
      fderivWithin ℝ (fun z : α × R2 ↦ iteratedPartialDeriv [a] (g z.1) z.2) (S ×ˢ univ)
  set σ : ℝ → ℝ := fun s ↦ max 0 (min s 1) with hσ
  have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1 :=
    fun s ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hσeq : ∀ s ∈ Ioo (0 : ℝ) 1, σ s = s := fun s hs ↦ by grind
  have hpS : ∀ s, p + σ s • k ∈ S := fun s ↦ hS.add_smul_sub_mem hp hq (hσI s)
  set f : ℝ → R2 → ℝ := fun s y ↦ (σ s)⁻¹ * (g (p + σ s • k) y - g p y)
  set f' : ℝ → R2 → (R2 →L[ℝ] ℝ) :=
    fun s y ↦ (σ s)⁻¹ • (fderiv ℝ (g (p + σ s • k)) y - fderiv ℝ (g p) y)
  have hdf : ∀ s y, HasFDerivAt (f s) (f' s y) y := by
    intro s y
    have h1 := ((hsm _ (hpS s)).differentiable (by simp) y).hasFDerivAt
    have h2 := ((hsm p hp).differentiable (by simp) y).hasFDerivAt
    exact (h1.sub h2).const_mul (σ s)⁻¹
  have : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  have hI : ∀ᶠ s in 𝓝[Ioo (0 : ℝ) 1] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hps : Tendsto (fun s ↦ p + σ s • k) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[S] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hpS⟩
    have hc : Continuous fun s : ℝ ↦ p + σ s • k :=
      continuous_const.add
        ((continuous_const.max (continuous_id.min continuous_const)).smul continuous_const)
    have := hc.tendsto 0
    have h0 : σ 0 = 0 := by simp [hσ]
    rw [h0, zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hza : ∀ a : Fin 2, ∀ p ∈ S, ∀ y, y ∉ Kc → iteratedPartialDeriv [a] (g p) y =
      0 := fun a p hp ↦
    smoothFamN_Kop_aux_iter_zero hKc.isClosed (hz p hp) [a]
  have hfg : ∀ y, Tendsto (fun s ↦ f s y) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (D (p, y) (k, 0))) := by
    intro y
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hc : 0 < ε / (‖k‖ + 1) := by positivity
    have hu := hps.eventually (smoothFamN_Kop_aux_unifdiff hS hU hKc hg hz hp hc)
    filter_upwards [hu, hI] with s hs hsI
    rw [hσeq s hsI] at hs
    change dist ((σ s)⁻¹ * (g (p + σ s • k) y - g p y)) (D (p, y) (k, 0)) < ε
    rw [hσeq s hsI]
    have hs0 : 0 < s := hsI.1
    have h1 := hs y
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at h1
    have hlin : D (p, y) (s • k, 0) = s * D (p, y) (k, 0) := by
      rw [show ((s • k, (0 : R2)) : α × R2) = s • (k, 0) by simp, map_smul, smul_eq_mul]
    rw [hlin] at h1
    rw [Real.dist_eq]
    have : s⁻¹ * (g (p + s • k) y - g p y) - D (p, y) (k, 0) =
        s⁻¹ * (g (p + s • k) y - g p y - s * D (p, y) (k, 0)) := by
      field_simp
    rw [this, abs_mul, abs_inv, abs_of_pos hs0]
    calc s⁻¹ * |g (p + s • k) y - g p y - s * D (p, y) (k, 0)| ≤
          s⁻¹ * (ε / (‖k‖ + 1) * (s * ‖k‖)) := by
          gcongr
      _ = ε * (‖k‖ / (‖k‖ + 1)) := by field_simp
      _ < ε * 1 := by gcongr; exact (div_lt_one (by positivity)).mpr (by linarith)
      _ = ε := mul_one _
  have hff' : TendstoUniformly f'
      (fun y ↦ ∑ a : Fin 2, (Da a (p, y) (k, 0)) • (EuclideanSpace.proj a : R2 →L[ℝ] ℝ))
        (𝓝[Ioo (0 : ℝ) 1] 0) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hc : 0 < ε / (4 * (‖k‖ + 1)) := by positivity
    have hua : ∀ a : Fin 2, ∀ᶠ s in 𝓝[Ioo (0 : ℝ) 1] (0 : ℝ), ∀ y,
        |iteratedPartialDeriv [a] (g (p + σ s • k)) y - iteratedPartialDeriv [a] (g p) y -
            Da a (p, y) (p + σ s • k - p, 0)| ≤
          ε / (4 * (‖k‖ + 1)) * ‖p + σ s • k - p‖ := fun a ↦
      hps.eventually (smoothFamN_Kop_aux_unifdiff hS hU hKc (hga a) (hza a) hp hc)
    filter_upwards [hua 0, hua 1, hI] with s hs0' hs1' hsI y
    have hσs : σ s = s := hσeq s hsI
    rw [hσs] at hs0' hs1'
    have hs0 : 0 < s := hsI.1
    rw [dist_comm, dist_eq_norm]
    have hb : ∀ a : Fin 2, |s⁻¹ * (iteratedPartialDeriv [a] (g (p + s • k)) y -
        iteratedPartialDeriv [a] (g p) y) - Da a (p, y) (k, 0)| ≤
        ε / (4 * (‖k‖ + 1)) * ‖k‖ := by
      intro a
      have h1 : |iteratedPartialDeriv [a] (g (p + s • k)) y - iteratedPartialDeriv [a] (g p) y -
          Da a (p, y) (p + s • k - p, 0)| ≤
          ε / (4 * (‖k‖ + 1)) * ‖p + s • k - p‖ := by
        fin_cases a
        · exact hs0' y
        · exact hs1' y
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at h1
      have hlin : Da a (p, y) (s • k, 0) = s * Da a (p, y) (k, 0) := by
        rw [show ((s • k, (0 : R2)) : α × R2) = s • (k, 0) by simp, map_smul, smul_eq_mul]
      rw [hlin] at h1
      have : s⁻¹ * (iteratedPartialDeriv [a] (g (p + s • k)) y - iteratedPartialDeriv [a] (g p) y) -
          Da a (p, y) (k, 0) =
          s⁻¹ * (iteratedPartialDeriv [a] (g (p + s • k)) y - iteratedPartialDeriv [a] (g p) y -
            s * Da a (p, y) (k, 0)) := by
        field_simp
      rw [this, abs_mul, abs_inv, abs_of_pos hs0]
      calc s⁻¹ * |iteratedPartialDeriv [a] (g (p + s • k)) y - iteratedPartialDeriv [a] (g p) y -
            s * Da a (p, y) (k, 0)|
          ≤ s⁻¹ * (ε / (4 * (‖k‖ + 1)) * (s * ‖k‖)) := by gcongr
        _ = ε / (4 * (‖k‖ + 1)) * ‖k‖ := by field_simp
    have hop : ‖f' s y - ∑ a : Fin 2, (Da a (p, y) (k, 0)) • (EuclideanSpace.proj a : R2 →L[ℝ] ℝ)‖ ≤
        2 * (ε / (4 * (‖k‖ + 1)) * ‖k‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [sub_apply, sum_apply, Fin.sum_univ_two,
        smul_apply, smul_apply]
      simp only [hσs, smul_apply, sub_apply, smul_eq_mul,
        smoothFamN_Kop_aux_fderiv_apply, Fin.sum_univ_two]
      have e0 : (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ) v = v 0 := rfl
      have e1 : (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) v = v 1 := rfl
      rw [e0, e1]
      have hv0 : |v 0| ≤ ‖v‖ := abs_apply_le_norm v 0
      have hv1 : |v 1| ≤ ‖v‖ := abs_apply_le_norm v 1
      have hb0 := hb 0
      have hb1 := hb 1
      rw [Real.norm_eq_abs]
      have hid : s⁻¹ * (v 0 * iteratedPartialDeriv [0] (g (p + s • k)) y +
          v 1 * iteratedPartialDeriv [1] (g (p + s • k)) y -
            (v 0 * iteratedPartialDeriv [0] (g p) y + v 1 * iteratedPartialDeriv [1] (g p) y)) -
          (Da 0 (p, y) (k, 0) * v 0 + Da 1 (p, y) (k, 0) * v 1) =
          v 0 * (s⁻¹ * (iteratedPartialDeriv [0] (g (p + s • k)) y -
            iteratedPartialDeriv [0] (g p) y) - Da 0 (p, y) (k, 0)) +
          v 1 * (s⁻¹ * (iteratedPartialDeriv [1] (g (p + s • k)) y -
            iteratedPartialDeriv [1] (g p) y) - Da 1 (p, y) (k, 0)) := by
        ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc |v 0| * |s⁻¹ * (iteratedPartialDeriv [0] (g (p + s • k)) y -
            iteratedPartialDeriv [0] (g p) y) - Da 0 (p, y) (k, 0)| +
            |v 1| * |s⁻¹ * (iteratedPartialDeriv [1] (g (p + s • k)) y -
                iteratedPartialDeriv [1] (g p) y) - Da 1 (p, y) (k, 0)|
          ≤ ‖v‖ * (ε / (4 * (‖k‖ + 1)) * ‖k‖) + ‖v‖ * (ε / (4 * (‖k‖ + 1)) * ‖k‖) :=
            add_le_add (mul_le_mul hv0 hb0 (abs_nonneg _) (norm_nonneg _))
                (mul_le_mul hv1 hb1 (abs_nonneg _) (norm_nonneg _))
        _ = 2 * (ε / (4 * (‖k‖ + 1)) * ‖k‖) * ‖v‖ := by ring
    refine hop.trans_lt ?_
    calc 2 * (ε / (4 * (‖k‖ + 1)) * ‖k‖) = (ε / 2) * (‖k‖ / (‖k‖ + 1)) := by field_simp; ring
      _ < (ε / 2) * 1 := by gcongr; exact (div_lt_one (by positivity)).mpr (by linarith)
      _ < ε := by linarith
  exact hasFDerivAt_of_tendstoUniformly hff' hdf hfg y

/-- The coordinate projection evaluates the coordinate. -/
private theorem smoothFamN_Kop_aux_proj (v : R2) (a : Fin 2) :
    (EuclideanSpace.proj a : R2 →L[ℝ] ℝ) v = v a := rfl

/-- Iterated partials of a `C^n` family are again `C^n` families with the same support property. -/
private theorem smoothFamN_Kop_aux_fam_iter {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {S : Set α} {Kc : Set R2}
    (hKc : IsClosed Kc) {n : WithTop ℕ∞} {g : α → R2 → ℝ}
    (hsm : ∀ p ∈ S, ContDiff ℝ ∞ (g p)) (hz : ∀ p ∈ S, ∀ y, y ∉ Kc → g p y = 0)
    (hJ : ∀ w', ContDiffOn ℝ n (fun q : α × R2 ↦ iteratedPartialDeriv w' (g q.1) q.2) (S ×ˢ univ))
    (w : List (Fin 2)) :
    (∀ p ∈ S, ContDiff ℝ ∞ (iteratedPartialDeriv w (g p))) ∧
    (∀ p ∈ S, ∀ y, y ∉ Kc → iteratedPartialDeriv w (g p) y = 0) ∧
    (∀ w', ContDiffOn ℝ n (fun q : α × R2 ↦
      iteratedPartialDeriv w' (iteratedPartialDeriv w (g q.1)) q.2) (S ×ˢ univ)) := by
  refine ⟨fun p hp ↦ contDiff_top_iteratedPartialDeriv (hsm p hp) w,
    fun p hp ↦ smoothFamN_Kop_aux_iter_zero hKc (hz p hp) w, fun w' ↦ ?_⟩
  simp_rw [smoothFamN_Kop_aux_iter_append]
  exact hJ (w' ++ w)

/-- Iterated spatial partials commute with the parameter derivative. -/
private theorem smoothFamN_Kop_aux_iterD {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {S : Set α} (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S) {Kc : Set R2} (hKc : IsCompact Kc) :
    ∀ (w : List (Fin 2)) {g : α → R2 → ℝ}, (∀ p ∈ S, ContDiff ℝ ∞ (g p)) →
    (∀ p ∈ S, ∀ y, y ∉ Kc → g p y = 0) →
      (∀ w', ContDiffOn ℝ 1 (fun q : α × R2 ↦ iteratedPartialDeriv w' (g q.1) q.2) (S ×ˢ univ)) →
      ∀ {p q : α}, p ∈ S → q ∈ S →
        iteratedPartialDeriv w (fun y ↦
          fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ) (p, y) (q - p, 0)) =
          fun y ↦ fderivWithin ℝ (fun z : α × R2 ↦ iteratedPartialDeriv w (g z.1) z.2) (S ×ˢ univ)
            (p, y) (q - p, 0)
  | [], g, _, _, _, p, q, _, _ => rfl
  | a :: w, g, hsm, hz, hJ, p, q, hp, hq => by
    have ih := smoothFamN_Kop_aux_iterD hS hU hKc w hsm hz hJ hp hq
    change ∂[a] (iteratedPartialDeriv w
      (fun y ↦ fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ) (p, y) (q - p, 0))) = _
    rw [ih]
    obtain ⟨hsm', hz', hJ'⟩ := smoothFamN_Kop_aux_fam_iter hKc.isClosed hsm hz hJ w
    funext y
    have hD := smoothFamN_Kop_aux_hasFDerivAt_D hS hU hKc hsm' (hJ' [])
        (fun b ↦ hJ' [b]) hz' hp hq y
    change fderiv ℝ (fun y ↦ fderivWithin ℝ (fun z : α × R2 ↦ iteratedPartialDeriv w (g z.1) z.2)
        (S ×ˢ univ) (p, y) (q - p, 0))
      y (EuclideanSpace.single a 1) = _
    rw [hD.fderiv, sum_apply, Fin.sum_univ_two]
    simp only [smul_apply, smul_eq_mul, smoothFamN_Kop_aux_proj, smoothFamN_Kop_aux_iter_append,
      List.cons_append, List.nil_append, PiLp.single_apply]
    fin_cases a <;> simp

/-- The parameter derivative of a family is smooth in space. -/
private theorem smoothFamN_Kop_aux_smoothD {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {S : Set α} (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S) {Kc : Set R2} (hKc : IsCompact Kc) :
    ∀ (m : ℕ) {g : α → R2 → ℝ}, (∀ p ∈ S, ContDiff ℝ ∞ (g p)) → (∀ p ∈ S, ∀ y, y ∉ Kc → g p y = 0) →
      (∀ w', ContDiffOn ℝ 1 (fun q : α × R2 ↦ iteratedPartialDeriv w' (g q.1) q.2) (S ×ˢ univ)) →
      ∀ {p q : α}, p ∈ S → q ∈ S →
        ContDiff ℝ m (fun y ↦ fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2)
          (S ×ˢ univ) (p, y) (q - p, 0))
  | 0, g, hsm, hz, hJ, p, q, hp, hq => by
    have hD := fun y ↦ smoothFamN_Kop_aux_hasFDerivAt_D hS hU hKc hsm (hJ [])
        (fun b ↦ hJ [b]) hz hp hq y
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun y ↦ (hD y).continuousAt)
  | m + 1, g, hsm, hz, hJ, p, q, hp, hq => by
    have hD := fun y ↦ smoothFamN_Kop_aux_hasFDerivAt_D hS hU hKc hsm (hJ [])
        (fun b ↦ hJ [b]) hz hp hq y
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨_, ?_, hD⟩
    refine ContDiff.sum fun a _ ↦ ?_
    obtain ⟨hsm', hz', hJ'⟩ := smoothFamN_Kop_aux_fam_iter hKc.isClosed hsm hz hJ [a]
    have hc := smoothFamN_Kop_aux_smoothD hS hU hKc m hsm' hz' hJ' hp hq
    have := hc.smul (contDiff_const (c := (EuclideanSpace.proj a : R2 →L[ℝ] ℝ)))
    exact this

/-- The parameter derivative in direction `k` is smooth in space and commutes with iterated
partials. -/
private theorem smoothFamN_Kop_aux_genD {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {S : Set α} (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S) {Kc : Set R2} (hKc : IsCompact Kc)
    {z₀ : α} {ρ : ℝ} (hρ : 0 < ρ) (hzS : Metric.ball z₀ ρ ⊆ S)
    {g : α → R2 → ℝ} (hsm : ∀ p ∈ S, ContDiff ℝ ∞ (g p)) (hz : ∀ p ∈ S, ∀ y, y ∉ Kc → g p y = 0)
    (hJ : ∀ w', ContDiffOn ℝ 1 (fun q : α × R2 ↦ iteratedPartialDeriv w' (g q.1) q.2) (S ×ˢ univ))
    {p : α} (hp : p ∈ S) (k : α) :
    ContDiff ℝ ∞ (fun y ↦ fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ) (p, y) (k, 0)) ∧
    ∀ w, iteratedPartialDeriv w (fun y ↦
      fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ) (p, y) (k, 0)) =
      fun y ↦ fderivWithin ℝ (fun z : α × R2 ↦ iteratedPartialDeriv w (g z.1) z.2) (S ×ˢ univ)
        (p, y) (k, 0) := by
  by_cases hk : k = 0
  · subst hk
    have h0 : ∀ (F : α × R2 → ℝ),
        (fun y ↦ fderivWithin ℝ F (S ×ˢ univ) (p, y) ((0 : α), (0 : R2))) =
        fun _ ↦ 0 := fun F ↦ by funext y; rw [show (((0 : α)), (0 : R2)) =
          (0 : α × R2) from rfl, map_zero]
    refine ⟨by rw [h0]; exact contDiff_const, fun w ↦ ?_⟩
    rw [h0, h0, Analysis.iterPartial_zero]
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  set q₁ : α := z₀ + (ρ / (2 * ‖k‖)) • k with hq₁
  have hq₁S : q₁ ∈ S := hzS (by
    rw [Metric.mem_ball, dist_eq_norm, hq₁, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)
  have hq₂S : z₀ ∈ S := hzS (Metric.mem_ball_self hρ)
  set c : ℝ := 2 * ‖k‖ / ρ with hc
  have hdec : ((k, (0 : R2)) : α × R2) = c • (((q₁ - p, (0 : R2)) : α × R2) - (z₀ - p, 0)) := by
    rw [hq₁, hc]
    ext <;> simp only [Prod.mk_sub_mk, sub_sub_sub_cancel_right, add_sub_cancel_left, sub_self,
        Prod.smul_mk, smul_zero, PiLp.zero_apply]
    rw [smul_smul]; field_simp; rw [one_smul]
  have hlin : ∀ (F : α × R2 → ℝ) (y : R2),
      fderivWithin ℝ F (S ×ˢ univ) (p, y) (k, 0) =
        c * (fderivWithin ℝ F (S ×ˢ univ) (p, y) (q₁ - p, 0) -
          fderivWithin ℝ F (S ×ˢ univ) (p, y) (z₀ - p, 0)) := by
    intro F y; rw [hdec, map_smul, map_sub, smul_eq_mul]
  have hs₁ : ContDiff ℝ ∞ (fun y ↦
      fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ) (p, y) (q₁ - p, 0)) :=
    contDiff_infty.mpr fun m ↦ smoothFamN_Kop_aux_smoothD hS hU hKc m hsm hz hJ hp hq₁S
  have hs₂ : ContDiff ℝ ∞ (fun y ↦
      fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ) (p, y) (z₀ - p, 0)) :=
    contDiff_infty.mpr fun m ↦ smoothFamN_Kop_aux_smoothD hS hU hKc m hsm hz hJ hp hq₂S
  have hfun : (fun y ↦ fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ) (p, y) (k, 0)) =
      fun y ↦ c * (fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ) (p, y) (q₁ - p, 0) -
        fderivWithin ℝ (fun z : α × R2 ↦ g z.1 z.2) (S ×ˢ univ) (p, y)
          (z₀ - p, 0)) := funext fun y ↦ hlin _ y
  refine ⟨by rw [hfun]; exact contDiff_const.mul (hs₁.sub hs₂), fun w ↦ ?_⟩
  rw [hfun, Analysis.iterPartial_const_mul]
  funext y
  rw [hlin, Evolution.cnormOn_sub_le_aux_eq isOpen_univ hs₁.contDiffOn hs₂.contDiffOn w
      (Set.mem_univ y),
    smoothFamN_Kop_aux_iterD hS hU hKc w hsm hz hJ hp hq₁S,
      smoothFamN_Kop_aux_iterD hS hU hKc w hsm hz hJ hp hq₂S]

/-- The core disc around a node, away from the axis, is compact. -/
private theorem smoothFamN_Kop_aux_Kc (g : RingGeom) (xc : R2) :
    IsCompact (Metric.closedBall xc g.R₀ ∩ {x : R2 | g.r₀ / 2 ≤ g.rad x}) := by
  refine (isCompact_closedBall xc g.R₀).inter_right ?_
  have hc : Continuous fun x : R2 ↦ g.rad x :=
    continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  exact isClosed_le continuous_const hc

/-- The velocity law commutes with scalars on admissible sources. -/
private theorem smoothFamN_Kop_aux_smulK {g : RingGeom} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    {u : R2 → ℝ} (hu : Ring3D.AdmSrc g.r₀ u) (c : ℝ) (i : Fin 2) :
    (fun x ↦ Kop (fun y ↦ c * u y) x i) = fun x ↦ c * Kop u x i := by
  have h1 := hK.linear u u c 0 hu hu
  have h2 : (fun y ↦ c * u y) = c • u + (0 : ℝ) • u := by funext y; simp
  funext x
  rw [h2, h1]
  simp

/-- The velocity law is additive on admissible sources. -/
private theorem smoothFamN_Kop_aux_addK {g : RingGeom} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    {u v : R2 → ℝ} (hu : Ring3D.AdmSrc g.r₀ u) (hv : Ring3D.AdmSrc g.r₀ v) (i : Fin 2) :
    (fun x ↦ Kop (fun y ↦ u y + v y) x i) = fun x ↦ Kop u x i + Kop v x i := by
  have h1 := hK.linear u v 1 1 hu hv
  have h2 : (fun y ↦ u y + v y) = (1 : ℝ) • u + (1 : ℝ) • v := by funext y; simp
  funext x
  rw [h2, h1]
  simp

/-- The velocity law applied to a family has parameter derivative the law applied to the parameter
derivative of the family. -/
private theorem smoothFamN_Kop_aux_hasFDeriv (hK : Ring3D.KaxiFacts g.r₀ Kop) {α : Type}
    [NormedAddCommGroup α]
    [NormedSpace ℝ α] [FiniteDimensional ℝ α] {S : Set α} (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S)
    {z₀ : α} {ρ : ℝ} (hρ : 0 < ρ) (hzS : Metric.ball z₀ ρ ⊆ S) (xc : R2)
    (hxc : g.NodeOK xc) (i : Fin 2)
    {u : α → R2 → ℝ} (hsm : ∀ p ∈ S, ContDiff ℝ ∞ (u p))
    (hsupp : ∀ p ∈ S, tsupport (u p) ⊆ Metric.closedBall xc g.R₀ ∩ {x | g.r₀ / 2 ≤ g.rad x})
    (hJ : ∀ w', ContDiffOn ℝ 1 (fun q : α × R2 ↦ iteratedPartialDeriv w' (u q.1) q.2) (S ×ˢ univ))
    (w : List (Fin 2)) {p : α} (hp : p ∈ S) {x : R2} (hx : x ∈ g.halfPlane) :
    ∃ L : α × R2 →L[ℝ] ℝ,
      HasFDerivWithinAt (fun q : α × R2 ↦ iteratedPartialDeriv w (fun y ↦ Kop (u q.1) y i) q.2) L
        (S ×ˢ g.halfPlane) (p, x) ∧
      ∀ (k : α) (v : R2), L (k, v) =
        iteratedPartialDeriv w (fun y ↦ Kop
          (fun y' ↦ fderivWithin ℝ (fun z : α × R2 ↦ u z.1 z.2) (S ×ˢ univ) (p, y') (k, 0)) y i) x +
          ∑ a : Fin 2, v a * iteratedPartialDeriv (a :: w) (fun y ↦ Kop (u p) y i) x := by
  set Kc := Metric.closedBall xc g.R₀ ∩ {x : R2 | g.r₀ / 2 ≤ g.rad x}
  have hKc : IsCompact Kc := smoothFamN_Kop_aux_Kc g xc
  have hz : ∀ p ∈ S, ∀ y, y ∉ Kc → u p y = 0 := fun p hp y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hsupp p hp h)
  set H := g.halfPlane
  have hH : IsOpen H := smoothFam_Kop_aux_open g
  have hadm : ∀ p ∈ S, Ring3D.AdmSrc g.r₀ (u p) :=
    fun p hp ↦ smoothFam_Kop_aux_adm g xc (hsm p hp) (hsupp p hp)
  set U : α → R2 → ℝ := fun k y ↦
      fderivWithin ℝ (fun z : α × R2 ↦ u z.1 z.2) (S ×ˢ univ) (p, y) (k, 0)
  have hgen := fun k ↦ smoothFamN_Kop_aux_genD hS hU hKc hρ hzS hsm hz hJ hp k
  have hUs : ∀ k, ContDiff ℝ ∞ (U k) := fun k ↦ (hgen k).1
  have hUz : ∀ k y, y ∉ Kc → U k y = 0 := by
    intro k y hy
    change fderivWithin ℝ (fun z : α × R2 ↦ u z.1 z.2) (S ×ˢ univ) (p, y) (k, 0) = 0
    rw [smoothFamN_Kop_aux_fderiv_zero hKc.isClosed hz hp hy]; rfl
  have hUsupp : ∀ k, tsupport (U k) ⊆ Kc := fun k ↦
    closure_minimal (Function.support_subset_iff'.mpr (hUz k)) hKc.isClosed
  have hUadm : ∀ k, Ring3D.AdmSrc g.r₀ (U k) :=
    fun k ↦ smoothFam_Kop_aux_adm g xc (hUs k) (hUsupp k)
  have hKUs : ∀ k, ContDiffOn ℝ ∞ (fun y ↦ Kop (U k) y i) H := fun k ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hK.smooth (U k) (hUadm k))
  have hKus : ContDiffOn ℝ ∞ (fun y ↦ Kop (u p) y i) H :=
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hK.smooth (u p) (hadm p hp))
  have hUadd : ∀ k k', U (k + k') = fun y ↦ U k y + U k' y := by
    intro k k'; funext y
    change fderivWithin ℝ (fun z : α × R2 ↦ u z.1 z.2) (S ×ˢ univ) (p, y) (k + k', 0) = _
    rw [show ((k + k', (0 : R2)) : α × R2) = (k, 0) + (k', 0) by simp, map_add]
  have hUsmul : ∀ (c : ℝ) k, U (c • k) = fun y ↦ c * U k y := by
    intro c k; funext y
    change fderivWithin ℝ (fun z : α × R2 ↦ u z.1 z.2) (S ×ˢ univ) (p, y) (c • k, 0) = _
    rw [show ((c • k, (0 : R2)) : α × R2) = c • (k, 0) by simp, map_smul, smul_eq_mul]
  have hKadd : ∀ k k', (fun y ↦ Kop (U (k + k')) y i) = fun y ↦ Kop (U k) y i + Kop (U k') y i := by
    intro k k'; rw [hUadd]; exact smoothFamN_Kop_aux_addK hK (hUadm k) (hUadm k') i
  have hKsmul : ∀ (c : ℝ) k, (fun y ↦ Kop (U (c • k)) y i) = fun y ↦ c * Kop (U k) y i := by
    intro c k; rw [hUsmul]; exact smoothFamN_Kop_aux_smulK hK (hUadm k) c i
  have hΛlin : ∀ x' ∈ H, ∃ Λ : α →L[ℝ] ℝ, ∀ k, Λ k =
      iteratedPartialDeriv w (fun y ↦ Kop (U k) y i) x' := by
    intro x' hx'
    refine ⟨LinearMap.toContinuousLinearMap
      { toFun := fun k ↦ iteratedPartialDeriv w (fun y ↦ Kop (U k) y i) x'
        map_add' := fun k k' ↦ by
          simp only
          rw [hKadd, Evolution.cnormOn_add_le_aux_eq hH (hKUs k) (hKUs k') w hx']
        map_smul' := fun c k ↦ by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [hKsmul, Analysis.iterPartial_const_mul] }, fun k ↦ rfl⟩
  classical
  set Λf : R2 → (α →L[ℝ] ℝ) :=
    fun x' ↦ if h : x' ∈ H then Classical.choose (hΛlin x' h) else 0 with hΛf
  have hΛapply : ∀ x' (_ : x' ∈ H) (k : α), Λf x' k =
      iteratedPartialDeriv w (fun y ↦ Kop (U k) y i) x' := by
    grind
  have hΛcont : ContinuousOn Λf H := by
    refine continuousOn_clm_apply.mpr fun k ↦ ?_
    have hc : ContinuousOn (iteratedPartialDeriv w (fun y ↦ Kop (U k) y i)) H :=
      (Evolution.cnormOn_add_le_aux_smooth hH (hKUs k) w).continuousOn
    exact hc.congr fun x' hx' ↦ hΛapply x' hx' k
  set Gx : R2 →L[ℝ] ℝ := ∑ a : Fin 2, (iteratedPartialDeriv (a :: w) (fun y ↦ Kop (u p) y i) x) •
    (EuclideanSpace.proj a : R2 →L[ℝ] ℝ) with hGx
  have hGx3 : HasFDerivAt (iteratedPartialDeriv w (fun y ↦ Kop (u p) y i)) Gx x := by
    have hd := Evolution.cnormOn_add_le_aux_diff hH hKus w hx
    have heq : fderiv ℝ (iteratedPartialDeriv w (fun y ↦ Kop (u p) y i)) x = Gx := by
      ext v
      rw [smoothFamN_Kop_aux_fderiv_apply, hGx, sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_apply, smoothFamN_Kop_aux_proj, smul_eq_mul, mul_comm,
        smoothFamN_Kop_aux_iter_append]
      rfl
    rw [← heq]; exact hd.hasFDerivAt
  refine ⟨(Λf x).comp (ContinuousLinearMap.fst ℝ α R2) +
      Gx.comp (ContinuousLinearMap.snd ℝ α R2), ?_, fun k v ↦ ?_⟩
  swap
  · have e : ((Λf x).comp (ContinuousLinearMap.fst ℝ α R2) +
        Gx.comp (ContinuousLinearMap.snd ℝ α R2)) (k, v) =
        Λf x k + Gx v := rfl
    rw [e, hΛapply x hx k, hGx, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_apply, smoothFamN_Kop_aux_proj, smul_eq_mul, mul_comm]
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hT3 : ∀ᶠ x' in 𝓝 x, ‖iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) x' -
      iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) x -
      Gx (x' - x)‖ ≤ c / 3 * ‖x' - x‖ := by
    have := hGx3
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at this
    exact this (by positivity)
  have hT2 : ∀ᶠ x' in 𝓝 x, ‖Λf x' - Λf x‖ ≤ c / 3 := by
    have h1 : ContinuousAt Λf x := (hΛcont x hx).continuousAt (hH.mem_nhds hx)
    have := Metric.tendsto_nhds.mp h1 (c / 3) (by positivity)
    filter_upwards [this] with x' hx'
    rw [dist_eq_norm] at hx'; exact hx'.le
  obtain ⟨C, hC0, hC⟩ := cnorm_Kop_le Kop hK w.length
  obtain ⟨T, hT⟩ : ∃ T : Finset (List (Fin 2)), ∀ w' : List (Fin 2), w'.length ≤
      w.length → w' ∈ T :=
    ⟨(List.finite_length_le (Fin 2) w.length).toFinset, fun w' hw' ↦ by simpa using hw'⟩
  set c' : ℝ := c / (3 * (C + 1)) with hc'
  have hc'0 : 0 < c' := by positivity
  have hCc' : C * c' ≤ c / 3 := by
    rw [hc']
    have : C * (c / (3 * (C + 1))) = (c / 3) * (C / (C + 1)) := by field_simp
    rw [this]
    have h1 : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc (c / 3) * (C / (C + 1)) ≤ (c / 3) * 1 := by gcongr
      _ = c / 3 := mul_one _
  have hT1w : ∀ w' ∈ T, ∀ᶠ q in 𝓝[S] p, ∀ y,
      |iteratedPartialDeriv w' (u q) y - iteratedPartialDeriv w' (u p) y -
        fderivWithin ℝ (fun z : α × R2 ↦ iteratedPartialDeriv w' (u z.1) z.2) (S ×ˢ univ) (p, y)
          (q - p, 0)| ≤ c' * ‖q - p‖ := by
    intro w' _
    obtain ⟨_, hz', _⟩ := smoothFamN_Kop_aux_fam_iter hKc.isClosed hsm hz hJ w'
    exact smoothFamN_Kop_aux_unifdiff hS hU hKc (hJ w') hz' hp hc'0
  have hT1 : ∀ᶠ q in 𝓝[S] p, ∀ x' ∈ H,
      |iteratedPartialDeriv w (fun y ↦ Kop (u q) y i) x' -
          iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) x' -
        iteratedPartialDeriv w (fun y ↦ Kop (U (q - p)) y i) x'| ≤ c / 3 * ‖q - p‖ := by
    filter_upwards [(Filter.eventually_all_finset T).mpr hT1w, self_mem_nhdsWithin] with q hq
        hqS x' hx'
    have hRs : ContDiff ℝ ∞ (fun y ↦ u q y - u p y - U (q - p) y) :=
      ((hsm q hqS).sub (hsm p hp)).sub (hUs _)
    have hRsupp : tsupport (fun y ↦ u q y - u p y - U (q - p) y) ⊆ Kc :=
      (reg_uLayer_aux2 _ _).trans (Set.union_subset
        ((reg_uLayer_aux2 _ _).trans (Set.union_subset (hsupp q hqS) (hsupp p hp))) (hUsupp _))
    have hRn : Analysis.cnorm w.length (fun y ↦ u q y - u p y - U (q - p) y) ≤
        ENNReal.ofReal (c' * ‖q - p‖) := by
      rw [← Analysis.cnormOn_univ]
      refine Analysis.cnormOn_le_of_forall fun w' hw' y _ ↦ ?_
      have e1 : iteratedPartialDeriv w' (fun y ↦ u q y - u p y - U (q - p) y) y =
          iteratedPartialDeriv w' (fun y ↦ u q y - u p y) y -
            iteratedPartialDeriv w' (U (q - p)) y :=
        Evolution.cnormOn_sub_le_aux_eq isOpen_univ ((hsm q hqS).sub (hsm p hp)).contDiffOn
          (hUs _).contDiffOn w' (Set.mem_univ y)
      have e2 : iteratedPartialDeriv w' (fun y ↦ u q y - u p y) y =
          iteratedPartialDeriv w' (u q) y - iteratedPartialDeriv w' (u p) y :=
        Evolution.cnormOn_sub_le_aux_eq isOpen_univ (hsm q hqS).contDiffOn (hsm p hp).contDiffOn w'
          (Set.mem_univ y)
      rw [e1, e2, congrFun ((hgen (q - p)).2 w') y]
      exact hq w' (hT w' hw') y
    have hKR := hC xc hxc _ _ (by positivity) hRs hRsupp hRn i
    have hRadm : Ring3D.AdmSrc g.r₀ (fun y ↦ u q y - u p y) :=
      smoothFam_Kop_aux_adm g xc ((hsm q hqS).sub (hsm p hp))
        ((reg_uLayer_aux2 _ _).trans (Set.union_subset (hsupp q hqS) (hsupp p hp)))
    have hs1 : ∀ x, Kop (fun y ↦ u q y - u p y - U (q - p) y) x i =
        Kop (fun y ↦ u q y - u p y) x i - Kop (U (q - p)) x i :=
      fun x ↦ congrFun (smoothFam_Kop_aux_sub hK hRadm (hUadm _) i) x
    have hs2 : ∀ x, Kop (fun y ↦ u q y - u p y) x i = Kop (u q) x i - Kop (u p) x i :=
      fun x ↦ congrFun (smoothFam_Kop_aux_sub hK (hadm q hqS) (hadm p hp) i) x
    simp only [hs1, hs2] at hKR
    have h1 := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity) hKR
        w le_rfl x' hx'
    have hKqs : ContDiffOn ℝ ∞ (fun y ↦ Kop (u q) y i) H :=
      (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hK.smooth (u q) (hadm q hqS))
    have e3 : iteratedPartialDeriv w (fun y ↦
        Kop (u q) y i - Kop (u p) y i - Kop (U (q - p)) y i) x' =
        iteratedPartialDeriv w (fun y ↦ Kop (u q) y i - Kop (u p) y i) x' -
          iteratedPartialDeriv w (fun y ↦ Kop (U (q - p)) y i) x' :=
      Evolution.cnormOn_sub_le_aux_eq hH (hKqs.sub hKus) (hKUs _) w hx'
    have e4 : iteratedPartialDeriv w (fun y ↦ Kop (u q) y i - Kop (u p) y i) x' =
        iteratedPartialDeriv w (fun y ↦ Kop (u q) y i) x' -
          iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) x' :=
      Evolution.cnormOn_sub_le_aux_eq hH hKqs hKus w hx'
    rw [e3, e4] at h1
    refine h1.trans ?_
    calc C * (c' * ‖q - p‖) = (C * c') * ‖q - p‖ := by ring
      _ ≤ c / 3 * ‖q - p‖ := by gcongr
  have hT2' : ∀ᶠ x' in 𝓝[H] x, ‖Λf x' - Λf x‖ ≤ c / 3 := mem_nhdsWithin_of_mem_nhds hT2
  have hT3' : ∀ᶠ x' in 𝓝[H] x, ‖iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) x' -
      iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) x - Gx (x' - x)‖ ≤ c / 3 * ‖x' - x‖ :=
        mem_nhdsWithin_of_mem_nhds hT3
  have hmemH : ∀ᶠ x' in 𝓝[H] x, x' ∈ H := eventually_mem_nhdsWithin
  rw [nhdsWithin_prod_eq]
  filter_upwards [hT1.prod_inl (𝓝[H] x), hT2'.prod_inr (𝓝[S] p), hT3'.prod_inr (𝓝[S] p),
      hmemH.prod_inr (𝓝[S] p)]
    with q h1 h2 h3 h4
  have e1 := h1 q.2 h4
  rw [← hΛapply q.2 h4 (q.1 - p)] at e1
  have hn1 : ‖q.1 - p‖ ≤ ‖q - (p, x)‖ := by
    have := norm_fst_le (q - (p, x)); rwa [Prod.fst_sub] at this
  have hn2 : ‖q.2 - x‖ ≤ ‖q - (p, x)‖ := by
    have := norm_snd_le (q - (p, x)); rwa [Prod.snd_sub] at this
  have hsplit : iteratedPartialDeriv w (fun y ↦ Kop (u q.1) y i) q.2 -
      iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) x -
      ((Λf x).comp (ContinuousLinearMap.fst ℝ α R2) + Gx.comp (ContinuousLinearMap.snd ℝ α R2))
        (q - (p, x)) =
      (iteratedPartialDeriv w (fun y ↦ Kop (u q.1) y i) q.2 -
        iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) q.2 -
          Λf q.2 (q.1 - p)) +
        (Λf q.2 - Λf x) (q.1 - p) +
        (iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) q.2 -
          iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) x - Gx (q.2 - x)) := by
    cas
  rw [hsplit]
  have e2 : ‖(Λf q.2 - Λf x) (q.1 - p)‖ ≤ c / 3 * ‖q.1 - p‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  calc ‖(iteratedPartialDeriv w (fun y ↦ Kop (u q.1) y i) q.2 -
      iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) q.2 -
          Λf q.2 (q.1 - p)) + (Λf q.2 - Λf x) (q.1 - p) +
        (iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) q.2 -
          iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) x - Gx (q.2 - x))‖
      ≤ ‖iteratedPartialDeriv w (fun y ↦ Kop (u q.1) y i) q.2 -
        iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) q.2 -
          Λf q.2 (q.1 - p)‖ + ‖(Λf q.2 - Λf x) (q.1 - p)‖ +
        ‖iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) q.2 -
          iteratedPartialDeriv w (fun y ↦ Kop (u p) y i) x - Gx (q.2 - x)‖ :=
        norm_add₃_le
    _ ≤ c / 3 * ‖q.1 - p‖ + c / 3 * ‖q.1 - p‖ + c / 3 * ‖q.2 - x‖ := by
        refine add_le_add (add_le_add ?_ e2) h3
        rw [Real.norm_eq_abs]; exact e1
    _ ≤ c / 3 * ‖q - (p, x)‖ + c / 3 * ‖q - (p, x)‖ + c / 3 * ‖q - (p, x)‖ := by gcongr
    _ = c * ‖q - (p, x)‖ := by ring

/-- Induction step of `smoothFamN_Kop`: all iterated partials of the law applied to a `C^N` family
are `C^N`. -/
private theorem smoothFamN_Kop_aux_main (hK : Ring3D.KaxiFacts g.r₀ Kop) {α : Type}
    [NormedAddCommGroup α]
    [NormedSpace ℝ α] [FiniteDimensional ℝ α] {S : Set α} (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S)
    {z₀ : α} {ρ : ℝ} (hρ : 0 < ρ) (hzS : Metric.ball z₀ ρ ⊆ S) (xc : R2)
    (hxc : g.NodeOK xc) (i : Fin 2) :
    ∀ (N : ℕ) {u : α → R2 → ℝ}, (∀ p ∈ S, ContDiff ℝ ∞ (u p)) →
      (∀ p ∈ S, tsupport (u p) ⊆ Metric.closedBall xc g.R₀ ∩ {x | g.r₀ / 2 ≤ g.rad x}) →
      (∀ w, ContDiffOn ℝ N (fun q : α × R2 ↦ iteratedPartialDeriv w (u q.1) q.2) (S ×ˢ univ)) →
      ∀ w, ContDiffOn ℝ N (fun q : α × R2 ↦ iteratedPartialDeriv w (fun y ↦ Kop (u q.1) y i) q.2)
        (S ×ˢ g.halfPlane)
  | 0, u, hsm, hsupp, hJ, w => by
    have hf : Evolution.SmoothFam S univ u :=
      ⟨fun p hp ↦ (hsm p hp).contDiffOn, fun w' ↦ by
        have := hJ w'
        rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero] at this
        exact this⟩
    have h := smoothFam_Kop Kop hK xc hxc hf hsupp i
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    exact h.joint w
  | N + 1, u, hsm, hsupp, hJ, w => by
    have hH : IsOpen g.halfPlane := smoothFam_Kop_aux_open g
    have hKc : IsCompact (Metric.closedBall xc g.R₀ ∩ {x : R2 | g.r₀ / 2 ≤ g.rad x}) :=
      smoothFamN_Kop_aux_Kc g xc
    have hz : ∀ p ∈ S, ∀ y, y ∉ Metric.closedBall xc g.R₀ ∩ {x : R2 | g.r₀ / 2 ≤ g.rad x} →
        u p y = 0 :=
      fun p hp y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hy (hsupp p hp h)
    have hT : UniqueDiffOn ℝ (S ×ˢ g.halfPlane) := hU.prod hH.uniqueDiffOn
    have hT' : UniqueDiffOn ℝ (S ×ˢ (univ : Set R2)) := hU.prod uniqueDiffOn_univ
    have hJ1 : ∀ w', ContDiffOn ℝ 1 (fun q : α × R2 ↦ iteratedPartialDeriv w' (u q.1) q.2)
        (S ×ˢ univ) := fun w' ↦
      (hJ w').of_le (by norm_cast; omega)
    have hJN : ∀ w', ContDiffOn ℝ N (fun q : α × R2 ↦ iteratedPartialDeriv w' (u q.1) q.2)
        (S ×ˢ univ) := fun w' ↦
      (hJ w').of_le (by norm_cast; omega)
    have hC3 := fun (q : α × R2) (hq : q ∈ S ×ˢ g.halfPlane) ↦
      smoothFamN_Kop_aux_hasFDeriv Kop hK hS hU hρ hzS xc hxc i hsm hsupp hJ1 w hq.1 hq.2
    classical
    let f' : α × R2 → (α × R2 →L[ℝ] ℝ) := fun q ↦
      if hq : q ∈ S ×ˢ g.halfPlane then Classical.choose (hC3 q hq) else 0
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hT]
    refine ⟨fun h ↦ absurd h (by simp), f', ?_, fun q hq ↦ ?_⟩
    · refine contDiffOn_clm_apply.mpr fun kv ↦ ?_
      have hform : ∀ q ∈ S ×ˢ g.halfPlane, f' q kv =
          iteratedPartialDeriv w (fun y ↦ Kop
            (fun y' ↦ fderivWithin ℝ (fun z : α × R2 ↦ u z.1 z.2) (S ×ˢ univ) (q.1, y') (kv.1, 0)) y
              i) q.2 +
          ∑ a : Fin 2, kv.2 a * iteratedPartialDeriv (a :: w) (fun y ↦ Kop (u q.1) y i) q.2 := by
        grind
      refine ContDiffOn.congr ?_ hform
      refine ContDiffOn.add ?_ (ContDiffOn.sum fun a _ ↦ ContDiffOn.mul ?_ ?_)
      · set Uk : α → R2 → ℝ := fun p y' ↦
          fderivWithin ℝ (fun z : α × R2 ↦ u z.1 z.2) (S ×ˢ univ) (p, y') (kv.1, 0)
        have hgen := fun p (hp : p ∈ S) ↦
            smoothFamN_Kop_aux_genD hS hU hKc hρ hzS hsm hz hJ1 hp kv.1
        have hUs : ∀ p ∈ S, ContDiff ℝ ∞ (Uk p) := fun p hp ↦ (hgen p hp).1
        have hUz : ∀ p ∈ S, ∀ y, y ∉ Metric.closedBall xc g.R₀ ∩ {x : R2 | g.r₀ / 2 ≤ g.rad x} →
            Uk p y = 0 := by
          intro p hp y hy
          change fderivWithin ℝ (fun z : α × R2 ↦ u z.1 z.2) (S ×ˢ univ) (p, y) (kv.1, 0) = 0
          rw [smoothFamN_Kop_aux_fderiv_zero hKc.isClosed hz hp hy]; rfl
        have hUsupp : ∀ p ∈ S, tsupport (Uk p) ⊆ Metric.closedBall xc g.R₀ ∩
            {x : R2 | g.r₀ / 2 ≤ g.rad x} :=
          fun p hp ↦ closure_minimal (Function.support_subset_iff'.mpr (hUz p hp)) hKc.isClosed
        have hUJ : ∀ w', ContDiffOn ℝ N (fun q : α × R2 ↦ iteratedPartialDeriv w' (Uk q.1) q.2)
            (S ×ˢ univ) := by
          intro w'
          have h1 : ContDiffOn ℝ N (fun q : α × R2 ↦
              fderivWithin ℝ (fun z : α × R2 ↦ iteratedPartialDeriv w' (u z.1) z.2) (S ×ˢ univ) q
                (kv.1, 0)) (S ×ˢ univ) :=
            ((hJ w').fderivWithin hT' (by norm_cast)).clm_apply contDiffOn_const
          refine h1.congr fun q hq ↦ ?_
          have := congrFun ((hgen q.1 hq.1).2 w') q.2
          exact this
        exact smoothFamN_Kop_aux_main hK hS hU hρ hzS xc hxc i N hUs hUsupp hUJ w
      · exact contDiffOn_const
      · exact smoothFamN_Kop_aux_main hK hS hU hρ hzS xc hxc i N hsm hsupp hJN (a :: w)
    · simp only [f', dite_eq_left hq]
      exact (Classical.choose_spec (hC3 q hq)).1

/-- The velocity law maps `C^n` families of sources supported in the core disc around a node to
`C^n` families on the half-plane. -/
theorem smoothFamN_Kop (hK : Ring3D.KaxiFacts g.r₀ Kop) {α : Type} [NormedAddCommGroup α]
    [NormedSpace ℝ α] [FiniteDimensional ℝ α]
    {n : ℕ∞} {P : Set α} (hPc : Convex ℝ P) (hPu : UniqueDiffOn ℝ P) (hPi : (interior P).Nonempty)
    {f : α → R2 → ℝ} (xc : R2) (hxc : g.NodeOK xc) (hf : Evolution.SmoothFamN n P univ f)
    (hsupp : ∀ p ∈ P, tsupport (f p) ⊆ Metric.closedBall xc g.R₀ ∩ {x | g.r₀ / 2 ≤ g.rad x})
    (i : Fin 2) :
    Evolution.SmoothFamN n P g.halfPlane (fun p x ↦ Kop (f p) x i) := by
  obtain ⟨z₀, hz₀⟩ := hPi
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  have hzS : Metric.ball z₀ ρ ⊆ P := hball.trans interior_subset
  have hsm : ∀ p ∈ P, ContDiff ℝ ∞ (f p) := fun p hp ↦ contDiffOn_univ.1 (hf.smooth p hp)
  have hadm : ∀ p ∈ P, Ring3D.AdmSrc g.r₀ (f p) :=
    fun p hp ↦ smoothFam_Kop_aux_adm g xc (hsm p hp) (hsupp p hp)
  refine ⟨fun p hp ↦ (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hK.smooth (f p) (hadm p hp)),
    fun w ↦ ?_⟩
  cases n with
  | top =>
    have hJ : ∀ w', ContDiffOn ℝ ∞ (fun q : α × R2 ↦ iteratedPartialDeriv w' (f q.1) q.2)
        (P ×ˢ univ) := fun w' ↦ hf.joint w'
    change ContDiffOn ℝ ∞ _ _
    refine contDiffOn_infty.2 fun N ↦ ?_
    exact smoothFamN_Kop_aux_main Kop hK hPc hPu hρ hzS xc hxc i N hsm hsupp
      (fun w' ↦ contDiffOn_infty.1 (hJ w') N) w
  | coe N =>
    exact smoothFamN_Kop_aux_main Kop hK hPc hPu hρ hzS xc hxc i N hsm hsupp
        (fun w' ↦ hf.joint w') w

/-- Arithmetic of the sequence `α j β^j` used for the rate Lipschitz bound. -/
theorem rate_lip_aux_seq (α β : ℝ) (hα0 : 0 ≤ α) (hβ1 : 1 ≤ β) (j : ℕ) :
    0 ≤ α * j * β ^ j ∧ α * j * β ^ j ≤ α * ((j + 1 : ℕ) : ℝ) * β ^ (j + 1) ∧
      β * (α * j * β ^ j) + α ≤ α * ((j + 1 : ℕ) : ℝ) * β ^ (j + 1) := by
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ1
  refine ⟨by positivity, ?_, ?_⟩
  · push_cast
    have hb : β ^ j ≤ β ^ (j + 1) := pow_le_pow_right₀ hβ1 (Nat.le_succ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hα0) hb (pow_nonneg hβ0 j)
        (by positivity)
  · push_cast
    have hb1 : 1 ≤ β ^ (j + 1) := one_le_pow₀ hβ1
    have h1 : α * 1 ≤ α * β ^ (j + 1) := mul_le_mul_of_nonneg_left hb1 hα0
    have e1 : α * ((j : ℝ) + 1) * β ^ (j + 1) = β * (α * j * β ^ j) + α * β ^ (j + 1) := by
      rw [pow_succ]; ring
    rw [e1]; linarith

/-- A state whose components are all bounded by `B` has norm at most `B`. -/
theorem tower_field_aux_normE (z : E F) (B : ℝ) (hB : 0 ≤ B) (h1 : |z.1| ≤ B) (h2 : |z.2.1| ≤ B)
    (h3 : |z.2.2.1| ≤ B)
    (h4 : ‖z.2.2.2.1‖ ≤ B) (h5 : ∀ j, ‖z.2.2.2.2.1 j‖ ≤ B)
    (h6 : ∀ i, ‖(z.2.2.2.2.2 i).1‖ ≤ B ∧ ‖(z.2.2.2.2.2 i).2.1‖ ≤ B ∧ ‖(z.2.2.2.2.2 i).2.2‖ ≤ B) :
      ‖z‖ ≤ B := by
  have hn : ∀ (X Y : Type) [NormedAddCommGroup X] [NormedAddCommGroup Y] (p : X × Y), ‖p.1‖ ≤ B →
      ‖p.2‖ ≤ B → ‖p‖ ≤ B :=
    fun X Y _ _ p hp1 hp2 ↦ by rw [Prod.norm_def]; exact max_le hp1 hp2
  refine hn _ _ z (by rw [Real.norm_eq_abs]; exact h1)
      (hn _ _ _ (by rw [Real.norm_eq_abs]; exact h2) (hn _ _ _ (by rw [Real.norm_eq_abs]; exact h3)
    (hn _ _ _ h4 (hn _ _ _ ((pi_norm_le_iff_of_nonneg hB).2 h5)
      ((pi_norm_le_iff_of_nonneg hB).2 fun i ↦ ?_)))))
  obtain ⟨a, b, c⟩ := h6 i
  exact hn _ _ _ a (hn _ _ _ b c)

/-- The undrifted ring amplitude generator has norm at most `|a| + |b|`, is linear in `(a, b)`, and
has explicit matrix entries. -/
theorem tower_field_aux_amp (a b : ℝ) :
    ‖Layer.ampGenRing a b 0‖ ≤ |a| + |b| ∧
    (∀ a' b' : ℝ, Layer.ampGenRing a b 0 - Layer.ampGenRing a' b' 0 =
      Layer.ampGenRing (a - a') (b - b') 0) ∧
    Layer.ampGenRing a b 0 (e 0) 0 = 0 ∧ Layer.ampGenRing a b 0 (e 0) 1 = b ∧
    Layer.ampGenRing a b 0 (e 1) 0 = a ∧ Layer.ampGenRing a b 0 (e 1) 1 = 0 := by
  have happ := fun a b (v : R2) ↦ Layer.ampGenRing_apply a b 0 v
  refine ⟨?_, fun a' b' ↦ ?_, ?_, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    obtain ⟨h0, h1⟩ := happ a b v
    rw [eq_smul_e_add_smul_e (Layer.ampGenRing a b 0 v)]
    refine (BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _).trans ?_
    rw [h0, h1, zero_mul, add_zero, abs_mul, abs_mul]
    have hv0 : |v 0| ≤ ‖v‖ := abs_apply_le_norm v 0
    have hv1 : |v 1| ≤ ‖v‖ := abs_apply_le_norm v 1
    nlinarith [abs_nonneg a, abs_nonneg b]
  · ext v i
    rw [sub_apply, PiLp.sub_apply]
    obtain ⟨h0, h1⟩ := happ a b v
    obtain ⟨h0', h1'⟩ := happ a' b' v
    obtain ⟨g0, g1⟩ := happ (a - a') (b - b') v
    fin_cases i
    · change Layer.ampGenRing a b 0 v 0 - Layer.ampGenRing a' b' 0 v 0 =
          Layer.ampGenRing (a - a') (b - b') 0 v 0
      rw [h0, h0', g0]; ring
    · change Layer.ampGenRing a b 0 v 1 - Layer.ampGenRing a' b' 0 v 1 =
          Layer.ampGenRing (a - a') (b - b') 0 v 1
      rw [h1, h1', g1]; ring
  · rw [(happ a b (e 0)).1]; simp [e]
  · rw [(happ a b (e 0)).2]; simp [e]
  · rw [(happ a b (e 1)).1]; simp [e]
  · rw [(happ a b (e 1)).2]; simp [e]

/-- A linear map of the plane with entries at most `b` has norm at most `4 b`. -/
private theorem tower_field_aux_clmNorm (A : R2 →L[ℝ] R2) (b : ℝ)
    (h : ∀ i j : Fin 2, |A (e j) i| ≤ b) :
    ‖A‖ ≤ 4 * b := by
  have hcol : ∀ j : Fin 2, ‖A (e j)‖ ≤ 2 * b := fun j ↦ by
    rw [eq_smul_e_add_smul_e (A (e j))]
    refine (BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _).trans ?_
    linarith [h 0 j, h 1 j]
  refine (Layer.opNorm_le_norm_apply_e_add _).trans ?_
  linarith [hcol 0, hcol 1]

/-- The entries of the derivative at 0 of a field smooth on the core disc are its first partials. -/
private theorem tower_field_aux_fderiv0 {U : R2 → R2}
    (hU : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ U x q) (Metric.ball (0 : R2) g.R₀)) :
    ∀ j q : Fin 2, fderiv ℝ U 0 (e j) q = iteratedPartialDeriv [j] (fun x ↦ U x q) 0 := by
  intro j q
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) g.R₀ := Metric.mem_ball_self g.R₀_pos
  have hdiff : DifferentiableAt ℝ U 0 :=
    ((contDiffOn_euclidean.2 hU).contDiffAt (Metric.isOpen_ball.mem_nhds h0)).differentiableAt
      (by simp)
  have hc := ((EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt.comp (0 : R2) hdiff.hasFDerivAt).fderiv
  change _ = fderiv ℝ (fun y ↦ U y q) 0 (e j)
  have e1 : (fun y ↦ U y q) = (EuclideanSpace.proj q) ∘ U := rfl
  rw [e1, hc]; rfl

/-- The jet coefficients of `truncJet` are the mixed partials at 0. -/
theorem tower_field_aux_truncJet (k : ℕ) (U : R2 → R2) (m : Fin 2) (p q : ℕ) (h : p + q ≤ k) :
    Analysis.truncJet k U m p q = Analysis.mixedPartial p q (fun x ↦ U x m) 0 := by
  unfold Analysis.truncJet Analysis.vjet; rw [ite_eq_left h]

/-- The frame vector `frameE2` is bounded by 2, 2-Lipschitz and continuous. -/
theorem tower_field_aux_frame :
    (∀ a : ℝ, ‖frameE2 a‖ ≤ 2) ∧ (∀ a b : ℝ, ‖frameE2 a - frameE2 b‖ ≤ 2 * |a - b|) ∧
    Continuous frameE2 := by
  have hc : ∀ a : ℝ, frameE2 a 0 = -Real.sin a ∧ frameE2 a 1 = Real.cos a := fun a ↦ by
    constructor <;> simp [frameE2, e, PiLp.add_apply, PiLp.smul_apply]
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_, ?_⟩
  · rw [eq_smul_e_add_smul_e (frameE2 a)]
    refine (BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _).trans ?_
    rw [(hc a).1, (hc a).2, abs_neg]
    linarith [Real.abs_sin_le_one a, Real.abs_cos_le_one a]
  · rw [eq_smul_e_add_smul_e (frameE2 a - frameE2 b)]
    refine (BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _).trans ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, (hc a).1, (hc a).2, (hc b).1, (hc b).2,
      show -Real.sin a - -Real.sin b = -(Real.sin a - Real.sin b) by ring, abs_neg]
    linarith [Real.abs_sin_sub_sin_le a b, Real.abs_cos_sub_cos_le a b]
  · unfold frameE2
    exact (Real.continuous_sin.neg.smul continuous_const).add
        (Real.continuous_cos.smul continuous_const)

/-- The velocity gradient at 0 is bounded by `4 B` and continuous in time when the first jets
are. -/
theorem tower_field_aux_grad0 {U : ℝ → R2 → R2} {I : Set ℝ}
    (hU : ∀ t ∈ I, ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ U t x q) (Metric.ball (0 : R2) g.R₀))
    {B : ℝ} (hB : ∀ t ∈ I, ∀ (q : Fin 2) (a b : ℕ), a + b ≤ 1 →
      |Analysis.mixedPartial a b (fun x ↦ U t x q) 0| ≤ B)
    (hc : ∀ (q : Fin 2) (a b : ℕ), a + b ≤ 1 →
      ContinuousOn (fun t ↦ Analysis.mixedPartial a b (fun x ↦ U t x q) 0) I) :
    (∀ t ∈ I, ‖fderiv ℝ (U t) 0‖ ≤ 4 * B) ∧ ContinuousOn (fun t ↦ fderiv ℝ (U t) 0) I := by
  have hent : ∀ t ∈ I, ∀ j q : Fin 2, fderiv ℝ (U t) 0 (e j) q =
      iteratedPartialDeriv [j] (fun x ↦ U t x q) 0 :=
    fun t ht ↦ tower_field_aux_fderiv0 (g := g) (hU t ht)
  have hw : ∀ j : Fin 2, ∃ a b : ℕ, a + b ≤ 1 ∧ ∀ (f : R2 → ℝ), iteratedPartialDeriv [j] f 0 =
      Analysis.mixedPartial a b f 0 := by
    intro j; fin_cases j
    · exact ⟨1, 0, by norm_num, fun f ↦ rfl⟩
    · exact ⟨0, 1, by norm_num, fun f ↦ rfl⟩
  constructor
  · intro t ht
    refine tower_field_aux_clmNorm _ B fun q j ↦ ?_
    obtain ⟨a, b, hab, hf⟩ := hw j
    rw [hent t ht j q, hf]; exact hB t ht q a b hab
  · refine Evolution.Tower.tower_field_aux_clm_cont fun q j ↦ ?_
    obtain ⟨a, b, hab, hf⟩ := hw j
    refine (hc q a b hab).congr fun t ht ↦ ?_
    change fderiv ℝ (U t) 0 (e j) q = _
    rw [hent t ht j q, hf]

end Evolution
end Ring
end EulerBlowup
