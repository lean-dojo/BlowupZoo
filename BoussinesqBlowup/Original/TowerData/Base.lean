/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Objects
import BoussinesqBlowup.Original.TowerData.State
import BoussinesqBlowup.Original.Hypotheses
public import BoussinesqBlowup.Original.TowerData.RunClass
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Tactic.Echelon.Zsqrtd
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
# The base of the tower and the analytic rows

The base layer of a tower and the conditions `BaseOK` that fix it: the base plane wave turned by the
stirrer angle, the normalisation `κ A0 = 1e5`, a stirrer at rest during the free growth of layer 1,
and the parameters of layer 1. `baseParamsOf` gives the base parameters the construction uses.

We also state the analytic rows as propositions: `BackgroundGaugeRows` and `TaylorRows`
bound the jets of a background from the jets of the layers below it, `R1primeRow` gives the site jet
bounds of a layer, and `CrossRow` bounds the cross shear of a layer. Theorem H takes them as
hypotheses and chapters 07 and 13 prove them.
-/

public section

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The rotation of the plane by the angle `a`. -/
@[expose] def rot (a : ℝ) (x : R2) : R2 :=
  (Real.cos a * x 0 - Real.sin a * x 1) • e 0 + (Real.sin a * x 0 + Real.cos a * x 1) • e 1

namespace TowerData

variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The stream function of the base layer at time `t`: the cosine wave of frequency `N0` along the
base wave vector, scaled by `-Om0 / N0^2` and cut off by `χ0` in the frame turned by `ψ`. -/
@[expose] def basePsi (t' : ℝ) (x : R2) : ℝ :=
  -(T.Om0 t' / T.base.N0 ^ 2) * Real.cos (inner ℝ (T.xi 0 t') x) * Pr.χ0 (rot (-(T.ψ t')) x)

/-- The base conditions of a tower: time starts at `0`, the stirrer starts at rest and stays at `0`
during the free growth of layer 1, `κ A0 = 1e5`, the base layer is the cut off plane wave turned by
`ψ`, layer 1 has `β = 1/80` and the base steering, and grows freely as `cosh` and `sinh` until its
manoeuvre starts. -/
structure BaseOK : Prop where
  /-- The first stage starts at time `0`. -/
  t_zero : T.t 0 = 0
  /-- The stirrer starts at rest. -/
  rest : T.ψ 0 = 0 ∧ derivWithin T.ψ (Icc 0 (T.t 1)) 0 = 0
  /-- The stirrer does not move during the free window. -/
  free_window : ∀ t' ∈ Icc 0 (T.base.firstFreeLength / Real.sqrt (κ * T.base.A0)), T.ψ t' = 0
  /-- The normalisation `κ A₀ = 1e5`. -/
  normalisation : κ * T.base.A0 = 1e5
  /-- The base frequency is at least `sqrt(κ A₀) / 2`. -/
  N0_ge : Real.sqrt (κ * T.base.A0) / 2 ≤ T.base.N0
  /-- The base temperature is the cut off plane wave turned by `ψ`. -/
  theta0 : ∀ t', 0 ≤ t' → ∀ x,
    T.θL 0 t' x = T.base.Theta0 * Real.sin (inner ℝ (T.xi 0 t') x) * Pr.χ0 (rot (-(T.ψ t')) x)
  /-- The base velocity is `∇^⊥` of the base stream function. -/
  u0 : ∀ t', 0 ≤ t' → ∀ x, T.uL 0 t' x = perpGrad (T.basePsi t') x
  /-- The base vorticity is the curl of the base velocity. -/
  om0 : ∀ t', 0 ≤ t' → ∀ x, T.omL 0 t' x = curl2 (T.uL 0 t') x
  /-- The first layer has `β = 1/80`. -/
  beta1 : (T.P 1).β = 1 / 80
  /-- The first layer has steering constant `0.45 / sqrt 2`. -/
  steer1 : (T.P 1).steer = 0.45 / Real.sqrt 2
  /-- The first layer's amplitude unit is `κ A₀`. -/
  units1 : (T.P 1).aPrev = κ * T.base.A0
  /-- The first manoeuvre starts at the end of the free window. -/
  manStart1 : T.manStart 1 = T.base.firstFreeLength / Real.sqrt (κ * T.base.A0)
  /-- During the free window the first layer grows like `cosh` and `sinh` of `sqrt(κ A₀) t`. -/
  free_growth : ∀ t' ∈ Icc 0 (T.manStart 1),
    T.growth 1 t' = Real.cosh (Real.sqrt (κ * T.base.A0) * t') ∧
    T.whatD 1 t' = Real.sinh (Real.sqrt (κ * T.base.A0) * t')

end TowerData

/-- The background gauge row: for a layer `m` above threshold, with the stirrer, the base vorticity
and the older layers obeying their size, support, jet and frequency bounds, the background of layer
`m` has jets on the disc of radius `2` at most `(L ^ Cg β)^(k + 1)` with `L = log N m`, and
satisfies the global hypotheses of chapter 07 with `K.P = L ^ Cg β`. -/
@[expose] def BackgroundGaugeRows {κ : ℝ} {Pr : Profiles} (Cg Nrow : ℝ → ℝ) : Prop :=
  ∀ (T' : TowerData κ Pr) (m : ℕ) (t' : ℝ), 1 ≤ m → T'.BaseOK →
    let kmax := (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2)
    let L := Real.log (T'.N m)
    Nrow (T'.P m).β ≤ T'.N m → 0 < (T'.P m).β → (T'.P m).β ≤ 1 / 80 → 0 ≤ T'.tIn m →
    (2 ≤ L ∧ T'.base.N0 ≤ L ∧ T'.base.A0 ≤ L ∧ Real.sqrt (κ * T'.base.A0) ≤ L ∧
      ∀ u ∈ Icc (T'.tIn m) t', |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0)) →
    (∀ u ∈ Icc (T'.tIn m) t', |deriv T'.ψ u| ≤ L) →
    (∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.tIn m) t',
      1 ≤ (T'.bg i u).Aflat ∧
      tsupport (T'.θL i u) ⊆ Metric.closedBall (0 : R2) L ∧ tsupport (T'.omL i u) ⊆
        Metric.closedBall (0 : R2) L ∧
      ∀ k ≤ kmax,
        Analysis.cnorm k (T'.θL i u) ≤ ENNReal.ofReal
          (CszOf Pr (T'.P i).β (Cg (T'.P i).β) k * Real.log (T'.N i) ^ CszOf Pr (T'.P i).β
            (Cg (T'.P i).β) k *
            (T'.P i).thetaPark * T'.N i ^ (k : ℝ)) ∧
        Analysis.cnorm k (T'.omL i u) ≤ ENNReal.ofReal
          (CszOf Pr (T'.P i).β (Cg (T'.P i).β) k * Real.log (T'.N i) ^ CszOf Pr (T'.P i).β
            (Cg (T'.P i).β) k *
            (T'.bg i u).nu κ (T'.N i) * (T'.P i).thetaPark * T'.N i ^ (k : ℝ))) →
    (∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.tIn m) t',
      T'.uL i u = biotSavart (T'.omL i u) ∧ ContDiff ℝ ∞ (T'.omL i u) ∧ ContDiff ℝ ∞ (T'.θL i u)) →
    PotentialTheoryR2 →
    (∀ i, 1 ≤ i → i < m → Real.exp 1 ≤ T'.N i ∧ Nrow (T'.P i).β ≤ T'.N i ∧
      T'.N i ≤ (L / (2 * (T'.P (i + 1)).β)) ^ (4 / (T'.P i).β) ∧ T'.N i ^ 2 ≤ T'.N (i + 1) ∧
      0 < (T'.P i).β ∧ (T'.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T'.P i).β = 2 ^ h * (T'.P m).β) →
    (∀ u ∈ Icc (T'.tIn m) t', ∀ k ≤ kmax,
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ (T'.bg m t').U u x i) ≤
        ENNReal.ofReal ((L ^ Cg (T'.P m).β) ^ (k + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.bg m t').Th u) ≤
        ENNReal.ofReal ((L ^ Cg (T'.P m).β) ^ (k + 1))) ∧
    (∀ K : S4Const, K.P = L ^ Cg (T'.P m).β → Layer.S4GlobalHyp (T'.bg m t') (T'.P m) K)

/-- The Taylor row: under the hypotheses of `BackgroundGaugeRows`, the jets of the background
velocity and temperature of layer `m` on the disc of radius `2` are at most `(L ^ Ct β)^(k + 1)`. -/
@[expose] def TaylorRows {κ : ℝ} {Pr : Profiles} (Cg Ct Nrow : ℝ → ℝ) : Prop :=
  ∀ (T' : TowerData κ Pr) (m : ℕ) (t' : ℝ), 1 ≤ m → T'.BaseOK →
    let kmax := (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2)
    let L := Real.log (T'.N m)
    Nrow (T'.P m).β ≤ T'.N m → 0 < (T'.P m).β → (T'.P m).β ≤ 1 / 80 → 0 ≤ T'.tIn m →
    (2 ≤ L ∧ T'.base.N0 ≤ L ∧ T'.base.A0 ≤ L ∧ Real.sqrt (κ * T'.base.A0) ≤ L ∧
      ∀ u ∈ Icc (T'.tIn m) t', |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0)) →
    (∀ u ∈ Icc (T'.tIn m) t', |deriv T'.ψ u| ≤ L) →
    (∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.tIn m) t',
      1 ≤ (T'.bg i u).Aflat ∧
      tsupport (T'.θL i u) ⊆ Metric.closedBall (0 : R2) L ∧ tsupport (T'.omL i u) ⊆
        Metric.closedBall (0 : R2) L ∧
      ∀ k ≤ kmax,
        Analysis.cnorm k (T'.θL i u) ≤ ENNReal.ofReal
          (CszOf Pr (T'.P i).β (Cg (T'.P i).β) k * Real.log (T'.N i) ^ CszOf Pr (T'.P i).β
            (Cg (T'.P i).β) k *
            (T'.P i).thetaPark * T'.N i ^ (k : ℝ)) ∧
        Analysis.cnorm k (T'.omL i u) ≤ ENNReal.ofReal
          (CszOf Pr (T'.P i).β (Cg (T'.P i).β) k * Real.log (T'.N i) ^ CszOf Pr (T'.P i).β
            (Cg (T'.P i).β) k *
            (T'.bg i u).nu κ (T'.N i) * (T'.P i).thetaPark * T'.N i ^ (k : ℝ))) →
    (∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.tIn m) t',
      T'.uL i u = biotSavart (T'.omL i u) ∧ ContDiff ℝ ∞ (T'.omL i u) ∧ ContDiff ℝ ∞ (T'.θL i u)) →
    PotentialTheoryR2 →
    (∀ i, 1 ≤ i → i < m → Real.exp 1 ≤ T'.N i ∧ Nrow (T'.P i).β ≤ T'.N i ∧
      T'.N i ≤ (L / (2 * (T'.P (i + 1)).β)) ^ (4 / (T'.P i).β) ∧ T'.N i ^ 2 ≤ T'.N (i + 1) ∧
      0 < (T'.P i).β ∧ (T'.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T'.P i).β = 2 ^ h * (T'.P m).β) →
    ∀ u ∈ Icc (T'.tIn m) t', ∀ k ≤ kmax,
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ (T'.bg m t').U u x i) ≤
        ENNReal.ofReal ((L ^ Ct (T'.P m).β) ^ (k + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.bg m t').Th u) ≤
        ENNReal.ofReal ((L ^ Ct (T'.P m).β) ^ (k + 1))

/-- The site jet row: a built layer realised by a recipe that satisfies the stage hypotheses, with
its vorticity amplitude at most `3.3 sigmaFlat` and its gauge bounds, has site jet bounds with the
error sizes `epsJ Cε`. -/
@[expose] def R1primeRow {κ : ℝ} {Pr : Profiles} (Cg Cε Nrow : ℝ → ℝ) : Prop :=
  ∀ (T' : TowerData κ Pr) (i : ℕ) (s t' : ℝ) (R : RecipeKin κ (T'.P i).M (T'.bg i s)) (K : S4Const),
    1 ≤ i → 0 < (T'.P i).β → (T'.P i).β ≤ 1 / 80 → Nrow (T'.P i).β ≤ T'.N i → 0 < T'.N (i - 1) →
    t' ∈ Icc (T'.tIn i) s → T'.tIn i + (T'.N (i - 1))⁻¹ ≤ t' → T'.IsKinOn i s R →
    S4Hyp R (T'.P i) K →
    GaugeHyp κ (T'.P i) (T'.bg i s) K (T'.N (i - 1)) (Cg (T'.P i).β) →
    Layer.S4GlobalHyp (T'.bg i s) (T'.P i) K →
    Layer.AmpBound (T'.P i) R → PotentialTheoryR2 →
    (∀ x, T'.θL i t' x = Layer.thetaLayer Pr (T'.P i) R (T'.N (i - 1)) t' x) →
    (T'.uL i t' = Layer.uLayer Pr (T'.P i) R (T'.N (i - 1)) t') →
    (∀ x, T'.omL i t' x = Layer.omegaLayer Pr (T'.P i) R (T'.N (i - 1)) t' x) →
    |T'.Omega i t'| ≤ 3.3 * T'.sigmaFlat i →
    (T'.bg i s).nu κ (T'.N i) * |T'.Theta i t'| ≤ T'.N i ^ ((T'.P i).β / 2) * T'.gaugeJ Cg i *
        T'.sigmaFlat i →
    (T'.bg i s).sigma κ ≤ T'.gaugeJ Cg i * T'.sigmaFlat i →
    SiteJetBounds T' (T'.epsJ Cε) i t'

/-- The cross shear row: above the threshold `NStar`, the velocity of a layer sheared along its own
unit wave vector `ξ̂` and read against `ξ̂^⊥` at the origin is at most
`N^(-(1 - 2β)) ν N growth θseed`. -/
@[expose] def CrossRow {Pr : Profiles} (Cg NStar : ℝ → ℝ) : Prop :=
  ∀ (p : LayerParams), 0 < p.β → NStar p.β ≤ p.N →
    ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev (Cg p.β) → S4Hyp R p K → Layer.AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        |inner ℝ (‖R.xi p.N t‖⁻¹ • R.xi p.N t)
            ((fderiv ℝ (Layer.uLayer Pr p R Nprev t) 0) (perp (‖R.xi p.N t‖⁻¹ • R.xi p.N t)))| ≤
          p.N ^ (-(1 - 2 * p.β)) * (B.nu κ p.N * (R.growth t * p.thetaSeed))

/-- The base parameters of the construction: `N0 = sqrt 1e5`, `A0 = 1e5 / κ` and the free growth
length `L`. -/
@[expose]
def baseParamsOf (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 0 < L) : BaseParams where
  N0 := Real.sqrt 1e5
  A0 := 1e5 / κ
  firstFreeLength := L
  N0_pos := Real.sqrt_pos.mpr (by norm_num)
  A0_ge := by rw [le_div_iff₀ hκ]; linarith
  firstFreeLength_pos := hL

end Tower
end BoussinesqBlowup
