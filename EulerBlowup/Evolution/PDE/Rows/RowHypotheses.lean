/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Stage.LayerForce
import EulerBlowup.Layer.Stage.NodeLip

import EulerBlowup.Geometry.Objects
import EulerBlowup.Geometry.Merid
import EulerBlowup.Layer.Phase
import EulerBlowup.Layer.Amplitude
import EulerBlowup.Layer.Iteration
import EulerBlowup.Layer.Recipe.Smoothness
import EulerBlowup.Layer.Force.Regularity
public import EulerBlowup.Layer.Stage.Output
public import EulerBlowup.TowerData.ReducedLayer
import BoussinesqBlowup.ReducedSystem.LandingWindows
import CAS.CEGA
import BoussinesqBlowup.TowerEstimates.PDE.SiteJet
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The row hypotheses and the `R1'` row

We define the constants of the ring layer proposition (`CszRingOf`, `CshRingOf`, `NvlCRingOf`,
`censusRoom`), the stage sizes and the hypotheses of the partial differential equation rows of the
ring (`StageSizesAtRing`, `RowAnteRing`, `BackgroundGaugeRowsRing`, `R1primeRowRing`). The `R1'`
row holds above a threshold (`R1primeRowRing_above`), from the swirl gradient of a landed layer at
its node, and persists when the jet exponent increases (`R1primeRowRing_mono_Ceps`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

section Constants
variable (g : RingGeom) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (Pr : Layer.Profiles) (β Cg : ℝ)
  (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)

/-- Size constants of the ring layer proposition `Layer.exists_stageOutputRing` for exponent `β` and
gauge `Cg`. -/
@[expose] def CszRingOf : ℕ → ℝ :=
  Classical.choose (Classical.choose_spec
      (Layer.exists_stageOutputRing g K hK Pr β (max Cg 0) (le_max_right Cg 0) χ₀ hχ))

/-- Shear constant of the ring layer proposition `Layer.exists_stageOutputRing`. -/
@[expose] def CshRingOf : ℝ :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Layer.exists_stageOutputRing g K hK Pr β (max Cg 0)
      (le_max_right Cg 0) χ₀ hχ)))

/-- Constant of the node Lipschitz bound `Layer.vLayer_nodeLip_struct_ring` for the layer velocity.
-/
@[expose] def NvlCRingOf : ℝ :=
  Classical.choose (Classical.choose_spec
    (show ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
        (Kc : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R Kc Nprev (max Cg 0) → Layer.AmpBound p R →
      ∀ u ∈ Icc B.tIn B.τ,
        |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed u| ≤
            C * Real.log p.N ^ C * (p.N ^ p.β * p.gauge (max Cg 0)) ∧
        ‖Layer.vLayer K Pr p R Nprev χ₀ u 0‖ ≤
            C * Real.log p.N ^ C * (p.N ^ p.β * p.gauge (max Cg 0)) * p.N ^ (-2 + p.β) ∧
        (∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
          |inner ℝ ((‖R.xi p.N u‖)⁻¹ • R.xi p.N u) (Layer.vLayer K Pr p R Nprev χ₀ u d)| ≤
            C * Real.log p.N ^ C * (p.N ^ p.β * p.gauge (max Cg 0)) * p.N ^ (-2 : ℝ)) ∧
        (∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
          ‖Layer.vLayer K Pr p R Nprev χ₀ u d - Layer.vLayer K Pr p R Nprev χ₀ u 0 +
              R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed u • Layer.shearCLM (R.xi p.N u) d‖ ≤
            C * Real.log p.N ^ C * (p.N ^ p.β * p.gauge (max Cg 0)) *
              (p.N ^ (-(2 * p.β)) * ‖d‖ + p.N * ‖d‖ ^ 2)) from by
      exact Layer.vLayer_nodeLip_struct_ring g K hK Pr β (max Cg 0) (le_max_right Cg 0) χ₀ hχ))

end Constants

/-- Gauge exponent with room for the census: `Cr β` plus logarithmic allowances for the shear
constant and the node Lipschitz constant, plus 4. -/
@[expose]
def censusRoom (g : RingGeom) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (Pr : Layer.Profiles)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (Cr : ℝ → ℝ) : ℝ → ℝ := fun β ↦
  Cr β
    + (max 0 (CshRingOf g K hK Pr β (Cr β) χ₀ hχ) +
      Real.logb 4 (max 1 (CshRingOf g K hK Pr β (Cr β) χ₀ hχ)))
    + (max 0 (NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ) +
      Real.logb 4 (max 1 (6 * NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ)))
    + 4

namespace TowerData

variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (T : Tower.TowerData g κc Pr)

/-- Stage sizes of layer `m` up to `s`: a recipe with the tower kinematics whose ring stage output
holds with the size constants `CszRingOf` and shear constant `CshRingOf`, with the layer fields of
the tower equal to the recipe's fields read at offsets from node `m`, and smooth. -/
@[expose] def StageSizesAtRing (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (Cg : ℝ → ℝ) (m : ℕ) (s : ℝ) : Prop :=
  ∃ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R ∧
    ∃ tv : ℝ,
      Layer.StageOutputRing K Pr (T.pl.P m) (T.nbg m s) R (T.pl.N (m - 1)) χ₀ tv (T.pl.t m)
        (CszRingOf g K hK Pr (T.pl.P m).β (Cg (T.pl.P m).β) χ₀ hχ)
          (CshRingOf g K hK Pr (T.pl.P m).β (Cg (T.pl.P m).β) χ₀ hχ) ∧
      (T.pl.t m ≤ s → Layer.sigmaNext κc Pr (T.pl.P m) R (T.pl.N (m - 1))
        (T.pl.t m) = T.pl.sigmaFlat m) ∧
      (1 ≤ m → ∀ t' ∈ Icc (T.pl.tIn m) s,
        T.pl.Omega m t' =
          Tower.TowerData.sgnAmp * Real.exp (-(T.nbg m s).imu t') *
            R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
              (T.pl.P m).thetaSeed t') ∧
      (∀ t' ∈ Icc (T.pl.tIn m) s, ∀ x, T.pl.θL m t' x =
        Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) t' (x - T.nodeRel m t')) ∧
      (∀ t' ∈ Icc (T.pl.tIn m) s, ∀ x,
        T.pl.omL m t' x = Layer.omegaLayerR Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t'
          (x - T.nodeRel m t')) ∧
      (∀ t' ∈ Icc (T.pl.tIn m) s, ∀ x, T.pl.uL m t' x =
        Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t' (x - T.nodeRel m t')) ∧
      (∀ t' ∈ Icc (T.pl.tIn m) s,
        ContDiff ℝ ∞ (Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) t') ∧
        ContDiff ℝ ∞ (Layer.omegaLayerR Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t') ∧
        ContDiffOn ℝ ∞ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t')
          (Layer.halfPlaneN g ((T.nbg m s).xc t')))

end TowerData

namespace TowerData

variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (T' : Tower.TowerData g κc Pr)

/-- Antecedents of a background row for layer `m` of a run `T'` at time `t'`: the run data and
exponents, the node kinematics, node bounds for the older layers and the base, the node offset of
layer `m`, gauges at most `N^(β/4)`, the centre and node `m` within `R₀/4`, a continuous centre
velocity and the distance bound. -/
@[expose] def RowAnteRing (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (steer : Tower.TowerData g κc Pr → ℝ → Prop) (Cr Cg Nrow : ℝ → ℝ)
    (b : RingBaseParams g) (k m : ℕ)
    (t' : ℝ) : Prop :=
  let kmax := (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2)
  let L := Real.log (T'.pl.N m)
  1 ≤ m ∧ T'.BaseOKRing Cg b ∧ Nrow (T'.pl.P m).β ≤ T'.pl.N m ∧ 0 < (T'.pl.P m).β ∧
    (T'.pl.P m).β ≤ 1 / 80 ∧
  0 ≤ T'.pl.tIn m ∧ (∀ i, i < m → T'.pl.tIn i ≤ T'.pl.tIn m) ∧
  (2 ≤ L ∧ T'.pl.base.N0 ≤ L ∧ T'.pl.base.A0 ≤ L ∧ Real.sqrt (κc * T'.pl.base.A0) ≤
    L ∧ b.Gbar0 ≤ L ∧
    g.r₀ ≤ L ∧ g.r₀⁻¹ ≤ L ∧ ∀ u ∈ Icc (T'.pl.tIn m) t', |T'.pl.Om0 u| ≤
      3.3 * Real.sqrt (κc * T'.pl.base.A0)) ∧
  (∀ u ∈ Icc (T'.pl.tIn m) t', |deriv T'.pl.ψ u| ≤ L) ∧ steer T' t' ∧
  (∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.pl.tIn m) t',
    1 ≤ (T'.nbg i u).Aflat ∧
    tsupport (T'.pl.θL i u) ⊆ Metric.closedBall (0 : R2) g.R₀ ∧ tsupport (T'.pl.omL i u) ⊆
      Metric.closedBall (0 : R2) g.R₀ ∧
    ContDiff ℝ ∞ (T'.pl.omL i u) ∧ ContDiff ℝ ∞ (T'.pl.θL i u) ∧
    ∀ k ≤ kmax,
      Analysis.cnorm k (T'.pl.θL i u) ≤ ENNReal.ofReal
        (CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ k *
            Real.log (T'.pl.N i) ^ CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ k *
          (T'.pl.P i).thetaPark * T'.pl.N i ^ (k : ℝ)) ∧
      Analysis.cnorm k (T'.pl.omL i u) ≤ ENNReal.ofReal
        (CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ k *
            Real.log (T'.pl.N i) ^ CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ k *
          (T'.nbg i u).nu κc (T'.pl.N i) * (T'.pl.P i).thetaPark * T'.pl.N i ^ (k : ℝ))) ∧
  T'.UsesKOn K (m - 1) t' ∧
  (∀ i, 1 ≤ i → i < m → Real.exp 1 ≤ T'.pl.N i ∧ Nrow (T'.pl.P i).β ≤ T'.pl.N i ∧
    T'.pl.N i ≤ (L / (2 * (T'.pl.P (i + 1)).β)) ^ (4 / (T'.pl.P i).β) ∧
    T'.pl.N i ^ 2 ≤ T'.pl.N (i + 1) ∧
    0 < (T'.pl.P i).β ∧ (T'.pl.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T'.pl.P i).β = 2 ^ h * (T'.pl.P m).β) ∧
  m ≤ k + 1 ∧ T'.NodeKinematics k t' ∧ (∀ j, 1 ≤ j → j < m → T'.Lnode Cg j (T'.pl.tIn j) t') ∧
    T'.Lnode0 Cg 0 t' ∧
  (∀ u ∈ Icc (T'.pl.tIn m) t', ‖T'.nodeRel m u‖ ≤
    T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cg m) ∧
  (∀ β, Cr β ≤ Cg β) ∧ (∀ j, 1 ≤ j → j ≤ m → T'.gaugeL Cg j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4)) ∧
  (∀ u ∈ Icc 0 t', ‖T'.xc u‖ ≤ g.R₀ / 4) ∧ (∀ u ∈ Icc (T'.pl.tIn m) t', ‖T'.node m u‖ ≤ g.R₀ / 4) ∧
    ContinuousOn T'.xcDot (Icc 0 t') ∧
  (∀ u ∈ Icc 0 t', T'.dTot 0 u ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cg 1)

end TowerData

/-- Background gauge rows: whenever the antecedents hold, the node background of layer `m` has `C^k`
norms of velocity, swirl and vorticity at most `P^(k+1)` on the ball of radius 2, satisfies the
global recipe hypotheses with constant `P`, and has `r₀, 1/r₀ ≤ P` and `|μ| ≤ P`. -/
@[expose] def BackgroundGaugeRowsRing (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (steer : Tower.TowerData g κc Pr → ℝ → Prop)
    (b : RingBaseParams g) (Cr Nrow : ℝ → ℝ) : Prop :=
  ∀ (T' : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ) (k m : ℕ) (t' : ℝ),
    T'.RowAnteRing K hK χ₀ hχ steer Cr Cg Nrow b k m t' →
    let kmax := (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2)
    let P := Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β
    (∀ u ∈ Icc (T'.pl.tIn m) t', ∀ k ≤ kmax,
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩
        Layer.halfPlaneN g ((T'.nbg m t').xc u)) k
          (fun x ↦ (T'.nbg m t').U u x i) ≤ ENNReal.ofReal (P ^ (k + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.nbg m t').Th u) ≤
        ENNReal.ofReal (P ^ (k + 1)) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg m t').xc u)) k
        ((T'.nbg m t').Om u) ≤
        ENNReal.ofReal (P ^ (k + 1))) ∧
    (∀ Kc : Layer.S4Const, Kc.P = P → Layer.S4GlobalHypRing (T'.nbg m t') (T'.pl.P m) Kc) ∧
    (g.r₀ ≤ P ∧ g.r₀⁻¹ ≤ P ∧ ∀ u ∈ Icc (T'.pl.tIn m) t', |(T'.nbg m t').mu u| ≤ P)

/-- The `R1'` row: a landed layer `i` with bounded shear, amplitude and rate and with its node
bounds at `t'` satisfies the ring site jet bounds with tolerance `epsJRing Cε`. -/
@[expose] def R1primeRowRing (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (Cr Cε Nrow : ℝ → ℝ) : Prop :=
  ∀ (T' : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ) (i : ℕ) (s t' : ℝ) (R : Layer.NodeRecipeKin κc
    (T'.pl.P i).M (T'.nbg i s))
    (Kc : Layer.S4Const),
    1 ≤ i → 0 < (T'.pl.P i).β → (T'.pl.P i).β ≤ 1 / 80 → Nrow (T'.pl.P i).β ≤ T'.pl.N i →
    0 < T'.pl.N (i - 1) →
    (∀ β, Cr β ≤ Cg β) → T'.gaugeL Cg i ≤ T'.pl.N i ^ ((T'.pl.P i).β / 4) →
    t' ∈ Icc (T'.pl.tIn i) s → T'.pl.tIn i + (T'.pl.N (i - 1))⁻¹ ≤ t' → T'.IsKinOnRing i s R →
    Layer.RecipeHyp (T'.pl.P i) R Kc (T'.pl.N (i - 1)) (Cr (T'.pl.P i).β) →
    Layer.S4GlobalHypRing (T'.nbg i s) (T'.pl.P i) Kc → Layer.AmpBound (T'.pl.P i) R →
    T'.StageSizesAtRing K hK χ₀ hχ Cr i s →
    (∃ ε : ℝ, ε ≤ 1e-5 ∧ Layer.DressHyp R ε) →
    (∀ u ∈ Icc (T'.pl.tIn i) s, HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc u)) →
    T'.node i (T'.pl.tIn i) = T'.xc (T'.pl.tIn i) →
    ‖T'.nodeRel i t'‖ ≤ T'.pl.N i ^ (-2 + 9 / 4 * (T'.pl.P i).β) →
    Real.exp ((T'.nbg i s).imu t') = T'.conjFactor i t' →
    (∀ x, T'.pl.θL i t' x = Layer.gamLayer Pr (T'.pl.P i) R (T'.pl.N (i - 1)) t'
      (x - T'.nodeRel i t')) →
    (∀ x, T'.pl.uL i t' x = Layer.vLayer K Pr (T'.pl.P i) R (T'.pl.N (i - 1)) χ₀ t'
      (x - T'.nodeRel i t')) →
    (∀ x, T'.pl.omL i t' x = Layer.omegaLayerR Pr (T'.pl.P i) R (T'.pl.N (i - 1)) χ₀ t'
      (x - T'.nodeRel i t')) →
    T'.pl.t i ≤ t' →
    |T'.pl.Omega i t'| ≤ 3.3 * T'.pl.sigmaFlat i →
    (T'.nbg i s).nu κc (T'.pl.N i) * |T'.pl.Theta i t'| ≤
        T'.pl.N i ^ ((T'.pl.P i).β / 2) * T'.pl.gaugeJ Cr i * T'.pl.sigmaFlat i →
    (T'.nbg i s).sigma κc ≤ T'.pl.gaugeJ Cr i * T'.pl.sigmaFlat i →
    T'.Lnode Cg i t' t' →
    SiteJetBoundsRing T' (T'.epsJRing Cε) i t'

/-- Adding a function with zero derivative at `x` does not change the derivative there. -/
theorem fderiv_add_of_hasFDerivAt_zero {f h : R2 → ℝ} {x : R2}
    (hf : HasFDerivAt f (0 : R2 →L[ℝ] ℝ) x) :
    fderiv ℝ (fun y ↦ f y + h y) x = fderiv ℝ h x := by
  by_cases hh : DifferentiableAt ℝ h x
  · rw [show (fun y ↦ f y + h y) = f + h from rfl,
        fderiv_add hf.differentiableAt hh, hf.fderiv, zero_add]
  · have hfh : ¬ DifferentiableAt ℝ (fun y ↦ f y + h y) x := by
      intro hd
      apply hh
      exact (hd.sub hf.differentiableAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by simp)
    rw [fderiv_zero_of_not_differentiableAt hfh, fderiv_zero_of_not_differentiableAt hh]

/-- For a node born at the centre, the frequency rate `ν` of the node background of layer `i` is the
planar `ν_i`. -/
private theorem R1primeRowRing_above_s_pot_0_aux_nu {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : Tower.TowerData g κc Pr)
    (i : ℕ) (hi : 1 ≤ i) (s : ℝ) (hs : T'.pl.tIn i ≤ s)
    (hflat : HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc (T'.pl.tIn i)))
    (hins : T'.node i (T'.pl.tIn i) = T'.xc (T'.pl.tIn i)) :
    (T'.nbg i s).nu κc (T'.pl.P i).N = T'.pl.nu i := by
  have hi0 : i ≠ 0 := by omega
  have hN : T'.pl.N i = (T'.pl.P i).N := by simp [Tower.TowerData.N, hi0]
  have hGS : HasFDerivAt (T'.GamBarS (T'.pl.tIn i)) (0 : R2 →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (fun x : R2 ↦ T'.xc (T'.pl.tIn i) + x) (ContinuousLinearMap.id ℝ R2) 0 :=
      (hasFDerivAt_id (0 : R2)).const_add _
    have h2 : HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc (T'.pl.tIn i) + 0) := by rwa [add_zero]
    have h3 := h2.comp (0 : R2) h1
    rw [ContinuousLinearMap.zero_comp] at h3
    exact h3
  have hrel : T'.nodeRel i (T'.pl.tIn i) = 0 := by
    unfold Tower.TowerData.nodeRel; rw [hins, sub_self]
  have hTh : (T'.nbg i s).Th (T'.pl.tIn i) = T'.GamFlat i (T'.pl.tIn i) := by
    funext x
    change T'.GamFlat i (min (T'.pl.tIn i) s)
        (T'.nodeRel i (max (min (T'.pl.tIn i) s) (T'.pl.tIn i)) + x) = _
    rw [min_eq_left hs, max_self, hrel, zero_add]
  have hpd : ∀ j : Fin 2, pd j ((T'.nbg i s).Th (T'.pl.tIn i)) 0 =
      pd j ((T'.pl.bg i (T'.pl.tIn i)).Th (T'.pl.tIn i)) 0 := by
    intro j
    rw [hTh]
    change pd j (T'.GamFlat i (T'.pl.tIn i)) 0 =
        pd j (T'.pl.Thlt i (min (T'.pl.tIn i) (T'.pl.tIn i))) 0
    rw [min_self]
    unfold pd Tower.TowerData.GamFlat Tower.TowerData.Thlt
    rw [fderiv_add_of_hasFDerivAt_zero hGS]
  have hA : (T'.nbg i s).Aflat = T'.pl.Aflat4 i := by
    change ‖(T'.nbg i s).G (T'.pl.tIn i)‖ = ‖(T'.pl.bg i (T'.pl.tIn i)).G (T'.pl.tIn i)‖
    simp only [Layer.Background.G, hpd]
  unfold Layer.Background.nu Tower.TowerData.nu
  rw [hA, hN]

/-- For a dressed recipe the accumulated stretching is at most `10⁻⁷`. -/
theorem R1primeRowRing_above_s_pot_0_aux_imu {g : RingGeom} {κ : ℝ} {M : ℕ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) {ε : ℝ} (hD : Layer.DressHyp R ε) {t' : ℝ}
    (ht' : t' ∈ Icc B.tIn B.τ) :
    |B.imu t'| ≤ 1e-7 := by
  unfold Layer.NodeBackground.imu
  have h1 := intervalIntegral.abs_integral_le_integral_abs (f := B.mu) (μ := volume) ht'.1
  have h2 : ∫ s in B.tIn..t', |B.mu s| ≤ ∫ s in B.tIn..B.τ, |B.mu s| :=
    intervalIntegral.integral_mono_interval le_rfl ht'.1 ht'.2
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hD.mu_int.abs
  linarith [hD.mu_small]

/-- Absorbing the shear constant into the gauge:
`C_sh (log N)^(C_sh) N^(-2β) A ≤ N^(-3β/2) (log N)^C A`. -/
private theorem R1primeRowRing_above_s_pot_0_aux_absorbθ {Csh C β N A : ℝ}
    (hC : Csh ≤ C) (hA : 0 ≤ A)
    (hN : Real.exp 1 ≤ N) (hgap : max Csh 0 ≤ N ^ (β / 2)) :
    Csh * Real.log N ^ Csh * N ^ (-(2 * β)) * A ≤ N ^ (-(3 * β / 2)) * Real.log N ^ C * A := by
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL : 1 ≤ Real.log N := by rw [Real.le_log_iff_exp_le hNpos]; exact hN
  have hsplit : N ^ (-(2 * β)) = (N ^ (β / 2))⁻¹ * N ^ (-(3 * β / 2)) := by cas
  rcases le_or_gt Csh 0 with hneg | _
  · have hlhs : Csh * Real.log N ^ Csh * N ^ (-(2 * β)) * A ≤ 0 := by
      have : 0 ≤ Real.log N ^ Csh * N ^ (-(2 * β)) * A := by positivity
      nlinarith
    exact hlhs.trans (by positivity)
  · have hgap' : Csh ≤ N ^ (β / 2) := (le_max_left _ _).trans hgap
    have hpowpos : 0 < N ^ (β / 2) := Real.rpow_pos_of_pos hNpos _
    have h1 : Csh * (N ^ (β / 2))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hpowpos, one_mul]; exact hgap'
    have h2 : Real.log N ^ Csh ≤ Real.log N ^ C := Real.rpow_le_rpow_of_exponent_le hL hC
    calc Csh * Real.log N ^ Csh * N ^ (-(2 * β)) * A
        = (Csh * (N ^ (β / 2))⁻¹) * Real.log N ^ Csh * (N ^ (-(3 * β / 2)) * A) := by
          rw [hsplit]; ring
      _ ≤ 1 * Real.log N ^ C * (N ^ (-(3 * β / 2)) * A) := by
          gcongr
      _ = N ^ (-(3 * β / 2)) * Real.log N ^ C * A := by ring

/-- For a recipe with the tower kinematics the recipe growth is the growth of layer `i`. -/
theorem R1primeRowRing_above_s_pot_0_aux_growth {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : Tower.TowerData g κc Pr)
    (i : ℕ) (s t' : ℝ) (R : Layer.NodeRecipeKin κc (T'.pl.P i).M (T'.nbg i s))
    (hK : T'.IsKinOnRing i s R) (ht' : t' ∈ Icc (T'.pl.tIn i) s) :
      R.growth t' = T'.pl.growth i t' := by
  have htIn : T'.pl.tIn i ∈ Icc (T'.pl.tIn i) s := left_mem_Icc.2 (ht'.1.trans ht'.2)
  rw [← (Layer.Rtil_design R t').1]
  change R.Rtil t' (T'.pl.tIn i) (e 0) 0 = T'.pl.Rhat i t' (T'.pl.tIn i) (e 0) 0
  rw [hK.Rtil_eq _ htIn _ ht']

/-- For a recipe with the tower kinematics: `N_i` is the layer frequency, `ξ_i = R.xi N`, and `Θ_i`
is minus the recipe amplitude. -/
theorem R1primeRowRing_above_s_pot_0_auxKin0 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : Tower.TowerData g κc Pr)
    (i : ℕ) (hi : 1 ≤ i) (s t' : ℝ) (R : Layer.NodeRecipeKin κc (T'.pl.P i).M (T'.nbg i s))
    (hK : T'.IsKinOnRing i s R) (ht' : t' ∈ Icc (T'.pl.tIn i) s) :
    T'.pl.N i = (T'.pl.P i).N ∧
    T'.pl.xi i t' = R.xi (T'.pl.P i).N t' ∧
    T'.pl.Theta i t' =
      -(R.Theta (Layer.ramp Pr (T'.nbg i s) (T'.pl.N (i - 1))) (T'.pl.P i).thetaSeed t') := by
  have hi0 : i ≠ 0 := by omega
  have hN : T'.pl.N i = (T'.pl.P i).N := by simp [Tower.TowerData.N, hi0]
  have hgrowth : R.growth t' = T'.pl.growth i t' :=
    R1primeRowRing_above_s_pot_0_aux_growth T' i s t' R hK ht'
  have hramp : Layer.ramp Pr (T'.nbg i s) (T'.pl.N (i - 1)) t' = T'.pl.ramp i t' := rfl
  have hX : R.X t' = T'.pl.X i t' := funext (hK.X_eq t' ht')
  have hxiN : R.xiN t' = T'.pl.xiN i t' := by
    have h := Layer.fderiv_poly_eval_zero_e (R.Xt t')
    have h0 : R.xiN t' 0 = pd 0 (T'.pl.X i t') 0 := by rw [← hX]; exact h.1.symm
    have h1 : R.xiN t' 1 = pd 1 (T'.pl.X i t') 0 := by rw [← hX]; exact h.2.symm
    rw [Tower.TowerData.xiN, ite_eq_right hi0]
    ext j
    fin_cases j
    · simpa [e] using h0
    · simpa [e] using h1
  refine ⟨hN, ?_, ?_⟩
  · change T'.pl.N i • T'.pl.xiN i t' = (T'.pl.P i).N • R.xiN t'
    rw [hN, hxiN]
  · unfold Tower.TowerData.Theta Layer.NodeRecipeKin.Theta Tower.TowerData.sgnAmp
    rw [ite_eq_right hi0, hgrowth, hramp]; ring

/-- The identities of `R1primeRowRing_above_s_pot_0_auxKin0` together with `Ω_i = -e^(-∫μ)
R.Omega`. -/
private theorem R1primeRowRing_above_s_pot_0_auxKin {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : Tower.TowerData g κc Pr)
    (i : ℕ) (hi : 1 ≤ i) (s t' : ℝ) (R : Layer.NodeRecipeKin κc (T'.pl.P i).M (T'.nbg i s))
    (hK : T'.IsKinOnRing i s R) (ht' : t' ∈ Icc (T'.pl.tIn i) s)
    (hν : (T'.nbg i s).nu κc (T'.pl.P i).N = T'.pl.nu i) :
    T'.pl.N i = (T'.pl.P i).N ∧
    T'.pl.xi i t' = R.xi (T'.pl.P i).N t' ∧
    T'.pl.Theta i t' =
      -(R.Theta (Layer.ramp Pr (T'.nbg i s) (T'.pl.N (i - 1))) (T'.pl.P i).thetaSeed t') ∧
    T'.pl.Omega i t' = -(Real.exp (-(T'.nbg i s).imu t') *
      R.Omega (T'.pl.P i).N (Layer.ramp Pr (T'.nbg i s) (T'.pl.N (i - 1)))
        (T'.pl.P i).thetaSeed t') := by
  obtain ⟨hN, hxi, hTh⟩ := R1primeRowRing_above_s_pot_0_auxKin0 T' i hi s t' R hK ht'
  refine ⟨hN, hxi, hTh, ?_⟩
  have hi0 : i ≠ 0 := by omega
  have htIn : T'.pl.tIn i ∈ Icc (T'.pl.tIn i) s := left_mem_Icc.2 (ht'.1.trans ht'.2)
  have hwhat : R.whatDc t' = T'.pl.whatD i t' := by
    rw [← (Layer.Rtil_design R t').2]
    change R.Rtil t' (T'.pl.tIn i) (e 0) 1 = T'.pl.Rhat i t' (T'.pl.tIn i) (e 0) 1
    rw [hK.Rtil_eq _ htIn _ ht']
  have hramp : Layer.ramp Pr (T'.nbg i s) (T'.pl.N (i - 1)) t' = T'.pl.ramp i t' := rfl
  unfold Tower.TowerData.Omega Layer.NodeRecipeKin.Omega Tower.TowerData.sgnAmp
  rw [ite_eq_right hi0, ← hwhat, Layer.NodeRecipeKin.whatDc, hramp, ← hν]; ring

/-- At landing the next rate of the recipe is the flat rate `σ_i` of the tower. -/
theorem R1primeRowRing_above_s_pot_0_aux_sigma {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : Tower.TowerData g κc Pr)
    (i : ℕ) (hi : 1 ≤ i) (s : ℝ) (R : Layer.NodeRecipeKin κc (T'.pl.P i).M (T'.nbg i s))
    (hK : T'.IsKinOnRing i s R) (hti : T'.pl.t i ∈ Icc (T'.pl.tIn i) s) :
    Layer.sigmaNext κc Pr (T'.pl.P i) R (T'.pl.N (i - 1)) (T'.pl.t i) = T'.pl.sigmaFlat i := by
  obtain ⟨-, hxi, hTheta⟩ := R1primeRowRing_above_s_pot_0_auxKin0 T' i hi s (T'.pl.t i) R hK hti
  unfold Layer.sigmaNext Tower.TowerData.sigmaFlat Tower.TowerData.Aflat Layer.NodeRecipeKin.Agrad
      Tower.TowerData.Agrad
  rw [hTheta, hxi, abs_neg]

/-- Core of the `R1'` row: the swirl gradient of layer `i` at the centre is `Θ ξ` up to
`C_sh (log N)^(C_sh) N^(-2β) A_grad`, and its velocity gradient is the scaled shear up to
`C_sh (log N)^(C_sh) σ N^(-3β/2)`. -/
private theorem R1primeRowRing_above_s_pot_0_aux_coreD {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (K : KOp)
    (T' : Tower.TowerData g κc Pr) (i : ℕ) (hi : 1 ≤ i) (s t' : ℝ) (ht' : t' ∈ Icc (T'.pl.tIn i) s)
    (R : Layer.NodeRecipeKin κc (T'.pl.P i).M (T'.nbg i s))
    (hK : T'.IsKinOnRing i s R) (χ₀ : R2 → ℝ)
    {Csh σn : ℝ}
    (hgradδ : ‖Layer.siteGrad (fun y ↦
      Layer.gamLayer Pr (T'.pl.P i) R (T'.pl.N (i - 1)) t' (-T'.nodeRel i t' + y)) +
        R.Theta (Layer.ramp Pr (T'.nbg i s) (T'.pl.N (i - 1))) (T'.pl.P i).thetaSeed t' •
          R.xi (T'.pl.P i).N t'‖ ≤
      Csh * Real.log (T'.pl.P i).N ^ Csh * (T'.pl.P i).N ^ (-(2 * (T'.pl.P i).β)) *
        (R.growth t' * (T'.pl.P i).thetaSeed * ‖R.xi (T'.pl.P i).N t'‖))
    (hshearδ : ‖fderiv ℝ (Layer.vLayer K Pr (T'.pl.P i) R (T'.pl.N (i - 1)) χ₀ t')
      (-T'.nodeRel i t') +
        R.Omega (T'.pl.P i).N (Layer.ramp Pr (T'.nbg i s) (T'.pl.N (i - 1)))
          (T'.pl.P i).thetaSeed t' •
          Layer.shearCLM (R.xi (T'.pl.P i).N t')‖ ≤
      Csh * Real.log (T'.pl.P i).N ^ Csh * σn * (T'.pl.P i).N ^ (-(3 * (T'.pl.P i).β / 2)))
    (hramp : Layer.ramp Pr (T'.nbg i s) (T'.pl.N (i - 1)) t' = 1) (hgrowth : 0 ≤ R.growth t')
    (hθ : ∀ x, T'.pl.θL i t' x =
      Layer.gamLayer Pr (T'.pl.P i) R (T'.pl.N (i - 1)) t' (x - T'.nodeRel i t'))
    (hu : ∀ x, T'.pl.uL i t' x =
      Layer.vLayer K Pr (T'.pl.P i) R (T'.pl.N (i - 1)) χ₀ t' (x - T'.nodeRel i t'))
    (hν : (T'.nbg i s).nu κc (T'.pl.P i).N = T'.pl.nu i) (cf : ℝ)
    (hcf : Real.exp ((T'.nbg i s).imu t') = cf) :
    ‖((pd 0 (T'.pl.θL i t') 0) • e 0 + (pd 1 (T'.pl.θL i t') 0) • e 1) -
      T'.pl.Theta i t' • T'.pl.xi i t'‖ ≤
        Csh * Real.log (T'.pl.P i).N ^ Csh * (T'.pl.P i).N ^ (-(2 * (T'.pl.P i).β)) *
          T'.pl.Agrad i t' ∧
    ‖fderiv ℝ (T'.pl.uL i t') 0 -
        (cf * T'.pl.Omega i t') • ContinuousLinearMap.smulRight
          (innerSL ℝ (‖T'.pl.xi i t'‖⁻¹ • T'.pl.xi i t'))
          (Layer.perp (‖T'.pl.xi i t'‖⁻¹ • T'.pl.xi i t'))‖ ≤
      Csh * Real.log (T'.pl.P i).N ^ Csh * σn * (T'.pl.P i).N ^ (-(3 * (T'.pl.P i).β / 2)) := by
  obtain ⟨_, hxi, hTheta, hOmega⟩ := R1primeRowRing_above_s_pot_0_auxKin T' i hi s t' R hK ht' hν
  have hseed : 0 ≤ (T'.pl.P i).thetaSeed := (T'.pl.P i).thetaSeed_pos.le
  have hθfun : T'.pl.θL i t' = fun y ↦
      Layer.gamLayer Pr (T'.pl.P i) R (T'.pl.N (i - 1)) t' (-T'.nodeRel i t' + y) := by
    funext y; rw [hθ, neg_add_eq_sub]
  have hufun : T'.pl.uL i t' = fun y ↦
      Layer.vLayer K Pr (T'.pl.P i) R (T'.pl.N (i - 1)) χ₀ t' (y - T'.nodeRel i t') :=
    funext hu
  have hfd : fderiv ℝ (T'.pl.uL i t') 0 =
      fderiv ℝ (Layer.vLayer K Pr (T'.pl.P i) R (T'.pl.N (i - 1)) χ₀ t') (-T'.nodeRel i t') := by
    rw [hufun, fderiv_comp_sub, zero_sub]
  refine ⟨?_, ?_⟩
  · have hAgrad : T'.pl.Agrad i t' =
        R.growth t' * (T'.pl.P i).thetaSeed * ‖R.xi (T'.pl.P i).N t'‖ := by
      unfold Tower.TowerData.Agrad
      rw [hTheta, hxi]
      unfold Layer.NodeRecipeKin.Theta
      rw [hramp, one_mul, abs_neg, abs_of_nonneg (mul_nonneg hseed hgrowth)]
      ring
    have hlhs : ((pd 0 (T'.pl.θL i t') 0) • e 0 + (pd 1 (T'.pl.θL i t') 0) • e 1) -
        T'.pl.Theta i t' • T'.pl.xi i t'
        = Layer.siteGrad (fun y ↦ Layer.gamLayer Pr (T'.pl.P i) R (T'.pl.N (i - 1)) t'
          (-T'.nodeRel i t' + y)) +
          R.Theta (Layer.ramp Pr (T'.nbg i s) (T'.pl.N (i - 1))) (T'.pl.P i).thetaSeed t' •
            R.xi (T'.pl.P i).N t' := by
      rw [hθfun, hTheta, hxi, Layer.siteGrad, neg_smul, sub_neg_eq_add]
    rw [hlhs, hAgrad]
    exact hgradδ
  · have hμdef : R.Omega (T'.pl.P i).N (Layer.ramp Pr (T'.nbg i s) (T'.pl.N (i - 1)))
        (T'.pl.P i).thetaSeed t' =
        -(cf * T'.pl.Omega i t') := by
      rw [← hcf, hOmega, mul_neg, neg_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_mul]
    have e1 : ∀ (A S : R2 →L[ℝ] R2) (a : ℝ), A - a • S = A + (-a) • S := by
      intro A S a
      module
    rw [hfd, BoussinesqBlowup.TowerEstimates.R1primeRow_above_auxCLM, hxi, e1, ← hμdef]
    exact hshearδ

/-- Absorbing the shear constant in the velocity error:
`C_sh (log N)^(C_sh) σ N^(-3β/2) ≤ N^(-3β/2) (log N)^C σ`. -/
private theorem R1primeRowRing_above_s_pot_0_aux_absorbV {Csh C N σ : ℝ}
    (hC : Csh + 1 ≤ C) (hσ : 0 ≤ σ)
    (hN : Real.exp 1 ≤ N) (hL : Csh ≤ Real.log N) (β : ℝ) :
    Csh * Real.log N ^ Csh * σ * N ^ (-(3 * β / 2)) ≤ N ^ (-(3 * β / 2)) * Real.log N ^ C * σ := by
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ Real.log N := by rw [Real.le_log_iff_exp_le hNpos]; exact hN
  have hLpos : 0 < Real.log N := one_pos.trans_le hL1
  rcases le_or_gt Csh 0 with hneg | _
  · have hlhs : Csh * Real.log N ^ Csh * σ * N ^ (-(3 * β / 2)) ≤ 0 := by
      have : 0 ≤ Real.log N ^ Csh * σ * N ^ (-(3 * β / 2)) := by positivity
      nlinarith
    exact hlhs.trans (by positivity)
  · have h1 : Csh * Real.log N ^ Csh ≤ Real.log N ^ C := by
      calc Csh * Real.log N ^ Csh ≤ Real.log N * Real.log N ^ Csh :=
            mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hLpos.le _)
        _ = Real.log N ^ (Csh + 1) := by rw [Real.rpow_add hLpos, Real.rpow_one, mul_comm]
        _ ≤ Real.log N ^ C := Real.rpow_le_rpow_of_exponent_le hL1 hC
    calc Csh * Real.log N ^ Csh * σ * N ^ (-(3 * β / 2)) =
          (Csh * Real.log N ^ Csh) * (σ * N ^ (-(3 * β / 2))) := by ring
      _ ≤ Real.log N ^ C * (σ * N ^ (-(3 * β / 2))) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

/-- The `R1'` row holds above a threshold: there are a jet exponent `Cε ≥ Cr` and a frequency `N₁`
such that `R1primeRowRing` holds for every row threshold above `N₁`. -/
theorem R1primeRowRing_above (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (Cr : ℝ → ℝ) :
    ∃ Cε : ℝ → ℝ, (∀ β, Cr β ≤ Cε β) ∧
      ∃ N₁ : ℝ → ℝ, ∀ Nrow : ℝ → ℝ, (∀ β, N₁ β ≤ Nrow β) →
      R1primeRowRing g κc Pr K hK χ₀ hχ Cr Cε Nrow := by
  classical
  refine ⟨fun β ↦ max (Cr β) (CshRingOf g K hK Pr β (Cr β) χ₀ hχ + 1), fun β ↦ le_max_left _ _,
    fun β ↦ max (max (Real.exp (max (CshRingOf g K hK Pr β (Cr β) χ₀ hχ) 1))
      ((40 * max (CshRingOf g K hK Pr β (Cr β) χ₀ hχ) 1) ^ (2 / β)))
      ((2 * g.R₀)⁻¹ ^ (2 : ℕ) + 1), ?_⟩
  intro Nrow hNrow T' Cg' i s t' R Kc hi hβ0 hβ1 hNi hNprev _ _ ht' htr hKin hRH _ hAmp hSz hDr
      hflat hins hd0 hcf hθ _ _ hti _ _ _ _
  obtain ⟨R₀, hKin₀, tv, hSO, hσeq, _, hθ₀, -, hu₀, hreg⟩ := hSz
  obtain ⟨ε, -, hD⟩ := hDr
  have hi0 : i ≠ 0 := by omega
  have hN : T'.pl.N i = (T'.pl.P i).N := by simp [Tower.TowerData.N, hi0]
  have hNge0 := (hNrow (T'.pl.P i).β).trans (hN ▸ hNi)
  have hNge := (le_max_left _ _).trans hNge0
  have hNR : (2 * g.R₀)⁻¹ ^ (2 : ℕ) + 1 ≤ (T'.pl.P i).N := (le_max_right _ _).trans hNge0
  have hexpQ : Real.exp (max (CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ) 1) ≤
      (T'.pl.P i).N :=
    (le_max_left _ _).trans hNge
  have hexp1 : Real.exp 1 ≤ (T'.pl.P i).N := (Real.exp_le_exp.2 (le_max_right _ _)).trans hexpQ
  have hNpos : 0 < (T'.pl.P i).N := (T'.pl.P i).N_pos
  have hlogCsh : CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ ≤
      Real.log (T'.pl.P i).N := by
    have := (Real.le_log_iff_exp_le hNpos).2 hexpQ
    exact (le_max_left _ _).trans this
  have hQ : 40 * max (CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ) 1 ≤
      (T'.pl.P i).N ^ ((T'.pl.P i).β / 2) := by
    have hq0 : 0 ≤ 40 * max (CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ) 1 :=
      mul_nonneg (by norm_num) ((zero_le_one).trans (le_max_right _ _))
    have h := (le_max_right _ _).trans hNge
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hq0 _) h (by linarith : 0 ≤ (T'.pl.P i).β / 2)
    rwa [← Real.rpow_mul hq0, show 2 / (T'.pl.P i).β * ((T'.pl.P i).β / 2) =
        1 by field_simp, Real.rpow_one] at h2
  have hgapθ : max (CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ) 0 ≤
      (T'.pl.P i).N ^ ((T'.pl.P i).β / 2) := by
    grind
  have hle : T'.pl.tIn i ≤ s := ht'.1.trans ht'.2
  have hν := R1primeRowRing_above_s_pot_0_aux_nu T' i hi s hle (hflat _ ⟨le_rfl, hle⟩) hins
  have hμ := R1primeRowRing_above_s_pot_0_aux_imu R hD ht'
  have hramp1 : Layer.ramp Pr (T'.nbg i s) (T'.pl.N (i - 1)) t' = 1 :=
    (Layer.ramp_flat Pr (T'.nbg i s).toBackground (T'.pl.N (i - 1)) hNprev t').2 htr
  have hgrowth : 0 ≤ R₀.growth t' := by
    rw [R1primeRowRing_above_s_pot_0_aux_growth T' i s t' R₀ hKin₀ ht',
      ← R1primeRowRing_above_s_pot_0_aux_growth T' i s t' R hKin ht']
    exact (hAmp t' ht').1
  have hti' : t' ∈ Icc (T'.pl.t i) s := ⟨hti, ht'.2⟩
  have hδ : ‖-T'.nodeRel i t'‖ ≤ (T'.pl.P i).N ^ (-2 + 9 / 4 * (T'.pl.P i).β) := by
    rw [norm_neg, ← hN]; exact hd0
  obtain ⟨hθb, hvb⟩ := R1primeRowRing_above_s_pot_0_aux_coreD K T' i hi s t' ht' R₀ hKin₀ χ₀
    (hSO.node_grad t' ht' _ hδ) (hSO.node_resid_shear t' hti' _ hδ) hramp1 hgrowth (hθ₀ t' ht')
      (hu₀ t' ht') hν _ hcf
  have heps : T'.epsJRing (fun β ↦ max (Cr β) (CshRingOf g K hK Pr β (Cr β) χ₀ hχ + 1)) i =
      (T'.pl.P i).N ^ (-(3 * (T'.pl.P i).β / 2)) *
        Real.log (T'.pl.P i).N ^ max (Cr (T'.pl.P i).β)
          (CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ + 1) := by
    unfold Tower.TowerData.epsJRing Tower.TowerData.gaugeL Layer.LayerParams.gauge
    rw [ite_eq_right hi0, hN]
  have hxc := hRH.wf.node_ok t' ht'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show T'.pl.θL i t' = fun x ↦
        Layer.gamLayer Pr (T'.pl.P i) R (T'.pl.N (i - 1)) t' (x - T'.nodeRel i t') from funext hθ]
    have hs :=
      ((Layer.layer_contDiff_eq_zero_off g Pr (T'.pl.P i) R Kc
          (T'.pl.N (i - 1)) _ hRH t' ht').1.1.differentiable
      (by simp))
    exact (hs _).comp _ ((differentiableAt_id).sub_const _)
  · rw [show T'.pl.uL i t' = fun x ↦
        Layer.vLayer K Pr (T'.pl.P i) R₀ (T'.pl.N (i - 1)) χ₀ t' (x + -T'.nodeRel i t') from
      funext fun x ↦ by rw [hu₀ t' ht', sub_eq_add_neg]]
    refine DifferentiableAt.comp _ ?_ ((differentiableAt_id).add_const _)
    rw [zero_add]
    obtain ⟨hopen, hdisc, -, -⟩ := Layer.isOpen_halfPlaneN_radN_ne_zero g ((T'.nbg i s).xc t') hxc
    have hmem : -T'.nodeRel i t' ∈ Layer.halfPlaneN g ((T'.nbg i s).xc t') := by
      refine hdisc ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      refine hδ.trans ?_
      have hN1 : 1 ≤ (T'.pl.P i).N :=
        le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hexp1
      have h1 : (T'.pl.P i).N ^ (-2 + 9 / 4 * (T'.pl.P i).β) ≤ (T'.pl.P i).N ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h2 : (T'.pl.P i).N ^ (-(1 / 2 : ℝ)) ≤ 2 * g.R₀ := by
        have hR := g.R₀_pos
        rw [Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow,
            inv_le_comm₀ (Real.sqrt_pos.2 hNpos) (by positivity),
          Real.le_sqrt (by positivity) hNpos.le]
        nlinarith [hNR]
      exact h1.trans h2
    exact ((hreg t' ht').2.2.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  · rw [heps]
    have hA : 0 ≤ T'.pl.Agrad i t' := by unfold Tower.TowerData.Agrad; positivity
    exact hθb.trans (R1primeRowRing_above_s_pot_0_aux_absorbθ
      (Csh := CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ)
      (C := max (Cr (T'.pl.P i).β) (CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ + 1))
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) hA hexp1 hgapθ)
  · rw [← hcf]
    obtain ⟨h1, h2⟩ := abs_le.1 hμ
    exact ⟨Real.exp_le_exp.2 h1, Real.exp_le_exp.2 h2⟩
  · rw [heps]
    have hσ0 : 0 ≤ T'.pl.sigmaFlat i := Real.sqrt_nonneg _
    rw [hσeq (hti.trans ht'.2)] at hvb
    exact hvb.trans (R1primeRowRing_above_s_pot_0_aux_absorbV (C := max (Cr (T'.pl.P i).β)
      (CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ + 1)) (le_max_right _ _)
        hσ0 hexp1 hlogCsh
      (T'.pl.P i).β)

/-- Ring site jet bounds persist when the tolerance increases. -/
private theorem R1primeRowRing_mono_Ceps_s_pot_0_aux_site {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (eps eps' : ℕ → ℝ) (i : ℕ) (t' : ℝ) (hle : eps i ≤ eps' i) (h : SiteJetBoundsRing T eps i t') :
    SiteJetBoundsRing T eps' i t' := by
  have hA : 0 ≤ T.pl.Agrad i t' := by unfold Tower.TowerData.Agrad; positivity
  have hσ : 0 ≤ T.pl.sigmaFlat i := Real.sqrt_nonneg _
  exact ⟨h.diffθ, h.diffu, h.theta.trans (mul_le_mul_of_nonneg_right hle hA), h.conj,
    h.vel.trans (mul_le_mul_of_nonneg_right hle hσ)⟩

/-- The `R1'` row persists when the jet exponent `Cε` increases. -/
theorem R1primeRowRing_mono_Ceps (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (Cr Cε Cε' Nrow : ℝ → ℝ)
    (hC : ∀ β, Cε β ≤ Cε' β) (hNrow : ∀ β, Real.exp 1 ≤ Nrow β)
    (h : R1primeRowRing g κc Pr K hK χ₀ hχ Cr Cε Nrow) :
    R1primeRowRing g κc Pr K hK χ₀ hχ Cr Cε' Nrow := by
  intro T' Cg i s t' R Kc hi hβ0 hβ1 hNi hNprev hCrCg hgL ht' htr hKin hRH hGl hAmp hSz hDr hflat
      hins hd0 hcf hθ hu hω hti hΩ hνΘ hσ hL
  have hS := h T' Cg i s t' R Kc hi hβ0 hβ1 hNi hNprev hCrCg hgL ht' htr hKin hRH hGl hAmp hSz hDr
      hflat hins hd0 hcf hθ hu hω
    hti hΩ hνΘ hσ hL
  have hi0 : i ≠ 0 := by omega
  have hN : T'.pl.N i = (T'.pl.P i).N := by simp [Tower.TowerData.N, hi0]
  have hNpos : 0 < (T'.pl.P i).N := (T'.pl.P i).N_pos
  have hNe : Real.exp 1 ≤ (T'.pl.P i).N := by rw [← hN]; exact (hNrow _).trans hNi
  have hlog1 : 1 ≤ Real.log (T'.pl.P i).N := by rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  refine R1primeRowRing_mono_Ceps_s_pot_0_aux_site T' _ _ i t' ?_ hS
  unfold Tower.TowerData.epsJRing Tower.TowerData.gaugeL Layer.LayerParams.gauge
  rw [ite_eq_right hi0, ite_eq_right hi0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog1 (hC _))
      (Real.rpow_nonneg (by rw [hN]; exact hNpos.le) _)

/-- Second-order Taylor bound: with `‖D² U‖ ≤ Λ₂` on the segment,
`‖U y - U x - DU(x)(y - x)‖ ≤ Λ₂ ‖y - x‖²`. -/
theorem row11_Lnode_ring_s_cyl_0_aux_taylor2 (U : R2 → R2) (x y : R2) (Λ₂ : ℝ)
    (hU : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ U z ∧ DifferentiableAt ℝ (fderiv ℝ U) z ∧
      ‖fderiv ℝ (fderiv ℝ U) z‖ ≤ Λ₂) :
    ‖U y - U x - fderiv ℝ U x (y - x)‖ ≤ Λ₂ * ‖y - x‖ ^ 2 := by
  have hconv : Convex ℝ (segment ℝ x y) := convex_segment x y
  have hxs : x ∈ segment ℝ x y := left_mem_segment ℝ x y
  have hD : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ U z - fderiv ℝ U x‖ ≤ Λ₂ * ‖y - x‖ := by
    intro z hz
    have hsub : segment ℝ x z ⊆ segment ℝ x y := hconv.segment_subset hxs hz
    have h := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ U)
      (fun w hw ↦ (hU w (hsub hw)).2.1) (fun w hw ↦ (hU w (hsub hw)).2.2)
      (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
    have hΛ : 0 ≤ Λ₂ := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ U) x)) (hU x hxs).2.2
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hΛ)
    rw [← mem_closedBall_iff_norm]
    exact (convex_closedBall x ‖y - x‖).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl) hz
  have hg : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ (fun w ↦ U w - fderiv ℝ U x w) z := fun z hz ↦
    (hU z hz).1.sub ((fderiv ℝ U x).differentiableAt)
  have hg' : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ (fun w ↦ U w - fderiv ℝ U x w) z‖ ≤ Λ₂ * ‖y - x‖ := by
    intro z hz
    rw [fderiv_fun_sub (hU z hz).1 (fderiv ℝ U x).differentiableAt, ContinuousLinearMap.fderiv]
    exact hD z hz
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hg hg' hxs (right_mem_segment ℝ x y)
  have e : U y - fderiv ℝ U x y - (U x - fderiv ℝ U x x) = U y - U x - fderiv ℝ U x (y - x) := by
    rw [map_sub]; abel
  rw [e] at h
  calc _ ≤ Λ₂ * ‖y - x‖ * ‖y - x‖ := h
    _ = Λ₂ * ‖y - x‖ ^ 2 := by ring

end Tower
end EulerBlowup.Ring
