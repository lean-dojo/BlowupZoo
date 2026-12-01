/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore
import EulerBlowup.Layer.Stage.NodeLip
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.Evolution.PDE.Rows
import CAS.CEGA
public import EulerBlowup.Layer.Stage.Causal

/-!
# The stage facts supplied by the rows

We define the facts of a stage that the rows supply (`StagePDEAtRing`, `ForceOKAtRing`,
`RealisedAtRing`, `ChildBuiltAtRing`), the row hypotheses `RowsRing` with the Taylor rows
`TaylorRowsRing`, and the interface `PDEIface.ofPDE` through which the ring tower reads them. The
stage sizes and the smallness of the force hold on the era of a layer (`sizes_on_era_ring`,
`force_on_era_ring`), and the background velocity has `C²` bounds near the centre
(`olderBackground_C2_near_site`). The facts restrict to earlier times along a run
(`realisedAtRing_restrict`, `isPartialRun_restrict`, `isPartialRun_restrict_Icc`,
`stageSizesAtRing_restrict`).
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

/-- Frequency threshold of the ring layer proposition `Layer.exists_stageOutputRing` for exponent
`β` and gauge `Cg`. -/
@[expose] def NthrRingOf : ℝ :=
  Classical.choose (Layer.exists_stageOutputRing g K hK Pr β (max Cg 0) (le_max_right Cg 0) χ₀ hχ)

/-- Frequency threshold of the node Lipschitz bound `Layer.vLayer_nodeLip_struct_ring` for the layer
velocity. -/
@[expose] def NvlNthrRingOf : ℝ :=
  Classical.choose (show ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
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
    exact Layer.vLayer_nodeLip_struct_ring g K hK Pr β (max Cg 0) (le_max_right Cg 0) χ₀ hχ)

end Constants

namespace TowerData

variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (T : Tower.TowerData g κc Pr)

/-- Stage PDE facts of layer `m` at time `s`: a recipe on its node background with the tower
kinematics, the amplitude bound, the recipe and global hypotheses with some constants, and a
dressing of size at most `10⁻⁵`. -/
@[expose] def StagePDEAtRing (Cg : ℝ → ℝ) (m : ℕ) (s : ℝ) : Prop :=
  ∃ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R ∧
    Layer.AmpBound (T.pl.P m) R ∧
    ∃ Kc : Layer.S4Const, Layer.RecipeHyp (T.pl.P m) R Kc (T.pl.N (m - 1)) (Cg (T.pl.P m).β) ∧
      Layer.S4GlobalHypRing (T.nbg m s) (T.pl.P m) Kc ∧
      ∃ ε : ℝ, ε ≤ 1e-5 ∧ Layer.DressHyp R ε

/-- The force of layer `m` is small up to time `s`: for a recipe with the tower kinematics the force
pieces of the layer have `C^{m0}` norms at most `N^(-1/2)`, and the corrector force with its
velocity at most `N⁻¹`. -/
@[expose] def ForceOKAtRing (K : KOp) (m : ℕ) (s : ℝ) : Prop :=
  ∃ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R ∧
    ∀ t ∈ Icc (T.pl.tIn m) s,
    (∀ j ≤ (T.pl.P m).M,
      Analysis.cnorm (T.pl.P m).m0 (Layer.FgoodG K Pr (T.pl.P m) R (T.pl.N (m - 1)) j t) +
          Layer.velCnormRing g ((T.nbg m s).xc t) (T.pl.P m).m0
            (Layer.velFormRing K ((T.nbg m s).xc t)
              (Layer.FgoodO K Pr (T.pl.P m) R (T.pl.N (m - 1)) j t)) ≤
        ENNReal.ofReal ((T.pl.P m).N ^ (-(1 / 2 : ℝ)))) ∧
    Analysis.cnorm (T.pl.P m).m0 (Layer.Pres2.realTh R.X (T.pl.P m).N
      (Layer.Ftilde Pr (T.pl.P m) R (T.pl.N (m - 1)) (T.pl.P m).M) t) +
        Layer.velCnormRing g ((T.nbg m s).xc t) (T.pl.P m).m0
          (Layer.velFormRing K ((T.nbg m s).xc t)
            (Layer.Pres2.realOm R.X (T.pl.P m).N
              (Layer.Ftilde Pr (T.pl.P m) R (T.pl.N (m - 1)) (T.pl.P m).M) t)) ≤
      ENNReal.ofReal ((T.pl.P m).N ^ (-(1 : ℝ)))

/-- Layer `m` of the tower is realised up to `τ` by a recipe with the tower kinematics: its swirl,
vorticity and velocity are the recipe's layer fields read at offsets from node `m`, together with
the regularity of these fields. -/
@[expose] def RealisedAtRing (K : KOp) (χ₀ : R2 → ℝ) (m : ℕ) (τ : ℝ) : Prop :=
  ∃ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ), T.IsKinOnRing m τ R ∧
      (∀ t' ∈ Icc (T.pl.tIn m) τ, ∀ x, T.pl.θL m t' x =
        Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) t' (x - T.nodeRel m t')) ∧
      (∀ t' ∈ Icc (T.pl.tIn m) τ, ∀ x,
        T.pl.omL m t' x = Layer.omegaLayerR Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t'
          (x - T.nodeRel m t')) ∧
      (∀ t' ∈ Icc (T.pl.tIn m) τ, ∀ x, T.pl.uL m t' x =
        Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t' (x - T.nodeRel m t')) ∧
      (T.pl.t m ≤ τ → Layer.sigmaNext κc Pr (T.pl.P m) R (T.pl.N (m - 1))
        (T.pl.t m) = T.pl.sigmaFlat m) ∧
      (1 ≤ m → ∀ t' ∈ Icc (T.pl.tIn m) τ,
        T.pl.Omega m t' =
          Tower.TowerData.sgnAmp * Real.exp (-(T.nbg m τ).imu t') *
            R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ) (T.pl.N (m - 1)))
              (T.pl.P m).thetaSeed t') ∧
      (∀ t' ∈ Icc (T.pl.tIn m) τ,
        ContDiff ℝ ∞ (Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) t') ∧
        ContDiff ℝ ∞ (Layer.omegaLayerR Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t') ∧
        ContDiffOn ℝ ∞ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t')
          (Layer.halfPlaneN g ((T.nbg m τ).xc t')))

/-- Layer `m` is built: its stage sizes hold at its landing time `t_m`. -/
@[expose] def ChildBuiltAtRing (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (Cg : ℝ → ℝ) (m : ℕ) : Prop :=
  T.StageSizesAtRing K hK χ₀ hχ Cg m (T.pl.t m)

end TowerData

/-- Taylor rows of the node backgrounds: along every run, the `C^k` norms on the ball of radius 2 of
the velocity, swirl and vorticity of each node background are at most `P^(k+1)` up to the order the
phase regime needs, with gauge exponent `Ct`. -/
@[expose] def TaylorRowsRing (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (steer : Tower.TowerData g κc Pr → ℝ → Prop)
    (b : RingBaseParams g) (Cr Ct Nrow : ℝ → ℝ) : Prop :=
  ∀ (T' : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ) (k m : ℕ) (t' : ℝ),
    T'.RowAnteRing K hK χ₀ hχ steer Cr Cg Nrow b k m t' →
    let kmax := (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2)
    let P := Real.log (T'.pl.N m) ^ Ct (T'.pl.P m).β
    ∀ u ∈ Icc (T'.pl.tIn m) t', ∀ k ≤ kmax,
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩
        Layer.halfPlaneN g ((T'.nbg m t').xc u)) k
          (fun x ↦ (T'.nbg m t').U u x i) ≤ ENNReal.ofReal (P ^ (k + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.nbg m t').Th u) ≤
        ENNReal.ofReal (P ^ (k + 1)) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg m t').xc u)) k
        ((T'.nbg m t').Om u) ≤
        ENNReal.ofReal (P ^ (k + 1))

/-- The constant of the phase lemma `Layer.phaseHypRing_phase` at order `⌈1/β²⌉`. -/
@[expose] def C43R (β : ℝ) : ℝ := Classical.choose (Layer.phaseHypRing_phase (Nat.ceil (1 / β ^ 2)))

/-- The exponent of the phase lemma `Layer.phaseHypRing_phase` at order `⌈1/β²⌉`. -/
@[expose] def e43R (β : ℝ) : ℕ :=
  Classical.choose (Classical.choose_spec (Layer.phaseHypRing_phase (Nat.ceil (1 / β ^ 2)))).2

/-- Lower bound on the gauge exponent `Cr β` needed to absorb the phase lemma constants and the
Taylor row exponent `Ct β`. -/
@[expose] def CgLowerR (Ct : ℝ → ℝ) (β : ℝ) : ℝ :=
  Real.logb 3 (C43R β) +
    (e43R β : ℝ) * (Real.logb 3 ((Nat.ceil (1 / β ^ 2) : ℝ) + 1) +
      Ct β * ((Nat.ceil (1 / β ^ 2) : ℝ) + 1) + 8 / β + 6) + 2

/-- All row hypotheses of the ring stage: the background gauge rows, the `R1'` row, Taylor rows with
an exponent `Ct` small enough against `Cr`, and the row threshold below `NStar`. -/
@[expose]
def RowsRing (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (steer : Tower.TowerData g κc Pr → ℝ → Prop)
    (b : RingBaseParams g)
    (Cr Cε Nrow NStar : ℝ → ℝ) : Prop :=
  BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ steer b Cr Nrow ∧
    R1primeRowRing g κc Pr K hK χ₀ hχ Cr Cε Nrow ∧
    (∃ Ct : ℝ → ℝ, (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ CgLowerR Ct β ≤ Cr β) ∧
      TaylorRowsRing g κc Pr K hK χ₀ hχ steer b Cr Ct Nrow) ∧
    (∀ β : ℝ, 0 < β → Nrow β ≤ NStar β)

/-- Stage sizes of layer `m` at a time `s ≥ t_m`, from the stage PDE facts, the realisation of the
layer by a recipe and the smoothness of its fields. -/
theorem sizes_on_era_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T : Tower.TowerData g κc Pr) (Cr : ℝ → ℝ) (m : ℕ) (s : ℝ) (hs : T.pl.t m ≤ s)
    (hthr : NthrRingOf g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) χ₀ hχ ≤ (T.pl.P m).N)
    (hIF : T.StagePDEAtRing Cr m s)
    (hbirth : ∀ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R →
      ∃ (tv δ : ℝ), Layer.HabSelDip R tv (T.pl.t m) δ ∧
        Layer.ReadsOffLambdaR (T.pl.P m) R (T.pl.t m) ∧
        (∀ t ∈ Icc (T.pl.tIn m) s, t ≤ T.pl.tIn m + (T.pl.N (m - 1))⁻¹ →
          ‖R.Rtil t (T.pl.tIn m)‖ ≤ Real.exp 3) ∧
        (T.pl.N (m - 1))⁻¹ ≤ 2 / (T.nbg m s).sigma κc ∧ T.pl.tIn m + (T.pl.N (m - 1))⁻¹ ≤ T.pl.t m ∧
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
        (∀ t' ∈ Icc (T.pl.tIn m) s, ∀ x,
          T.pl.uL m t' x = Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t'
            (x - T.nodeRel m t')) ∧
        (∀ t' ∈ Icc (T.pl.tIn m) s,
          ContDiff ℝ ∞ (Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) t') ∧
          ContDiff ℝ ∞ (Layer.omegaLayerR Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t') ∧
          ContDiffOn ℝ ∞ (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ t')
            (Layer.halfPlaneN g ((T.nbg m s).xc t')))) :
    T.StageSizesAtRing K hK χ₀ hχ Cr m s := by
  obtain ⟨R, hKin, hAmp, Kc, hRec, hGlob, -⟩ := hIF
  obtain ⟨tv, δ, hsel, hΛ, hburn, hN, hramp, hσn, hOm, hθ, hom, hu, hsm⟩ := hbirth R hKin
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Layer.exists_stageOutputRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (le_max_right (Cr (T.pl.P m).β) 0) χ₀ hχ)))
  exact ⟨R, hKin, tv, hspec (T.pl.P m) rfl hthr R Kc (T.pl.N (m - 1)) tv (T.pl.t m) δ
    (Layer.targets_ring_s_cyl_8_aux_recipeMono _ R Kc _ (le_max_left _ 0) hRec) hGlob
      hAmp hburn hsel
      hΛ hN hramp hs, hσn, hOm, hθ, hom, hu, hsm⟩

/-- Smallness of the force of layer `m` up to `s`, from the burn-in bounds `‖R̃‖ ≤ e³` early on and
`N_{m-1}⁻¹ ≤ 2/σ`. -/
theorem force_on_era_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (T : Tower.TowerData g κc Pr) (Cr : ℝ → ℝ) (m : ℕ) (s : ℝ) (hCg : 0 ≤ Cr (T.pl.P m).β)
    (hthr : Classical.choose (Layer.cnorm_good_forces_le_ring g K hK Pr (T.pl.P m).β
      (Cr (T.pl.P m).β) hCg) ≤
      (T.pl.P m).N)
    (hIF : T.StagePDEAtRing Cr m s)
    (hburn : ∀ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R →
      (∀ t ∈ Icc (T.pl.tIn m) s, t ≤ T.pl.tIn m + (T.pl.N (m - 1))⁻¹ →
        ‖R.Rtil t (T.pl.tIn m)‖ ≤ Real.exp 3) ∧
        (T.pl.N (m - 1))⁻¹ ≤ 2 / (T.nbg m s).sigma κc) :
    T.ForceOKAtRing K m s := by
  obtain ⟨R, hKin, hAmp, Kc, hRH, hGH, -⟩ := hIF
  obtain ⟨hb1, hb2⟩ := hburn R hKin
  refine ⟨R, hKin, fun t ht ↦ ?_⟩
  exact Classical.choose_spec
      (Layer.cnorm_good_forces_le_ring g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) hCg)
      (T.pl.P m) rfl hthr R Kc
    (T.pl.N (m - 1)) hRH hGH hAmp hb1 hb2 t ht

/-- A linear form on `R2` with `|L e_j| ≤ M` satisfies `|L v| ≤ 2 M ‖v‖`. -/
private theorem olderBackground_C2_near_site_aux_lin2_bound (L : R2 →L[ℝ] ℝ) (M : ℝ)
    (h : ∀ j : Fin 2, |L (e j)| ≤ M) (v : R2) :
    |L v| ≤ 2 * M * ‖v‖ := by
  rw [Layer.linearForm_apply_eq_coord L v]
  have h0 := h 0; have h1 := h 1
  have hv0 := abs_apply_le_norm v 0
  have hv1 := abs_apply_le_norm v 1
  calc |v 0 * L (e 0) + v 1 * L (e 1)| ≤ |v 0| * |L (e 0)| + |v 1| * |L (e 1)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖v‖ * M + ‖v‖ * M := by
        gcongr
    _ = 2 * M * ‖v‖ := by ring

/-- A map with partial derivatives of its coordinates at most `M` has derivative of norm at most
`4M`. -/
theorem olderBackground_C2_near_site_aux_opnorm1 {f : R2 → R2} {y : R2}
    (hf : DifferentiableAt ℝ f y) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j : Fin 2, |fderiv ℝ (fun x ↦ f x i) y (e j)| ≤ M) : ‖fderiv ℝ f y‖ ≤ 4 * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hc : ∀ i : Fin 2, |(fderiv ℝ f y v) i| ≤ 2 * M * ‖v‖ := fun i ↦ by
    rw [← fderiv_coord_apply hf v i]
    exact olderBackground_C2_near_site_aux_lin2_bound _ M (h i) v
  calc ‖fderiv ℝ f y v‖ ≤ |(fderiv ℝ f y v) 0| +
        |(fderiv ℝ f y v) 1| := BoussinesqBlowup.norm_le_abs_add_abs _
    _ ≤ 2 * M * ‖v‖ + 2 * M * ‖v‖ := add_le_add (hc 0) (hc 1)
    _ = 4 * M * ‖v‖ := by ring

/-- A `C³` map with second partials at most `M` has second derivative of norm at most `8M`. -/
theorem olderBackground_C2_near_site_aux_opnorm2 {f : R2 → R2} {U : Set R2} (hU : IsOpen U)
    {y : R2} (hy : y ∈ U)
    (hf : ContDiffOn ℝ 3 f U) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j l : Fin 2, |fderiv ℝ (fun x ↦ fderiv ℝ (fun x' ↦ f x' i) x (e j)) y (e l)| ≤ M) :
    ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ 8 * M := by
  have hUy : U ∈ nhds y := hU.mem_nhds hy
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx ↦
    (hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((hf.fderiv_of_isOpen (m := 2) hU (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt hUy
  have hgi : ∀ i : Fin 2, ContDiffOn ℝ 3 (fun x ↦ f x i) U := fun i ↦ by fun_prop
  have hgij : ∀ i j : Fin 2, ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fun x' ↦ f x' i) x (e j)) U :=
    fun i j ↦
    ((hgi i).fderiv_of_isOpen (m := 2) hU (by norm_num)).clm_apply contDiffOn_const
  have hgijd : ∀ i j : Fin 2, DifferentiableAt ℝ (fun x ↦ fderiv ℝ (fun x' ↦ f x' i) x (e j)) y :=
    fun i j ↦
    ((hgij i j).differentiableOn (by norm_num)).differentiableAt hUy
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have h1 : (fderiv ℝ (fderiv ℝ f) y v) w = fderiv ℝ (fun x ↦ fderiv ℝ f x w) y v := by
    rw [fderiv_clm_apply hD (differentiableAt_const w)]
    simp
  have hDw : DifferentiableAt ℝ (fun x ↦ fderiv ℝ f x w) y :=
    hD.clm_apply (differentiableAt_const w)
  have hcomp : ∀ i : Fin 2, |(fderiv ℝ (fun x ↦ fderiv ℝ f x w) y v) i| ≤ 4 * M * ‖v‖ * ‖w‖ := by
    intro i
    rw [← fderiv_coord_apply hDw v i]
    have hev : (fun x ↦ (fderiv ℝ f x w) i) =ᶠ[nhds y]
        fun x ↦ w 0 * fderiv ℝ (fun x' ↦ f x' i) x (e 0) +
          w 1 * fderiv ℝ (fun x' ↦ f x' i) x (e 1) := by
      filter_upwards [hUy] with x hx
      rw [← fderiv_coord_apply (hdiff x hx) w i,
        Layer.linearForm_apply_eq_coord (fderiv ℝ (fun x' ↦ f x' i) x) w]
    rw [hev.fderiv_eq]
    rw [fderiv_fun_add ((hgijd i 0).const_mul _) ((hgijd i 1).const_mul _),
      fderiv_const_mul (hgijd i 0), fderiv_const_mul (hgijd i 1)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hb : ∀ j : Fin 2, |fderiv ℝ (fun x ↦ fderiv ℝ (fun x' ↦ f x' i) x (e j)) y v| ≤
        2 * M * ‖v‖ := fun j ↦
      olderBackground_C2_near_site_aux_lin2_bound _ M (fun l ↦ h i j l) v
    have hw0 := abs_apply_le_norm w 0
    have hw1 := abs_apply_le_norm w 1
    calc |w 0 * fderiv ℝ (fun x ↦ fderiv ℝ (fun x' ↦ f x' i) x (e 0)) y v +
            w 1 * fderiv ℝ (fun x ↦ fderiv ℝ (fun x' ↦ f x' i) x (e 1)) y v|
        ≤ |w 0| * |fderiv ℝ (fun x ↦ fderiv ℝ (fun x' ↦ f x' i) x (e 0)) y v| +
            |w 1| * |fderiv ℝ (fun x ↦ fderiv ℝ (fun x' ↦ f x' i) x (e 1)) y v| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖w‖ * (2 * M * ‖v‖) + ‖w‖ * (2 * M * ‖v‖) := by
          gcongr
          · exact hb 0
          · exact hb 1
      _ = 4 * M * ‖v‖ * ‖w‖ := by ring
  rw [h1]
  calc ‖fderiv ℝ (fun x ↦ fderiv ℝ f x w) y v‖
      ≤ |(fderiv ℝ (fun x ↦ fderiv ℝ f x w) y v) 0| + |(fderiv ℝ (fun x ↦ fderiv ℝ f x w) y v) 1| :=
        BoussinesqBlowup.norm_le_abs_add_abs _
    _ ≤ 4 * M * ‖v‖ * ‖w‖ + 4 * M * ‖v‖ * ‖w‖ := add_le_add (hcomp 0) (hcomp 1)
    _ = 8 * M * ‖v‖ * ‖w‖ := by ring

/-- On a ball around the centre that stays near the nodes and in the half-plane, the background
velocity `Vlt m` is twice differentiable with `‖D Vlt‖ ≤ 4P²` and `‖D² Vlt‖ ≤ 8P³`. -/
theorem uL_hessian_near_node_aux_C2win {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : TowerData g κc Pr) (m : ℕ) (s a : ℝ) (ha : T.pl.tIn m ≤ a)
    {R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s)} {Kc : Layer.S4Const} {Nprev Cg : ℝ}
    (hRH : Layer.RecipeHyp (T.pl.P m) R Kc Nprev Cg) {P : ℝ} (hP : Kc.P ≤ P) (hP0 : 0 ≤ Kc.P)
    {r : ℝ} (hr : ∀ u ∈ Icc a s, ∀ x ∈ Metric.closedBall (0 : R2) r,
      ‖x - T.nodeRel m u‖ < 2 ∧ x - T.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4)) :
    ∀ u ∈ Icc a s, ∀ x ∈ Metric.closedBall (0 : R2) r,
      DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
      ‖fderiv ℝ (T.Vlt m u) x‖ ≤ 4 * P ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤ 8 * P ^ 3 := by
  intro u hu' x hx
  have hu : u ∈ Icc (T.pl.tIn m) s := ⟨ha.trans hu'.1, hu'.2⟩
  set B := T.nbg m s
  set nR := T.nodeRel m u
  set c : R2 := derivWithin (T.node m) (Icc (T.pl.tIn m) s) u
  set gU : R2 → R2 := B.U u
  set Uo : Set R2 := Ring3D.halfPlane (3 * g.r₀ / 4)
  have hUopen : IsOpen Uo := Ring3D.s_cyl_4_aux_ce_open _
  obtain ⟨hy2, hyU⟩ := hr u hu' x hx
  have hmin : min u s = u := min_eq_left hu.2
  have hmax : max (min u s) (T.pl.tIn m) = u := by rw [hmin]; exact max_eq_left hu.1
  have hUz : ∀ z, gU z = T.Vlt m u (nR + z) - c := by
    intro z
    change T.Vlt m (min u s) (T.nodeRel m (max (min u s) (T.pl.tIn m)) + z) -
      derivWithin (T.node m) (Icc (T.pl.tIn m) s) (max (min u s) (T.pl.tIn m)) = _
    rw [hmax, hmin]
  have hV : T.Vlt m u = fun z ↦ gU (z - nR) + c := by cas
  have hsm := hRH.wf.smoothU_slab
  have hgs : ContDiffOn ℝ 3 gU Uo := by
    have h1 : ContDiffOn ℝ 3 (fun z : R2 ↦ ((u, z) : ℝ × R2)) Uo :=
      (contDiffOn_const.prodMk contDiffOn_id)
    exact (hsm.of_le (by norm_cast)).comp h1 (fun z hz ↦ ⟨hu, hz⟩)
  have hgd : ∀ z ∈ Uo, DifferentiableAt ℝ gU z := fun z hz ↦
    (hgs.differentiableOn (by norm_num)).differentiableAt (hUopen.mem_nhds hz)
  have hgd2 : ∀ z ∈ Uo, DifferentiableAt ℝ (fderiv ℝ gU) z := fun z hz ↦
    ((hgs.fderiv_of_isOpen (m := 2) hUopen (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt
      (hUopen.mem_nhds hz)
  have hpre : IsOpen {z : R2 | z - nR ∈ Uo} := hUopen.preimage (continuous_id.sub continuous_const)
  have hfd : ∀ z, z - nR ∈ Uo → HasFDerivAt (T.Vlt m u) (fderiv ℝ gU (z - nR)) z := by
    intro z hz
    rw [hV]
    have h1 := ((hgd (z - nR) hz).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const nR)).add_const c
    simpa using h1
  have hfdeq : fderiv ℝ (T.Vlt m u) =ᶠ[nhds x] fun z ↦ fderiv ℝ gU (z - nR) := by
    filter_upwards [hpre.mem_nhds (show x ∈ {z : R2 | z - nR ∈ Uo} from hyU)] with z hz
    exact (hfd z hz).fderiv
  have hfd2 : HasFDerivAt (fderiv ℝ (T.Vlt m u)) (fderiv ℝ (fderiv ℝ gU) (x - nR)) x := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hfdeq
    have h1 := (hgd2 (x - nR) hyU).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const nR)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1
  have hy : x - nR ∈ Metric.ball (0 : R2) 2 := by rw [Metric.mem_ball, dist_zero_right]; exact hy2
  have hkmax : 2 ≤ (T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2) := by omega
  have hT1 : ∀ i j : Fin 2, |fderiv ℝ (fun x' ↦ gU x' i) (x - nR) (e j)| ≤ Kc.P ^ 2 := by
    intro i j
    have h1 := hRH.taylorU u hu i 1 (by omega)
    exact Evolution.abs_iterPartial_le_of_cnormOn (by positivity) h1 [j] (by simp) (x - nR) hy
  have hT2 : ∀ i j l : Fin 2, |fderiv ℝ (fun x' ↦ fderiv ℝ (fun x'' ↦ gU x'' i) x' (e j)) (x - nR)
      (e l)| ≤ Kc.P ^ 3 := by
    intro i j l
    have h1 := hRH.taylorU u hu i 2 hkmax
    exact Evolution.abs_iterPartial_le_of_cnormOn (by positivity) h1 [l, j] (by simp) (x - nR) hy
  have hb1 := olderBackground_C2_near_site_aux_opnorm1 (hgd (x - nR) hyU) (by positivity) hT1
  have hb2 := olderBackground_C2_near_site_aux_opnorm2 hUopen hyU hgs (by positivity) hT2
  have hP2 : Kc.P ^ 2 ≤ P ^ 2 := by gcongr
  have hP3 : Kc.P ^ 3 ≤ P ^ 3 := by gcongr
  refine ⟨(hfd x hyU).differentiableAt, hfd2.differentiableAt, ?_, ?_⟩
  · rw [(hfd x hyU).fderiv]; linarith
  · rw [hfd2.fderiv]; linarith

/-- The `C²` bounds of `uL_hessian_near_node_aux_C2win` from the insertion time on. -/
theorem olderBackground_C2_near_site_aux_C2 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : TowerData g κc Pr) (m : ℕ) (s : ℝ)
    {R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s)} {Kc : Layer.S4Const} {Nprev Cg : ℝ}
    (hRH : Layer.RecipeHyp (T.pl.P m) R Kc Nprev Cg) {P : ℝ} (hP : Kc.P ≤ P) (hP0 : 0 ≤ Kc.P)
    {r : ℝ} (hr : ∀ u ∈ Icc (T.pl.tIn m) s, ∀ x ∈ Metric.closedBall (0 : R2) r,
      ‖x - T.nodeRel m u‖ < 2 ∧ x - T.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4)) :
    ∀ u ∈ Icc (T.pl.tIn m) s, ∀ x ∈ Metric.closedBall (0 : R2) r,
      DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
      ‖fderiv ℝ (T.Vlt m u) x‖ ≤ 4 * P ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤ 8 * P ^ 3 :=
  uL_hessian_near_node_aux_C2win T m s (T.pl.tIn m) le_rfl hRH hP hP0 hr

/-- `C²` bounds for the background velocity near the centre: with nodes within 1 of the centre and
the velocity law up to `s`, on the ball of radius `2 N_m^(-2+9β/4)` the background `Vlt m` has
`‖D Vlt‖ ≤ 4 P_m²` and `‖D² Vlt‖ ≤ 8 P_m³`. -/
theorem olderBackground_C2_near_site (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (b : RingBaseParams g) (Cr : ℝ → ℝ) :
    ∃ N₃ : ℝ → ℝ, ∀ (T : Tower.TowerData g κc Pr) (Cg En : ℝ → ℝ) (k m : ℕ) (s : ℝ),
      1 ≤ m → m ≤ k + 1 → T.pl.tIn m ≤ s → N₃ (T.pl.P m).β ≤ T.pl.N m →
      0 < (T.pl.P m).β → (T.pl.P m).β ≤ 1 / 80 → 0 ≤ T.pl.tIn m →
      (2 ≤ Real.log (T.pl.N m) ∧ T.pl.base.N0 ≤ Real.log (T.pl.N m) ∧
        T.pl.base.A0 ≤ Real.log (T.pl.N m) ∧
        Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N m) ∧ b.Gbar0 ≤ Real.log (T.pl.N m) ∧
        g.r₀ ≤ Real.log (T.pl.N m) ∧ g.r₀⁻¹ ≤ Real.log (T.pl.N m) ∧
        ∀ u ∈ Icc (T.pl.tIn m) s, |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0)) →
      T.BaseOKRing Cg b →
      (∀ u ∈ Icc (T.pl.tIn m) s, |deriv T.pl.ψ u| ≤ Real.log (T.pl.N m)) → T.SteerAlongRun η s →
      (∀ i, 1 ≤ i → i < m → Real.exp 1 ≤ T.pl.N i ∧
        T.pl.N i ≤ (Real.log (T.pl.N m) / (2 * (T.pl.P (i + 1)).β)) ^ (4 / (T.pl.P i).β) ∧
        T.pl.N i ^ 2 ≤ T.pl.N (i + 1) ∧
        0 < (T.pl.P i).β ∧ (T.pl.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T.pl.P i).β = 2 ^ h * (T.pl.P m).β) →
      (∀ j, 1 ≤ j → j < m → T.StagePDEAtRing Cr j s ∧ T.StageSizesAtRing K hK χ₀ hχ Cr j s) →
      T.StagePDEAtRing Cr m s →
      (∀ j, 1 ≤ j → j < m → ∀ u ∈ Icc (T.pl.tIn m) s,
        ‖T.nodeRel j u‖ ≤ T.pl.N j ^ (-2 + 2 * T.betaL j) * T.gaugeL En j) →
      (∀ j, 1 ≤ j → j < m → T.gaugeL En j ≤ T.gaugeL Cg j / 2) →
      (∀ β, Cr β ≤ Cg β) →
      (∀ j, j < m → T.pl.t j ≤ T.pl.tIn m) →
      (∀ j, 1 ≤ j → j < m → ∀ u ∈ Icc (T.pl.tIn m) s, |T.pl.Omega j u| ≤ 3.3 * T.pl.sigmaFlat j) →
      (∀ j, 1 ≤ j → j < m → T.pl.sigmaFlat j ≤ 6 * (T.pl.N j ^ ((T.pl.P j).β / 2) * T.gaugeL Cr j) ∧
        1 ≤ T.pl.sigmaFlat j) →
      1 ≤ T.pl.sigmaFlat (m - 1) →
      T.NodeKinematics k s → (∀ u ∈ Icc 0 s, ‖T.xc u‖ ≤ g.R₀ / 4) →
      (∀ j, j < m → ∀ u ∈ Icc (T.pl.tIn j) s, ‖T.node j u‖ ≤ g.R₀ / 4) →
      (∀ u ∈ Icc (T.pl.tIn m) s, ‖T.nodeRel m u‖ ≤ 1) →
      T.UsesKOn K (m - 1) s →
      ∀ u ∈ Icc (T.pl.tIn m) s,
        ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
        ‖fderiv ℝ (T.Vlt m u) x‖ ≤ 4 * T.gaugeL Cr m ^ 2 ∧
        ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤ 8 * T.gaugeL Cr m ^ 3 := by
  refine ⟨fun _ ↦ 1, ?_⟩
  intro T Cg En k m s _ _ _ hN3 hβ0 hβ80 _ hA2 _ _ _ _ _ hPDEm _ _ _ _ _ _ _ _ _ _ hoff _
  obtain ⟨R, _, -, Kc, hRH, -, -⟩ := hPDEm
  have hP : Kc.P ≤ T.gaugeL Cr m := hRH.gauge.P
  have hP0 : 0 ≤ Kc.P := zero_le_one.trans Kc.P_one
  have hN1 : 1 ≤ T.pl.N m := hN3
  have hNpos : 0 < T.pl.N m := zero_lt_one.trans_le hN1
  have hlog2 : 2 ≤ Real.log (T.pl.N m) := hA2.1
  have hNe : Real.exp 2 ≤ T.pl.N m := by
    have := Real.exp_le_exp.mpr hlog2
    rwa [Real.exp_log hNpos] at this
  have hN4 : (4 : ℝ) ≤ T.pl.N m := by
    have h : (4 : ℝ) ≤ Real.exp 2 := by cega
    exact h.trans hNe
  have hρ : T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) ≤ 1 / 4 := by
    have hexp : -2 + 9 / 4 * (T.pl.P m).β ≤ -1 := by linarith
    calc T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) ≤ T.pl.N m ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 hexp
      _ = (T.pl.N m)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 4 := by rw [inv_le_comm₀ hNpos (by norm_num)]; linarith
  have hr4 := g.four_le_r₀
  have hr : ∀ u ∈ Icc (T.pl.tIn m) s,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
      ‖x - T.nodeRel m u‖ < 2 ∧ x - T.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro u hu x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx2 : ‖x‖ ≤ 1 / 2 := by linarith
    have hd : ‖x - T.nodeRel m u‖ < 2 := by
      calc ‖x - T.nodeRel m u‖ ≤ ‖x‖ + ‖T.nodeRel m u‖ := norm_sub_le _ _
        _ ≤ 1 / 2 + 1 := add_le_add hx2 (hoff u hu)
        _ < 2 := by norm_num
    refine ⟨hd, ?_⟩
    change -(3 * g.r₀ / 4) < (x - T.nodeRel m u) 1
    have h1 : |(x - T.nodeRel m u) 1| ≤ ‖x - T.nodeRel m u‖ := by
      have := PiLp.norm_apply_le (x - T.nodeRel m u) 1
      rw [Real.norm_eq_abs] at this; exact this
    have := (abs_le.mp h1).1
    linarith
  intro u hu x hx
  have h := olderBackground_C2_near_site_aux_C2 T m s hRH hP hP0 hr u hu x hx
  exact h

/-- The PDE interface of the ring tower: built layers are those with stage sizes at landing, and the
stage PDE, sizes, force, realisation, rows, steering, carried pieces and layer proposition are the
ring predicates for the velocity law `K`, corrector `χ₀`, cutoff `η` and base `b`. -/
@[expose] def PDEIface.ofPDE (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) :
      PDEIface g κc Pr where
  childBuilt := fun T Cg m ↦ T.ChildBuiltAtRing K hK χ₀ hχ Cg m
  forceOK := fun T m s ↦ T.ForceOKAtRing K m s
  stagePDE := fun T Cg m s ↦ T.StagePDEAtRing Cg m s
  sizes := fun T Cg m s ↦ T.StageSizesAtRing K hK χ₀ hχ Cg m s
  realised := fun T m τ ↦ T.RealisedAtRing K χ₀ m τ
  rows := fun Cg Cε Nrow NStar ↦
    RowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cg Cε Nrow NStar
  steering := fun T τ ↦ T.SteerAlongRun η τ
  carriedPiece := fun T Cg m _r τ ↦ T.StageSizesAtRing K hK χ₀ hχ Cg m τ
  layerPropOn := fun T Cg k τ ↦ T.StagePDEAtRing Cg (k + 1) τ ∧
    (T.LandedR (k + 1) → T.pl.t (k + 1) ≤ τ → T.StageSizesAtRing K hK χ₀ hχ Cg (k + 1) τ)

/-- Casting a recipe along equal layer parameters and backgrounds keeps its kinematics, layer fields
and forces. -/
theorem isKinOnRing_transport_aux_cast {κ : ℝ} {g : RingGeom} {p p' : Layer.LayerParams}
    {B B' : Layer.NodeBackground g}
    (hp : p = p') (hB : B = B') (R' : Layer.NodeRecipeKin κ p'.M B') :
    ∃ R : Layer.NodeRecipeKin κ p.M B, R.X = R'.X ∧ R.Phi = R'.Phi ∧ R.Rtil = R'.Rtil ∧
    R.Rhat = R'.Rhat ∧ R.ad = R'.ad ∧ R.bd = R'.bd ∧
      R.xiN = R'.xiN ∧ (∀ (Pr : Layer.Profiles) (N tt : ℝ), Layer.sigmaNext κ Pr p R N tt =
        Layer.sigmaNext κ Pr p' R' N tt) ∧
      (∀ (N : ℝ) (w : ℝ → ℝ) (θ tt : ℝ), R.Omega N w θ tt = R'.Omega N w θ tt) ∧
      (Layer.ExactSiteCoeffs p R ↔ Layer.ExactSiteCoeffs p' R') ∧
      (Layer.AmpBound p R ↔ Layer.AmpBound p' R') ∧
      (∀ (Kc : Layer.S4Const) (N C : ℝ), Layer.RecipeHyp p R Kc N C ↔
        Layer.RecipeHyp p' R' Kc N C) ∧
      (∀ ε : ℝ, Layer.DressHyp R ε ↔ Layer.DressHyp R' ε) ∧
      (∀ (Kop : KOp) (Pr : Layer.Profiles) (N : ℝ) (χ₀ : R2 → ℝ) (tv tm : ℝ)
        (Csz : ℕ → ℝ) (Csh : ℝ),
        Layer.StageOutputRing Kop Pr p B R N χ₀ tv tm Csz Csh ↔
        Layer.StageOutputRing Kop Pr p' B' R' N χ₀ tv tm Csz Csh) ∧
      (∀ (Kop : KOp) (Pr : Layer.Profiles) (N : ℝ) (χ₀ : R2 → ℝ),
        Layer.gamLayer Pr p R N = Layer.gamLayer Pr p' R' N ∧ Layer.omegaLayerR Pr p R N χ₀ =
          Layer.omegaLayerR Pr p' R' N χ₀ ∧
          Layer.vLayer Kop Pr p R N χ₀ = Layer.vLayer Kop Pr p' R' N χ₀) ∧
      (∀ (Kop : KOp) (Pr : Layer.Profiles) (N : ℝ),
        Layer.FgoodG Kop Pr p R N = Layer.FgoodG Kop Pr p' R' N ∧ Layer.FgoodO Kop Pr p R N =
          Layer.FgoodO Kop Pr p' R' N ∧
          Layer.Ftilde Pr p R N = Layer.Ftilde Pr p' R' N) := by
  subst hp; subst hB
  exact ⟨R', rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦
      rfl, Iff.rfl, Iff.rfl, fun _ _ _ ↦ Iff.rfl, fun _ ↦ Iff.rfl,
    fun _ _ _ _ _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- A recipe has the kinematics of `T` iff its cast has the kinematics of `S`, when the two towers
share the layer data of `m` up to `s`. -/
theorem isKinOnRing_transport_aux_kin {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (S T : Tower.TowerData g κc Pr) (m : ℕ) (s : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s))
    (R' : Layer.NodeRecipeKin κc (S.pl.P m).M (S.nbg m s))
    (hX : R.X = R'.X) (hΦ : R.Phi = R'.Phi) (hRh : R.Rtil = R'.Rtil) (hxi : R.xiN = R'.xiN)
    (hE : Layer.ExactSiteCoeffs (T.pl.P m) R ↔ Layer.ExactSiteCoeffs (S.pl.P m) R')
    (htIn : T.pl.tIn m = S.pl.tIn m)
    (hXf : ∀ t' ∈ Icc (S.pl.tIn m) s, T.pl.X m t' = S.pl.X m t')
    (hXiN : ∀ t' ∈ Icc (S.pl.tIn m) s, T.pl.xiN m t' = S.pl.xiN m t')
    (hPhi : ∀ u ∈ Icc (S.pl.tIn m) s, ∀ t' ∈ Icc (S.pl.tIn m) s, T.pl.Phi m t' u = S.pl.Phi m t' u)
    (hRhat : ∀ u ∈ Icc (S.pl.tIn m) s, ∀ t' ∈ Icc (S.pl.tIn m) s,
      T.pl.Rhat m t' u = S.pl.Rhat m t' u) :
    (T.IsKinOnRing m s R ↔ S.IsKinOnRing m s R') := by
  constructor
  · intro hR
    refine ⟨fun t' ht' x ↦ ?_, fun u hu t' ht' ↦ ?_, fun u hu t' ht' ↦
        ?_, fun t' ht' ↦ ?_, hE.1 hR.exact⟩
    · rw [← hX, hR.X_eq t' (htIn ▸ ht') x, hXf t' ht']
    · rw [← hΦ, hR.Phi_eq u (htIn ▸ hu) t' (htIn ▸ ht'), hPhi u hu t' ht']
    · rw [← hRh, hR.Rtil_eq u (htIn ▸ hu) t' (htIn ▸ ht'), hRhat u hu t' ht']
    · rw [← hxi, ← hR.xiN_eq t' (htIn ▸ ht'), hXiN t' ht']
  · intro hR
    refine ⟨fun t' ht' x ↦ ?_, fun u hu t' ht' ↦ ?_, fun u hu t' ht' ↦
        ?_, fun t' ht' ↦ ?_, hE.2 hR.exact⟩
    · rw [htIn] at ht'
      rw [hX, hR.X_eq t' ht' x, hXf t' ht']
    · rw [htIn] at hu ht'
      rw [hΦ, hR.Phi_eq u hu t' ht', hPhi u hu t' ht']
    · rw [htIn] at hu ht'
      rw [hRh, hR.Rtil_eq u hu t' ht', hRhat u hu t' ht']
    · rw [htIn] at ht'
      rw [hxi, ← hR.xiN_eq t' ht', hXiN t' ht']

/-- Towers that agree through stage `k` share, for `m ≤ k` up to `s ≤ t_k`, the phase, propagators,
layer fields, node offset and wave vector of layer `m`. -/
theorem isKinOnRing_transport_aux_pins {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T T' : Tower.TowerData g κc Pr) (k : ℕ)
    (h : T.AgreesUpTo T' k) (m : ℕ) (hm : m ≤ k)
    (s : ℝ) (hs : s ≤ T.pl.t k) :
    T'.pl.P m = T.pl.P m ∧ T'.pl.N (m - 1) = T.pl.N (m - 1) ∧ T'.pl.tIn m = T.pl.tIn m ∧
    T'.pl.t m = T.pl.t m ∧
      (∀ t' ∈ Icc (T.pl.tIn m) s, T'.pl.X m t' = T.pl.X m t') ∧
      (∀ u ∈ Icc (T.pl.tIn m) s, ∀ t' ∈ Icc (T.pl.tIn m) s, T'.pl.Phi m t' u = T.pl.Phi m t' u) ∧
      (∀ u ∈ Icc (T.pl.tIn m) s, ∀ t' ∈ Icc (T.pl.tIn m) s, T'.pl.Rhat m t' u = T.pl.Rhat m t' u) ∧
      (∀ t' ∈ Icc (T.pl.tIn m) s,
        T'.pl.θL m t' = T.pl.θL m t' ∧ T'.pl.omL m t' = T.pl.omL m t' ∧
        T'.pl.uL m t' = T.pl.uL m t') ∧
      (∀ t' ∈ Icc (T.pl.tIn m) s, T'.nodeRel m t' = T.nodeRel m t') ∧
      (∀ t' ∈ Icc (T.pl.tIn m) s, T'.pl.xiN m t' = T.pl.xiN m t') := by
  have hP : T'.pl.P m = T.pl.P m := (h.pl.params m hm).1
  have hN : T'.pl.N (m - 1) = T.pl.N (m - 1) := by
    unfold Tower.TowerData.N
    rcases Nat.eq_zero_or_pos (m - 1) with h0 | h0
    · simp [h0, h.pl.base]
    · rw [ite_eq_right h0.ne', ite_eq_right h0.ne', (h.pl.params (m - 1) (by omega)).1]
  have htIn' : T'.pl.tIn m = T.pl.tIn m := by
    unfold Tower.TowerData.tIn; exact (h.pl.times (m - 1) (by omega)).1
  refine ⟨hP, hN, htIn', (h.pl.times m hm).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t' ht' ↦ (h.pl.fields m hm t' (ht'.2.trans hs)).2.2.2
  · exact fun u hu t' ht' ↦ (h.pl.kin m hm u (hu.2.trans hs) t' (ht'.2.trans hs)).1
  · exact fun u hu t' ht' ↦ (h.pl.kin m hm u (hu.2.trans hs) t' (ht'.2.trans hs)).2
  · intro t' ht'
    have hf := h.pl.fields m hm t' (ht'.2.trans hs)
    exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
  · intro t' ht'
    unfold Tower.TowerData.nodeRel
    rw [h.nodes m hm t' (ht'.2.trans hs), h.site t' (ht'.2.trans hs)]
  · intro t' ht'
    unfold Tower.TowerData.xiN
    rw [h.pl.control t' (ht'.2.trans hs), (h.pl.fields m hm t' (ht'.2.trans hs)).2.2.2]

/-- The right derivative of the clamped tangent extension of a path on `[a, τ]` is the derivative of
the path at every `t ∈ [a, τ]`. -/
private theorem realisedAtRing_restrict_aux_clampVel2 (p : ℝ → R2) (a τ : ℝ) (haτ : a < τ)
    (hreg : ∀ u ∈ Icc a τ, DifferentiableWithinAt ℝ p (Icc a τ) u) (t : ℝ) (ht : t ∈ Icc a τ)
    (ht0 : 0 ≤ t) :
    derivWithin (fun s ↦ p (max (min s τ) a) + (s - max (min s τ) a) •
      derivWithin p (Icc a τ) (max (min s τ) a)) (Ici 0) t
      = derivWithin p (Icc a τ) t := by
  set v : ℝ → R2 := derivWithin p (Icc a τ)
  set f : ℝ → R2 := fun s ↦
      p (max (min s τ) a) + (s - max (min s τ) a) • v (max (min s τ) a) with hf
  have hUI : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) t := uniqueDiffOn_Ici 0 t ht0
  have hmid : HasDerivWithinAt f (v t) (Icc a τ) t := by
    have hp : HasDerivWithinAt p (v t) (Icc a τ) t := (hreg t ht).hasDerivWithinAt
    refine hp.congr (fun s hs ↦ ?_) ?_
    · simp only [hf, min_eq_left hs.2, max_eq_left hs.1, sub_self, zero_smul, add_zero]
    · simp only [hf, min_eq_left ht.2, max_eq_left ht.1, sub_self, zero_smul, add_zero]
  have hleft : a = t → HasDerivWithinAt f (v t) (Iic a) t := by
    intro hta
    have ha : HasDerivWithinAt (fun s : ℝ ↦ p a + (s - a) • v a) ((1 : ℝ) • v a) (Iic a) t :=
      (((hasDerivWithinAt_id t (Iic a)).sub_const a).smul_const (v a)).const_add (p a)
    rw [one_smul] at ha
    rw [← hta] at ha ⊢
    refine ha.congr (fun s hs ↦ ?_) ?_
    · have h1 : max (min s τ) a = a := by grind
      simp only [hf, h1]
    · simp only [hf, min_eq_left haτ.le, max_self, sub_self, zero_smul, add_zero]
  have hright : t = τ → HasDerivWithinAt f (v t) (Ici τ) t := by
    intro htτ
    have ha : HasDerivWithinAt (fun s : ℝ ↦ p τ + (s - τ) • v τ) ((1 : ℝ) • v τ) (Ici τ) t :=
      (((hasDerivWithinAt_id t (Ici τ)).sub_const τ).smul_const (v τ)).const_add (p τ)
    rw [one_smul] at ha
    rw [htτ] at ha ⊢
    refine ha.congr (fun s hs ↦ ?_) ?_
    · have h1 : max (min s τ) a = τ := by grind
      simp only [hf, h1]
    · simp only [hf, min_self, max_eq_left haτ.le, sub_self, zero_smul, add_zero]
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · have htτ' : t < τ := hta ▸ haτ
    have h2 : HasDerivWithinAt f (v t) (Iic a ∪ Icc a τ) t := (hleft hta).union hmid
    have h4 : HasDerivWithinAt f (v t) (Ici 0 ∩ Iio τ) t := h2.mono fun s hs ↦ by grind
    rw [← derivWithin_inter (Iio_mem_nhds htτ')]
    exact h4.derivWithin (hUI.inter (Iio_mem_nhds htτ'))
  rcases eq_or_lt_of_le ht.2 with htτ | htτ
  · have h2 : HasDerivWithinAt f (v t) (Icc a τ ∪ Ici τ) t := hmid.union (hright htτ)
    have h4 : HasDerivWithinAt f (v t) (Ici 0 ∩ Ioi a) t := h2.mono fun s hs ↦ by grind
    rw [← derivWithin_inter (Ioi_mem_nhds hta)]
    exact h4.derivWithin (hUI.inter (Ioi_mem_nhds hta))
  · have hn : Ioo a τ ∈ 𝓝 t := Ioo_mem_nhds hta htτ
    have h4 : HasDerivWithinAt f (v t) (Ici 0 ∩ Ioo a τ) t := hmid.mono fun s hs ↦
        ⟨le_of_lt hs.2.1, le_of_lt hs.2.2⟩
    rw [← derivWithin_inter hn]
    exact h4.derivWithin (hUI.inter hn)

/-- The node velocity of the background of layer `m` does not depend on the horizon `ts ≤ t₁`. -/
private theorem realisedAtRing_restrict_aux_nodeVel2 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ) (t₁ ts : ℝ) (hts : ts ≤ t₁) (hlt : T.pl.tIn m < ts)
    (hreg : ∀ u ∈ Icc (T.pl.tIn m) t₁,
      DifferentiableWithinAt ℝ (T.node m) (Icc (T.pl.tIn m) t₁) u) :
    ∀ t ∈ Icc (T.nbg m ts).tIn (T.nbg m ts).τ, nodeVel (T.nbg m ts).xc t =
      nodeVel (T.nbg m t₁).xc t := by
  intro t ht
  have ht' : t ∈ Icc (T.pl.tIn m) ts := ht
  have hlt1 : T.pl.tIn m < t₁ := hlt.trans_le hts
  have hsub : Icc (T.pl.tIn m) ts ⊆ Icc (T.pl.tIn m) t₁ := Icc_subset_Icc le_rfl hts
  have hreg' : ∀ u ∈ Icc (T.pl.tIn m) ts,
      DifferentiableWithinAt ℝ (T.node m) (Icc (T.pl.tIn m) ts) u :=
    fun u hu ↦ (hreg u (hsub hu)).mono hsub
  unfold nodeVel
  by_cases ht0 : 0 ≤ t
  swap
  · have hcl : t ∉ closure (Ici (0 : ℝ)) := by rw [closure_Ici]; exact ht0
    rw [derivWithin_zero_of_notMem_closure hcl, derivWithin_zero_of_notMem_closure hcl]
  have e1 := realisedAtRing_restrict_aux_clampVel2 (T.node m) (T.pl.tIn m) ts hlt hreg' t ht' ht0
  have e2 := realisedAtRing_restrict_aux_clampVel2 (T.node m) (T.pl.tIn m) t₁ hlt1 hreg
      t (hsub ht') ht0
  have e3 : derivWithin (T.node m) (Icc (T.pl.tIn m) ts) t =
      derivWithin (T.node m) (Icc (T.pl.tIn m) t₁) t :=
    derivWithin_subset hsub (uniqueDiffOn_Icc hlt t ht') (hreg t (hsub ht'))
  change derivWithin (fun s ↦ T.node m (max (min s ts) (T.pl.tIn m)) +
      (s - max (min s ts) (T.pl.tIn m)) •
      derivWithin (T.node m) (Icc (T.pl.tIn m) ts) (max (min s ts) (T.pl.tIn m))) (Ici 0) t
    = derivWithin (fun s ↦ T.node m (max (min s t₁) (T.pl.tIn m)) +
      (s - max (min s t₁) (T.pl.tIn m)) •
      derivWithin (T.node m) (Icc (T.pl.tIn m) t₁) (max (min s t₁) (T.pl.tIn m))) (Ici 0) t
  rw [e1, e2, e3]

/-- The node backgrounds of layer `m` with horizons `t₁` and `ts ≤ t₁` agree up to `ts`. -/
theorem realisedAtRing_restrict_aux_bg {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ)
    (t₁ ts : ℝ) (hts : ts ≤ t₁) (hlt : T.pl.tIn m < ts)
    (hreg : ∀ u ∈ Icc (T.pl.tIn m) t₁,
      DifferentiableWithinAt ℝ (T.node m) (Icc (T.pl.tIn m) t₁) u) :
    Layer.BgAgreeRing (T.nbg m t₁) (T.nbg m ts) ts := by
  refine ⟨rfl, rfl, rfl, fun u hu ↦ ?_⟩
  have hu' : u ∈ Icc (T.pl.tIn m) ts := hu
  have hm1 : min u ts = u := min_eq_left hu'.2
  have hm2 : min u t₁ = u := min_eq_left (hu'.2.trans hts)
  have hmax : max u (T.pl.tIn m) = u := max_eq_left hu'.1
  have hsub : Icc (T.pl.tIn m) ts ⊆ Icc (T.pl.tIn m) t₁ := Icc_subset_Icc le_rfl hts
  have e3 : derivWithin (T.node m) (Icc (T.pl.tIn m) ts) u =
      derivWithin (T.node m) (Icc (T.pl.tIn m) t₁) u :=
    derivWithin_subset hsub (uniqueDiffOn_Icc hlt u hu') (hreg u (hsub hu'))
  have hv := (realisedAtRing_restrict_aux_nodeVel2 T m t₁ ts hts hlt hreg u hu).symm
  refine ⟨?_, ?_, ?_, ?_, hv⟩
  · funext x; simp only [Tower.TowerData.nbg, hm1, hm2, hmax]
  · funext x; simp only [Tower.TowerData.nbg, hm1, hm2, hmax, e3]
  · funext x; simp only [Tower.TowerData.nbg, hm1, hm2, hmax]
  · simp only [Tower.TowerData.nbg, hm1, hm2, hmax, e3, sub_self, zero_smul, add_zero]

/-- Realisation of layer `m` up to `t₁` implies realisation up to any earlier `ts > t_in`. -/
theorem realisedAtRing_restrict {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (K : KOp) (χ₀ : R2 → ℝ)
    (T : Tower.TowerData g κc Pr)
    (m : ℕ) (t₁ ts : ℝ) (hts : ts ∈ Icc (T.pl.tIn m) t₁) (hlt : T.pl.tIn m < ts)
    (hreg : ∀ u ∈ Icc (T.pl.tIn m) t₁, DifferentiableWithinAt ℝ (T.node m) (Icc (T.pl.tIn m) t₁) u)
    (h : T.RealisedAtRing K χ₀ m t₁) : T.RealisedAtRing K χ₀ m ts := by
  obtain ⟨R, hR, hθ, hω, hu, hσn, hΩ, hsm⟩ := h
  obtain ⟨R', hR', hXt, hΦ, hRh, had, hbd⟩ := isKinOnRing_restrict T m t₁ ts hts hlt hreg R hR
  have hB := realisedAtRing_restrict_aux_bg T m t₁ ts hts.2 hlt hreg
  have hK : Layer.KinAgreeRing R R' ts :=
    ⟨fun s _ ↦ ⟨by rw [hXt], by rw [had], by rw [hbd]⟩, fun s _ s' _ ↦ ⟨by rw [hΦ], by rw [hRh]⟩⟩
  have hcg := Layer.layer_causal_congr K Pr (T.pl.P m) R R' (T.pl.N (m - 1)) χ₀ ts hB hK hts.1
  obtain ⟨hν, -, hdat⟩ := Layer.layer_causal_congr_aux_data R R' hB hK hts.1 (T.pl.P m).N
  have hsig : ∀ tt, Layer.sigmaNext κc Pr (T.pl.P m) R' (T.pl.N (m - 1)) tt =
      Layer.sigmaNext κc Pr (T.pl.P m) R (T.pl.N (m - 1)) tt := by
    intro tt
    unfold Layer.sigmaNext Layer.NodeRecipeKin.Agrad Layer.NodeRecipeKin.Theta
        Layer.NodeRecipeKin.growth
        Layer.NodeRecipeKin.xi
      Layer.NodeRecipeKin.xiN
    rw [hRh, hXt]; rfl
  have hO : ∀ tt, R'.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m ts) (T.pl.N (m - 1)))
      (T.pl.P m).thetaSeed tt =
      R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m t₁) (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed tt := by
    intro tt
    unfold Layer.NodeRecipeKin.Omega Layer.NodeRecipeKin.whatD
    rw [hRh, ← hν]; rfl
  have himu : ∀ t' ∈ Icc (T.pl.tIn m) ts, (T.nbg m ts).imu t' = (T.nbg m t₁).imu t' := by
    intro t' ht'
    unfold Layer.NodeBackground.imu
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu' : u ∈ Icc (T.pl.tIn m) ts := by
      rw [uIcc_of_le (show (T.nbg m ts).tIn ≤ t' from ht'.1)] at hu; exact ⟨hu.1, hu.2.trans ht'.2⟩
    exact ((hdat u hu').2.2.2.2.2.2.2.1).symm
  refine ⟨R', hR', fun t' ht' x ↦ ?_, fun t' ht' x ↦ ?_, fun t' ht' x ↦ ?_, ?_, ?_, ?_⟩
  · rw [← (hcg t' ht').1]; exact hθ t' ⟨ht'.1, ht'.2.trans hts.2⟩ x
  · rw [← (hcg t' ht').2.2.2.1]; exact hω t' ⟨ht'.1, ht'.2.trans hts.2⟩ x
  · rw [← (hcg t' ht').2.2.2.2.1]; exact hu t' ⟨ht'.1, ht'.2.trans hts.2⟩ x
  · intro htm
    rw [hsig]; exact hσn (htm.trans hts.2)
  · intro hm1 t' ht'
    rw [hO t', himu t' ht']; exact hΩ hm1 t' ⟨ht'.1, ht'.2.trans hts.2⟩
  · intro t' ht'
    obtain ⟨s1, s2, s3⟩ := hsm t' ⟨ht'.1, ht'.2.trans hts.2⟩
    have hxc : (T.nbg m ts).xc t' = (T.nbg m t₁).xc t' := ((hB.2.2.2 t' ht').2.2.2.1).symm
    rw [← (hcg t' ht').1, ← (hcg t' ht').2.2.2.1, ← (hcg t' ht').2.2.2.2.1, hxc]
    exact ⟨s1, s2, s3⟩

/-- A layer realised up to time `τ` is realised on the one-point interval at its insertion time. -/
theorem realisedAtRing_at_tIn {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (T' : Tower.TowerData g κc Pr) (m : ℕ) (τ : ℝ)
    (hτ : T'.pl.tIn m ≤ τ) (h : T'.RealisedAtRing Kop χ₀ m τ) :
      T'.RealisedAtRing Kop χ₀ m (T'.pl.tIn m) := by
  obtain ⟨R, hKR, hθ, hom, hu, hsig, hOm, _⟩ := h
  have hsub : (Icc (T'.nbg m (T'.pl.tIn m)).tIn (T'.nbg m (T'.pl.tIn m)).τ).Subsingleton := by
    change (Icc (T'.pl.tIn m) (T'.pl.tIn m)).Subsingleton
    rw [Icc_self]
    exact subsingleton_singleton
  have hmem : T'.pl.tIn m ∈ Icc (T'.pl.tIn m) τ := ⟨le_rfl, hτ⟩
  have hTh : (T'.nbg m (T'.pl.tIn m)).toBackground.Th (T'.pl.tIn m) =
      (T'.nbg m τ).toBackground.Th (T'.pl.tIn m) := by
    funext x
    simp only [Tower.TowerData.nbg, min_self, min_eq_left hτ]
  have hxc : (T'.nbg m (T'.pl.tIn m)).xc (T'.pl.tIn m) = (T'.nbg m τ).xc (T'.pl.tIn m) := by
    simp [Tower.TowerData.nbg, min_eq_left hτ]
  obtain ⟨hG, hAσ⟩ := Evolution.Tower.local_step_repack_core_aux_bgG κc
      (T'.nbg m (T'.pl.tIn m)).toBackground (T'.nbg m τ).toBackground
  have hGt := hG (T'.pl.tIn m) hTh
  have hAf := (hAσ hTh).1
  have hkap : (T'.nbg m (T'.pl.tIn m)).kappaC (T'.pl.tIn m) =
      (T'.nbg m τ).kappaC (T'.pl.tIn m) := by
    have h1 : (T'.nbg m (T'.pl.tIn m)).GamC (T'.pl.tIn m) = (T'.nbg m τ).GamC (T'.pl.tIn m) := by
      change (T'.nbg m (T'.pl.tIn m)).toBackground.Th (T'.pl.tIn m) 0 =
          (T'.nbg m τ).toBackground.Th (T'.pl.tIn m) 0
      rw [hTh]
    have h2 : (T'.nbg m (T'.pl.tIn m)).rc (T'.pl.tIn m) = (T'.nbg m τ).rc (T'.pl.tIn m) := by
      change g.rad ((T'.nbg m (T'.pl.tIn m)).xc (T'.pl.tIn m)) =
          g.rad ((T'.nbg m τ).xc (T'.pl.tIn m)); rw [hxc]
    unfold Layer.NodeBackground.kappaC; rw [h1, h2]
  let R' : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m (T'.pl.tIn m)) :=
    ⟨R.Xt, R.Phi, R.ad, R.bd, R.Rhat,
      ⟨fun t _ ↦ BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _
        hsub t, R.phase.datum⟩,
      ⟨fun s hs ↦ R.flow.init s ⟨hs.1, hs.2.trans hτ⟩, fun s _ t _ ↦
        BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t⟩,
      ⟨fun s hs ↦ R.prop.init s ⟨hs.1, hs.2.trans hτ⟩, fun s _ t _ ↦
        BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t⟩⟩
  have hX' : ∀ t x, R'.X t x = R.X t x := fun _ _ ↦ rfl
  have hPhi' : ∀ t s, R'.Phi t s = R.Phi t s := fun _ _ ↦ rfl
  have hxi' : ∀ t, R'.xiN t = R.xiN t := fun _ ↦ rfl
  have hsigEq : ∀ T₀, Layer.sigmaNext κc Pr (T'.pl.P m) R' (T'.pl.N (m - 1)) T₀ =
      Layer.sigmaNext κc Pr (T'.pl.P m) R (T'.pl.N (m - 1)) T₀ := fun _ ↦ rfl
  have hsing : ∀ t' ∈ Icc (T'.pl.tIn m) (T'.pl.tIn m), t' = T'.pl.tIn m :=
    fun t' ht' ↦ le_antisymm ht'.2 ht'.1
  obtain ⟨hg0, -, -, hom0, hv0⟩ :=
    Layer.layer_vanishes_at_insertion_ring Kop hK Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀
  obtain ⟨hg0', -, -, hom0', hv0'⟩ :=
    Layer.layer_vanishes_at_insertion_ring Kop hK Pr (T'.pl.P m) R' (T'.pl.N (m - 1)) χ₀
  change Layer.gamLayer Pr (T'.pl.P m) R (T'.pl.N (m - 1)) (T'.pl.tIn m) = 0 at hg0
  change Layer.omegaLayerR Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ (T'.pl.tIn m) = 0 at hom0
  change Layer.vLayer Kop Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ (T'.pl.tIn m) = 0 at hv0
  change Layer.gamLayer Pr (T'.pl.P m) R' (T'.pl.N (m - 1)) (T'.pl.tIn m) = 0 at hg0'
  change Layer.omegaLayerR Pr (T'.pl.P m) R' (T'.pl.N (m - 1)) χ₀ (T'.pl.tIn m) = 0 at hom0'
  change Layer.vLayer Kop Pr (T'.pl.P m) R' (T'.pl.N (m - 1)) χ₀ (T'.pl.tIn m) = 0 at hv0'
  have hw : Layer.ramp Pr (T'.nbg m τ) (T'.pl.N (m - 1)) (T'.pl.tIn m) = 0 := by
    change Pr.wb (T'.pl.N (m - 1) * (T'.pl.tIn m - T'.pl.tIn m)) =
        0; rw [sub_self, mul_zero]; exact Pr.hw.zero 0 le_rfl
  have hw' : Layer.ramp Pr (T'.nbg m (T'.pl.tIn m)) (T'.pl.N (m - 1)) (T'.pl.tIn m) = 0 := by cas
  have hRtil : R'.Rtil (T'.pl.tIn m) (T'.pl.tIn m) = R.Rtil (T'.pl.tIn m) (T'.pl.tIn m) := by
    have h1 : (T'.nbg m (T'.pl.tIn m)).imu (T'.pl.tIn m) = 0 := intervalIntegral.integral_same
    have h2 : (T'.nbg m τ).imu (T'.pl.tIn m) = 0 := intervalIntegral.integral_same
    unfold Layer.NodeRecipeKin.Rtil
    rw [h1, h2]
  refine ⟨R', ⟨fun t' ht' x ↦ ?_, fun s hs t' ht' ↦ ?_, fun s hs t' ht' ↦
      ?_, fun t' ht' ↦ ?_, fun t ht ↦ ?_⟩,
    fun t' ht' x ↦ ?_, fun t' ht' x ↦ ?_, fun t' ht' x ↦ ?_, fun hle ↦ ?_, fun hm1 t' ht' ↦
      ?_, fun t' ht' ↦ ?_⟩
  · rw [hX']; exact hKR.X_eq t' ⟨ht'.1, ht'.2.trans hτ⟩ x
  · rw [hPhi']; exact hKR.Phi_eq s ⟨hs.1, hs.2.trans hτ⟩ t' ⟨ht'.1, ht'.2.trans hτ⟩
  · obtain rfl := hsing s hs; obtain rfl := hsing t' ht'
    rw [hRtil]; exact hKR.Rtil_eq _ hmem _ hmem
  · rw [hxi']; exact hKR.xiN_eq t' ⟨ht'.1, ht'.2.trans hτ⟩
  · have ht' : t = T'.pl.tIn m := le_antisymm ht.2 ht.1
    rw [ht']
    obtain ⟨ha, hb⟩ := hKR.exact (T'.pl.tIn m) hmem
    unfold Layer.NodeRecipeKin.a Layer.NodeRecipeKin.a0 at ha
    unfold Layer.NodeRecipeKin.b Layer.NodeRecipeKin.b0 at hb
    obtain ⟨hac, _⟩ := Evolution.Tower.local_step_repack_core_aux_coef
        (T'.nbg m (T'.pl.tIn m)).toBackground
      (T'.nbg m τ).toBackground R.Xt R.Xt (T'.pl.tIn m) rfl hGt hAf
    refine ⟨?_, ?_⟩
    · change R.ad (T'.pl.tIn m) =
          Layer.aCoef (T'.nbg m (T'.pl.tIn m)).toBackground R.Xt (T'.pl.tIn m);
          rw [hac]; exact ha
    · change κc * R.bd (T'.pl.tIn m) = (T'.nbg m (T'.pl.tIn m)).kappaC (T'.pl.tIn m) *
          Layer.bCoef R.Xt (T'.pl.tIn m)
      rw [hkap]; exact hb
  · obtain rfl := hsing t' ht'; rw [hθ _ hmem, hg0, hg0']
  · obtain rfl := hsing t' ht'; rw [hom _ hmem, hom0, hom0']
  · obtain rfl := hsing t' ht'; rw [hu _ hmem, hv0, hv0']
  · rw [hsigEq]; exact hsig (hle.trans hτ)
  · obtain rfl := hsing t' ht'
    rw [hOm hm1 _ hmem]
    unfold Layer.NodeRecipeKin.Omega
    rw [hw, hw']; simp
  · obtain rfl := hsing t' ht'
    rw [hg0', hom0', hv0']
    exact ⟨contDiff_const, contDiff_const, contDiffOn_const⟩

/-- A ring partial run up to `t₁` is a partial run up to every time `t₁'` between the stage start
and `t₁`. -/
theorem isPartialRun_restrict {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) {βn Λn aPn : ℝ} (t₁ t₁' : ℝ)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c βn Λn aPn t₁)
    (hmono : MonotoneOn T.pl.t {i | i ≤ k}) (h0 : 0 ≤ T.pl.tIn 1) (ht : t₁' ∈ Icc (T.pl.t k) t₁)
    (hdiff : DifferentiableAt ℝ T'.pl.ψ t₁') :
    T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c βn Λn aPn t₁' := by
  obtain ⟨hkt', ht'⟩ := ht
  obtain ⟨hag, hβ, hst, _, hlt, hland, hΛ, haP, h6, h7, h8, h9, h10, h11, h12, h13,
      hsteer, hreal, hnode, hK'⟩ := hrun
  have hsub : Icc (T.pl.t k) t₁' ⊆ Icc (T.pl.t k) t₁ := Icc_subset_Icc_right ht'
  refine ⟨hag, hβ, hst, hkt', hlt, fun h ↦ hland (h.trans_le ht'), hΛ, haP, h6,
      fun hk' t' ht'' hlt' ↦ h7 hk' t' (hsub ht'') hlt', fun hms ↦ h8 (hms.trans ht'),
    fun t' ht'' ↦ ?_, h10.mono (Icc_subset_Icc_right ht'), ⟨h11.1, hdiff, h11.2.2⟩, fun m hm1 hm ↦
      ?_, fun hms ↦ ?_,
    ⟨hsteer.1, fun t ht'' ↦ hsteer.2 t ⟨ht''.1, ht''.2.trans ht'⟩⟩, fun m hm1 hm ↦
      ?_, ⟨fun t' ht'' ↦ ?_, fun j hj t' ht'' h0 ↦ ?_,
      fun j hj1 hj hτ ↦ hnode.insert j hj1 hj (hτ.trans ht'),
        hnode.centre_cont.mono (Icc_subset_Icc_right ht'),
      fun j hj ↦ (hnode.nodes_cont j hj).mono (Icc_subset_Icc_right ht'),
      fun j hj ↦ (hnode.nodes_C1 j hj).mono (Icc_subset_Icc_right ht'), ?_, fun j hj hlt ↦ ?_⟩,
    ⟨fun m hm t ht'' htin y hy ↦ hK'.1 m hm t ⟨ht''.1, ht''.2.trans ht'⟩ htin y hy,
      fun t ht'' y hy ↦ hK'.2 t ⟨ht''.1, ht''.2.trans ht'⟩ y hy⟩⟩
  · have hsub' : Icc (T.pl.t k) (min t₁' (T'.pl.manStart (k + 1))) ⊆
        Icc (T.pl.t k) (min t₁ (T'.pl.manStart (k + 1))) :=
      Icc_subset_Icc_right (min_le_min ht' le_rfl)
    exact (h9 t' (hsub' ht'')).mono hsub'
  · obtain ⟨a, b', cc⟩ := h12 m hm1 hm
    have hs : Icc (T'.pl.tIn m) t₁' ⊆ Icc (T'.pl.tIn m) t₁ := Icc_subset_Icc_right ht'
    exact ⟨a.mono (Set.prod_mono hs hs), b'.mono (Set.prod_mono hs hs), fun s hs' t' ht'' ↦
        cc s (hs hs') t' (hs ht'')⟩
  · obtain ⟨ψref, pe, C, SD, h0, hder, hexc, hC⟩ := h13 (hms.trans ht')
    refine ⟨ψref, pe, C, SD, h0, fun t' ht'' ↦ ?_, hexc, fun t' ht'' ↦
        hC t' ⟨ht''.1, ht''.2.trans ht'⟩⟩
    exact (hder t' ⟨ht''.1, ht''.2.trans ht'⟩).mono (Icc_subset_Icc_right ht')
  · have htIn : T'.pl.tIn m ≤ t₁' := by
      have : T'.pl.tIn m ≤ T.pl.t k := by
        unfold Tower.TowerData.tIn; rw [(hag.pl.times (m - 1) (by omega)).1]
        exact hmono (show m - 1 ∈ {i | i ≤ k} by simp; omega)
            (show k ∈ {i | i ≤ k} by simp) (by omega)
      exact this.trans hkt'
    have htIn0 : 0 ≤ T'.pl.tIn m := by
      have h1 : T.pl.tIn 1 ≤ T'.pl.tIn m := by
        unfold Tower.TowerData.tIn; rw [(hag.pl.times (m - 1) (by omega)).1]
        exact hmono (show 1 - 1 ∈ {i | i ≤ k} by simp) (show m - 1 ∈
            {i | i ≤ k} by simp; omega) (by omega)
      exact h0.trans h1
    rcases eq_or_lt_of_le htIn with heq | hlt
    · rw [← heq]
      exact realisedAtRing_at_tIn Kop hK χ₀ T' m t₁ (htIn.trans ht') (hreal m hm1 hm)
    · exact Tower.realisedAtRing_restrict Kop χ₀ T' m t₁ t₁' ⟨htIn, ht'⟩ hlt
        (fun u hu ↦ (hnode.nodes m hm u hu (htIn0.trans hu.1)).differentiableWithinAt)
          (hreal m hm1 hm)
  · exact (hnode.centre t' ⟨ht''.1, ht''.2.trans ht'⟩).mono (Icc_subset_Icc_right ht')
  · exact (hnode.nodes j hj t' ⟨ht''.1, ht''.2.trans ht'⟩ h0).mono (Icc_subset_Icc_right ht')
  · rcases eq_or_lt_of_le ht' with h | h
    · rw [h]; exact hnode.centre_at
    · by_cases h0 : (0 : ℝ) ≤ t₁'
      · have hmem : Icc 0 t₁ ∈ 𝓝[Ici 0] t₁' :=
          mem_nhdsWithin.mpr ⟨Iio t₁, isOpen_Iio, h, fun y hy ↦ ⟨hy.2, le_of_lt hy.1⟩⟩
        exact (hnode.centre t₁' ⟨h0, ht'⟩).mono_of_mem_nhdsWithin hmem
      · refine HasFDerivWithinAt.of_notMem_closure ?_
        rw [closure_Ici]; exact h0
  · rcases eq_or_lt_of_le ht' with h | h
    · rw [h]; exact hnode.nodes_at j hj (by rw [← h]; exact hlt)
    · by_cases h0 : (0 : ℝ) ≤ t₁'
      · have hmem : Icc (T'.pl.tIn j) t₁ ∈ 𝓝[Ici 0] t₁' :=
          mem_nhdsWithin.mpr ⟨Ioo (T'.pl.tIn j) t₁, isOpen_Ioo, ⟨hlt, h⟩, fun y hy ↦
            ⟨hy.1.1.le, hy.1.2.le⟩⟩
        exact (hnode.nodes j hj t₁' ⟨hlt.le, ht'⟩ h0).mono_of_mem_nhdsWithin hmem
      · refine HasFDerivWithinAt.of_notMem_closure ?_
        rw [closure_Ici]; exact h0

/-- A ring partial run up to `t₁` from a tower whose stage times start at `0` and are monotone up
to `t_k` is a partial run up to every time of `[t_k, t₁]`: the tilt of the run is differentiable
there because it is smooth on `[0, t₁]` and differentiable at both ends. -/
theorem isPartialRun_restrict_Icc {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) {βn Λn aPn : ℝ} (t₁ : ℝ)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c βn Λn aPn t₁)
    (hmono : MonotoneOn T.pl.t {i | i ≤ k}) (h00 : T.pl.t 0 = 0) :
    ∀ w ∈ Icc (T.pl.t k) t₁,
      T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c βn Λn aPn w := by
  intro w hw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsmooth, ⟨hdiffk, hdifft₁, -⟩, -, -, -, -, -, -⟩ :=
    id hrun
  have ht0 : 0 ≤ T.pl.t k := by rw [← h00]; exact hmono (by simp) (by simp) (Nat.zero_le k)
  have hdiffw : DifferentiableAt ℝ T'.pl.ψ w := by
    rcases eq_or_lt_of_le hw.2 with h | h
    · rw [h]; exact hdifft₁
    rcases eq_or_lt_of_le hw.1 with h0 | h0
    · rw [← h0]; exact hdiffk
    exact ((hsmooth.differentiableOn (by simp)) w ⟨ht0.trans hw.1, hw.2⟩).differentiableAt
        (Icc_mem_nhds (ht0.trans_lt h0) h)
  exact isPartialRun_restrict Kop hK χ₀ hχ ηc T T' b k c t₁ w hrun hmono
    (by change 0 ≤ T.pl.t (1 - 1); rw [h00]) hw hdiffw

/-- A ring stage output for one recipe and background is a stage output for any other recipe and
background with the same layer data. -/
private theorem stageSizesAtRing_restrict_s_pot_8_aux_mono {g : RingGeom} (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ} {B B' : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B)
    (R' : Layer.NodeRecipeKin κ p.M B') (Nprev : ℝ) (χ₀ : R2 → ℝ) (tv T : ℝ) (Csz : ℕ → ℝ) (Csh : ℝ)
    (hIn : B'.tIn = B.tIn) (hτ : B'.τ ≤ B.τ) (hT : B'.tIn ≤ T)
    (hxc : ∀ t ∈ Icc B'.tIn B'.τ, B'.xc t = B.xc t)
    (hvel : ∀ t ∈ Icc B'.tIn B'.τ, nodeVel B'.xc t = nodeVel B.xc t)
    (hU : ∀ t ∈ Icc B'.tIn B'.τ, B'.U t = B.U t) (hThB : ∀ t ∈ Icc B'.tIn B'.τ, B'.Th t = B.Th t)
    (hOmB : ∀ t ∈ Icc B'.tIn B'.τ, B'.Om t = B.Om t)
    (hG : ∀ t ∈ Icc B'.tIn B'.τ, Layer.gamLayer Pr p R' Nprev t = Layer.gamLayer Pr p R Nprev t)
    (hO : ∀ t ∈ Icc B'.tIn B'.τ, Layer.omegaLayerR Pr p R' Nprev χ₀ t =
      Layer.omegaLayerR Pr p R Nprev χ₀ t)
    (hV : ∀ t ∈ Icc B'.tIn B'.τ, Layer.vLayer Kop Pr p R' Nprev χ₀ t =
      Layer.vLayer Kop Pr p R Nprev χ₀ t)
    (hFG : ∀ t ∈ Icc B'.tIn B'.τ, Layer.FlayerGam Kop Pr p R' Nprev χ₀ t =
      Layer.FlayerGam Kop Pr p R Nprev χ₀ t)
    (hFO : ∀ t ∈ Icc B'.tIn B'.τ, Layer.FlayerOm Kop Pr p R' Nprev χ₀ t =
      Layer.FlayerOm Kop Pr p R Nprev χ₀ t)
    (hTh : ∀ t, R'.Theta (Layer.ramp Pr B' Nprev) p.thetaSeed t =
      R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed t)
    (hOm : ∀ t, R'.Omega p.N (Layer.ramp Pr B' Nprev) p.thetaSeed t =
      R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t)
    (hxi : ∀ t, R'.xi p.N t = R.xi p.N t) (hgr : ∀ t, R'.growth t = R.growth t)
    (hnu : B'.nu κ p.N = B.nu κ p.N) (hσ : B'.sigma κ = B.sigma κ)
    (hsig : Layer.sigmaNext κ Pr p R' Nprev T = Layer.sigmaNext κ Pr p R Nprev T)
    (h : Layer.StageOutputRing Kop Pr p B R Nprev χ₀ tv T Csz Csh) :
    Layer.StageOutputRing Kop Pr p B' R' Nprev χ₀ tv T Csz Csh := by
  have hsub' : Icc B'.tIn B'.τ ⊆ Icc B.tIn B.τ := fun t ht ↦ ⟨hIn ▸ ht.1, ht.2.trans hτ⟩
  have hsub : ∀ t ∈ Icc B'.tIn B'.τ, t ∈ Icc B.tIn B.τ := fun t ht ↦ hsub' ht
  have hxH : ∀ t, Layer.xHalfR p R' t = Layer.xHalfR p R t := fun t ↦ by
    unfold Layer.xHalfR; rw [hxi t]
  have hstretch : ∀ (w : R2 → R2), ∀ t ∈ Icc B'.tIn B'.τ, ∀ x,
      Layer.stretchFrame g B' w t x = Layer.stretchFrame g B w t x := fun w t ht x ↦ by
    unfold Layer.stretchFrame; rw [hxc t ht, hvel t ht]
  refine
    { solves := fun t ht x hx ↦ ?_
      force := fun t ht ↦ ?_
      size_gam := fun k t ht ↦ ?_
      size_om := fun k t ht ↦ ?_
      site_grad := fun t ht ↦ ?_
      site_grad_half := fun t ht ↦ ?_
      site_vort_half := fun t ht ↦ ?_
      site_vort := fun t ht ↦ ?_
      site_shear := fun t ht ↦ ?_
      resid_shear := fun t ht ↦ ?_
      site_vel := fun t ht ↦ ?_
      node_vel := fun t ht δ hδ ↦ ?_
      node_vel_normal := fun t ht δ hδ ↦ ?_
      node_grad := fun t ht δ hδ ↦ ?_
      node_resid_shear := fun t ht δ hδ ↦ ?_
      sup_vel := fun t ht x hx ↦ ?_
      parks := ?_
      parked_amp := ?_
      supp_gam := fun t ht ↦ ?_
      supp_om := fun t ht ↦ ?_
      meanZero := fun t ht ↦ ?_ }
  · rw [hxc t ht] at hx
    obtain ⟨h1, h2⟩ := h.solves t (hsub t ht) x hx
    constructor
    · rw [hFG t ht, hU t ht, hV t ht, hG t ht, hThB t ht]
      exact (h1.mono hsub').congr (fun s hs ↦ by rw [hG s hs]) (by rw [hG t ht])
    · rw [hFO t ht, hstretch _ t ht, hstretch _ t ht, hU t ht, hV t ht, hOmB t ht, hO t ht,
          hxc t ht, hThB t ht, hG t ht]
      exact (h2.mono hsub').congr (fun s hs ↦ by rw [hO s hs]) (by rw [hO t ht])
  · rw [hFG t ht, hFO t ht, hxc t ht]; exact h.force t (hsub t ht)
  · rw [hG t ht]; exact h.size_gam k t (hsub t ht)
  · rw [hO t ht, hnu]; exact h.size_om k t (hsub t ht)
  · rw [hG t ht, hTh t, hxi t, hgr t]; exact h.site_grad t (hsub t ht)
  · rw [hG t ht, hxH t, hTh t, hxi t, hgr t]; exact h.site_grad_half t (hsub t ht)
  · rw [hO t ht, hxH t, hOm t, hnu, hgr t]; exact h.site_vort_half t (hsub t ht)
  · rw [hO t ht, hsig]; exact h.site_vort t (hsub t ht)
  · rw [hV t ht, hOm t, hxi t, hσ]; exact h.site_shear t (hsub t ht)
  · rw [hOm t, hxi t, hsig, hV t ⟨hT.trans ht.1, ht.2⟩]
    exact h.resid_shear t ⟨ht.1, ht.2.trans hτ⟩
  · rw [hV t ht, hsig]; exact h.site_vel t (hsub t ht)
  · rw [hV t ht, hsig]; exact h.node_vel t (hsub t ht) δ hδ
  · rw [hV t ht, hxi t, hsig]; exact h.node_vel_normal t (hsub t ht) δ hδ
  · rw [hG t ht, hTh t, hxi t, hgr t]; exact h.node_grad t (hsub t ht) δ hδ
  · rw [hOm t, hxi t, hsig, hV t ⟨hT.trans ht.1, ht.2⟩]
    exact h.node_resid_shear t ⟨ht.1, ht.2.trans hτ⟩ δ hδ
  · rw [hV t ht, hnu, hgr t, hOm t]
    rw [hxc t ht] at hx
    exact h.sup_vel t (hsub t ht) x hx
  · rw [hOm T]; exact h.parks
  · rw [hTh T]; exact h.parked_amp
  · rw [hG t ht]; exact h.supp_gam t (hsub t ht)
  · rw [hO t ht]; exact h.supp_om t (hsub t ht)
  · rw [hO t ht]; exact h.meanZero t (hsub t ht)

/-- Two recipes with the tower kinematics for horizons `t₁` and `ts` give the same layer fields and
forces up to `ts`. -/
private theorem stageSizesAtRing_restrict_s_pot_8_aux_congr {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (K : KOp)
    (T : Tower.TowerData g κc Pr) (m : ℕ) (t₁ ts : ℝ) (hts : ts ∈ Icc (T.pl.tIn m) t₁)
    (χ₀ : R2 → ℝ) (Nprev : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t₁))
    (R' : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m ts))
    (hXt : R'.Xt = R.Xt) (hPhi : R'.Phi = R.Phi) (hRhat : R'.Rhat = R.Rhat) (had : R'.ad = R.ad)
    (hbd : R'.bd = R.bd)
    (hbg : ∀ s ∈ Icc (T.nbg m ts).tIn (T.nbg m ts).τ,
      (T.nbg m ts).Th s = (T.nbg m t₁).Th s ∧ (T.nbg m ts).U s = (T.nbg m t₁).U s ∧
      (T.nbg m ts).Om s = (T.nbg m t₁).Om s ∧
      (T.nbg m ts).xc s = (T.nbg m t₁).xc s ∧ nodeVel (T.nbg m ts).xc s =
        nodeVel (T.nbg m t₁).xc s) :
    ∀ t ∈ Icc (T.pl.tIn m) ts,
      Layer.gamLayer Pr (T.pl.P m) R' Nprev t = Layer.gamLayer Pr (T.pl.P m) R Nprev t ∧
      Layer.omegaLayerR Pr (T.pl.P m) R' Nprev χ₀ t = Layer.omegaLayerR Pr (T.pl.P m) R Nprev χ₀ t ∧
      Layer.vLayer K Pr (T.pl.P m) R' Nprev χ₀ t = Layer.vLayer K Pr (T.pl.P m) R Nprev χ₀ t ∧
      Layer.FlayerGam K Pr (T.pl.P m) R' Nprev χ₀ t = Layer.FlayerGam K Pr (T.pl.P m) R Nprev χ₀ t ∧
      Layer.FlayerOm K Pr (T.pl.P m) R' Nprev χ₀ t =
        Layer.FlayerOm K Pr (T.pl.P m) R Nprev χ₀ t := by
  have hB : Layer.BgAgreeRing (T.nbg m t₁) (T.nbg m ts) ts := by
    refine ⟨rfl, rfl, rfl, fun s hs ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hbg s hs
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  have hR : Layer.KinAgreeRing R R' ts := by
    refine ⟨fun s _ ↦ ?_, fun s _ s' _ ↦ ?_⟩
    · rw [hXt, had, hbd]; exact ⟨rfl, rfl, rfl⟩
    · rw [hPhi, hRhat]; exact ⟨rfl, rfl⟩
  have hc := Layer.layer_causal_congr K Pr (T.pl.P m) R R' Nprev χ₀ ts hB hR hts.1
  intro t ht
  obtain ⟨h1, -, -, h4, h5, h6, h7⟩ := hc t ht
  exact ⟨h1.symm, h4.symm, h5.symm, h6.symm, h7.symm⟩

/-- Stage sizes of layer `m` up to `t₁` imply stage sizes up to any `ts ∈ [t_m, t₁]`. -/
theorem stageSizesAtRing_restrict {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ)
    (m : ℕ) (t₁ ts : ℝ) (htin : T.pl.tIn m ≤ T.pl.t m) (hts : ts ∈ Icc (T.pl.t m) t₁)
    (hlt : T.pl.tIn m < ts)
    (hreg : ∀ u ∈ Icc (T.pl.tIn m) t₁, DifferentiableWithinAt ℝ (T.node m) (Icc (T.pl.tIn m) t₁) u)
    (h : T.StageSizesAtRing K hK χ₀ hχ Cg m t₁) : T.StageSizesAtRing K hK χ₀ hχ Cg m ts := by
  obtain ⟨R, hR, tv, hSO, hsn, hΩr, hθ, hω, hu, hsm⟩ := h
  have hts' : ts ∈ Icc (T.pl.tIn m) t₁ := ⟨htin.trans hts.1, hts.2⟩
  obtain ⟨R', hR', hXt, hPhi, hRhat, had, hbd⟩ := isKinOnRing_restrict T m t₁ ts hts' hlt hreg R hR
  have hsubI : ∀ t ∈ Icc (T.pl.tIn m) ts, t ∈ Icc (T.pl.tIn m) t₁ :=
    fun t ht ↦ ⟨ht.1, ht.2.trans hts.2⟩
  have hsub0 : Icc (T.pl.tIn m) ts ⊆ Icc (T.pl.tIn m) t₁ := Icc_subset_Icc le_rfl hts.2
  have hmin : ∀ t ∈ Icc (T.nbg m ts).tIn (T.nbg m ts).τ, min t ts = t ∧ min t t₁ = t ∧
      max (min t ts) (T.pl.tIn m) = t ∧ max (min t t₁) (T.pl.tIn m) = t := fun t ht ↦
    ⟨min_eq_left (show t ≤ ts from ht.2), min_eq_left ((show t ≤ ts from ht.2).trans hts.2),
      by rw [min_eq_left (show t ≤ ts from ht.2), max_eq_left (show T.pl.tIn m ≤ t from ht.1)],
      by rw [min_eq_left ((show t ≤ ts from ht.2).trans hts.2),
          max_eq_left (show T.pl.tIn m ≤ t from ht.1)]⟩
  have hder : ∀ t ∈ Icc (T.nbg m ts).tIn (T.nbg m ts).τ,
      derivWithin (T.node m) (Icc (T.pl.tIn m) ts) t =
        derivWithin (T.node m) (Icc (T.pl.tIn m) t₁) t := fun t ht ↦
    derivWithin_subset hsub0 (uniqueDiffOn_Icc hlt t ht) (hreg t (hsub0 ht))
  have hU : ∀ t ∈ Icc (T.nbg m ts).tIn (T.nbg m ts).τ, (T.nbg m ts).U t = (T.nbg m t₁).U t := by
    intro t ht; funext x
    change T.Vlt m (min t ts) (T.nodeRel m (max (min t ts) (T.pl.tIn m)) + x)
        - derivWithin (T.node m) (Icc (T.pl.tIn m) ts) (max (min t ts) (T.pl.tIn m))
      = T.Vlt m (min t t₁) (T.nodeRel m (max (min t t₁) (T.pl.tIn m)) + x)
        - derivWithin (T.node m) (Icc (T.pl.tIn m) t₁) (max (min t t₁) (T.pl.tIn m))
    rw [(hmin t ht).2.2.1, (hmin t ht).2.2.2, (hmin t ht).1, (hmin t ht).2.1, hder t ht]
  have hThB : ∀ t ∈ Icc (T.nbg m ts).tIn (T.nbg m ts).τ, (T.nbg m ts).Th t = (T.nbg m t₁).Th t := by
    intro t ht; funext x
    change T.GamFlat m (min t ts) (T.nodeRel m (max (min t ts) (T.pl.tIn m)) + x)
      = T.GamFlat m (min t t₁) (T.nodeRel m (max (min t t₁) (T.pl.tIn m)) + x)
    rw [(hmin t ht).2.2.1, (hmin t ht).2.2.2, (hmin t ht).1, (hmin t ht).2.1]
  have hOmB : ∀ t ∈ Icc (T.nbg m ts).tIn (T.nbg m ts).τ, (T.nbg m ts).Om t = (T.nbg m t₁).Om t := by
    intro t ht; funext x
    (change T.Wlt m (min t ts) (T.nodeRel m (max (min t ts) (T.pl.tIn m)) + x)
        = T.Wlt m (min t t₁) (T.nodeRel m (max (min t t₁) (T.pl.tIn m)) + x)
     rw [(hmin t ht).2.2.1, (hmin t ht).2.2.2, (hmin t ht).1, (hmin t ht).2.1])
  have hxc : ∀ t ∈ Icc (T.nbg m ts).tIn (T.nbg m ts).τ, (T.nbg m ts).xc t = (T.nbg m t₁).xc t := by
    intro t ht
    change T.node m (max (min t ts) (T.pl.tIn m)) + (t - max (min t ts) (T.pl.tIn m)) •
        derivWithin (T.node m) (Icc (T.pl.tIn m) ts) (max (min t ts) (T.pl.tIn m))
      = T.node m (max (min t t₁) (T.pl.tIn m)) + (t - max (min t t₁) (T.pl.tIn m)) •
        derivWithin (T.node m) (Icc (T.pl.tIn m) t₁) (max (min t t₁) (T.pl.tIn m))
    rw [(hmin t ht).2.2.1, (hmin t ht).2.2.2, sub_self, zero_smul, zero_smul]
  have hvel : ∀ t ∈ Icc (T.nbg m ts).tIn (T.nbg m ts).τ, nodeVel (T.nbg m ts).xc t =
      nodeVel (T.nbg m t₁).xc t :=
    realisedAtRing_restrict_aux_nodeVel2 T m t₁ ts hts.2 hlt hreg
  have hcong := stageSizesAtRing_restrict_s_pot_8_aux_congr K T m t₁ ts hts' χ₀ (T.pl.N (m - 1)) R
      R' hXt hPhi hRhat had hbd
    (fun s hs ↦ ⟨hThB s hs, hU s hs, hOmB s hs, hxc s hs, hvel s hs⟩)
  have hgr : ∀ t, R'.growth t = R.growth t := fun t ↦ by
    change R'.Rhat t (T.nbg m ts).tIn (e 0) 0 = R.Rhat t (T.nbg m t₁).tIn (e 0) 0; rw [hRhat]; rfl
  have hwh : ∀ t, R'.whatD t = R.whatD t := fun t ↦ by
    change R'.Rhat t (T.nbg m ts).tIn (e 0) 1 = R.Rhat t (T.nbg m t₁).tIn (e 0) 1; rw [hRhat]; rfl
  have hramp : Layer.ramp Pr (T.nbg m ts) (T.pl.N (m - 1)) =
      Layer.ramp Pr (T.nbg m t₁) (T.pl.N (m - 1)) := by
    rfl
  have hTh : ∀ t, R'.Theta (Layer.ramp Pr (T.nbg m ts) (T.pl.N (m - 1))) (T.pl.P m).thetaSeed t
      = R.Theta (Layer.ramp Pr (T.nbg m t₁) (T.pl.N (m - 1))) (T.pl.P m).thetaSeed t := fun t ↦ by
    unfold Layer.NodeRecipeKin.Theta; rw [hgr t, hramp]
  have hAflat : (T.nbg m ts).Aflat = (T.nbg m t₁).Aflat := by
    change ‖(T.nbg m ts).G (T.nbg m ts).tIn‖ = ‖(T.nbg m t₁).G (T.nbg m t₁).tIn‖
    unfold Layer.Background.G
    have h0 : (T.nbg m ts).tIn ∈ Icc (T.nbg m ts).tIn (T.nbg m ts).τ := ⟨le_rfl, hts'.1⟩
    rw [hThB _ h0]
    rfl
  have hnu : (T.nbg m ts).nu κc (T.pl.P m).N = (T.nbg m t₁).nu κc (T.pl.P m).N := by
    unfold Layer.Background.nu; rw [hAflat]
  have hσ : (T.nbg m ts).sigma κc = (T.nbg m t₁).sigma κc := by
    unfold Layer.Background.sigma; rw [hAflat]
  have hOm : ∀ t, R'.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m ts) (T.pl.N (m - 1)))
      (T.pl.P m).thetaSeed t
      = R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m t₁) (T.pl.N (m - 1))) (T.pl.P m).thetaSeed t :=
        fun t ↦ by
    unfold Layer.NodeRecipeKin.Omega; rw [hwh t, hramp, hnu]
  have hxi : ∀ t, R'.xi (T.pl.P m).N t = R.xi (T.pl.P m).N t := fun t ↦ by
    unfold Layer.NodeRecipeKin.xi Layer.NodeRecipeKin.xiN; rw [hXt]
  have hsig : Layer.sigmaNext κc Pr (T.pl.P m) R' (T.pl.N (m - 1)) (T.pl.t m)
      = Layer.sigmaNext κc Pr (T.pl.P m) R (T.pl.N (m - 1)) (T.pl.t m) := by
    unfold Layer.sigmaNext Layer.NodeRecipeKin.Agrad; rw [hTh, hxi]
  refine ⟨R', hR', tv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stageSizesAtRing_restrict_s_pot_8_aux_mono K Pr (T.pl.P m) R R' (T.pl.N (m - 1)) χ₀
        tv (T.pl.t m) _ _
      rfl hts.2 htin hxc hvel hU hThB hOmB
      (fun t ht ↦ (hcong t ht).1) (fun t ht ↦ (hcong t ht).2.1) (fun t ht ↦ (hcong t ht).2.2.1)
      (fun t ht ↦ (hcong t ht).2.2.2.1) (fun t ht ↦ (hcong t ht).2.2.2.2)
      hTh hOm hxi hgr hnu hσ hsig hSO
  · intro _; rw [hsig]; exact hsn (hts.1.trans hts.2)
  · have himu : ∀ t' ∈ Icc (T.pl.tIn m) ts, (T.nbg m ts).imu t' = (T.nbg m t₁).imu t' := by
      intro t' ht'
      change (∫ s in (T.pl.tIn m)..t', (T.nbg m ts).mu s) = ∫ s in (T.pl.tIn m)..t',
          (T.nbg m t₁).mu s
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht'.1] at hs
      have hs' : s ∈ Icc (T.nbg m ts).tIn (T.nbg m ts).τ := ⟨hs.1, hs.2.trans ht'.2⟩
      change g.mu (T.nbg m ts).xc s = g.mu (T.nbg m t₁).xc s
      unfold RingGeom.mu RingGeom.rc
      rw [hvel s hs', hxc s hs']
    intro hm t' ht'
    (rw [hOm t', himu t' ht']; exact hΩr hm t' (hsubI t' ht'))
  · intro t' ht' x; rw [(hcong t' ht').1]; exact hθ t' (hsubI t' ht') x
  · intro t' ht' x; rw [(hcong t' ht').2.1]; exact hω t' (hsubI t' ht') x
  · intro t' ht' x; rw [(hcong t' ht').2.2.1]; exact hu t' (hsubI t' ht') x
  · intro t' ht'
    obtain ⟨h1, h2, h3⟩ := hsm t' (hsubI t' ht')
    rw [(hcong t' ht').1, (hcong t' ht').2.1, (hcong t' ht').2.2.1, hxc t' ht']
    exact ⟨h1, h2, h3⟩

/-- The stage PDE facts persist when the gauge exponent increases. -/
theorem stagePDEAtRing_mono {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (Cr Cg : ℝ → ℝ)
    (hCr : ∀ β, Cr β ≤ Cg β) (m : ℕ) (s : ℝ) (h : T.StagePDEAtRing Cr m s) :
    T.StagePDEAtRing Cg m s := by
  obtain ⟨R, hkin, hA, Kc, hRH, hGl, ε, hε, hD⟩ := h
  refine ⟨R, hkin, hA, Kc, ?_, hGl, ε, hε, hD⟩
  have hG := hRH.gauge
  have hNe : Real.exp 1 ≤ (T.pl.P m).N := hG.N_ge
  have hNpos : 0 < (T.pl.P m).N := (T.pl.P m).N_pos
  have hlog : 1 ≤ Real.log (T.pl.P m).N := hG.one_le_log_N
  have hmono : (T.pl.P m).gauge (Cr (T.pl.P m).β) ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) := by
    unfold Layer.LayerParams.gauge
    exact Real.rpow_le_rpow_of_exponent_le hlog (hCr _)
  have hgpos : 0 < (T.pl.P m).gauge (Cr (T.pl.P m).β) := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_pos_of_pos (by linarith) _
  have hinv : ((T.pl.P m).gauge (Cg (T.pl.P m).β))⁻¹ ≤ ((T.pl.P m).gauge (Cr (T.pl.P m).β))⁻¹ :=
    inv_anti₀ hgpos hmono
  exact
    { wf := hRH.wf, phase := hRH.phase, deform := hRH.deform, stretch := hRH.stretch,
       taylorU := hRH.taylorU,
      taylorTh := hRH.taylorTh, taylorOm := hRH.taylorOm, propagator :=
        hRH.propagator, eraLength := hRH.eraLength,
      coefSmooth := hRH.coefSmooth, imu_le := hRH.imu_le, exact := hRH.exact, growth_pos :=
        hRH.growth_pos,
      gauge :=
        { N_ge := hG.N_ge, psi0_le := hG.psi0_le, CR' := hG.CR'.trans hmono, P := hG.P.trans hmono,
          Tera := hG.Tera.trans hmono, CX := hG.CX.trans hmono, gammaStar :=
            hG.gammaStar.trans hmono,
          psi0_pos := hG.psi0_pos, Aflat := ⟨hG.Aflat.1, hG.Aflat.2.trans hmono⟩,
          kappa := ⟨hG.kappa.1, hG.kappa.2.1.trans hmono, hinv.trans hG.kappa.2.2⟩,
          Nprev := ⟨hG.Nprev.1, hG.Nprev.2.trans hmono⟩ },
      r0_gauge := ⟨hRH.r0_gauge.1.trans hmono, hRH.r0_gauge.2.trans hmono⟩,
      mu_gauge := fun t ht ↦ (hRH.mu_gauge t ht).trans hmono }

/-- From the stage PDE facts, `σ_m ≤ 6 N_m^(β/2) P_m`. -/
theorem sigmaFlat_le_of_sizes {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (Cr : ℝ → ℝ)
    (m : ℕ) (s : ℝ)
    (hm : 1 ≤ m) (htIn : T.pl.tIn m ≤ T.pl.t m) (hs : T.pl.t m ≤ s)
    (hsz : T.StageSizesAtRing K hK χ₀ hχ Cr m s)
    (hpde : T.StagePDEAtRing Cr m s) :
    T.pl.sigmaFlat m ≤ 6 * (T.pl.N m ^ ((T.pl.P m).β / 2) * T.gaugeL Cr m) := by
  obtain ⟨R, hKin, tv, hOut, hσ, -⟩ := hsz
  obtain ⟨R₁, hKin₁, -, Kc, hRH, -⟩ := hpde
  have hm0 : m ≠ 0 := by omega
  have hNm : T.pl.N m = (T.pl.P m).N := by
    change (if m = 0 then T.pl.base.N0 else (T.pl.P m).N) = _; rw [ite_eq_right hm0]
  have hG := hRH.gauge
  have hNpos : 0 < (T.pl.P m).N := (T.pl.P m).N_pos
  have hgauge1 : 1 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := hG.Aflat.1.trans hG.Aflat.2
  have hκ : 0 < κc ∧ κc ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := ⟨hG.kappa.1, hG.kappa.2.1⟩
  have htm : T.pl.t m ∈ Icc (T.nbg m s).tIn (T.nbg m s).τ := ⟨htIn, hs⟩
  have hΘ : (T.pl.P m).thetaPark ≤
      Layer.NodeRecipeKin.Theta R (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
      (T.pl.P m).thetaSeed (T.pl.t m) ∧
      Layer.NodeRecipeKin.Theta R (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed (T.pl.t m) ≤
        36 * (T.pl.P m).thetaPark := by
    exact ⟨hOut.parked_amp.1, le_trans hOut.parked_amp.2 (by
      have : 0 < (T.pl.P m).thetaPark := (T.pl.P m).thetaPark_pos
      nlinarith)⟩
  have hθp : 0 < (T.pl.P m).thetaPark := (T.pl.P m).thetaPark_pos
  have htm' : T.pl.t m ∈ Icc (T.pl.tIn m) s := ⟨htIn, hs⟩
  have hξ : ‖R.xiN (T.pl.t m)‖ ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := by
    have h2 : ‖R.xiN (T.pl.t m)‖ ≤ 6.5 / (T.pl.P m).psi0 := by
      rw [← hKin.xiN_eq (T.pl.t m) htm', hKin₁.xiN_eq (T.pl.t m) htm']
      exact (hRH.stretch (T.pl.t m) htm).2
    have h3 : 6.5 / (T.pl.P m).psi0 ≤ (T.pl.P m).gammaStar := by
      unfold Layer.LayerParams.gammaStar
      exact div_le_div_of_nonneg_right (by norm_num) hG.psi0_pos.le
    linarith [hG.gammaStar]
  have hA : Layer.NodeRecipeKin.Agrad R (T.pl.P m).N (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
      (T.pl.P m).thetaSeed (T.pl.t m) ≤
      36 * ((T.pl.P m).N ^ (T.pl.P m).β * (T.pl.P m).gauge (Cr (T.pl.P m).β)) := by
    change |Layer.NodeRecipeKin.Theta R _ _ (T.pl.t m)| * ‖(T.pl.P m).N • R.xiN (T.pl.t m)‖ ≤ _
    rw [abs_of_pos (hθp.trans_le hΘ.1), norm_smul, Real.norm_of_nonneg hNpos.le]
    have e : (T.pl.P m).N ^ (-1 + (T.pl.P m).β) * (T.pl.P m).N = (T.pl.P m).N ^ (T.pl.P m).β := by
      rw [← Real.rpow_add_one hNpos.ne']; congr 1; ring
    have hθ16 : Layer.NodeRecipeKin.Theta R (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed (T.pl.t m) ≤
        36 * (T.pl.P m).N ^ (-1 + (T.pl.P m).β) := hΘ.2
    calc Layer.NodeRecipeKin.Theta R (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed (T.pl.t m) *
          ((T.pl.P m).N * ‖R.xiN (T.pl.t m)‖)
        ≤ (36 * (T.pl.P m).N ^ (-1 + (T.pl.P m).β)) *
          ((T.pl.P m).N * (T.pl.P m).gauge (Cr (T.pl.P m).β)) :=
          mul_le_mul hθ16 (mul_le_mul_of_nonneg_left hξ hNpos.le) (by positivity) (by positivity)
      _ = 36 * (((T.pl.P m).N ^ (-1 + (T.pl.P m).β) * (T.pl.P m).N) *
          (T.pl.P m).gauge (Cr (T.pl.P m).β)) := by ring
      _ = 36 * ((T.pl.P m).N ^ (T.pl.P m).β * (T.pl.P m).gauge (Cr (T.pl.P m).β)) := by rw [e]
  have hσeq : Layer.sigmaNext κc Pr (T.pl.P m) R (T.pl.N (m - 1)) (T.pl.t m) =
      T.pl.sigmaFlat m := by
    grind
  rw [← hσeq, hNm]
  unfold Layer.sigmaNext Tower.TowerData.gaugeL
  have hP0 : 0 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := by linarith
  calc Real.sqrt (κc * Layer.NodeRecipeKin.Agrad R (T.pl.P m).N
      (Layer.ramp Pr (T.nbg m s) (T.pl.N (m - 1))) (T.pl.P m).thetaSeed (T.pl.t m))
      ≤ Real.sqrt ((T.pl.P m).gauge (Cr (T.pl.P m).β) *
        (36 * ((T.pl.P m).N ^ (T.pl.P m).β * (T.pl.P m).gauge (Cr (T.pl.P m).β)))) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul hκ.2 hA (by
          have : 0 ≤ ‖R.xi (T.pl.P m).N (T.pl.t m)‖ := norm_nonneg _
          unfold Layer.NodeRecipeKin.Agrad; positivity) hP0
    _ = Real.sqrt
        ((6 * ((T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).gauge (Cr (T.pl.P m).β))) ^ 2) := by
        congr 1
        have e2 : ((T.pl.P m).N ^ ((T.pl.P m).β / 2)) ^ 2 = (T.pl.P m).N ^ (T.pl.P m).β := by cas
        rw [mul_pow, mul_pow, e2]; ring
    _ = 6 * ((T.pl.P m).N ^ ((T.pl.P m).β / 2) * (T.pl.P m).gauge (Cr (T.pl.P m).β)) :=
        Real.sqrt_sq (by positivity)

end Tower
end EulerBlowup.Ring
