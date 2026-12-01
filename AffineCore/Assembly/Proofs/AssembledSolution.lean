/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Assembly.Statement.Base
import AffineCore.Assembly.Statement.LayerFacts
import AffineCore.Assembly.Construction.TotalsAux
import AffineCore.Assembly.Construction.OwnedForces
import AffineCore.Assembly.Proofs.BaseProfileSwap
public import AffineCore.Assembly.Proofs.ForceSplitting
import AffineCore.Assembly.Proofs.TemperatureBounded

/-!
# Theorem 7.2 (o): the assembled fields form a classical solution

On each `[0, τ]` with `τ < T*` only finitely many layers are nonzero, each layer vanishes before its
planting time, and the totals are smooth, with the right parities, supported in the ball of radius
`R_H`, and form a classical solution of the forced Boussinesq system with the residual forces
(`AssembledSolutionStatement.proof`). The solution property is the substitution of Proposition 3.3
applied to the total temperature and stream function.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

namespace Assembly

open BoussinesqBlowup Planar
open AffineCore.Construction.Assembly.OwnedForces

namespace AssembledSolutionStatement

/-- If the total stream function is supported in the ball of radius `R_H`, the total velocity
vanishes outside it. -/
private theorem u_vanish {P : DesignParams} {S : SkeletonReadout}
    {ψL : ℕ → ℝ → R2 → ℝ}
    (hΨ : ∀ t ∈ Ico 0 S.Tstar, tsupport (Fields.PsiTot P S ψL t) ⊆ Metric.ball (0 : R2) P.RH) :
    ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, P.RH < ‖x‖ → Fields.uTot P S ψL t x = 0 := by
  intro t ht x hx
  change perpGrad (Fields.PsiTot P S ψL t) x = 0
  refine perpGrad_eq_zero_of_notMem_tsupport _ fun h ↦ ?_
  have := hΨ t ht h
  rw [Metric.mem_ball, dist_zero_right] at this
  exact lt_asymm hx this

end AssembledSolutionStatement

open Assembly.AssembledSolutionStatement in
/-- Theorem 7.2 (o), the assembled fields form a classical solution, for every readout in full
standing and layer fields in `LayersOf`, given the cascade facts and Proposition 3.3 (b)-(d). -/
theorem AssembledSolutionStatement.proof (hcf : CascadeFactsClosed) (h33b : SubstForcesStatement)
    (h33c : SubstPressureStatement) (h33d : SubstSolvesStatement) :
    AssembledSolutionStatement := by
  intro W A C P B ε N1 k S hH θL ψL hL
  have hP : P.Admissible := hH.budg.skel.admissible
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := hH.budg.skel.facts
  obtain ⟨hT, -, hlim⟩ := Assembly.ForceSplittingStatement.plantingTimes_of_lemS_b hS.b
  have hbase : BaseProfileSwap P B S := BaseProfileSwapStatement.proof W A C P B ε N1 k S hH.budg
  obtain ⟨b1, b2, b3, -, -, -, -, b8, -, b10, -, -⟩ := id hbase
  obtain ⟨lθ, lψ, lv, lsθ, lsψ, loθ, leψ, -, -, -⟩ :=
    Assembly.TemperatureBoundedStatement.layerFacts_of_layersOf hL
      (hcf W A C P B ε N1 k S hH θL ψL hL)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    totals_classicalBoussinesq h33c h33d hP hT hlim
    b1 b2 b3 b8 b10 (fun t ht ↦
      Assembly.ForceSplittingStatement.tsupport_basePsi_subset hP hbase ht) lθ loθ lsθ
    (fun m hm t _ ht x ↦ (lv m hm t ht x).1) lψ leψ lsψ (fun m hm t _ ht x ↦ (lv m hm t ht x).2)
  obtain ⟨c11, c12⟩ := perTime_equations_of_substData h33b h33c h33d hT c9
  exact ⟨c1, lv, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, u_vanish c8⟩

end Assembly

end AffineCore
