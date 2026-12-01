/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Assembled
import AffineCore.Framework.Planar.MixedDerivBridge
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Assembly.Construction.TotalsAux
import AffineCore.Assembly.Construction.ForceNorms
import AffineCore.Assembly.Construction.OwnedForces

/-!
# Theorem 7.2 (c): the forces are admissible smooth forces

The temperature and velocity forces are admissible smooth forces on `[0, T*)`, odd, supported in the
closed ball of radius `R_H` inside the ball of radius `R_F`, extend smoothly to `[0, T*]` with the
same symmetries and supports, and have finite `XqNormST` norms (`ForcesAdmissibleStatement.proof`).
The extension is Lemma 3.4, fed by the summable bounds of part (b), and Lemma 3.1 (f) bounds the
Sobolev and moment parts of the norm.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Assembly

open BoussinesqBlowup Planar Planar.MixedDerivBridge Construction.Assembly.ForceNorms
  Construction.Assembly.TotalsAux

namespace ForcesAdmissibleStatement

/-- Part (c) for given fields, the admissibility of the forces, given parts (o) and (b) and
Proposition 3.3 (b). -/
private theorem of_inputs (h33b : SubstForcesStatement) {P : DesignParams} (hP : P.Admissible)
    {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (hT : 0 < S.Tstar) {θL ψL : ℕ → ℝ → R2 → ℝ}
    (ho : AssembledSolution P S θL ψL) (hb : ForceNormBounds P N1 k S θL ψL) :
    ForcesAdmissible P S θL ψL := by
  have hS : Planar.IsTimeSlab (Ico 0 S.Tstar) :=
    Construction.Assembly.OwnedForces.isTimeSlab_Ico hT
  have hRH : 0 < P.RH := by linarith [asm_R0_add_one_le_RH hP, hP.two_lt_R0]
  obtain ⟨-, -, -, -, -, -, -, -, -, hD, -⟩ := ho
  have eθ : Planar.Rtheta (Fields.thetaTot P S θL) (Fields.PsiTot P S ψL) =
      Fields.forceTheta P S θL ψL := rfl
  have eE : Planar.Romega (Fields.thetaTot P S θL) (Fields.PsiTot P S ψL) =
      Fields.forceOmega P S θL ψL := rfl
  have eu : Planar.substFu P.phi0 (Fields.thetaTot P S θL) (Fields.PsiTot P S ψL) =
      Fields.forceU P S θL ψL := rfl
  have h33 := h33b _ _ _ _ _ hD
  rw [eθ, eE, eu] at h33
  obtain ⟨hoddθ, hsθ, hvθ, hevE, hsE, hvE, hmeanE, hoddu, hsu, hvu, hcurl, -⟩ := h33
  obtain ⟨htail, hb'⟩ := hb
  have hfinθ : ∀ q : ℕ, Planar.cnormST (Ico 0 S.Tstar) q (Fields.forceTheta P S θL ψL) < ⊤ := by
    intro q
    obtain ⟨⟨hd, -⟩, hh, -, -, -⟩ := hb' q
    exact lt_of_le_of_lt hd (ENNReal.add_lt_top.mpr ⟨hh, htail⟩)
  have hfinu : ∀ q : ℕ, ∀ i : Fin 2,
      Planar.cnormST (Ico 0 S.Tstar) q (fun t x ↦ (Fields.forceU P S θL ψL t x) i) < ⊤ := by
    intro q i
    obtain ⟨⟨-, hd⟩, -, hh, -, -⟩ := hb' q
    exact lt_of_le_of_lt (hd i) (ENNReal.add_lt_top.mpr ⟨hh i, htail⟩)
  have hfinE : ∀ q : ℕ, Planar.cnormST (Ico 0 S.Tstar) q (Fields.forceOmega P S θL ψL) < ⊤ := by
    intro q
    obtain ⟨-, -, -, hd, hh⟩ := hb' q
    exact lt_of_le_of_lt hd (ENNReal.add_lt_top.mpr ⟨hh, ENNReal.mul_lt_top (by simp) htail⟩)
  have hFθ : SmoothForce S.Tstar (fun z : ℝ × R2 ↦ Fields.forceTheta P S θL ψL z.1 z.2) :=
    ⟨hsθ, ⟨P.RH, fun t ht x hx ↦ hvθ t ht x hx.le⟩,
      mixedBridge_bounded_iteratedFDerivWithin S.Tstar hT (Fields.forceTheta P S θL ψL) hsθ hfinθ⟩
  have hvui : ∀ i : Fin 2, ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, P.RH < ‖x‖ →
      (Fields.forceU P S θL ψL t x) i = 0 := by
    intro i t ht x hx
    rw [hvu t ht x hx]; rfl
  have hFu : ∀ i : Fin 2, SmoothForce S.Tstar (fun z : ℝ × R2 ↦
      (Fields.forceU P S θL ψL z.1 z.2) i) :=
    fun i ↦ ⟨hsu i, ⟨P.RH, fun t ht x hx ↦ hvui i t ht x hx⟩,
      mixedBridge_bounded_iteratedFDerivWithin S.Tstar hT (fun t x ↦
        (Fields.forceU P S θL ψL t x) i)
        (hsu i) (fun q ↦ hfinu q i)⟩
  have hFE : SmoothForce S.Tstar (fun z : ℝ × R2 ↦ Fields.forceOmega P S θL ψL z.1 z.2) :=
    ⟨hsE, ⟨P.RH, fun t ht x hx ↦ hvE t ht x hx.le⟩,
      mixedBridge_bounded_iteratedFDerivWithin S.Tstar hT (Fields.forceOmega P S θL ψL) hsE hfinE⟩
  obtain ⟨gθ, hgθ, gu, hgu, gE, hgE, heq, hT'⟩ :=
    exists_closedSlab_extension hT (fθ := Fields.forceTheta P S θL ψL)
      (E := Fields.forceOmega P S θL ψL) (fu := Fields.forceU P S θL ψL) (R := P.RH)
      hFθ hFu hFE hoddθ hoddu hevE (fun t ht x hx ↦ hvθ t ht x hx.le) hvu
      (fun t ht x hx ↦ hvE t ht x hx.le) hcurl hmeanE
  refine ⟨hFθ, hFu, hoddθ, hoddu, fun t ht ↦ ⟨?_, ?_⟩, ?_, ?_, fun q ↦
      ⟨⟨?_, hfinθ q⟩, fun i ↦ ⟨?_, hfinu q i⟩⟩⟩
  · exact tsupport_subset_closedBall (fun x hx ↦ hvθ t ht x hx.le)
  · exact tsupport_subset_closedBall (fun x hx ↦ hvu t ht x hx)
  · exact Metric.closedBall_subset_ball (by rw [DesignParams.RF]; linarith)
  · exact ⟨gθ, hgθ, gu, hgu, gE, hgE, heq, hT'⟩
  · exact XqNormST_le hS hsθ hRH (fun t ht x hx ↦ hvθ t ht x hx.le) q
  · exact XqNormST_le hS (hsu i) hRH (fun t ht x hx ↦ hvui i t ht x hx) q

end ForcesAdmissibleStatement

open StageAnalysis in
/-- Theorem 7.2 (c), the admissibility of the forces, for every readout in full standing and layer
fields in `LayersOf`, given Proposition 3.3 (b) and parts (o), (b). -/
theorem ForcesAdmissibleStatement.proof (h33b : SubstForcesStatement)
    (ho : AssembledSolutionStatement) (hb : ForceNormBoundsStatement) :
      ForcesAdmissibleStatement := by
  intro W A C P B ε N1 k S hStd θL ψL hL
  exact Assembly.ForcesAdmissibleStatement.of_inputs h33b hStd.budg.skel.admissible
    (StageAnalysis.ReadoutFacts.Tstar_pos hStd.budg.skel.facts)
    (ho W A C P B ε N1 k S hStd θL ψL hL) (hb W A C P B ε N1 k S hStd θL ψL hL)

end AffineCore.Assembly
