/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.AngleForm
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Gauge.Construction.TimeRegularity.TransferWindows

/-!
# Lemma 4.17 (v): the vorticity equation and the older tilts

`Ω_p' = -A_p sin(tilt_p)`, and the tilts of the older layers are the tilt of layer `l - 1` (in
growth and blend) or of layer `l` (in the steer) minus the angle between them
(`AngleFormVorticityRateStatement.proof`).
-/

public section

noncomputable section
open Set
open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity

namespace AngleFormVorticityRateStatement

open SkeletonReadout

/-- Part (v) at stage `l`, from the facts of Lemma S. -/
private theorem core {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (l : ℕ) :
      AngleFormVorticityRate P N1 S l := by
  refine ⟨fun p hp hpl t ht ↦ ?_, fun t _ ↦ ⟨fun p _ ↦ ?_, ?_⟩, fun t _ p _ ↦ ?_⟩
  · have htI : t ∈ S.Iwin p := TransferAux.transfer_Wwin_subset_Iwin hS hp hpl ht
    obtain ⟨-, -, -, hOm⟩ := ((hS.loop.1 p hp).2.1 t htI)
    have hz := (hS.zeta_polar hp htI).1
    have h0 : (S.zeta p t) 0 = ‖S.zeta p t‖ * Real.sin (S.phi p t) := by
      conv_lhs => rw [hz]
      rw [PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord _).1]
    have hval : S.bcoef P N1 p t * S.Theta p t = -(S.Aamp P N1 p t) * Real.sin (S.tilt p t) := by
      unfold bcoef Aamp tilt Pamp
      rw [ite_eq_right (by omega), ite_eq_right (by omega), h0]
      ring
    rw [← hval]
    exact hOm.mono (TransferAux.transfer_Wwin_subset_Iwin hS hp hpl)
  · unfold thetaPair; ring
  · unfold vartheta; ring
  · unfold thetaPair; ring

end AngleFormVorticityRateStatement

open TimeRegularity.AngleFormVorticityRateStatement in
/-- Lemma 4.17 (v) for every readout in standing. -/
theorem AngleFormVorticityRateStatement.proof : AngleFormVorticityRateStatement :=
  fun _ _ _ _ _ _ _ h l _ ↦ core h.facts l

end AffineCore.TimeRegularity

end
