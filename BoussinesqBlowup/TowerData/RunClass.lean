/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.TowerData.RunClass.Basic

/-!
# Congruence of stage runs

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `sumTo_congr_on`: Partial sums respect agreement on `J`: if each `Z i` and `Z' i` have the same
  number of bands and the same amplitudes at every time of `J`, in the temperature and in the
  vorticity part, then so do the partial sums `Def46.sumTo Z n` and `Def46.sumTo Z' n`.
* `layer_congr_of_isKinOn_aux_presGrad`: The gradient presentation `presGrad` built from agreeing
  phases and presentations agrees on `J`.
* `layer_congr_of_isKinOn_aux_uFrPres`: The frozen velocity presentation `uFrPres` built from
  agreeing wave vectors and presentations agrees on `J`.
* `layer_congr_of_isKinOn_aux_frealTh`: The realised temperature of agreeing presentations under
  agreeing phases agrees at `t`.
* `layer_congr_of_isKinOn_aux_frealOm`: The realised vorticity of agreeing presentations under
  agreeing phases agrees at `t`.
* `isPartialRun_of_isStageRun_aux_varpi`: The excursion of a stage run forces a nonzero slow rate.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer ReducedSystem

/-- Partial sums respect agreement on `J`: if each `Z i` and `Z' i` have the same number of bands
and the same amplitudes at every time of `J`, in the temperature and in the vorticity part, then so
do the partial sums `Def46.sumTo Z n` and `Def46.sumTo Z' n`. -/
theorem sumTo_congr_on (J : Set ℝ) (Z Z' : ℕ → Pres2)
    (hZ : ∀ i, ((Z i).th.L = (Z' i).th.L ∧ ∀ t ∈ J, ∀ l s, (Z i).th.g l s t = (Z' i).th.g l s t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ t ∈ J, ∀ l s, (Z i).om.g l s t = (Z' i).om.g l s t)) (n : ℕ) :
    ((Def46.sumTo Z n).th.L = (Def46.sumTo Z' n).th.L ∧
        ∀ t ∈ J, ∀ l s, (Def46.sumTo Z n).th.g l s t = (Def46.sumTo Z' n).th.g l s t) ∧
      ((Def46.sumTo Z n).om.L = (Def46.sumTo Z' n).om.L ∧
        ∀ t ∈ J, ∀ l s, (Def46.sumTo Z n).om.g l s t = (Def46.sumTo Z' n).om.g l s t) := by
  unfold Def46.sumTo
  induction n with
  | zero => exact ⟨⟨rfl, fun _ _ _ _ ↦ rfl⟩, ⟨rfl, fun _ _ _ _ ↦ rfl⟩⟩
  | succ n ih =>
    simp only [Pres2.sum, Pres2.add]
    exact ⟨layer_congr_of_isKinOn_auxC_add J _ _ _ _ ih.1.1 ih.1.2 (hZ (n + 1)).1.1
        (hZ (n + 1)).1.2,
      layer_congr_of_isKinOn_auxC_add J _ _ _ _ ih.2.1 ih.2.2 (hZ (n + 1)).2.1 (hZ (n + 1)).2.2⟩

/-- The gradient presentation `presGrad` built from agreeing phases and presentations agrees on `J`.
-/
theorem layer_congr_of_isKinOn_aux_presGrad (J : Set ℝ) (X X' : ℝ → R2 → ℝ) (N : ℝ) (i : Fin 2)
    (P P' : Analysis.Pres)
    (hX : ∀ t ∈ J, X' t = X t) (hL : P.L = P'.L) (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) :
    (presGrad X N i P).L = (presGrad X' N i P').L ∧
      ∀ t ∈ J, ∀ l s, (presGrad X N i P).g l s t = (presGrad X' N i P').g l s t :=
  ⟨by simp [presGrad, hL], fun t ht l s ↦ by funext x; simp [presGrad, hg t ht, hX t ht]⟩

/-- The frozen velocity presentation `uFrPres` built from agreeing wave vectors and presentations
agrees on `J`. -/
theorem layer_congr_of_isKinOn_aux_uFrPres (J : Set ℝ) (ξ ξ' : ℝ → R2) (m : Fin 2)
    (P P' : Analysis.Pres)
    (hξ : ∀ t ∈ J, ξ' t = ξ t) (hL : P.L = P'.L) (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) :
    (uFrPres ξ P m).L = (uFrPres ξ' P' m).L ∧
      ∀ t ∈ J, ∀ l s, (uFrPres ξ P m).g l s t = (uFrPres ξ' P' m).g l s t :=
  ⟨by simp [uFrPres, hL], fun t ht l s ↦ by funext x; simp [uFrPres, hg t ht, hξ t ht]⟩

/-- The realised temperature of agreeing presentations under agreeing phases agrees at `t`. -/
theorem layer_congr_of_isKinOn_aux_frealTh (X X' : ℝ → R2 → ℝ) (N : ℝ) (P P' : Pres2) (t : ℝ)
    (hX : X' t = X t) (hL : P.th.L = P'.th.L) (hg : ∀ l q, P.th.g l q t = P'.th.g l q t) :
    Pres2.realTh X N P t = Pres2.realTh X' N P' t := by
  funext x
  unfold Pres2.realTh Pres2.phase
  rw [hL, hX]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hg l q]

/-- The realised vorticity of agreeing presentations under agreeing phases agrees at `t`. -/
theorem layer_congr_of_isKinOn_aux_frealOm (X X' : ℝ → R2 → ℝ) (N : ℝ) (P P' : Pres2) (t : ℝ)
    (hX : X' t = X t) (hL : P.om.L = P'.om.L) (hg : ∀ l q, P.om.g l q t = P'.om.g l q t) :
    Pres2.realOm X N P t = Pres2.realOm X' N P' t := by
  funext x
  unfold Pres2.realOm Pres2.phase
  rw [hL, hX]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hg l q]

/-- The excursion of a stage run forces a nonzero slow rate. -/
theorem isPartialRun_of_isStageRun_aux_varpi {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ)
    (D : ℝ) (ψref : ℝ → ℝ)
    (hinit : ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)))
    (hexc : flatScheme.IsExcursion (T'.psi0 (k + 1)) D
      (fun s ↦ T'.ψ (T'.ofSlow k s) - ψref (T'.ofSlow k s)) (fun s ↦ T'.childC k (T'.ofSlow k s))
      (T'.slow k (T'.t (k + 1)))) :
    T'.varpiS k ≠ 0 := by
  intro hϖ
  obtain ⟨sv, σv, hsv, -, hcross, -, hpe, -⟩ := hexc
  have hof : ∀ s, T'.ofSlow k s = T'.manStart (k + 1) := fun s ↦ by
    unfold TowerData.ofSlow; rw [hϖ, div_zero, add_zero]
  have hψ0 : T'.psi0 (k + 1) ≠ 0 := by
    intro h0; rw [h0] at hcross; simp [overTilt] at hcross
  have hs0 : 0 < flatStep (sv / 2) := flatOverTiltField_lipschitz_step_pos_aux (by linarith)
  have hpe0 : (fun s ↦ T'.ψ (T'.ofSlow k s) - ψref (T'.ofSlow k s)) (sv / 2) = 0 := by grind
  have h := hpe (sv / 2) (by linarith)
  rw [hpe0] at h
  have hfr : flatRealizedControl (T'.psi0 (k + 1)) σv D sv (fun s ↦
      T'.childC k (T'.ofSlow k s)) (sv / 2) =
      flatStep (sv / 2) := by
    unfold flatRealizedControl flatControl; rw [ite_eq_left (by linarith)]
  rw [hfr] at h
  exact hψ0 ((mul_eq_zero.1 h.symm).resolve_right hs0.ne')

end Tower
end BoussinesqBlowup
