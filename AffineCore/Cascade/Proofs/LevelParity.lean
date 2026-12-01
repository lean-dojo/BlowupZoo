/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Structure
public import AffineCore.Cascade.Construction.ParityCalculus
import AffineCore.Cascade.Construction.LevelFamilyAux
import AffineCore.Cascade.Construction.FlatCoreCalculus

/-!
# Lemma 5.6 (A): parities of the levels

In the level setting, level `n` of a layer has the parity of `(-1)^n`: the temperature and vorticity
levels have sign `-ε_n` under `s ↦ -s` and `ε_n` under `a ↦ -a`, the stream levels and correctors
have `ε_n` under both, and the ramp terms and sources follow (`LevelParityStatement.proof`). These
parities give the oddness of the layer temperature and the evenness of the stream function.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade
namespace LevelParityStatement

open BoussinesqBlowup (R2)
open AffineCore.CascadeClasses
open AffineCore.Framework.Cascade (HasParity sNegL aNegL sNegL_apply aNegL_apply lsign_cases)
open AffineCore.Construction.Cascade.ParityCalculus
open AffineCore.Construction.Cascade.LevelFamilyAux

/-- The sign `(-1)^n` is `1` for even `n`. -/
private theorem epsSign_even_56A {n : ℕ} (h : Even n) : epsSign n = 1 := by
  unfold epsSign; exact h.neg_one_pow

/-- The sign `(-1)^n` is `-1` for odd `n`. -/
private theorem epsSign_odd_56A {n : ℕ} (h : Odd n) : epsSign n = -1 := by
  unfold epsSign; exact h.neg_one_pow

/-- Under `LevelSetting`, every level pair below `J + 1` has the parities `(-ε_j, ε_j)`, by
induction along the level equations. -/
theorem levPar_56A {D : AffineCore.CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ : ℝ → R2} {G : ℝ → R2} {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (hLS : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    LevPar Y (J + 1) := by
  obtain ⟨hData, hEqs, hReg⟩ := hLS
  unfold LevelDataOK at hData
  have hah : ContDiffOn ℝ ∞ ah D.cdom := by tauto
  have hbh : ContDiffOn ℝ ∞ bh D.cdom := by tauto
  have hFodd : ∀ s : ℝ, F (-s) = -F s := by tauto
  have hFper : Function.Periodic F (2 * π) := by tauto
  have hfeven : ∀ a : BoussinesqBlowup.R2, f (-a) = f a := by tauto
  clear hData
  obtain ⟨hV0, hW0, hsol⟩ := hEqs
  have hA : ContinuousOn ah D.cdom := hah.continuousOn
  have hB : ContinuousOn bh D.cdom := hbh.continuousOn
  have key : ∀ n, n ≤ J →
      Par (-epsSign n) (epsSign n) (lvV Y n) ∧ Par (-epsSign n) (epsSign n) (lvW Y n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hnJ
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [hV0, hW0]
        exact ⟨level0_par_56A hFodd hFper hfeven, level0_par_56A hFodd hFper hfeven⟩
      · have hLP : LevPar Y n := fun j hj ↦ ih j hj (by omega)
        have hs := hsol n hpos hnJ
        have hfs : ∀ x, fPair L Y n (sNegL x) = (-epsSign n) • fPair L Y n x :=
          fun x ↦ by rw [sNegL_apply]; exact fPair_reflect_s_56A L hLP hpos x
        have hfa : ∀ x, fPair L Y n (aNegL x) = (epsSign n) • fPair L Y n x :=
          fun x ↦ by rw [aNegL_apply]; exact fPair_reflect_a_56A L hLP hpos x
        have hys := lf_parity_s hA hB hs hfs
        have hya := lf_parity_a hA hB hs hfa
        have hper := hReg n hnJ
        have hsU := unit_neg_56A (lsign_cases n)
        have haU := lsign_cases n
        refine ⟨⟨fun x ↦ ?_, fun x ↦ ?_, hper.2.2.1, hsU, haU⟩,
          ⟨fun x ↦ ?_, fun x ↦ ?_, hper.2.2.2, hsU, haU⟩⟩
        · have e := congrArg (fun v ↦ v 0) (hys x)
          simpa [Construction.Cascade.FlatCoreCalculus.l56B_yPair_fst] using e
        · have e := congrArg (fun v ↦ v 0) (hya x)
          simpa [Construction.Cascade.FlatCoreCalculus.l56B_yPair_fst] using e
        · have e := congrArg (fun v ↦ v 1) (hys x)
          simpa [Construction.Cascade.FlatCoreCalculus.l56B_yPair_snd] using e
        · have e := congrArg (fun v ↦ v 1) (hya x)
          simpa [Construction.Cascade.FlatCoreCalculus.l56B_yPair_snd] using e
  exact fun j hj ↦ key j (by omega)

end LevelParityStatement

open AffineCore.Construction.Cascade.ParityCalculus Cascade.LevelParityStatement in
/-- Lemma 5.6 (A). Under `LevelSetting`, the truncated levels, stream levels, correctors, ramp terms
and sources have the bi-parities of their level sign `ε_n = (-1)^n`. -/
theorem LevelParityStatement.proof : LevelParityStatement := by
  intro D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y hLS
  have hJ : LevPar Y (J + 1) := levPar_56A hLS
  have hYt : ∀ n, LevPar (truncLv Y (J + 1)) n := levPar_trunc_56A hJ
  have h1 : LevPar Y 1 := hJ.mono (by omega)
  refine ⟨fun n ↦ ⟨toBi_56A (hYt (n + 1) n (Nat.lt_succ_self n)).1,
      toBi_56A (hYt (n + 1) n (Nat.lt_succ_self n)).2,
      toBi_56A (psiLv_par_56A L (hYt (n + 1)) (Nat.lt_succ_self n)),
      toBi_56A (zq_par_56A L (hYt (n + 1)))⟩,
    fun q hq ↦ toBi_56A (calZ_par_56A L (hYt q) hq),
    ⟨toBi_56A (sthetaRamp_par_56A L h1), toBi_56A (somegaRamp_par_56A L h1)⟩,
    fun n hn ↦ ⟨toBi_56A (stheta_par_56A L (hYt n) hn), toBi_56A (somega_par_56A L (hYt n) hn),
      toBi_56A (stomega_par_56A L (hYt n) hn)⟩,
    fun t x ↦ ⟨natural_odd_56A (sthetaRamp_par_56A L h1) L.N ζ Minv t x,
      natural_even_56A (somegaRamp_par_56A L h1) L.N ζ Minv t x,
      fun n hn ↦ ⟨natural_odd_56A (stheta_par_56A L (hYt n) hn) L.N ζ Minv t x,
        natural_even_56A (somega_par_56A L (hYt n) hn) L.N ζ Minv t x⟩⟩,
    fun n hn z _ ↦ ⟨fun he ↦ ?_, fun ho ↦ ?_⟩⟩
  · exact smean_zero_56A ((stheta_par_56A L (hYt n) hn).cast
      (by rw [epsSign_even_56A he]) rfl) z
  · exact smean_zero_56A ((somega_par_56A L (hYt n) hn).cast (epsSign_odd_56A ho) rfl) z

end AffineCore.Cascade
