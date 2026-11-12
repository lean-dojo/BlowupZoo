/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.TimeRates.Pieces.PieceRows.Coefficients

/-!
# Time rows of the pieces

`envTimeRows_pieces` puts the time rows of the pieces of a layer, `timeRows_pieces`, in the form
`EnvTimeRows` used by the velocity estimates. The time rows of the Taylor and torque rows of the
vorticity error are in `BoussinesqBlowup.Layer.TimeRates.Pieces.PieceRows.VorticityRows`, and the
induction on the piece index that gives the time rows of the sources and coefficients of every
piece is in `BoussinesqBlowup.Layer.TimeRates.Pieces.PieceRows.Coefficients`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

/-- The time rows of `timeRows_pieces` in the form `EnvTimeRows` used by the velocity estimates. For
every number `imax` of space derivatives there are constants `Cω n` such that each coefficient of
harmonic `l ≥ 1` of piece `1 ≤ i ≤ M` has envelope time rows up to order `j + 1` on the ball of
radius `γ* ℓ`, with size `Cω n (log N)^Cω n (L + bbar σ)^n envScale_i(t) N^(2βn)`, scale `N^(2β)`
and frequency `N l`, the vorticity coefficients with an extra factor `ν l`. -/
theorem envTimeRows_pieces (Pr : Profiles) (β Cg : ℝ) (imax : ℕ) :
    ∃ Cω : ℕ → ℝ, (∀ n, 0 ≤ Cω n) ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (i : ℕ), 1 ≤ i → i ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).th.g l q) (p.gammaStar * p.ell)
          (fun n t ↦ Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
            envScale p R i t * lamPow p n)
          (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax ∧
        EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).om.g l q) (p.gammaStar * p.ell)
          (fun n t ↦ B.nu κ p.N * l * (Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
            envScale p R i t * lamPow p n))
          (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax := by
  obtain ⟨Cp, hCp, N4, hT4⟩ := timeRows_pieces Pr β Cg
  obtain ⟨Nb, hbr⟩ := envTimeRows_of_envTimeBound Pr β Cg
  refine ⟨fun n ↦ ∑ k ∈ Finset.range (imax + 1), Cp (n + k), fun n ↦
      Finset.sum_nonneg fun k _ ↦ hCp _,
    max N4 Nb, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA j L hBT hNL bbar hbbar hrows i hi hiM l hl q
  have hN4 : N4 ≤ p.N := (le_max_left _ _).trans hpN
  have hNb : Nb ≤ p.N := (le_max_right _ _).trans hpN
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hL'0 : 0 ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
  have hB : ∀ n ≤ j + 1, ∀ k ≤ imax, ∀ t ∈ Icc B.tIn B.τ,
      EnvTimeBoundAt Pr p R Nprev Cp (L + bbar * B.sigma κ) i n k t :=
    fun n hn k _ t ht ↦
      (hT4 p hpβ hN4 R K Nprev hG hS hA j L hBT hNL bbar hbbar hrows i hi hiM k t ht).1 n hn
  exact hbr p hpβ hNb R K Nprev hG hS hA Cp (L + bbar * B.sigma κ) i (j + 1) imax hi
      hCp hL'0 hB l hl q

end Layer
end BoussinesqBlowup
