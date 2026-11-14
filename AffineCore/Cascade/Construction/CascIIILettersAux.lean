/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.LayerHypsOfAux
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.UniversalOfAux
import AffineCore.Cascade.Framework.Operators

/-!
# The letters of part (iii) at a stage

We read off the cascade hypotheses of stage `m` the scale facts that the force bound of part (iii)
uses (`casc_iii_let_letters`): the frequency and scale `σ` of the layer, the amplitude scale bound
`Ystar ≤ max 1 CTheta N^(-7/8)`, and the master bound `3 (1 + CRc kk) masterK kk ≤ N^(7/10)` for
`kk ≤ k_m`. The running maxima `Cbar` and the constants `frakX` are monotone.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade
namespace casc_iii_let_aux

open AffineCore.CascadeClasses

/-- `frakX (Cbar Cb)` is nondecreasing in the order. -/
private theorem casc_iii_let_frakX_mono (Cb : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    AffineCore.Cascade.frakX (AffineCore.Cascade.Cbar Cb) a
      ≤ AffineCore.Cascade.frakX (AffineCore.Cascade.Cbar Cb) b := by
  have h0 := AffineCore.Cascade.Cbar_nonneg Cb a
  have hle := AffineCore.Cascade.Cbar_mono Cb hab
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  unfold AffineCore.Cascade.frakX
  gcongr
  all_goals norm_num

/-- The exponent `Q` of the layer scales is `Q_m`. -/
private theorem casc_iii_let_scales_Q {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout} {m : ℕ}
    {Sc : AffineCore.CascadeClasses.Scales} (h : AffineCore.Cascade.IsLayerScales P N1 S m Sc) :
    Sc.Q = (Q P m : ℝ) :=
  h.2.2.2.1

/-- For a valid cascade letter and the scales of layer `m`, the base cascade hypotheses give the
frequency, the scale `σ`, the amplitude scale bound and the master bound at every order `kk ≤ k_m`.
-/
theorem casc_iii_let_letters {W : LemmaSWindows} {Lc : AffineCore.Cascade.CascadeLetters}
    {Cb : ℕ → ℝ} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {LC : AffineCore.Cascade.LevelTableCoeffs} {rfrak : ℕ → ℝ}
    {Sc : AffineCore.CascadeClasses.Scales} (hLc : Lc.Valid)
    (hSc : AffineCore.Cascade.IsLayerScales P N1 S m Sc)
    (hbase : AffineCore.Cascade.CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K
      (AffineCore.Cascade.masterK Lc.cK CRc (AffineCore.Cascade.Cbar Cb) rfrak LC))
    (hY : Sc.Ystar ≤ thetaStar P N1 W.CTheta m) :
    1 ≤ Lc.cK ∧ (∀ kk, 0 ≤ CRc kk) ∧ (∀ n, 0 ≤ AffineCore.Cascade.Cbar Cb n) ∧
      (∀ kk, kk ≤ k m → AffineCore.Cascade.frakX (AffineCore.Cascade.Cbar Cb) kk
        ≤ AffineCore.Cascade.frakX (AffineCore.Cascade.Cbar Cb) (k m)) ∧
      ((k m : ℕ) : ℝ) * 120 ≤ Sc.Q ∧
      Sc.N = N P N1 m ∧ Sc.piL = gaugePi P N1 m ∧ Sc.toFrame.Tstar = S.Tstar ∧
      Sc.toFrame.tin = S.tIn m ∧ Sc.toFrame.I = S.Iwin m ∧
      Sc.sigma = S.sigma (m - 1) ∧
      Sc.Ystar ≤ max 1 W.CTheta * Sc.N ^ (-(7 : ℝ) / 8) ∧
      (∀ kk, kk ≤ k m →
        3 * (1 + CRc kk)
            * AffineCore.Cascade.masterK Lc.cK CRc (AffineCore.Cascade.Cbar Cb) rfrak LC kk
          ≤ Sc.N ^ ((7 : ℝ) / 10)) := by
  have h0p := hbase.h0p
  obtain ⟨-, htin, hT, -, hpi, -, hN, hsig, -⟩ := LayerHypsOfAux.scales_split hSc
  have hQ := casc_iii_let_scales_Q hSc
  have hNpos : 0 < Sc.N := zero_lt_one.trans Sc.one_lt_N
  refine ⟨hLc.one_le_cK, fun kk ↦ (hbase.h7 kk).1.1, AffineCore.Cascade.Cbar_nonneg Cb,
    fun kk hkk ↦ casc_iii_let_frakX_mono Cb hkk, ?_, hN, hpi, hT, htin,
    LayerHypsOfAux.scales_I hSc, hsig, ?_, fun kk hkk ↦ ?_⟩
  · have hk : k m * 120 ≤ Q P m := (Nat.le_div_iff_mul_le (by norm_num)).1 h0p.k_le
    change ((k m : ℕ) : ℝ) * 120 ≤ Sc.Q
    rw [hQ]
    exact_mod_cast hk
  · have hpow : 0 ≤ Sc.N ^ (-(7 : ℝ) / 8) := Real.rpow_nonneg hNpos.le _
    refine hY.trans ?_
    change W.CTheta * N P N1 m ^ (-thetaStarExp) ≤ _
    rw [thetaStarExp, ← hN, show (-(7 / 8) : ℝ) = -(7 : ℝ) / 8 by norm_num]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpow
  · show _ ≤ Sc.N ^ ((7 : ℝ) / 10)
    rw [hN]
    exact h0p.master kk hkk

end casc_iii_let_aux
end AffineCore.Construction.Cascade
