/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.StageAux.ClosureGlue
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import BoussinesqBlowup.ReducedSystem.Prufer
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Step H (iii), the layer below during a stage

We prove `HoldLayerBelowStatement`. During stage `m ≥ 2` the vorticity `Ω_{m-1}` of the layer below
lies at the landing in `[(1/3 - kOmegaLand εs) σ_{m-1}, (1 + v̄ + kOmegaLand εs) σ_{m-1}]`, vanishes
with `φ_{m-1}` and `ζ_{m-1,0}` in growth, increases after the first clock unit of the steer, is at
least `-(kBlendPrev + kOmegaPrev) εs σ_{m-1}` up to that time, and stays below `2 CWall σ_{m-1}` in
absolute value on the whole stage.

The monotonicity comes from the law (M2) of Lemma 4.14 for the normalized vorticity `W` during the
kick, where the forcing `c2 gsteerDip / χ + d2` is nonnegative. The lower and upper bounds come from
the blend and steer recoveries of the closure and from the bootstrap boxes at the landing root.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace StageAnalysis

namespace HoldLayerBelowStatement

/-- Assembly of Step H (iii) from its pieces: the landing band, flatness in growth, monotonicity
after `t₁ + 1/Γ_m`, the blend bound `|Ω_{m-1}| ≤ kBlendPrev εs σ_{m-1}`, the steer bound
`Ω_{m-1} ≥ -kOmegaPrev εs σ_{m-1}` and the envelope `2 CWall σ_{m-1}`. The lower bound before
`t₁ + 1/Γ_m` is checked separately in growth, blend and steer. -/
private theorem of_parts (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (εs N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (hland : (1 / 3 - L.kOmegaLand * εs) * S.sigma (m - 1) ≤ S.Omega (m - 1) (S.tB m) ∧
      S.Omega (m - 1) (S.tB m) ≤ (1 + W.vbar + L.kOmegaLand * εs) * S.sigma (m - 1))
    (hgexact : ∀ t ∈ S.Gwin m,
      S.Omega (m - 1) t = 0 ∧ S.phi (m - 1) t = 0 ∧ (S.zeta (m - 1) t) 0 = 0)
    (hmono : MonotoneOn (S.Omega (m - 1)) (Icc (S.tOne m + (S.Gam P N1 k m)⁻¹) (S.tB m)))
    (hblend : ∀ t ∈ Icc (S.tA m) (S.tOne m),
      |S.Omega (m - 1) t| ≤ L.kBlendPrev * εs * S.sigma (m - 1))
    (hsteer : ∀ t ∈ Icc (S.tOne m) (S.tB m),
      -(L.kOmegaPrev * εs) * S.sigma (m - 1) ≤ S.Omega (m - 1) t)
    (hfit : S.tOne m + (S.Gam P N1 k m)⁻¹ ≤ S.tB m)
    (hKB : 0 ≤ L.kBlendPrev * εs * S.sigma (m - 1)) (hKO : 0 ≤ L.kOmegaPrev * εs * S.sigma (m - 1))
    (henv : ∀ t ∈ S.Wwin m, |S.Omega (m - 1) t| ≤ 2 * W.CWall * S.sigma (m - 1)) :
    HoldLayerBelow W L P εs N1 k S m := by
  refine ⟨hland, hgexact, hmono, ?_, henv⟩
  intro t ht
  rcases le_or_gt t (S.tA m) with h1 | h1
  · rw [(hgexact t ⟨ht.1, h1⟩).1]
    nlinarith
  rcases le_or_gt t (S.tOne m) with h2 | h2
  · have h := (abs_le.1 (hblend t ⟨h1.le, h2⟩)).1
    nlinarith
  · have h := hsteer t ⟨h2.le, ht.2.trans hfit⟩
    nlinarith

/-- The closure and the landing root of stage `m` give, along the protocol of record, the blend
bound on `|Ω_{m-1}|`, the two-sided steer band `[-kOmegaPrev εs, 1 + cLam + kOmegaPrev εs] σ_{m-1}`
and the bootstrap band `[-2ε σ_{m-1}, 2 CWall σ_{m-1}]` on the whole stage. Each comes from the run
at the root `λ_m`, which agrees with the record on the stage. -/
private theorem parts_of_closure (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (hm : 2 ≤ m)
    (hclo : Closure W L P ε εs N1 k m) (hroot : Root W L P εs N1 k m)
    (hord : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tA m ∧
      (Protocol.readout W P N1 k).tA m ≤ (Protocol.readout W P N1 k).tOne m ∧
      (Protocol.readout W P N1 k).tOne m ≤ (Protocol.readout W P N1 k).tB m) :
    (∀ t ∈ Icc ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tOne m),
      |(Protocol.readout W P N1 k).Omega (m - 1) t| ≤
        L.kBlendPrev * εs * (Protocol.readout W P N1 k).sigma (m - 1)) ∧
    (∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne m) ((Protocol.readout W P N1 k).tB m),
      -(L.kOmegaPrev * εs) * (Protocol.readout W P N1 k).sigma (m - 1) ≤
          (Protocol.readout W P N1 k).Omega (m - 1) t ∧
        (Protocol.readout W P N1 k).Omega (m - 1) t ≤
          (1 + P.cLam + L.kOmegaPrev * εs) * (Protocol.readout W P N1 k).sigma (m - 1)) ∧
    (∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
      -(2 * ε * (Protocol.readout W P N1 k).sigma (m - 1)) ≤
          (Protocol.readout W P N1 k).Omega (m - 1) t ∧
        (Protocol.readout W P N1 k).Omega (m - 1) t ≤
          2 * W.CWall * (Protocol.readout W P N1 k).sigma (m - 1)) := by
  set S := Protocol.readout W P N1 k
  have hfam : FamilyAtLam W P N1 k m := hroot.2.2.2.2.2.2
  have hlam : S.lam m ∈ Icc 0 (S.lamMax P N1 k m) := hroot.2.2.2.2.1.1
  obtain ⟨hbootR, hblendR, hsteerR⟩ := hclo (S.lam m) hlam
  have hm1 : 1 ≤ m - 1 := by omega
  have hm2 : m - 1 ≤ m := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have htW : t ∈ Icc (S.tIn m) (S.tB m) := ⟨hord.1.trans ht.1, ht.2.trans hord.2.2⟩
    have h := (hblendR t ht).2.1
    rwa [Skeleton.StageAux.FamilyAtLam.atLam_Omega_eq hfam htW hm1 hm2] at h
  · intro t ht
    have htW : t ∈ Icc (S.tIn m) (S.tB m) := ⟨(hord.1.trans hord.2.1).trans ht.1, ht.2⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, hOm, -⟩ := hsteerR t ht
    rwa [Skeleton.StageAux.FamilyAtLam.atLam_Omega_eq hfam htW hm1 hm2] at hOm
  · intro t ht
    have h1 := ((Skeleton.StageAux.FamilyAtLam.atLam_bootB hfam hm ε le_rfl).1 hbootR).1 t ht
    exact ⟨h1.2.2.2.2.1, h1.2.2.2.2.2.1⟩

/-- During the kick the read-off normalized vorticity `W` of the layer below is monotone on clock
`[1, τ_end]`. Law (M2) of Lemma 4.14 gives `W' = c2 gsteerDip / χ + d2`, and `gsteerDip ≥ 1` because
`μ`, `c3`, `Λ`, `χ₁` and `η₂` are nonnegative. With `|c2 - 1|, |d2| ≤ kRed εs` and `χ ≤ χmax` the
derivative is at least `(1 - kRed εs)/χmax - kRed εs ≥ 0`. -/
private theorem W_monotoneOn_dip (W : StageWindows) (L : StageLetters)
    (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam t' : ℝ) {χmax : ℝ}
    (hM2 : SteerReductionVorticity W L P ε εs N1 k S m lam t')
    (hhyp : SteerReductionHyp W L P ε εs N1 k S m lam t')
    (hchi : ∀ τ ∈ Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd,
      0 < (steerSystemOf P N1 k S m lam t').chi τ ∧ (steerSystemOf P N1 k S m lam t').chi τ ≤ χmax)
    (hc3 : ∀ τ ∈ Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd,
      0 ≤ (steerSystemOf P N1 k S m lam t').c3 τ)
    (hmu : 0 ≤ (steerSystemOf P N1 k S m lam t').mu)
    (hL : 0 ≤ (steerSystemOf P N1 k S m lam t').Lm)
    (hchi1 : 0 ≤ (steerSystemOf P N1 k S m lam t').chi1) (heta2 : ∀ y : ℝ, 0 ≤ P.eta2 y)
    (hK1 : L.kRed * εs ≤ 1) (hsmall : 0 ≤ (1 - L.kRed * εs) / χmax - L.kRed * εs) :
    MonotoneOn (steerSystemOf P N1 k S m lam t').W
      (Icc 1 (steerSystemOf P N1 k S m lam t').tauEnd) := by
  set M := steerSystemOf P N1 k S m lam t'
  obtain ⟨hWc, -, -, -, -, -, hdip, hcoef⟩ := hM2 hhyp
  rcases le_or_gt M.tauEnd 1 with hdeg | _
  · intro a ha b hb hab
    have : a = b := le_antisymm hab (hb.2.trans (hdeg.trans ha.1))
    rw [this]
  refine BoussinesqBlowup.ReducedSystem.monotoneOn_of_hasDerivAt_nonneg
      (hWc.mono (Icc_subset_Icc zero_le_one le_rfl)) hdip ?_
  intro τ hτ
  have hτ' : τ ∈ Icc 0 M.tauEnd := ⟨zero_le_one.trans hτ.1.le, hτ.2.le⟩
  obtain ⟨hc2, -, hd2, -⟩ := hcoef τ hτ'
  obtain ⟨hχ0, hχmax⟩ := hchi τ hτ'
  have hχmax0 : 0 < χmax := hχ0.trans_le hχmax
  have hg : 1 ≤ SteerSystem.gsteerDip M ⟨P.eta, P.eta2⟩ τ := by
    change 1 ≤ 1 + M.mu * M.c3 τ * M.Lm * M.chi1 * P.eta2 (M.Lm * (τ - 1))
    have : 0 ≤ M.mu * M.c3 τ * M.Lm * M.chi1 * P.eta2 (M.Lm * (τ - 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hmu (hc3 τ hτ')) hL) hchi1) (heta2 _)
    linarith
  have hc2' : 1 - L.kRed * εs ≤ M.c2 τ := by linarith [(abs_le.1 hc2).1]
  have hc2nn : 0 ≤ M.c2 τ := le_trans (by linarith) hc2'
  have hd2' : -(L.kRed * εs) ≤ M.d2 τ := (abs_le.1 hd2).1
  have h1 : (1 - L.kRed * εs) / χmax ≤
      M.c2 τ * SteerSystem.gsteerDip M ⟨P.eta, P.eta2⟩ τ / M.chi τ := by
    rw [div_le_div_iff₀ hχmax0 hχ0]
    calc (1 - L.kRed * εs) * M.chi τ ≤ M.c2 τ * 1 * χmax := by nlinarith
      _ ≤ M.c2 τ * SteerSystem.gsteerDip M ⟨P.eta, P.eta2⟩ τ * χmax :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hc2nn) hχmax0.le
  linarith

/-- Monotonicity transfers from the clock to the time. If `W` is monotone on clock `[1, τ_end]`,
then `Ω_{m-1} = σ_{m-1} W(Γ_m (t - t₁))` is monotone on `[t₁ + 1/Γ_m, t']`, using `Γ_m > 0` and
`σ_{m-1} > 0`. -/
private theorem Omega_monotoneOn_of_W (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (m : ℕ) (lam t' : ℝ) (hΓ : 0 < S.Gam P N1 k m) (hσ : 0 < S.sigma (m - 1))
    (hW : MonotoneOn (steerSystemOf P N1 k S m lam t').W
      (Icc 1 (steerSystemOf P N1 k S m lam t').tauEnd)) :
    MonotoneOn (S.Omega (m - 1)) (Icc (S.tOne m + (S.Gam P N1 k m)⁻¹) t') := by
  intro a ha b hb hab
  have key : ∀ t, S.Omega (m - 1) t =
      S.sigma (m - 1) * (steerSystemOf P N1 k S m lam t').W (S.Gam P N1 k m * (t - S.tOne m)) := by
    intro t
    change S.Omega (m - 1) t = S.sigma (m - 1) *
      (S.Omega (m - 1) (S.tOne m + S.Gam P N1 k m * (t - S.tOne m) / S.Gam P N1 k m) /
        S.sigma (m - 1))
    rw [mul_div_cancel_left₀ _ hΓ.ne', add_sub_cancel, mul_div_cancel₀ _ hσ.ne']
  have hmem : ∀ t ∈ Icc (S.tOne m + (S.Gam P N1 k m)⁻¹) t',
      S.Gam P N1 k m * (t - S.tOne m) ∈ Icc 1 (steerSystemOf P N1 k S m lam t').tauEnd := by
    intro t ht
    constructor
    · have : (S.Gam P N1 k m)⁻¹ ≤ t - S.tOne m := by linarith [ht.1]
      calc (1 : ℝ) = S.Gam P N1 k m * (S.Gam P N1 k m)⁻¹ := (mul_inv_cancel₀ hΓ.ne').symm
        _ ≤ S.Gam P N1 k m * (t - S.tOne m) := mul_le_mul_of_nonneg_left this hΓ.le
    · change S.Gam P N1 k m * (t - S.tOne m) ≤ S.Gam P N1 k m * (t' - S.tOne m)
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hΓ.le
  rw [key a, key b]
  exact mul_le_mul_of_nonneg_left
    (hW (hmem a ha) (hmem b hb) (mul_le_mul_of_nonneg_left (by linarith) hΓ.le)) hσ.le

/-- Step H (iii) at stage `m` from the family facts (Steps G, B and S and Lemmas 4.13 and 4.14 along
the kick family), (H) on the member at the landing root, the closure, the root and the landing
values, the bootstrap at `t_b`, the controls of growth and steer, the order of the times and the
signs of `Γ_m`, `σ_{m-1}`, `s_m` and `Λ_m`. -/
private theorem of_family_antecedents (W : StageWindows) (L : StageLetters)
    (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (hL : L.Valid) (hP : P.Admissible)
    (hPW : P.Compatible W) (hε : 0 < ε) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) (hm : 2 ≤ m)
    (hHR : hypH W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)) m)
    (hG : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
      GrowthExact W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t' ∧
        GrowthBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t')
    (hB : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
      BlendBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t')
    (hS : ∀ lam t' : ℝ,
      SteerPrescription W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t')
    (h13 : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
      OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t')
    (h14 : ∀ lam t' : ℝ,
      SteerReduction W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t')
    (hclo : Closure W L P ε εs N1 k m) (hroot : Root W L P εs N1 k m)
    (hland : LandingValues W L P εs N1 k (Protocol.readout W P N1 k) m)
    (hJ : BootBJ W (Protocol.readout W P N1 k) m ((Protocol.readout W P N1 k).tB m))
    (hctrl : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne m) ((Protocol.readout W P N1 k).tB m),
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).psidot t =
        (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).feedback P N1 k
            m t -
          (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).ZdotAt P N1 k m
              ((Protocol.readout W P N1 k).lam m) t /
            ((Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).zeta m t) 1)
    (hgctrl : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m),
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).psidot t =
        (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).feedback P N1 k
          (m - 1) t)
    (hord : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tA m ∧
      (Protocol.readout W P N1 k).tA m ≤ (Protocol.readout W P N1 k).tOne m ∧
      (Protocol.readout W P N1 k).tOne m <
        (Protocol.readout W P N1 k).tOne m + ((Protocol.readout W P N1 k).Gam P N1 k m)⁻¹ ∧
      (Protocol.readout W P N1 k).tOne m + ((Protocol.readout W P N1 k).Gam P N1 k m)⁻¹ <
        (Protocol.readout W P N1 k).tB m)
    (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k m)
    (hσ : 0 < (Protocol.readout W P N1 k).sigma (m - 1))
    (hs : 0 ≤ (Protocol.readout W P N1 k).sTilt P N1 k m)
    (hLam : 0 ≤ SkeletonReadout.Lam P N1 k m)
    (hsin : 0 < sinTilt P N1 k (Protocol.readout W P N1 k) m) :
    HoldLayerBelow W L P εs N1 k (Protocol.readout W P N1 k) m := by
  set S := Protocol.readout W P N1 k
  set R := Protocol.familyReadout W P N1 k m (S.lam m)
  have hfam : FamilyAtLam W P N1 k m := hroot.2.2.2.2.2.2
  have hlam : S.lam m ∈ Icc 0 (S.lamMax P N1 k m) := hroot.2.2.2.2.1.1
  have hε4 : ε ≤ 1 / 4 := (hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h1b : S.tOne m ≤ S.tB m := (hord.2.2.1.trans hord.2.2.2).le
  have hord3 : S.tIn m ≤ S.tA m ∧ S.tA m ≤ S.tOne m ∧ S.tOne m ≤ S.tB m := ⟨hord.1, hord.2.1, h1b⟩
  have hm1 : 1 ≤ m - 1 := by omega
  have hm2 : m - 1 ≤ m := by omega
  have hhyp := Skeleton.StageAux.ClosureGlue.steerReductionHyp_selected W L P ε εs N1 k
      m (S.tB m) hroot
    ⟨hsmall, hε4, hm, hHR, hclo, hB (S.lam m) hlam, hS (S.lam m), h13 (S.lam m) hlam,
      hJ, hctrl, hord3,
      hs, hσ, ⟨h1b, le_rfl⟩⟩
  have hM2 : SteerReductionVorticity W L P ε εs N1 k R m (S.lam m) (S.tB m) :=
    (h14 (S.lam m) (S.tB m)).2.2.1
  have hBS : bootBS P R m (S.tB m) := hhyp.2.2.2.2.2.2.2.1
  have hchi1w := hhyp.2.2.2.2.2.2.2.2.2.2.2.1
  have hchi1 : 0 < chiOne R m ∧ chiOne R m ≤ 3 / 2 := by
    obtain ⟨h1, h2⟩ := hchi1w
    simp only [Window.relTol] at h1 h2
    constructor <;> linarith [hsmall.halfChi1]
  have hK1 : L.kRed * εs ≤ 1 := by linarith [hsmall.kRed_eighth]
  have hdip : 0 ≤ (1 - L.kRed * εs) / (2 * chiOne R m) - L.kRed * εs := by
    have h2 : 0 < 2 * chiOne R m := by linarith [hchi1.1]
    have : (1 - 1 / 8) / 3 ≤ (1 - L.kRed * εs) / (2 * chiOne R m) := by
      rw [div_le_div_iff₀ (by norm_num) h2]
      nlinarith [hsmall.kRed_eighth, hchi1.2, hchi1.1]
    linarith [hsmall.kRed_eighth]
  have hsteerTime : ∀ τ ∈ Icc 0 (steerSystemOf P N1 k R m (S.lam m) (S.tB m)).tauEnd,
      steerTime P N1 k R m τ ∈ Icc (S.tOne m) (S.tB m) := by
    intro τ hτ
    change S.tOne m + τ / S.Gam P N1 k m ∈ Icc (S.tOne m) (S.tB m)
    have hτ2 : τ ≤ S.Gam P N1 k m * (S.tB m - S.tOne m) := hτ.2
    constructor
    · have : 0 ≤ τ / S.Gam P N1 k m := div_nonneg hτ.1 hΓ.le
      linarith
    · have : τ / S.Gam P N1 k m ≤ S.tB m - S.tOne m := by
        rw [div_le_iff₀ hΓ]; linarith
      linarith
  have hchi : ∀ τ ∈ Icc 0 (steerSystemOf P N1 k R m (S.lam m) (S.tB m)).tauEnd,
      0 < (steerSystemOf P N1 k R m (S.lam m) (S.tB m)).chi τ ∧
        (steerSystemOf P N1 k R m (S.lam m) (S.tB m)).chi τ ≤ 2 * chiOne R m := by
    intro τ hτ
    obtain ⟨h1, h2, -, -⟩ := hBS _ (hsteerTime τ hτ)
    exact ⟨by change 0 < chi R m _; linarith [hchi1.1], h2⟩
  have hc3 : ∀ τ ∈ Icc 0 (steerSystemOf P N1 k R m (S.lam m) (S.tB m)).tauEnd,
      0 ≤ (steerSystemOf P N1 k R m (S.lam m) (S.tB m)).c3 τ := by
    intro τ hτ
    have h := ((hM2 hhyp).2.2.2.2.2.2.2 τ hτ).2.1
    linarith [(abs_le.1 h).1]
  have hmu : 0 ≤ (steerSystemOf P N1 k R m (S.lam m) (S.tB m)).mu := by
    change 0 ≤ S.lam m / (SkeletonReadout.Lam P N1 k m * sinTilt P N1 k R m)
    exact div_nonneg hlam.1 (mul_nonneg hLam hsin.le)
  have hmonoW := W_monotoneOn_dip W L P ε εs N1 k R m (S.lam m) (S.tB m) hM2
    hhyp hchi hc3 hmu
    hLam (norm_nonneg _) hP.eta2_nonneg hK1 hdip
  have hmonoR := Omega_monotoneOn_of_W P N1 k R m (S.lam m) (S.tB m) hΓ hσ hmonoW
  have hmono : MonotoneOn (S.Omega (m - 1)) (Icc (S.tOne m + (S.Gam P N1 k m)⁻¹) (S.tB m)) := by
    refine hmonoR.congr (fun t ht ↦ ?_)
    have htW : t ∈ Icc (S.tIn m) (S.tB m) :=
      ⟨(hord.1.trans hord.2.1).trans (hord.2.2.1.le.trans ht.1), ht.2⟩
    exact Skeleton.StageAux.FamilyAtLam.atLam_Omega_eq hfam htW hm1 hm2
  obtain ⟨hbootTB, -, -⟩ := hclo (S.lam m) hlam
  have hgexact : ∀ t ∈ S.Gwin m, S.Omega (m - 1) t = 0 ∧ S.phi (m - 1) t = 0 ∧
      (S.zeta (m - 1) t) 0 = 0 := by
    intro t ht
    have hAB : S.tA m ≤ S.tB m := hord.2.1.trans h1b
    have htW : t ∈ Icc (S.tIn m) (S.tB m) := ⟨ht.1, ht.2.trans hAB⟩
    have h := ((hG (S.lam m) hlam (S.tA m)).1 hm
      (Skeleton.StageAux.ClosureGlue.bootB_J_mono W S m hJ hord.1 hAB) hHR
      (Skeleton.StageAux.HypHTransport.bootB_mono hbootTB hAB) hgctrl).2 t ht
    rw [Skeleton.StageAux.FamilyAtLam.atLam_Omega_eq hfam htW hm1 hm2,
      Skeleton.StageAux.FamilyAtLam.atLam_phi_eq hfam htW hm1 hm2,
      Skeleton.StageAux.FamilyAtLam.atLam_zeta_eq hfam htW hm1 hm2] at h
    exact ⟨h.2.2.1, h.2.1, h.1⟩
  obtain ⟨hblend, hsteer, henv⟩ :=
    parts_of_closure W L P ε εs N1 k m hm hclo hroot hord3
  have hKO : 0 ≤ L.kOmegaPrev * εs := (mul_pos hL.kOmegaPrev_pos hεs).le
  have hKB : 0 ≤ L.kBlendPrev * εs := (mul_pos hL.kBlendPrev_pos hεs).le
  have hCW : 1 ≤ W.CWall := by linarith [hPW.CWall_gt, hP.cLam_pos]
  refine of_parts W L P εs N1 k S m ⟨hland.2.1.1, hland.2.1.2.1⟩ hgexact hmono
    hblend
    (fun t ht ↦ (hsteer t ht).1) hord.2.2.2.le (mul_nonneg hKB hσ.le) (mul_nonneg hKO hσ.le) ?_
  intro t ht
  obtain ⟨hlo, hhi⟩ := henv t ht
  rw [abs_le]
  refine ⟨?_, hhi⟩
  have : 2 * ε * S.sigma (m - 1) ≤ 2 * W.CWall * S.sigma (m - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hσ.le
  linarith

end HoldLayerBelowStatement

open StageAnalysis.HoldLayerBelowStatement in
/-- Step H (iii) holds at every later stage under the standing hypotheses, the model links, the
stage index facts, the family facts and the landing conclusions. The proof gets the stage constants
from `ClosureGlue.stage_kit`, carries (H) to the member at the root with `HypHTransport`, and
applies `of_family_antecedents`. -/
theorem HoldLayerBelowStatement.proof : HoldLayerBelowStatement := by
  intro W L P ε εs N1 k hW hL _ hP hPW hε hεle hεs hsmall _ _ hsched m hm hND _ _ hH hidx hidxB
    hG hGhit hB hS h13 h14 h14m h14s hclo hroot hmass hland hwit hclk
  set S := Protocol.readout W P N1 k
  have hlam : S.lam m ∈ Icc 0 (S.lamMax P N1 k m) := hroot.2.2.2.2.1.1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  obtain ⟨hσ, hΓ, hs, hsin, hLam, hord⟩ :=
    Skeleton.StageAux.ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hH
  have htInlt : S.tIn (n + 2) < S.tB (n + 2) :=
    lt_of_le_of_lt (hord.1.trans hord.2.1) (hord.2.2.1.trans hord.2.2.2)
  have hHR := Skeleton.StageAux.HypHTransport.hypH_familyReadout_of_readout W L P ε εs N1 k
    (by omega : 1 ≤ n + 2) (S.lam (n + 2)) (hidx _ ⟨le_rfl, htInlt⟩)
    (Skeleton.StageAux.HypHTransport.one_le_tIn W L P ε εs N1 k hH) hH
  obtain ⟨hctrl, hgctrl⟩ := Skeleton.StageAux.ClosureGlue.controls_of_head_family W L P ε εs N1 k n
    hW hP hsmall hsched hND hH hclo hroot
  have hJ := Skeleton.StageAux.ClosureGlue.bootB_J_tB_family W L P ε εs N1 k n hW hP hsmall hsched
    hND hH hHR hclo hroot (hGhit (S.lam (n + 2)) hlam)
  exact of_family_antecedents W L P ε εs N1 k (n + 2) hL hP hPW hε hεle hεs hsmall
    hm hHR
    hG hB hS h13 h14 hclo hroot hland hJ hctrl hgctrl hord hΓ hσ hs.1.le hLam.le hsin

end StageAnalysis
end AffineCore
