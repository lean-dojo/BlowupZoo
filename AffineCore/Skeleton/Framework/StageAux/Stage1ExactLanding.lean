/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Stage1Angles
public import AffineCore.Skeleton.Framework.StageAux.Stage1SteerMass
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The first layer lands exactly flat

At the end `tb` of the first steer the prescribed horizontal covector vanishes
(`Zsteer_tb_eq_zero`), and with the flow map `rot psi` and `psi = s` the covector of the first layer
is exactly `e 1` (`zeta_eq_e1`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1ExactLanding

/-- After the steer, from `t1 + (1 + 1/Lam) / Gam` on, the prescribed horizontal covector is
zero. -/
private theorem Zsteer_eq_zero_after {pr : SteerProfiles} (h : Stage1SteerMass.ProfileFacts pr)
    {c : StageClock}
    (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam) (F : StageFrozen) {t : ℝ}
    (ht : F.t1 + (1 + 1 / c.Lam) / c.Gam ≤ t) :
    StageField.Zsteer pr c F t = 0 := by
  have h1 : F.t1 + 1 / c.Gam ≤ t := by
    have : 1 / c.Gam ≤ (1 + 1 / c.Lam) / c.Gam :=
      div_le_div_of_nonneg_right (by linarith [one_div_pos.mpr hΛ]) hΓ.le
    linarith
  rw [Stage1SteerMass.Zsteer_eq_dip h hΓ F h1]
  have hy : 1 ≤ c.Lam * (c.Gam * (t - F.t1) - 1) := by
    have h2 : (1 + 1 / c.Lam) / c.Gam ≤ t - F.t1 := by linarith
    have h3 : 1 + 1 / c.Lam ≤ c.Gam * (t - F.t1) := by
      rw [div_le_iff₀ hΓ] at h2
      linarith
    have h4 : 1 / c.Lam ≤ c.Gam * (t - F.t1) - 1 := by linarith
    have := mul_le_mul_of_nonneg_left h4 hΛ.le
    rwa [mul_one_div, div_self hΛ.ne'] at this
  rw [h.eta2_eq_zero (fun hm ↦ absurd hm.2 (not_lt.2 hy)), mul_zero, neg_zero]

/-- At the end of the steer the prescribed horizontal covector is zero. -/
theorem Zsteer_tb_eq_zero {pr : SteerProfiles} (h : Stage1SteerMass.ProfileFacts pr)
    {c : StageClock}
    (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam) (F : StageFrozen) {tb : ℝ}
    (htb : tb = F.t1 + (1 + 1 / c.Lam) / c.Gam) :
    StageField.Zsteer pr c F tb = 0 :=
  Zsteer_eq_zero_after h hΓ hΛ F htb.ge

/-- `unitAt 0 = e 1`. -/
theorem unitAt_zero : Mat2.unitAt 0 = e 1 := by
  obtain ⟨u0, u1⟩ := Mat2.unitAt_coord 0
  apply Mat2.ext_coord
  · rw [u0, Real.sin_zero, Mat2.e_apply]; simp
  · rw [u1, Real.cos_zero, Mat2.e_apply]; simp

/-- With direction `unitAt s`, flow map `rot psi` and `psi = s`, the first covector is `e 1`. -/
theorem zeta_eq_e1 {P : Planting 1} {x : StageState 1} {s : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = Mat2.rot x.psi) (hpsi : x.psi = s) : Readings.zeta P x 0 = e 1 := by
  rw [Stage1Angles.zeta_eq hp hM, hpsi, sub_self, unitAt_zero]

end Stage1ExactLanding
end StageAux
end Skeleton
end AffineCore
