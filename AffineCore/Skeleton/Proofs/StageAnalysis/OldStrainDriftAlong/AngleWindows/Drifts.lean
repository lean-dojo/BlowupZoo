/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Propagator
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import AffineCore.Skeleton.Framework.StageAux.HoldMassLetters
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.InitGrowth
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.SteerClosureReadback
import BoussinesqBlowup.ReducedSystem.Prufer
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainDriftAlong.Context
import CAS.CEGA

/-!
# Drifts of the vorticity and of the covector lengths along the stages

We read the planted state of the curve off the protocol readout (`x_tIn_Theta`, `x_tIn_rho`) and set
the tilt and angle caps `eTiltCap` and `eThetaCap`. Along the curve each older layer leans to the
negative side with nondecreasing vorticity, which gives the drift of `Ω` along the family of stages
(`e_Omega_drift`, `e_Omega_family`). The monotonicity of `log |ζ_i|` (`e_rho_monotone_gen`) and the
rate cap `dRhoRate` give the drift of `ρ` (`e_rho_family`, `d_rho_drift`), and the planting readings
of the relative tilts give the window of `ϑ` (`c3v_vartheta_of`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore.StageAnalysis
namespace OldStrainDriftAlongStatement

open Skeleton.StageAux Protocol

namespace RecCtx

/-- At the planting time the temperature amplitude of layer `i` of the curve is the amplitude
numbered `i + 1` of the protocol readout. -/
private theorem x_tIn_Theta (Q : RecCtx) (i : Fin (Q.n + 1)) :
    (Q.x (Q.c3S.tIn (Q.n + 1))).Theta i = Q.c3S.Theta (i.val + 1) (Q.c3S.tIn (Q.n + 1)) := by
  rw [← Q.R_Theta]; exact (Q.hagree (i.val + 1) (by omega)).2.1

/-- At the planting time the amplitude `-Θ` of layer `i` of the curve is that of the protocol
readout. -/
theorem x_tIn_Pamp (Q : RecCtx) (i : Fin (Q.n + 1)) :
    Readings.Pamp (Q.x (Q.c3S.tIn (Q.n + 1))) i = Q.c3S.Pamp (i.val + 1) (Q.c3S.tIn (Q.n + 1)) := by
  unfold Readings.Pamp SkeletonReadout.Pamp; rw [Q.x_tIn_Theta]

/-- At the planting time the gradient amplitude of layer `i` of the curve is that of the protocol
readout. -/
theorem x_tIn_Aamp (Q : RecCtx) (i : Fin (Q.n + 1)) :
    Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i =
      Q.c3S.Aamp Q.P Q.N1 (i.val + 1) (Q.c3S.tIn (Q.n + 1)) := by
  unfold Readings.Aamp SkeletonReadout.Aamp
  rw [ite_eq_right (Nat.succ_ne_zero _), Q.Sn_Nlay, Q.zeta_tIn, ← Q.x_tIn_Pamp]

/-- At the planting time `log |ζ_i|` of the curve is that of the protocol readout. -/
theorem x_tIn_rho (Q : RecCtx) (i : Fin (Q.n + 1)) :
    Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i =
      Q.c3S.rho (i.val + 1) (Q.c3S.tIn (Q.n + 1)) := by
  unfold Readings.rho SkeletonReadout.rho; rw [Q.zeta_tIn]

/-- The bootstrap band of an older layer `i + 2 ≤ n` in the coordinates of the curve: its vorticity
lies in `[cW σ_{i+1}/2, 2 CW σ_{i+1}]` and its gradient ratio `A_i / σ_{i+1}²` in
`[1 - 2ε, 1 + 2ε]`. -/
theorem box_old (Q : RecCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) (i : Fin (Q.n + 1))
    (hi : i.val + 2 ≤ Q.n) :
    1 / 2 * Q.W.cW * Q.c3S.sigma (i.val + 1) ≤ (Q.x t).Omega i ∧
    (Q.x t).Omega i ≤ 2 * Q.W.CW * Q.c3S.sigma (i.val + 1) ∧
    1 - 2 * Q.eps ≤ Readings.Aamp Q.Sn.P (Q.x t) i / Q.c3S.sigma (i.val + 1) ^ 2 ∧
    Readings.Aamp Q.Sn.P (Q.x t) i / Q.c3S.sigma (i.val + 1) ^ 2 ≤ 1 + 2 * Q.eps := by
  have h : 1 / 2 * Q.W.cW * Q.c3R.sigma (i.val + 1) ≤ Q.c3R.Omega (i.val + 1) t ∧
      Q.c3R.Omega (i.val + 1) t ≤ 2 * Q.W.CW * Q.c3R.sigma (i.val + 1) ∧
      (Window.relTol (2 * Q.eps)).Mem
        (Q.c3R.Aamp Q.P Q.N1 (i.val + 1) t / Q.c3R.sigma (i.val + 1) ^ 2) :=
    (Q.hbox t ht).1 (i.val + 1) (by omega) (by omega)
  rw [Q.R_Omega, Q.R_Aamp, Q.R_sigma] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The cap on the tilt of the older layer `i`: `cϑ s_n / 4` for the polar angle of layer `n - 1`,
plus the tilt caps `2 Cϑ s_{l+1}` of the landed layers `l` above `i`. -/
@[expose] def eTiltCap (Q : RecCtx) (i : Fin (Q.n + 1)) : ℝ :=
  Q.W.cvth / 4 * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n +
    ∑ l : Fin (Q.n + 1), if i < l ∧ l.val + 1 ≤ Q.n then
      2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0

/-- The cap on the angle from layer `k` to layer `i`: the sum of the tilt caps `2 Cϑ s_{l+1}` over
the layers `k < l ≤ i`. -/
@[expose] def eThetaCap (Q : RecCtx) (k i : Fin (Q.n + 1)) : ℝ :=
  ∑ l : Fin (Q.n + 1), if k < l ∧
    l ≤ i then 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0

/-- `ε ≤ 1/4`. -/
theorem e_eps_le (Q : RecCtx) : Q.eps ≤ 1 / 4 :=
  le_trans Q.hεle (le_trans (min_le_left _ _) (min_le_left _ _))

/-- The scales `σ_i` with `i ≤ n` are positive. -/
theorem e_sigma_pos (Q : RecCtx) (i : ℕ) (hi : i ≤ Q.n) : 0 < Q.c3S.sigma i :=
  Q.hHyp.sigma_pos i (by omega)

/-- The gradient amplitude of every older layer `i + 2 ≤ n` stays positive along the curve, by its
band. -/
private theorem e_Aamp_pos (Q : RecCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c)
    (i : Fin (Q.n + 1)) (hi : i.val + 2 ≤ Q.n) : 0 < Readings.Aamp Q.Sn.P (Q.x t) i := by
  have hb := (Q.box_old ht i hi).2.2.1
  have hσ2 : 0 < Q.c3S.sigma (i.val + 1) ^ 2 := pow_pos (Q.e_sigma_pos _ (by omega)) 2
  have hε := Q.e_eps_le
  have h1 : 0 < 1 - 2 * Q.eps := by linarith
  exact lt_of_lt_of_le (mul_pos h1 hσ2) ((le_div_iff₀ hσ2).1 hb)

/-- Along the curve the angle from layer `k` to a landed layer `i ≥ k` lies in
`[0, eThetaCap k i]`, because each relative tilt in between lies in `[0, 2 Cϑ s]`. -/
theorem e_thetaIdx_window (Q : RecCtx)
    (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q)
    {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c)
    (k i : Fin (Q.n + 1)) (hki : k ≤ i) (hi : i.val + 1 ≤ Q.n) :
    0 ≤ OldStrainState.thetaIdx Q.Sn.P (Q.x t) k i ∧
      |OldStrainState.thetaIdx Q.Sn.P (Q.x t) k i| ≤ Q.eThetaCap k i := by
  unfold eThetaCap
  refine OldStrainState.abs_thetaIdx_le Q.Sn.P (Q.x t) k i hki
    (hi := fun l ↦ 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1)) (fun l hkl hli ↦ ?_)
  have hl : l.val + 1 ≤ Q.n := by have := Fin.le_def.1 hli; omega
  have hb := Q.box_vth ht l hl
  have hs : 0 ≤ 1 / 2 * Q.W.cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) := by
    have := Q.hW.cvth_pos
    have h2 : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) :=
      (hsq (l.val + 1) (by have := Fin.lt_def.1 hkl; omega) (by omega)).le
    positivity
  exact ⟨hs.trans hb.1, hb.2⟩

/-- Every older layer `i + 2 ≤ n` leans to the negative side along the curve, with tilt at most
`-cϑ s_n / 4`. Its tilt is that of layer `n - 1`, at most `cϑ s_n / 4`, minus an angle of at least
the relative tilt of layer `n - 1`, which is at least `cϑ s_n / 2`. It gives the sign used in
`e_zeta1_old_nonpos`. -/
private theorem e_tilt_old_le (Q : RecCtx)
    (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q)
    {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) (i : Fin (Q.n + 1))
    (hi : i.val + 2 ≤ Q.n) :
    BoxesGrowth.tiltChart Q.Sn.P (Q.x t) i ≤ -(Q.W.cvth / 4 * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n) := by
  have h2 : 2 ≤ Q.n := by omega
  have hcap := abs_le.1 (Q.box_cap ht h2)
  have hkp : (Q.n - 1) < Q.n + 1 := by omega
  have hkq : (Q.n - 1 - 1) < Q.n + 1 := by omega
  have hpos : 0 < (⟨Q.n - 1, hkp⟩ : Fin (Q.n + 1)).val := by simp; omega
  have hrel := OldStrainState.relTilt_eq_thetaIdx Q.Sn.P (Q.x t) ⟨Q.n - 1, hkp⟩ hpos
  have hvth := (Q.box_vth ht ⟨Q.n - 1, hkp⟩ (by simp; omega)).1
  have hn1 : (⟨Q.n - 1, hkp⟩ : Fin (Q.n + 1)).val + 1 = Q.n := by simp; omega
  rw [hn1] at hvth
  have hθ0 :=
    (Q.e_thetaIdx_window hsq ht i ⟨Q.n - 1 - 1, hkq⟩
        (Fin.le_def.2 (by simp; omega)) (by simp; omega)).1
  have hadd := OldStrainState.thetaIdx_add Q.Sn.P (Q.x t) i ⟨Q.n - 1 - 1, hkq⟩ ⟨Q.n - 1, hkp⟩
  have hdef : BoxesGrowth.tiltChart Q.Sn.P (Q.x t) i =
      BoxesGrowth.tiltChart Q.Sn.P (Q.x t) ⟨Q.n - 1, hkp⟩ -
        OldStrainState.thetaIdx Q.Sn.P (Q.x t) i ⟨Q.n - 1, hkp⟩ := by
    unfold OldStrainState.thetaIdx
    ring
  rw [hdef, ← hadd]
  have hrel' : BoxesGrowth.relTilt Q.Sn.P (Q.x t) ⟨Q.n - 1, hkp⟩ =
      OldStrainState.thetaIdx Q.Sn.P (Q.x t) ⟨Q.n - 1 - 1, hkq⟩ ⟨Q.n - 1, hkp⟩ := hrel
  rw [← hrel']
  linarith [hcap.2]

/-- The horizontal component `ζ_i(0)` of every older layer `i + 2 ≤ n` is at most `0` along the
curve, since `ζ_i(0) = |ζ_i| sin` of its tilt and that tilt is negative. -/
private theorem e_zeta1_old_nonpos (Q : RecCtx)
    (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q) {t : ℝ}
    (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) (i : Fin (Q.n + 1)) (hi : i.val + 2 ≤ Q.n) :
    Readings.zeta Q.Sn.P (Q.x t) i 0 ≤ 0 := by
  have hz := Q.c3_zeta_ne_zero ht i
  rw [RecoverG.Readings.zeta_one_eq_norm_mul_sin Q.Sn.P (Q.x t) i hz]
  have hφ := Q.e_tilt_old_le hsq ht i hi
  have hφ0 : BoxesGrowth.tiltChart Q.Sn.P (Q.x t) i ≤ 0 := by
    have := Q.hW.cvth_pos
    have := hsq Q.n (by omega) le_rfl
    have : 0 ≤ Q.W.cvth / 4 * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n := by positivity
    linarith
  have hφ1 : -Real.pi ≤ BoxesGrowth.tiltChart Q.Sn.P (Q.x t) i := by
    unfold BoxesGrowth.tiltChart
    linarith [Real.neg_pi_div_two_le_arcsin ((Readings.ehat Q.Sn.P (Q.x t) i) 0), Real.pi_pos]
  have hsin : Real.sin (BoxesGrowth.tiltChart Q.Sn.P (Q.x t) i) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le hφ0 hφ1
  exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hsin

/-- Along the curve the vorticity of every older layer `i + 2 ≤ n` is nondecreasing. Its rate
`N_i ζ_i(0) Θ_i` is a product of two nonpositive factors, `ζ_i(0) ≤ 0` by `e_zeta1_old_nonpos` and
`Θ_i ≤ 0` because the gradient amplitude is positive. -/
private theorem e_Omega_monotone (Q : RecCtx) (hN : ∀ i : Fin (Q.n + 1), 0 < Q.Sn.P.Nlay i)
    (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q) (i : Fin (Q.n + 1))
    (hi : i.val + 2 ≤ Q.n) :
    MonotoneOn (fun s ↦ (Q.x s).Omega i) (Icc (Q.c3S.tIn (Q.n + 1)) Q.c) := by
  refine ReducedSystem.monotoneOn_of_hasDerivAt_nonneg (Along.continuousOn_Omega Q.hx' i)
    (fun t ht ↦ Along.hasDerivAt_Omega Q.hx' ht i) fun t ht ↦ ?_
  have htI : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c := Ioo_subset_Icc_self ht
  have hΘ : (Q.x t).Theta i ≤ 0 :=
    CarriedDrift.c3_Theta_nonpos_of_Aamp_pos Q.Sn.P (Q.x t) i (hN i) (Q.e_Aamp_pos htI i hi)
  have hz1 := Q.e_zeta1_old_nonpos hsq htI i hi
  unfold Readings.bcoef
  exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hN i).le hz1) hΘ

/-- The tilt of every older layer `i + 2 ≤ n` stays at most `eTiltCap i` in size along the curve.
It bounds the vorticity rate in `e_Omega_drift` and the older tilts in `c3t_tilt_cap`. -/
theorem e_abs_tilt_le (Q : RecCtx)
    (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q)
    {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) (i : Fin (Q.n + 1))
    (hi : i.val + 2 ≤ Q.n) : |BoxesGrowth.tiltChart Q.Sn.P (Q.x t) i| ≤ Q.eTiltCap i := by
  have h2 : 2 ≤ Q.n := by omega
  have hkp : (Q.n - 1) < Q.n + 1 := by omega
  have hcap := Q.box_cap ht h2
  have h := CarriedDrift.c3_abs_tiltChart_le Q.Sn.P (Q.x t) i ⟨Q.n - 1, hkp⟩
      (Fin.le_def.2 (by simp; omega))
    (hi := fun l ↦ 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1)) (fun l hkl hli ↦ ?_) hcap
  · refine h.trans ?_
    unfold eTiltCap
    refine add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦ ?_)
    by_cases hl : i < l ∧ l ≤ (⟨Q.n - 1, hkp⟩ : Fin (Q.n + 1))
    · rw [ite_eq_left hl, ite_eq_left ⟨hl.1, by have := Fin.le_def.1 hl.2; simp at this; omega⟩]
    · rw [ite_eq_right hl]
      split_ifs with hl'
      · have := Q.hW.Cvth_gt
        have := hsq (l.val + 1) (by have := Fin.lt_def.1 hl'.1; omega) (by omega)
        positivity
      · exact le_rfl
  · have hl : l.val + 1 ≤ Q.n := by have := Fin.le_def.1 hli; simp at this; omega
    have hb := Q.box_vth ht l hl
    have hlo : 0 ≤ 1 / 2 * Q.W.cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) := by
      have := Q.hW.cvth_pos
      have := hsq (l.val + 1) (by have := Fin.lt_def.1 hkl; omega) (by omega)
      positivity
    exact ⟨hlo.trans hb.1, hb.2⟩

/-- The vorticity of an older layer `i + 2 ≤ n` moves from its planting value by at most
`(1 + 2ε) σ_{i+1}² eTiltCap i` per unit time along the curve, which bounds its rate
`-A_i sin φ_i`. -/
private theorem e_Omega_drift (Q : RecCtx)
    (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q) (i : Fin (Q.n + 1))
    (hi : i.val + 2 ≤ Q.n) :
    ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c,
      |(Q.x t).Omega i - (Q.x (Q.c3S.tIn (Q.n + 1))).Omega i| ≤
        (1 + 2 * Q.eps) * Q.c3S.sigma (i.val + 1) ^ 2 * Q.eTiltCap i *
          (t - Q.c3S.tIn (Q.n + 1)) := by
  refine CarriedDrift.c3_Omega_drift Q.hx' i (fun t ht ↦
      Q.c3_zeta_ne_zero (Ioo_subset_Icc_self ht) i)
    (fun t ht ↦ ?_) (fun t ht ↦ Q.e_abs_tilt_le hsq (Ioo_subset_Icc_self ht) i hi)
  have htI := Ioo_subset_Icc_self ht
  have hσ2 : 0 < Q.c3S.sigma (i.val + 1) ^ 2 := pow_pos (Q.e_sigma_pos _ (by omega)) 2
  rw [abs_of_pos (Q.e_Aamp_pos htI i hi)]
  exact (div_le_iff₀ hσ2).1 (Q.box_old htI i hi).2.2.2

/-- The vorticity clause of part (d) along the curve. If the rate cap
`(1 + 2ε) σ_{i+1}² eTiltCap i` is at most `kOmRate σ_{i+1}² s_{i+2}`, then for every older layer
`1 ≤ j ≤ n - 1` the vorticity stays above its planting value, grows since the landing of layer
`j + 1` at most at the rate `kOmRate σ_j² s_{j+1}`, and stays in the landing band
`[(1/3 - kOmegaLand εs) σ_j, (1 + vbar + kOmegaLand εs) σ_j]` widened by that growth. The landing
band and the growth before planting come from (H), the growth after planting from `e_Omega_monotone`
and `e_Omega_drift`. -/
theorem e_Omega_family (Q : RecCtx) (hN : ∀ i : Fin (Q.n + 1), 0 < Q.Sn.P.Nlay i)
    (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (hdom : ∀ i : Fin (Q.n + 1), i.val + 2 ≤ Q.n →
      (1 + 2 * Q.eps) * Q.c3S.sigma (i.val + 1) ^ 2 * Q.eTiltCap i ≤
        Q.L.kOmRate * Q.c3S.sigma (i.val + 1) ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 2)) :
    ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ j : ℕ, 1 ≤ j → j + 1 ≤ Q.n →
      Q.c3S.Omega j (Q.c3S.tIn (Q.n + 1)) ≤ Q.c3R.Omega j t ∧
      Q.c3R.Omega j t - Q.c3S.Omega j (Q.c3S.tB (j + 1)) ≤
        Q.L.kOmRate * Q.c3S.sigma j ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (j + 1) *
          (t - Q.c3S.tB (j + 1)) ∧
      (1 / 3 - Q.L.kOmegaLand * Q.epsS) * Q.c3S.sigma j ≤ Q.c3R.Omega j t ∧
      Q.c3R.Omega j t ≤
        (1 + Q.W.vbar + Q.L.kOmegaLand * Q.epsS) * Q.c3S.sigma j +
          Q.L.kOmRate * Q.c3S.sigma j ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (j + 1) *
            (t - Q.c3S.tB (j + 1)) := by
  intro t ht j hj hjn
  obtain ⟨i0, rfl⟩ : ∃ i0, j = i0 + 1 := ⟨j - 1, by omega⟩
  set i : Fin (Q.n + 1) := ⟨i0, by omega⟩ with hidef
  have hi : i.val + 2 ≤ Q.n := by simp [hidef]; omega
  have hR : ∀ s, Q.c3R.Omega (i0 + 1) s = (Q.x s).Omega i := fun s ↦ Q.R_Omega i s
  have h0 : (Q.x (Q.c3S.tIn (Q.n + 1))).Omega i = Q.c3S.Omega (i0 + 1) (Q.c3S.tIn (Q.n + 1)) :=
    Q.x_tIn_Omega i
  have hmono := Q.e_Omega_monotone hN hsq i hi ⟨le_rfl, Q.htinc⟩ ht ht.1
  have hdrift := (abs_le.1 (Q.e_Omega_drift hsq i hi t ht)).2
  have hel : 0 ≤ t - Q.c3S.tIn (Q.n + 1) := by linarith [ht.1]
  have hdrift' : (Q.x t).Omega i - (Q.x (Q.c3S.tIn (Q.n + 1))).Omega i ≤
      Q.L.kOmRate * Q.c3S.sigma (i0 + 1) ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i0 + 1 + 1) *
        (t - Q.c3S.tIn (Q.n + 1)) :=
    hdrift.trans (mul_le_mul_of_nonneg_right (hdom i hi) hel)
  have H := Q.hHyp
  have hle : Q.c3S.tB (i0 + 1 + 1) ≤ Q.c3S.tIn (Q.n + 1) :=
    CloseCarry.tB_le_tIn H (i0 + 1 + 1) (by omega) (by omega)
  obtain ⟨hlo, hhi⟩ := H.Omega_anchor (i0 + 1) (by omega) (by omega)
  have hmonoS := H.Omega_monotone (i0 + 1) (by omega) (by omega) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have hincr := H.Omega_incr (i0 + 1) (by omega) (by omega) (Q.c3S.tIn (Q.n + 1)) ⟨hle, le_rfl⟩
  change Q.c3S.Omega (i0 + 1) (Q.c3S.tIn (Q.n + 1)) - Q.c3S.Omega (i0 + 1) (Q.c3S.tB (i0 + 1 + 1)) ≤
    Q.L.kOmRate * Q.c3S.sigma (i0 + 1) ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i0 + 1 + 1) *
      (Q.c3S.tIn (Q.n + 1) - Q.c3S.tB (i0 + 1 + 1)) at hincr
  change (1 / 3 - Q.L.kOmegaLand * Q.epsS) * Q.c3S.sigma (i0 + 1) ≤
      Q.c3S.Omega (i0 + 1) (Q.c3S.tB (i0 + 1 + 1)) at hlo
  change Q.c3S.Omega (i0 + 1) (Q.c3S.tB (i0 + 1 + 1)) ≤ (1 + Q.W.vbar + Q.L.kOmegaLand * Q.epsS) *
      Q.c3S.sigma (i0 + 1) at hhi
  rw [hR t]
  simp only [h0] at hmono
  rw [h0] at hdrift'
  have hrate0 : 0 ≤ Q.L.kOmRate * Q.c3S.sigma (i0 + 1) ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k
      (i0 + 1 + 1) := by
    have h1 := hdom i hi
    have hσ2 : 0 < Q.c3S.sigma (i0 + 1) ^ 2 := pow_pos (Q.e_sigma_pos _ (by omega)) 2
    have hcap0 : 0 ≤ Q.eTiltCap i := (abs_nonneg _).trans (Q.e_abs_tilt_le hsq ht i hi)
    have : 0 ≤ (1 + 2 * Q.eps) * Q.c3S.sigma (↑i + 1) ^ 2 * Q.eTiltCap i := by
      have := Q.hε; positivity
    simp only [hidef] at h1 this
    linarith
  refine ⟨hmono, by linarith, hlo.trans (hmonoS.trans hmono), ?_⟩
  nlinarith [hmono, hdrift', hincr, hhi, hrate0]

/-- Along a solution of the stage field with ramps in `[0, 1]`, `log |ζ_i|` is nondecreasing as long
as the layers below `i` have nonnegative vorticity, `ζ_i` is nonzero, the covectors of the layers
`k ≤ i` point upward and the angles from the layers below to layer `i` lie in `[0, π/2]`. Its rate
is then a sum of nonnegative terms `η_k Ω_k cos θ_{k,i} sin θ_{k,i}`. -/
private theorem e_rho_monotone_gen {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a c : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x) (i : Fin m)
    (hramp : ∀ y, 0 ≤ eta y ∧ eta y ≤ 1)
    (hΩ : ∀ t ∈ Ioo a c, ∀ k : Fin m, k < i → 0 ≤ (x t).Omega k)
    (hζ : ∀ t ∈ Icc a c, Readings.zeta P (x t) i ≠ 0)
    (hchart : ∀ t ∈ Ioo a c, ∀ k : Fin m, k ≤ i → 0 < Readings.zeta P (x t) k 1)
    (hθ : ∀ t ∈ Ioo a c, ∀ k : Fin m, k < i →
      0 ≤ OldStrainState.thetaIdx P (x t) k i ∧ OldStrainState.thetaIdx P (x t) k i ≤ Real.pi / 2) :
    MonotoneOn (fun s ↦ Readings.rho P (x s) i) (Icc a c) := by
  refine ReducedSystem.monotoneOn_of_hasDerivAt_nonneg (Along.continuousOn_rho hx i hζ)
    (fun t ht ↦ Along.hasDerivAt_rho_ehat hx ht i (hζ t (Ioo_subset_Icc_self ht))) fun t ht ↦ ?_
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  by_cases hk : k < i
  · rw [ite_eq_left hk, OldStrainState.inner_ehat_ehat P (x t) k i (hchart t ht k hk.le)
        (hchart t ht i le_rfl),
      OldStrainState.inner_perp_ehat_ehat P (x t) k i (hchart t ht k hk.le) (hchart t ht i le_rfl)]
    obtain ⟨h0, h1⟩ := hθ t ht k hk
    have hcos : 0 ≤ Real.cos (OldStrainState.thetaIdx P (x t) k i) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h1
    have hsin : 0 ≤ Real.sin (OldStrainState.thetaIdx P (x t) k i) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    have hw : 0 ≤ Readings.ramp eta P t k := by
      unfold Readings.ramp
      exact (hramp _).1
    have : 0 ≤ Readings.ramp eta P t k * (x t).Omega k *
        (Real.cos (OldStrainState.thetaIdx P (x t) k i) *
        Real.sin (OldStrainState.thetaIdx P (x t) k i)) :=
      mul_nonneg (mul_nonneg hw (hΩ t ht k hk)) (mul_nonneg hcos hsin)
    linarith
  · rw [ite_eq_right hk]

/-- The profile `η` of the protocol takes values in `[0, 1]`. -/
theorem e_eta_mem (Q : RecCtx) : ∀ y, 0 ≤ Q.c3pd.pr.eta y ∧ Q.c3pd.pr.eta y ≤ 1 := by
  intro y
  change 0 ≤ Q.P.eta y ∧ Q.P.eta y ≤ 1
  exact RecoverGParentCore.eta_mem_unit Q.hP y

/-- The `log |ζ|` clause of part (d) along the curve. If the covectors of the landed layers point
upward, the angle caps are at most `π/2`, and the rate cap of each landed layer is at most
`kRhoRate s_{i+1} σ_i`, then for every layer `1 ≤ j ≤ n` the value `log |ζ_j|` does not fall below
its planting value and exceeds its landing value by at most `kRhoRate s_j σ_{j-1} (t - t_b(j))`.
Monotonicity comes from `e_rho_monotone_gen`, the drift after planting from the rate cap, and the
drift before planting from (H). -/
theorem e_rho_family (Q : RecCtx)
    (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (hchart : ∀ t ∈ Ioo (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ k : Fin (Q.n + 1), k.val + 1 ≤ Q.n →
      0 < Readings.zeta Q.Sn.P (Q.x t) k 1)
    (hang : ∀ k i : Fin (Q.n + 1), k < i → i.val + 1 ≤ Q.n → Q.eThetaCap k i ≤ Real.pi / 2)
    (hdom : ∀ i : Fin (Q.n + 1), i.val + 1 ≤ Q.n →
      (∑ k : Fin (Q.n + 1), if k < i then
          (1 : ℝ) * (2 * Q.W.CW * Q.c3S.sigma (k.val + 1)) * Q.eThetaCap k i else 0) ≤
        Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) * Q.c3S.sigma i.val) :
    ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ j : ℕ, 1 ≤ j → j ≤ Q.n →
      0 ≤ Q.c3R.rho j t - Q.c3S.rho j (Q.c3S.tIn (Q.n + 1)) ∧
      Q.c3R.rho j t - Q.c3S.rho j (Q.c3S.tB j) ≤
        Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k j * Q.c3S.sigma (j - 1) * (t - Q.c3S.tB j) := by
  intro t ht j hj hjn
  obtain ⟨i0, rfl⟩ : ∃ i0, j = i0 + 1 := ⟨j - 1, by omega⟩
  set i : Fin (Q.n + 1) := ⟨i0, by omega⟩ with hidef
  have hi : i.val + 1 ≤ Q.n := by simp [hidef]; omega
  have hR : ∀ s, Q.c3R.rho (i0 + 1) s = Readings.rho Q.Sn.P (Q.x s) i := fun s ↦ Q.R_rho i s
  have h0 : Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i =
      Q.c3S.rho (i0 + 1) (Q.c3S.tIn (Q.n + 1)) :=
    Q.x_tIn_rho i
  have hζ : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, Readings.zeta Q.Sn.P (Q.x s) i ≠ 0 :=
    fun s hs ↦ Q.c3_zeta_ne_zero hs i
  have hΩ : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ k : Fin (Q.n + 1), k < i →
      0 ≤ (Q.x s).Omega k ∧ |(Q.x s).Omega k| ≤ 2 * Q.W.CW * Q.c3S.sigma (k.val + 1) := by
    intro s hs k hk
    have hk2 : k.val + 2 ≤ Q.n := by have := Fin.lt_def.1 hk; simp [hidef] at this; omega
    have hb := Q.box_old hs k hk2
    have hlo : 0 ≤ 1 / 2 * Q.W.cW * Q.c3S.sigma (k.val + 1) := by
      have := Q.hW.cW_pos
      have := Q.e_sigma_pos (k.val + 1) (by omega)
      positivity
    have h0' := hlo.trans hb.1
    exact ⟨h0', by rw [abs_of_nonneg h0']; exact hb.2.1⟩
  have hmono := e_rho_monotone_gen Q.hx' i Q.e_eta_mem
    (fun s hs k hk ↦ (hΩ s (Ioo_subset_Icc_self hs) k hk).1) hζ
    (fun s hs k hk ↦ hchart s hs k (by have := Fin.le_def.1 hk; omega))
    (fun s hs k hk ↦ by
      have hw := Q.e_thetaIdx_window hsq (Ioo_subset_Icc_self hs) k i hk.le hi
      exact ⟨hw.1, le_trans (le_abs_self _) (hw.2.trans (hang k i hk hi))⟩)
    ⟨le_rfl, Q.htinc⟩ ht ht.1
  have hdrift := RecoverGParentCore.rho_drift_abs_le_along Q.hx' i hζ
    (fun s hs ↦ hchart s hs i hi)
    (fun s hs k hk ↦ hchart s hs k (by have := Fin.lt_def.1 hk; omega))
    (Wb := fun _ ↦ (1 : ℝ)) (B := fun k ↦ 2 * Q.W.CW * Q.c3S.sigma (k.val + 1))
    (Θ := fun k ↦ Q.eThetaCap k i)
    (fun s _ k _ ↦ CarriedDrift.c3_abs_ramp_le_one Q.e_eta_mem Q.Sn.P s k)
    (fun s hs k hk ↦ (hΩ s (Ioo_subset_Icc_self hs) k hk).2)
    (fun s hs k hk ↦ (Q.e_thetaIdx_window hsq (Ioo_subset_Icc_self hs) k i hk.le hi).2) ht
  have hel : 0 ≤ t - Q.c3S.tIn (Q.n + 1) := by linarith [ht.1]
  have hdrift' : Readings.rho Q.Sn.P (Q.x t) i - Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i ≤
      Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k (i0 + 1) * Q.c3S.sigma i0 *
        (t - Q.c3S.tIn (Q.n + 1)) := by
    have h := (abs_le.1 hdrift).2
    have hd := hdom i hi
    simp only [hidef] at hd
    exact h.trans (mul_le_mul_of_nonneg_right hd hel)
  rw [hR t]
  simp only [h0] at hmono
  rw [h0] at hdrift'
  refine ⟨by linarith, ?_⟩
  have H := Q.hHyp
  change Readings.rho Q.Sn.P (Q.x t) i - Q.c3S.rho (i0 + 1) (Q.c3S.tB (i0 + 1)) ≤
    Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k (i0 + 1) * Q.c3S.sigma (i0 + 1 - 1) *
      (t - Q.c3S.tB (i0 + 1))
  rw [Nat.add_sub_cancel]
  by_cases hlast : i0 + 1 = Q.n
  · have htb : Q.c3S.tB (i0 + 1) = Q.c3S.tIn (Q.n + 1) := by
      rw [(H.times (i0 + 1) (by omega) (by omega)).2.2.2, hlast]
    rw [htb]
    exact hdrift'
  · have hle : Q.c3S.tB (i0 + 1) ≤
        Q.c3S.tIn (Q.n + 1) := CloseCarry.tB_le_tIn H (i0 + 1) (by omega) (by omega)
    have hincr := H.rho_incr (i0 + 1) (by omega) (by omega) (Q.c3S.tIn (Q.n + 1)) ⟨hle, le_rfl⟩
    change Q.c3S.rho (i0 + 1) (Q.c3S.tIn (Q.n + 1)) - Q.c3S.rho (i0 + 1) (Q.c3S.tB (i0 + 1)) ≤
      Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k (i0 + 1) * Q.c3S.sigma (i0 + 1 - 1) *
        (Q.c3S.tIn (Q.n + 1) - Q.c3S.tB (i0 + 1)) at hincr
    rw [Nat.add_sub_cancel] at hincr
    linarith

/-- The rate cap of `log |ζ_i|` along the curve: the sum over the layers `k < i` of their vorticity
caps `2 CW σ_{k+1}` times the angle caps `eThetaCap k i`. -/
@[expose] def dRhoRate (Q : RecCtx) (i : Fin (Q.n + 1)) : ℝ :=
  ∑ k : Fin (Q.n + 1), if k <
    i then (1 : ℝ) * (2 * Q.W.CW * Q.c3S.sigma (k.val + 1)) * Q.eThetaCap k i else 0

/-- The rate cap `dRhoRate` is nonnegative when the planting tilts are. -/
theorem d_rhoRate_nonneg (Q : RecCtx)
    (hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n + 1 → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (i : Fin (Q.n + 1)) : 0 ≤ Q.dRhoRate i := by
  have hCW : 0 ≤ Q.W.CW := by linarith [Q.hW.CW_gt, Q.hW.vbar_gt]
  have hCv : 0 ≤ Q.W.Cvth := by linarith [Q.hW.Cvth_gt]
  unfold dRhoRate eThetaCap
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · refine mul_nonneg (mul_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hCW)
      (Q.e_sigma_pos (k.val + 1) (by have := Fin.lt_def.1 ‹k < i›; omega)).le))
        (Finset.sum_nonneg fun l _ ↦ ?_)
    split_ifs
    · exact mul_nonneg (mul_nonneg (by norm_num) hCv) (hs0 (l.val + 1) (by omega) (by omega))
    · exact le_rfl
  · exact le_rfl

/-- Along the curve `log |ζ_i|` of a landed layer `i + 1 ≤ n` moves from its planting value by at
most `dRhoRate i` per unit time, given that the covectors of the landed layers point upward. -/
theorem d_rho_drift (Q : RecCtx) (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (hchart : ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ k : Fin (Q.n + 1), k.val + 1 ≤ Q.n →
      0 < Readings.zeta Q.Sn.P (Q.x t) k 1)
    (i : Fin (Q.n + 1)) (hi : i.val + 1 ≤ Q.n) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    |Readings.rho Q.Sn.P (Q.x t) i - Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i| ≤
      Q.dRhoRate i * (t - Q.c3S.tIn (Q.n + 1)) := by
  have hcW : 0 < Q.W.cW := Q.hW.cW_pos
  have hΩ : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ k : Fin (Q.n + 1), k < i →
      |(Q.x s).Omega k| ≤ 2 * Q.W.CW * Q.c3S.sigma (k.val + 1) := by
    intro s hs k hk
    have hk2 : k.val + 2 ≤ Q.n := by have := Fin.lt_def.1 hk; omega
    obtain ⟨hlo, hhi, -, -⟩ := Q.box_old hs k hk2
    have hσ := (Q.e_sigma_pos (k.val + 1) (by omega)).le
    rw [abs_le]; exact ⟨by nlinarith, hhi⟩
  exact RecoverGParentCore.rho_drift_abs_le_along Q.hx' i (fun s hs ↦ Q.c3_zeta_ne_zero hs i)
    (fun s hs ↦ hchart s (Ioo_subset_Icc_self hs) i (by omega))
    (fun s hs k hk ↦ hchart s (Ioo_subset_Icc_self hs) k (by have := Fin.lt_def.1 hk; omega))
    (Wb := fun _ ↦ (1 : ℝ)) (B := fun k ↦ 2 * Q.W.CW * Q.c3S.sigma (k.val + 1))
    (Θ := fun k ↦ Q.eThetaCap k i)
    (fun s _ k _ ↦ CarriedDrift.c3_abs_ramp_le_one Q.e_eta_mem Q.Sn.P s k)
    (fun s hs k hk ↦ hΩ s (Ioo_subset_Icc_self hs) k hk)
    (fun s hs k hk ↦ (Q.e_thetaIdx_window hsq (Ioo_subset_Icc_self hs) k i hk.le (by omega)).2) ht

end RecCtx

open AffineCore.Protocol AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.BoxesGeneric
  AffineCore.Skeleton.StageAux.CarriedDrift

/-- The base gradient is small against every later rate scale: `A₀ ≤ εs σ_{q-1}² s_q` for
`2 ≤ q ≤ n + 1`. -/
theorem c3s_A0_le {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (q : ℕ) (h2 : 2 ≤ q) (hq : q ≤ n + 1) :
    P.A0 ≤ εs * (S.sigma (q - 1) ^ 2 * S.sTilt P N1 k q) :=
  sched_S14.A0_le_sigma_sq_s (StageAnalysis.OldStrainDriftStatement.c3s_facts hH hsched).2.2.2 h2 hq

/-- The layer frequencies `N_j` with `1 ≤ j ≤ n + 1` exceed `1`. -/
theorem c3s_one_lt_N {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ n + 1) :
    1 < N P N1 j :=
  sched_S15.one_lt_N (hsched (n + 1)
    (HoldMassLetters.clockLaw_of_hypH hH)).2.2.2.2.2.2.2.2.2.2.2.2.2.2 h1 hj

/-- `200 εs ≤ 1`, from the smallness of `εs` against `kVarthetaRate` and the domination of that
letter. -/
theorem c3k_epss_small {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hDom : L.Dominates W P) (hsmall : SmallEnough W L P ε εs) (hεs : 0 ≤ εs) :
    200 * εs ≤ 1 := by
  have h1 := hsmall.vthRate_small
  have h2 := hDom.kVarthetaRate_dom
  have hCW : 5 / 2 < W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCv := hW.Cvth_gt
  have hCS := hW.CS_gt
  have hCT : 2 < W.CT := by unfold StageWindows.CT; linarith
  have h3 : 50 ≤ L.kVarthetaRate := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ L.kVarthetaRate - 50)
      (by linarith : (0 : ℝ) ≤ W.CT - 2)) hεs,
    mul_nonneg (by linarith : (0 : ℝ) ≤ L.kVarthetaRate - 50) hεs,
      mul_nonneg (by linarith : (0 : ℝ) ≤ W.CT - 2) hεs]

/-- The rate cap of `log |ζ_i|`, the sum over `kk < i` of `2 CW σ_{kk+1}` times the tilt caps
between `kk` and `i`, is at most `5 CW Cϑ σ_i s_{i+1}`. Each angle cap is cut by `c3s_thetaCap_le`,
the earlier rate scales sum through `c3s_sum_sigma_s` and `c3s_sigma_s_step`, and `200 εs ≤ 1`
absorbs the factors `1 + εs`. -/
theorem c3k_rho_dom5 {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (hW : W.Valid) (hDom : L.Dominates W P)
    (hP : P.Admissible)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs)
    (i : Fin (n + 1)) (hi : i.val + 1 ≤ n) :
    (∑ kk : Fin (n + 1), if kk < i then
        (1 : ℝ) * (2 * W.CW * S.sigma (kk.val + 1)) *
          (∑ l : Fin (n + 1), if kk < l ∧ l ≤ i then 2 * W.Cvth * S.sTilt P N1 k (l.val + 1) else 0)
      else 0) ≤
      5 * (W.CW * W.Cvth) * (S.sigma i.val * S.sTilt P N1 k (i.val + 1)) := by
  have hε0 : 0 ≤ εs := hεs.le
  have hε9 : 200 * εs ≤ 1 := c3k_epss_small hW hDom hsmall hε0
  have hCW : 1 < W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCv : 1 < W.Cvth := hW.Cvth_gt
  have hK : 0 ≤ W.CW * W.Cvth := by positivity
  have hσi : 0 < S.sigma i.val := StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos
      hH _ (by omega)
  have hspos : 0 < S.sTilt P N1 k (i.val + 1) := by
    rcases Nat.lt_or_ge (i.val + 1) 2 with hlt | hge
    · rw [show i.val + 1 = 1 by omega, StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one];
          exact hP.sStar_pos
    · exact (c3s_sTilt hH hsched (i.val + 1) hge (by omega)).1
  set M := S.sigma i.val * S.sTilt P N1 k (i.val + 1)
  have hmain : 0 ≤ M := by positivity
  by_cases h0 : i.val = 0
  · have : (∑ kk : Fin (n + 1), if kk < i then
        (1 : ℝ) * (2 * W.CW * S.sigma (kk.val + 1)) *
          (∑ l : Fin (n + 1), if kk < l ∧ l ≤ i then 2 * W.Cvth * S.sTilt P N1 k (l.val + 1) else 0)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun kk _ ↦ ?_
      rw [ite_eq_right (fun hk ↦ absurd (Fin.lt_def.1 hk) (by omega))]
    rw [this]
    positivity
  have h1 : 1 ≤ i.val := by omega
  have hterm : ∀ kk : Fin (n + 1), kk < i →
      (1 : ℝ) * (2 * W.CW * S.sigma (kk.val + 1)) *
          (∑ l : Fin (n + 1), if kk < l ∧
            l ≤ i then 2 * W.Cvth * S.sTilt P N1 k (l.val + 1) else 0) ≤
        (4 * (W.CW * W.Cvth) * (1 + εs)) *
          (S.sigma (kk.val + 1) * S.sTilt P N1 k (kk.val + 1 + 1)) := by
    intro kk hk
    rw [one_mul]
    have hσk : 0 < S.sigma (kk.val + 1) :=
      StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos hH _ (by have := Fin.lt_def.1 hk; omega)
    have ht := c3s_thetaCap_le hH hsched hW kk i hk hi
    have h0' : 0 ≤ 2 * W.CW * S.sigma (kk.val + 1) := by positivity
    calc _ ≤ 2 * W.CW * S.sigma (kk.val + 1) *
          (2 * W.Cvth * ((1 + εs) * S.sTilt P N1 k (kk.val + 2))) :=
          mul_le_mul_of_nonneg_left ht h0'
      _ = (4 * (W.CW * W.Cvth) * (1 + εs)) *
          (S.sigma (kk.val + 1) * S.sTilt P N1 k (kk.val + 1 + 1)) := by ring
  have hsum : (∑ kk : Fin (n + 1), if kk < i then
        (1 : ℝ) * (2 * W.CW * S.sigma (kk.val + 1)) *
          (∑ l : Fin (n + 1), if kk < l ∧ l ≤ i then 2 * W.Cvth * S.sTilt P N1 k (l.val + 1) else 0)
        else 0) ≤ (4 * (W.CW * W.Cvth) * (1 + εs)) *
      ∑ kk : Fin (n + 1), (if kk.val <
            i.val then S.sigma (kk.val + 1) * S.sTilt P N1 k (kk.val + 1 + 1) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun kk _ ↦ ?_
    by_cases hk : kk < i
    · rw [ite_eq_left hk, ite_eq_left (Fin.lt_def.1 hk)]; exact hterm kk hk
    · rw [ite_eq_right hk, ite_eq_right (fun h ↦ hk (Fin.lt_def.2 h))]; simp
  rw [c3s_sum_guard_lt i.val (by omega) (fun p ↦
      S.sigma (p + 1) * S.sTilt P N1 k (p + 1 + 1))] at hsum
  have hshift : ∑ p ∈ Finset.range i.val, S.sigma (p + 1) * S.sTilt P N1 k (p + 1 + 1) =
      ∑ p ∈ Finset.Ico 1 (i.val + 1), S.sigma p * S.sTilt P N1 k (p + 1) := by
    have h' := Finset.sum_Ico_add' (fun p ↦ S.sigma p * S.sTilt P N1 k (p + 1)) 0 i.val 1
    simp only [zero_add] at h'
    rw [Finset.range_eq_Ico]; exact h'
  rw [hshift, Finset.sum_Ico_succ_top h1] at hsum
  set Sold := ∑ p ∈ Finset.Ico 1 i.val, S.sigma p * S.sTilt P N1 k (p + 1) with hSold
  have hold0 : 0 ≤ Sold := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    rw [Finset.mem_Ico] at hp
    have := StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos hH p (by omega)
    obtain ⟨hs', -⟩ := c3s_sTilt hH hsched (p + 1) (by omega) (by omega)
    positivity
  have hOld : (1 - εs) * Sold ≤ εs * M := by
    rcases Nat.lt_or_ge (i.val + 1) 3 with hlt | h3
    · have he : Finset.Ico 1 i.val = ∅ := by grind
      rw [hSold, he, Finset.sum_empty, mul_zero]
      exact mul_nonneg hε0 hmain
    · have hIcc : Finset.Ico 1 i.val = Finset.Icc 1 (i.val + 1 - 2) := by rfl
      rw [hSold, hIcc]
      have hs := c3s_sum_sigma_s hH hsched (i.val + 1) h3 (by omega)
      rw [show i.val + 1 - 1 = i.val by omega, show i.val + 1 - 2 = i.val - 1 by omega] at hs
      have hstep := c3s_sigma_s_step hH hsched i.val (by omega) (by omega)
      calc _ ≤ S.sTilt P N1 k i.val * S.sigma (i.val - 1) := hs
        _ = S.sigma (i.val - 1) * S.sTilt P N1 k i.val := mul_comm _ _
        _ ≤ εs * M := hstep
  have hT : (1 - εs) * (Sold + M) ≤ M := by nlinarith
  have hcore : 4 * (1 + εs) * (Sold + M) ≤ 5 * M := by nlinarith
  calc _ ≤ (4 * (W.CW * W.Cvth) * (1 + εs)) * (Sold + M) := hsum
    _ = (W.CW * W.Cvth) * (4 * (1 + εs) * (Sold + M)) := by ring
    _ ≤ (W.CW * W.Cvth) * (5 * M) := mul_le_mul_of_nonneg_left hcore hK
    _ = 5 * (W.CW * W.Cvth) * M := by ring

open BoussinesqBlowup AffineCore.Protocol AffineCore.Protocol.StageSetup
    AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.BoxesGrowth
  AffineCore.Skeleton.StageAux.OldStrainState AffineCore.Skeleton.StageAux.CarriedDrift

/-- The planting tilt `s_{i+1}` of the protocol readout is the tilt angle of the inputs of stage
`i`. -/
theorem c3v_S_sTilt_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (i : ℕ) :
    (Protocol.readout W P N1 k).sTilt P N1 k (i + 1) =
      tiltScaleAt (protocolData W.CS P N1 k) i := by
  rw [Skeleton.ReadoutDict.readout_sTilt_succ]; rfl

/-- In the readout of a curve the polar angle numbered `i + 1` is the tilt chart of layer `i`. -/
private theorem c3v_R_phi_succ (fr : CurveFrame) {m : ℕ} (Pl : Planting (m + 1))
    (X : ℝ → StageState (m + 1))
    (i : Fin (m + 1)) (t : ℝ) : (readoutOfCurve fr Pl X).phi (i.val + 1) t = tiltChart Pl (X t) i :=
  readoutOfCurve_phi fr Pl X _ i t

/-- Under (H) at stage `n + 1` and the schedule facts, the protocol runs stage `n` at its own
planting time. The planting times increase up to stage `n`, and stage `n` has positive rate, blend
length `1` and nonnegative steer length and horizon, so `t_in(n) < t_in(n + 1)`. -/
theorem c3v_hidx_of {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} (hW : W.Valid) {n : ℕ} (h1 : 1 ≤ n)
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1))
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) :
    Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) n) = n := by
  have hchain : ∀ i, i < n → Readout.tIn (protocolData W.CS P N1 k) i <
      Readout.tIn (protocolData W.CS P N1 k) (i + 1) := by
    intro i hi
    rw [← Bridge.readout_tIn_succ W P N1 k i, ← Bridge.readout_tIn_succ W P N1 k (i + 1)]
    obtain ⟨h1, h2, h3, h4⟩ := hH.1.times (i + 1) (by omega) (by omega)
    rw [← h4]; linarith
  have h := hsched (n + 1) (by simpa using Skeleton.StageAux.HoldMassLetters.clockLaw_of_hypH hH)
  have hΓ : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.Gam := by
    have := sched_S10.Gam_pos h.2.2.2.2.2.2.2.2.2.1 (j := n + 1) (by omega) le_rfl
    rwa [show rateAlong P N1 k (Protocol.readout W P N1 k).sigma (n + 1) =
      (Protocol.readout W P N1 k).Gam P N1 k (n + 1) from rfl,
        Skeleton.ReadoutDict.readout_Gam_succ] at this
  have hL : 0 < logGain P N1 k (n + 1) := SchedS5.L_pos h.2.2.2.2.1 (by omega) le_rfl
  have hb : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.blendLen := by
    rw [show (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.blendLen = 1 from
      Skeleton.ReadoutDict.inputs_blendLen W P N1 k n]
    exact one_pos
  have hs : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.steerLen := by
    change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) n).steerLen
    rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
    change 0 ≤ 1 + 1 / steerRate P (n + 1) (logGain P N1 k (n + 1))
    unfold steerRate
    rw [ite_eq_right (by omega)]
    positivity
  have hh : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.horizon := by
    change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) n).horizon
    rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
    change 0 ≤ (if n + 1 ≤ 1 then _ else W.CS / (Protocol.readout W P N1 k).sigma (n - 1))
    rw [ite_eq_right (by omega)]
    exact div_nonneg (by linarith [hW.CS_gt]) (hH.1.sigma_pos (n - 1) (by omega)).le
  exact (stageIndex_on_window (protocolData W.CS P N1 k) hchain
    (tIn_lt_tIn_succ (protocolData W.CS P N1 k) n hΓ hb hs hh)).2

/-- At the planting time `t_in(n + 1)`, the polar angles, the stirring angle and the covectors of
the protocol readout are those of the planted state of stage `n`. -/
private theorem c3v_x0_phi_psi (W : StageWindows) {L : StageLetters} (P : DesignParams) {ε εs : ℝ}
    (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1))
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) n) = n) :
    (∀ i : Fin (n + 1), (Protocol.readout W P N1 k).phi (i.val + 1)
      ((Protocol.readout W P N1 k).tIn (n + 1)) =
        tiltChart (Readout.stageSetup (protocolData W.CS P N1 k) n).P
          (Readout.stageSetup (protocolData W.CS P N1 k) n).x0 i) ∧
      (Protocol.readout W P N1 k).psi ((Protocol.readout W P N1 k).tIn (n + 1)) =
        (Readout.stageSetup (protocolData W.CS P N1 k) n).x0.psi ∧
      (∀ i : Fin (n + 1), (Protocol.readout W P N1 k).zeta (i.val + 1)
        ((Protocol.readout W P N1 k).tIn (n + 1)) =
        Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) n).P
          (Readout.stageSetup (protocolData W.CS P N1 k) n).x0 i) := by
  have hx0 := InitGeneric.traj_tIn_eq_x0 (protocolData W.CS P N1 k) n
  have hP := InitGeneric.stageOut_P_eq (protocolData W.CS P N1 k) n
  have htIn : (Protocol.readout W P N1 k).tIn (n + 1) = Readout.tIn (protocolData W.CS P N1 k) n :=
    Bridge.readout_tIn_succ W P N1 k n
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [htIn, Bridge.readout_phi_eq W P N1 k hidx i, hx0, hP]; rfl
  · have hle : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) n := by
      rw [Bridge.protocolData_tin, ← htIn, ← hH.1.tIn_one]
      exact InitGeneric.tIn_one_le hH.1 (n + 1) (by have := hH.1.two_le; omega) le_rfl
    rw [htIn, Bridge.readout_psi_eq W P N1 k hle hidx, hx0]
  · rw [htIn, Bridge.readout_zeta_eq W P N1 k hidx i, hx0, hP]

/-- At the planting time the relative tilt `ϑ_{i+1}` of the protocol readout is the relative tilt of
layer `i` in the planted state of stage `n`. -/
private theorem c3v_x0_vartheta (W : StageWindows) {L : StageLetters} (P : DesignParams)
    {ε εs : ℝ} (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1))
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) n) = n)
    (i : Fin (n + 1)) :
    (Protocol.readout W P N1 k).vartheta (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 1)) =
      varthetaIdx (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        (Readout.stageSetup (protocolData W.CS P N1 k) n).x0 i := by
  obtain ⟨hphi, hpsi, -⟩ := c3v_x0_phi_psi W P N1 k n hH hidx
  unfold SkeletonReadout.vartheta SkeletonReadout.tilt varthetaIdx tiltIdx
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, hphi i]
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi, dite_eq_left hi, hpsi]; rfl
  · have e : i.val = (⟨i.val - 1, by omega⟩ : Fin (n + 1)).val + 1 := by simp; omega
    rw [ite_eq_right hi, dite_eq_right hi]
    conv_lhs => rw [e, hphi]
    rfl

/-- The tilt scales of the layers strictly above `i` and up to `n - 1` sum to at most `εs`, so
`Σ_{i < l ≤ n - 1} 2 Cϑ s_{l+1} ≤ 2 Cϑ εs`, by the tail bound of the schedule. -/
private theorem c3v_tilt_sum_le (W : StageWindows) {L : StageLetters} (P : DesignParams)
    {ε εs : ℝ} (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (hW : W.Valid) (hP : P.Admissible) (hεs : 0 < εs)
    (hεs14 : εs ≤ 1 / 4) (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1))
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (i : Fin (n + 1)) (hin : i.val < n) :
    (∑ l : Fin (n + 1), if i < l ∧ l ≤ (⟨n - 1, by omega⟩ : Fin (n + 1))
      then 2 * W.Cvth * tiltScaleAt (protocolData W.CS P N1 k) l else 0) ≤ 2 * W.Cvth * εs := by
  set pd := protocolData W.CS P N1 k
  set S := Protocol.readout W P N1 k
  have hCv : 1 < W.Cvth := hW.Cvth_gt
  have hsT := c3s_sTilt hH hsched
  have hsTail := c3s_sTilt_tail hH hsched
  have hterm : ∀ l : Fin (n + 1), (if i < l ∧ l ≤ (⟨n - 1, by omega⟩ : Fin (n + 1))
      then 2 * W.Cvth * tiltScaleAt pd l else 0) ≤
      2 * W.Cvth * (if i < l ∧ l ≤
        (⟨n - 1, by omega⟩ : Fin (n + 1)) then S.sTilt P N1 k (l.val + 1) else 0) := by
    intro l
    split_ifs with hl
    · rw [c3v_S_sTilt_succ]
    · simp
  refine (Finset.sum_le_sum fun l _ ↦ hterm l).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hre : (∑ l : Fin (n + 1), if i < l ∧ l ≤ (⟨n - 1, by omega⟩ : Fin (n + 1))
      then S.sTilt P N1 k (l.val + 1) else 0) = ∑ q ∈ Finset.Ioc (i.val + 1) n,
        S.sTilt P N1 k q := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_nbij' (fun l ↦ l.val + 1) (fun q ↦ ⟨min (q - 1) n, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def] at hl
      simp only [Finset.mem_Ioc]; omega
    · intro q hq
      simp only [Finset.mem_Ioc] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
      constructor <;> simp <;> omega
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def] at hl
      ext; simp; omega
    · intro q hq
      simp only [Finset.mem_Ioc] at hq
      simp only; omega
    · intro l _; rfl
  rw [hre]
  have ht1 := hsTail (i.val + 1) n (by omega) (by omega) (by omega)
  have hs1 : S.sTilt P N1 k (i.val + 1) ≤ 1 := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hi0
    · rw [hi0, zero_add, Skeleton.ReadoutDict.readout_sTilt_succ]
      change (Readout.inputs pd 0).sAngle ≤ 1
      rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
      exact hP.sStar_lt_one.le
    · exact ((hsT (i.val + 1) (by omega) (by omega)).2).trans (by linarith)
  calc ∑ q ∈ Finset.Ioc (i.val + 1) n, S.sTilt P N1 k q ≤ εs * S.sTilt P N1 k (i.val + 1) := ht1
    _ ≤ εs * 1 := mul_le_mul_of_nonneg_left hs1 hεs.le
    _ = εs := mul_one _

/-- At a state whose relative tilts below `n` lie in `[cv/2 sc_l, 2 Cϑ sc_l]`, with the tilt sums
above every layer at most `2 Cϑ εs ≤ 1/6`, every angle `θ_{k,q}` with `k ≤ q < n` lies in
`[0, 1/6]`. -/
private theorem theta_window_of_tilts {n : ℕ} (Pl : Planting (n + 1)) (y : StageState (n + 1))
    (sc : ℕ → ℝ) {cv Cv εs : ℝ} (hcv : 0 < cv) (hCv : 1 < Cv)
    (hsc : ∀ l : ℕ, l < n + 1 → 0 < sc l)
    (hvth : ∀ l : Fin (n + 1), l.val < n →
      cv / 2 * sc l ≤ relTilt Pl y l ∧ relTilt Pl y l ≤ 2 * Cv * sc l)
    (hsum : ∀ i : Fin (n + 1), i.val < n →
      (∑ l : Fin (n + 1), if i < l ∧ l ≤ (⟨n - 1, by omega⟩ : Fin (n + 1))
        then 2 * Cv * sc l else 0) ≤ 2 * Cv * εs)
    (hCvεs : 2 * Cv * εs ≤ 1 / 6) :
    ∀ k q : Fin (n + 1), k ≤ q → q.val < n →
      0 ≤ thetaIdx Pl y k q ∧ thetaIdx Pl y k q ≤ 1 / 6 := by
  intro k q hkq hq
  obtain ⟨hlo, hhi⟩ := thetaIdx_window Pl y k q hkq
    (lo := fun _ ↦ 0) (hi := fun l ↦ 2 * Cv * sc l)
    (fun l _ hlq ↦ ⟨le_trans (by have := hsc l (by omega); nlinarith)
      (hvth l (by have := Fin.le_def.1 hlq; omega)).1,
        (hvth l (by have := Fin.le_def.1 hlq; omega)).2⟩)
  have h0 : (0 : ℝ) ≤ ∑ l : Fin (n + 1), if k < l ∧ l ≤ q then (0 : ℝ) else 0 :=
    Finset.sum_nonneg fun l _ ↦ by split_ifs <;> exact le_rfl
  have hmono : (∑ l : Fin (n + 1), if k < l ∧ l ≤ q then 2 * Cv * sc l else 0) ≤
      ∑ l : Fin (n + 1), if k < l ∧
      l ≤ (⟨n - 1, by omega⟩ : Fin (n + 1)) then 2 * Cv * sc l else 0 := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases h1 : k < l ∧ l ≤ q
    · have h2 : k < l ∧ l ≤ (⟨n - 1, by omega⟩ : Fin (n + 1)) :=
        ⟨h1.1, Fin.le_def.2 (by have := Fin.le_def.1 h1.2; simp; omega)⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]
      split_ifs
      · have := hsc l l.isLt; nlinarith
      · exact le_rfl
  exact ⟨h0.trans hlo, hhi.trans (hmono.trans ((hsum k (by omega)).trans hCvεs))⟩

/-- At a state whose relative tilts below `n` lie in `[cv/2 sc_l, 2 Cϑ sc_l]`, with the polar angle
of layer `n - 1` at most `cv/4 sc_{n-1}` and the tilt sums at most `2 Cϑ εs ≤ 1/6`, every polar
angle `φ_i` with `i + 1 < n` is below `π/2`. -/
private theorem tiltChart_lt_of_tilts {n : ℕ} (Pl : Planting (n + 1)) (y : StageState (n + 1))
    (sc : ℕ → ℝ) {cv Cv εs : ℝ} (hcv : 0 < cv) (hcv23 : cv < 2 / 3)
    (hεs : 0 < εs) (hεs14 : εs ≤ 1 / 4) (hsc : ∀ l : ℕ, l < n + 1 → 0 < sc l)
    (hsc_le : ∀ l : ℕ, 1 ≤ l → l < n + 1 → sc l ≤ εs)
    (hvth : ∀ l : Fin (n + 1), l.val < n →
      cv / 2 * sc l ≤ relTilt Pl y l ∧ relTilt Pl y l ≤ 2 * Cv * sc l)
    (hphi : 2 ≤ n → |tiltChart Pl y ⟨n - 1, by omega⟩| ≤ cv / 4 * sc (n - 1))
    (hsum : ∀ i : Fin (n + 1), i.val < n →
      (∑ l : Fin (n + 1), if i < l ∧ l ≤ (⟨n - 1, by omega⟩ : Fin (n + 1))
        then 2 * Cv * sc l else 0) ≤ 2 * Cv * εs)
    (hCvεs : 2 * Cv * εs ≤ 1 / 6) :
    ∀ i : Fin (n + 1), i.val + 1 < n → |tiltChart Pl y i| < Real.pi / 2 := by
  intro i hi'
  have hi : i.val < n := by omega
  have hip : i ≤ (⟨n - 1, by omega⟩ : Fin (n + 1)) := Fin.le_def.2 (by simp; omega)
  have h := c3_abs_tiltChart_le Pl y i ⟨n - 1, by omega⟩ hip
    (hi := fun l ↦ 2 * Cv * sc l)
    (fun l _ hlp ↦ ⟨le_trans (by have := hsc l (by omega); nlinarith) (hvth l (by
      grind)).1, (hvth l (by
      grind)).2⟩) (hphi (by omega))
  have hs := hsum i hi
  have hpar : cv / 4 * sc (n - 1) ≤ 1 / 6 * εs + 1 / 4 := by
    rcases Nat.eq_zero_or_pos (n - 1) with h0 | h0
    · omega
    · have := hsc_le (n - 1) h0 (by omega)
      nlinarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  calc |tiltChart Pl y i| ≤ cv / 4 * sc (n - 1) + _ := h
    _ ≤ (1 / 6 * εs + 1 / 4) + 2 * Cv * εs := add_le_add hpar hs
    _ < Real.pi / 2 := by nlinarith

/-- The angle steps below layer `I` needed for the antitonicity of `ϑ_I`: from the window
`θ_{k,q} ∈ [0, 1/6]` and `ϑ_I ≥ 0`, for `k + 1 < I` the angle `θ_{k,I-1}` is nonnegative, at most
`θ_{k,I}`, and `θ_{k,I} ≤ π/2`. -/
private theorem theta_steps_of_window {n : ℕ} (Pl : Planting (n + 1)) (y : StageState (n + 1))
    (sc : ℕ → ℝ) {cv Cv : ℝ} (hcv : 0 < cv) (hsc : ∀ l : ℕ, l < n + 1 → 0 < sc l)
    (hvth : ∀ l : Fin (n + 1), l.val < n →
      cv / 2 * sc l ≤ relTilt Pl y l ∧ relTilt Pl y l ≤ 2 * Cv * sc l)
    (hθ : ∀ k q : Fin (n + 1), k ≤ q → q.val < n →
      0 ≤ thetaIdx Pl y k q ∧ thetaIdx Pl y k q ≤ 1 / 6)
    (I : Fin (n + 1)) (hI0 : 0 < I.val) (hIn : I.val < n) :
    ∀ k : Fin (n + 1), k.val + 1 < I.val →
      0 ≤ thetaIdx Pl y k ⟨I.val - 1, by omega⟩ ∧
        thetaIdx Pl y k ⟨I.val - 1, by omega⟩ ≤ thetaIdx Pl y k I ∧
        thetaIdx Pl y k I ≤ Real.pi / 2 := by
  intro k hk
  set Ip : Fin (n + 1) := ⟨I.val - 1, by omega⟩ with hIp
  have h1 := hθ k Ip (Fin.le_def.2 (by simp [hIp]; omega)) (by simp [hIp]; omega)
  have h2 := hθ k I (Fin.le_def.2 (by omega)) hIn
  have hadd := thetaIdx_add Pl y k Ip I
  have hrel : thetaIdx Pl y Ip I = relTilt Pl y I := (relTilt_eq_thetaIdx Pl y I hI0).symm
  have hϑ0 : 0 ≤ relTilt Pl y I :=
    le_trans (by have := hsc I.val (by omega); nlinarith) (hvth I hIn).1
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  refine ⟨h1.1, by linarith, by linarith⟩

/-- The numerical floor of the relative tilt: with `0 ≤ B`, the rate `R ≤ kVarthetaRate B`, the
span `B (c - t_b) ≤ 2 CT εs`, `t_b ≤ t_in ≤ c` and the domination of `kVarthetaFloor`, the landing
floor `2/3 - kVarthetaLand εs` decayed at rate `kVarthetaRate B` up to `t_in` and at rate `R` up to
`c` stays above `2/3 - kVarthetaFloor εs`. -/
private theorem c3v_floor_num {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {εs B R c tin tb : ℝ} (hL : L.Valid) (hDom : L.Dominates W P) (hεs : 0 < εs)
    (ha0 : 0 ≤ 2 / 3 - L.kVarthetaLand * εs) (hB0 : 0 ≤ B) (hR : R ≤ L.kVarthetaRate * B)
    (hsp : B * (c - tb) ≤ 2 * W.CT * εs) (htB : tb ≤ tin) (htc : tin ≤ c) :
    2 / 3 - L.kVarthetaFloor * εs ≤ (2 / 3 - L.kVarthetaLand * εs) *
      Real.exp (-(L.kVarthetaRate * B * (tin - tb))) * Real.exp (-R * (c - tin)) := by
  have hkVR : 0 ≤ L.kVarthetaRate := hL.kVarthetaRate_pos.le
  have hdomF : L.kVarthetaLand + 2 * L.kVarthetaRate * W.CT ≤ L.kVarthetaFloor :=
    hDom.kVarthetaFloor_dom
  set X := L.kVarthetaRate * B * (c - tb) with hX
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (mul_nonneg hkVR hB0) (by linarith)
  have hXle : X ≤ 2 * L.kVarthetaRate * W.CT * εs := by
    rw [hX, mul_assoc]
    calc L.kVarthetaRate * (B * (c - tb)) ≤ L.kVarthetaRate * (2 * W.CT * εs) :=
          mul_le_mul_of_nonneg_left hsp hkVR
      _ = 2 * L.kVarthetaRate * W.CT * εs := by ring
  have hexp : L.kVarthetaRate * B * (tin - tb) + R * (c - tin) ≤ X := by
    rw [hX]
    have h1 : R * (c - tin) ≤ L.kVarthetaRate * B * (c - tin) :=
      mul_le_mul_of_nonneg_right hR (by linarith)
    have e : L.kVarthetaRate * B * (tin - tb) + L.kVarthetaRate * B * (c - tin) =
        L.kVarthetaRate * B * (c - tb) := by ring
    linarith [h1, e]
  have hlin : 1 - X ≤ Real.exp (-X) := by have := Real.add_one_le_exp (-X); linarith
  have hkVL0 : 0 ≤ L.kVarthetaLand * εs := mul_nonneg hL.kVarthetaLand_pos.le hεs.le
  have hd1 : (L.kVarthetaLand + 2 * L.kVarthetaRate * W.CT) * εs ≤ L.kVarthetaFloor * εs :=
    mul_le_mul_of_nonneg_right hdomF hεs.le
  have hd2 : 0 ≤ L.kVarthetaLand * εs * X := mul_nonneg hkVL0 hX0
  have e2 : (2 / 3 - L.kVarthetaLand * εs) * (1 - X) =
      2 / 3 - L.kVarthetaLand * εs - 2 / 3 * X + L.kVarthetaLand * εs * X := by ring
  have e3 : (L.kVarthetaLand + 2 * L.kVarthetaRate * W.CT) * εs =
      L.kVarthetaLand * εs + 2 * L.kVarthetaRate * W.CT * εs := by ring
  calc 2 / 3 - L.kVarthetaFloor * εs ≤
        2 / 3 - (L.kVarthetaLand + 2 * L.kVarthetaRate * W.CT) * εs := by
        linarith
    _ ≤ (2 / 3 - L.kVarthetaLand * εs) * (1 - X) := by rw [e2, e3]; linarith [hXle, hX0, hd2]
    _ ≤ (2 / 3 - L.kVarthetaLand * εs) * Real.exp (-X) := mul_le_mul_of_nonneg_left hlin ha0
    _ ≤ (2 / 3 - L.kVarthetaLand * εs) *
          Real.exp (-(L.kVarthetaRate * B * (tin - tb) + R * (c - tin))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) ha0
    _ = (2 / 3 - L.kVarthetaLand * εs) *
        Real.exp (-(L.kVarthetaRate * B * (tin - tb))) * Real.exp (-R * (c - tin)) := by
        rw [neg_add, Real.exp_add]; ring_nf

/-- The anchor of the floor of the relative tilt at planting: by (H), `ϑ_{i+1}(t_in)` is at least
the landing floor `2/3 - kVarthetaLand εs` times `s_{i+1}`, decayed at the rate
`kVarthetaRate (σ_i s_{i+1} + s_i σ_{i-1})` since `t_b(i + 1)`. -/
private theorem c3v_anchor_floor (W : StageWindows) (L : StageLetters) (P : DesignParams)
    {ε εs : ℝ} (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (x : ℝ → StageState (n + 1))
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1))
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) n) = n)
    (hx0 : x ((Protocol.readout W P N1 k).tIn (n + 1)) =
      (Readout.stageSetup (protocolData W.CS P N1 k) n).x0)
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i < n) :
    (2 / 3 - L.kVarthetaLand * εs) * tiltScaleAt (protocolData W.CS P N1 k) i *
        Real.exp (-(L.kVarthetaRate * ((Protocol.readout W P N1 k).sigma i *
          (Protocol.readout W P N1 k).sTilt P N1 k (i + 1) + (if 3 ≤ i + 1 then
            (Protocol.readout W P N1 k).sTilt P N1 k i * (Protocol.readout W P N1 k).sigma (i - 1)
            else 0)) * ((Protocol.readout W P N1 k).tIn (n + 1) -
              (Protocol.readout W P N1 k).tB (i + 1)))) ≤
      varthetaIdx (Readout.stageSetup (protocolData W.CS P N1 k) n).P
        (x ((Protocol.readout W P N1 k).tIn (n + 1))) ⟨i, by omega⟩ := by
  set pd := protocolData W.CS P N1 k
  set Sset := Readout.stageSetup pd n
  set S := Protocol.readout W P N1 k
  set tin := S.tIn (n + 1)
  set I : Fin (n + 1) := ⟨i, by omega⟩ with hI
  have eI : i + 1 = I.val + 1 := rfl
  have hanc := InitGrowth.vartheta_at_tIn hH.1 (i + 1) (by omega) (by omega)
  set B := S.sigma i * S.sTilt P N1 k (i + 1) +
      (if 3 ≤ i + 1 then S.sTilt P N1 k i * S.sigma (i - 1) else 0) with hB
  have hE0 : (HypConsts.ofLetters W L P εs).c1 * S.sigma (i + 1 - 1) * S.sTilt P N1 k (i + 1) +
      (if 3 ≤ i + 1 then
        (HypConsts.ofLetters W L P εs).c2 * S.sTilt P N1 k (i + 1 - 1) * S.sigma (i + 1 - 2)
        else 0) = L.kVarthetaRate * B := by
    rw [hB, Nat.add_sub_cancel, show i + 1 - 2 = i - 1 by omega]
    change (L.kVarthetaRate * S.sigma i * S.sTilt P N1 k (i + 1) +
      (if 3 ≤ i + 1 then L.kVarthetaRate * S.sTilt P N1 k i * S.sigma (i - 1) else 0)) = _
    split_ifs <;> ring
  have hCl : (HypConsts.ofLetters W L P εs).varthetaLandLo = 2 / 3 - L.kVarthetaLand * εs := rfl
  rw [hE0, hCl, eI, c3v_x0_vartheta W P N1 k n hH hidx I, ← hx0, c3v_S_sTilt_succ] at hanc
  exact hanc.1

/-- The tilt scales of the protocol data are positive below `n + 1` and at most `εs` from layer `1`
on, and the scales `σ` of the layers below `n` are nonnegative. -/
private theorem c3v_scales (W : StageWindows) {L : StageLetters} (P : DesignParams) {ε εs : ℝ}
    (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (hP : P.Admissible)
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1))
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) :
    (∀ l : ℕ, l < n + 1 → 0 < tiltScaleAt (protocolData W.CS P N1 k) l) ∧
      (∀ l : ℕ, 1 ≤ l → l < n + 1 → tiltScaleAt (protocolData W.CS P N1 k) l ≤ εs) ∧
      ∀ l : ℕ, l + 1 ≤ n → 0 ≤ sigAt (protocolData W.CS P N1 k) l := by
  set pd := protocolData W.CS P N1 k
  have hsT := c3s_sTilt hH hsched
  refine ⟨fun l hl ↦ ?_, fun l hl1 hl ↦ ?_, fun l hl ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos l with rfl | hl1
    · change 0 < (Readout.inputs pd 0).sAngle
      rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
      exact hP.sStar_pos
    · rw [← c3v_S_sTilt_succ W P N1 k l]; exact (hsT (l + 1) (by omega) (by omega)).1
  · rw [← c3v_S_sTilt_succ W P N1 k l]; exact (hsT (l + 1) (by omega) (by omega)).2
  · rw [← SteerClosureReadback.readout_sigma_eq W P N1 k l]
    exact (hH.1.sigma_pos (l + 1) (by omega)).le

/-- In the smallness range the old tilts give `2 Cϑ εs ≤ 1/6`. -/
private theorem c3v_Cvth_eps {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) : 2 * W.Cvth * εs ≤ 1 / 6 := by
  have h := hsmall.oldTilt_neg
  have hcv23 : W.cvth < 2 / 3 := hW.cvth_lt
  have hCv : 1 < W.Cvth := hW.Cvth_gt
  have hCphi : 0 < W.Cphi :=
    lt_trans (mul_pos hP.cLam_pos (lt_of_lt_of_le one_pos hP.one_le_H2)) hPW.Cphi_gt
  nlinarith

/-- The relative tilt clause of part (d). Along a solution `x` of the stage field that starts at the
planted state, under (H), the old-layer boxes and the rate and span hypotheses of `c3s_vth_rate` and
`c3s_vth_span`, every relative tilt `ϑ_j` with `2 ≤ j ≤ n` stays between
`(2/3 - kVarthetaFloor εs) s_j` and its planting value, and `ϑ_1` stays equal to `s*`. The lower
bound starts from the landing band of (H) and decays at most exponentially at the rate of
`c3s_vth_rate` over the span of `c3s_vth_span` (`c3_vthOld_window_gen`), and the domination of
`kVarthetaFloor` absorbs the loss. The upper bound is the antitonicity `c3_vartheta_antitone`, and
`ϑ_1` is constant along the stage. -/
theorem c3v_vartheta_of (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hP : P.Admissible)
    (hPW : P.Compatible W) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (n : ℕ) (lam : ℝ) (x : ℝ → StageState (n + 1)) (c : ℝ) (h1 : 1 ≤ n)
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) n) = n)
    (hx0 : x ((Protocol.readout W P N1 k).tIn (n + 1)) =
      (Readout.stageSetup (protocolData W.CS P N1 k) n).x0)
    (hx : ODE.SolvesOn ((Readout.stageSetup (protocolData W.CS P N1 k) n).fieldAt
      (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th lam) ((Readout.stageSetup (protocolData W.CS P N1 k) n).U
        (protocolData W.CS P N1 k).th) ((Protocol.readout W P N1 k).tIn (n + 1)) c x)
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 1))
    (hrate : ∀ i : Fin n, 0 < i.val →
      c3VthRate (2 * W.CW) (2 * W.Cvth) (protocolData W.CS P N1 k) n i ≤
        L.kVarthetaRate * ((Protocol.readout W P N1 k).sigma i.val *
            (Protocol.readout W P N1 k).sTilt P N1 k (i.val + 1) +
          (if 3 ≤ i.val + 1 then (Protocol.readout W P N1 k).sTilt P N1 k i.val *
            (Protocol.readout W P N1 k).sigma (i.val - 1) else 0)))
    (hspan : ∀ i : Fin n, 0 < i.val →
      ((Protocol.readout W P N1 k).sigma i.val * (Protocol.readout W P N1 k).sTilt P N1
        k (i.val + 1) +
          (if 3 ≤ i.val + 1 then (Protocol.readout W P N1 k).sTilt P N1 k i.val *
            (Protocol.readout W P N1 k).sigma (i.val - 1) else 0)) *
        (c - (Protocol.readout W P N1 k).tB (i.val + 1)) ≤ 2 * W.CT * εs)
    (hbox : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1)) c,
      (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 2 →
        1 / 2 * W.cW * (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
            (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).sigma j ≤
          (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
            (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).Omega j t ∧
        (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
            (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).Omega j t ≤
          2 * W.CW * (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
            (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).sigma j ∧
        (Window.relTol (2 * ε)).Mem ((readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
            (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).Aamp P N1 j t /
          (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
            (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).sigma j ^ 2)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 1 →
        1 / 2 * W.cvth * (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
            (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).sTilt P N1 k j ≤
          (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
            (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).vartheta j t ∧
        (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
            (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).vartheta j t ≤
          2 * W.Cvth * (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
            (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).sTilt P N1 k j) ∧
      (2 ≤ n → |(readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
          (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).phi (n + 1 - 1) t| ≤
        W.cvth / 4 * (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
          (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).sTilt P N1 k (n + 1 - 1))) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1)) c,
      (∀ j : ℕ, 2 ≤ j → j ≤ n →
        (2 / 3 - L.kVarthetaFloor * εs) * (Protocol.readout W P N1 k).sTilt P N1 k j ≤
            (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
              (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).vartheta j t ∧
          (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
              (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).vartheta j t ≤
            (Protocol.readout W P N1 k).vartheta j ((Protocol.readout W P N1 k).tIn (n + 1))) ∧
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
          (Readout.stageSetup (protocolData W.CS P N1 k) n).P x).vartheta 1 t = P.sStar := by
  set pd := protocolData W.CS P N1 k
  set Sset := Readout.stageSetup pd n
  set S := Protocol.readout W P N1 k
  set tin := S.tIn (n + 1)
  have hxF :
      ODE.SolvesOn (StageField.fieldWith pd.pr.eta Sset.P
        (StageField.control pd.pr Sset.P Sset.clock
      (Sset.frozenAt pd.pr pd.th lam))) (Sset.U pd.th) tin c x := hx
  have hth : pd.th.Nonneg := ReadoutAlong.thresholds_protocolData W.CS P N1 k
  have hζne : ∀ s ∈ Icc tin c, ∀ i : Fin (n + 1), Readings.zeta Sset.P (x s) i ≠ 0 := fun s hs i ↦
    Along.zeta_ne_zero_of_mem_Uopen hth.len (hxF.mem s hs) i
  have hramp : ∀ y, 0 ≤ pd.pr.eta y ∧ pd.pr.eta y ≤ 1 :=
    fun y ↦ RecoverGParentCore.eta_mem_unit hP y
  have hrampR : ∀ s (i : Fin (n + 1)), 0 ≤ Readings.ramp pd.pr.eta Sset.P s i ∧
      Readings.ramp pd.pr.eta Sset.P s i ≤ 1 := fun s i ↦ hramp _
  have hεs14 : εs ≤ 1 / 4 :=
    hsmall.epss_le_eps.trans ((hεle.trans (min_le_left _ _)).trans (min_le_left _ _))
  have hcv : 0 < W.cvth := hW.cvth_pos
  have hcv23 : W.cvth < 2 / 3 := hW.cvth_lt
  have hCv : 1 < W.Cvth := hW.Cvth_gt
  have hcW : 0 < W.cW := hW.cW_pos
  have hCvεs : 2 * W.Cvth * εs ≤ 1 / 6 := c3v_Cvth_eps hW hP hPW hεs hsmall
  have hsT := c3s_sTilt hH hsched
  obtain ⟨hscale, hscale_le, hσ⟩ := c3v_scales W P N1 k n hP hH hsched
  have hvthS : ∀ s ∈ Icc tin c, ∀ l : Fin (n + 1), l.val < n →
      W.cvth / 2 * tiltScaleAt pd l ≤ relTilt Sset.P (x s) l ∧
        relTilt Sset.P (x s) l ≤ 2 * W.Cvth * tiltScaleAt pd l := by
    intro s hs l hl
    have h := (hbox s hs).2.1 (l.val + 1) (by omega) (by omega)
    rw [AffineCore.Leaves.SteerOlderLayersUpperStatement.c3_R_sTilt_succ,
        AffineCore.Leaves.SteerOlderLayersUpperStatement.c3_R_vartheta_succ,
        RecoverBPampBoxes.varthetaIdx_eq_relTilt] at h
    exact ⟨by linarith [h.1], h.2⟩
  have homS : ∀ s ∈ Icc tin c, ∀ l : Fin (n + 1), l.val + 1 < n →
      W.cW / 2 * sigAt pd l ≤ (x s).Omega l ∧ (x s).Omega l ≤ 2 * W.CW * sigAt pd l := by
    intro s hs l hl
    have h := (hbox s hs).1 (l.val + 1) (by omega) (by omega)
    rw [AffineCore.Leaves.SteerOlderLayersUpperStatement.c3_R_sigma_succ,
        AffineCore.Leaves.SteerOlderLayersUpperStatement.c3_R_Omega_succ] at h
    exact ⟨by linarith [h.1], h.2.1⟩
  have hphiS : 2 ≤ n → ∀ s ∈ Icc tin c, |tiltChart Sset.P (x s) ⟨n - 1, by omega⟩| ≤
      W.cvth / 4 * tiltScaleAt pd (n - 1) := by
    intro hn2 s hs
    have h := (hbox s hs).2.2 hn2
    have e : n + 1 - 1 = (⟨n - 1, (by omega : n - 1 < n + 1)⟩ : Fin (n + 1)).val + 1 := by
      simp; omega
    rw [e, c3v_R_phi_succ, AffineCore.Leaves.SteerOlderLayersUpperStatement.c3_R_sTilt_succ] at h
    simpa using h
  have hsumP := c3v_tilt_sum_le W P N1 k n hW hP hεs hεs14 hH hsched
  have htilt : ∀ s ∈ Icc tin c, ∀ i : Fin (n + 1), i.val + 1 < n → |tiltChart Sset.P (x s) i| <
      Real.pi / 2 := fun s hs ↦ tiltChart_lt_of_tilts Sset.P (x s) (tiltScaleAt pd) hcv hcv23
    hεs hεs14 hscale hscale_le (hvthS s hs) (fun hn2 ↦ hphiS hn2 s hs) hsumP hCvεs
  have hchart : ∀ s ∈ Icc tin c, ∀ i : Fin (n + 1), i.val < n →
      0 < Readings.zeta Sset.P (x s) i 1 := by
    intro s hs i hi
    by_cases hi' : i.val + 1 < n
    · have h0 : 0 < Readings.zeta Sset.P (x tin) i 1 := by
        rw [hx0, ← (c3v_x0_phi_psi W P N1 k n hH hidx).2.2 i]
        exact (hW.zeta2Lo_pos.trans_le (hH.1.zeta2_floor (i.val + 1) (by omega) (by omega)))
      exact RecoverGParentCore.zeta2_persist_along hxF i (fun s hs ↦ hζne s hs i)
        (fun s hs ↦ htilt s hs i hi') h0 s hs
    · exact hth.z2.trans_lt ((hxF.mem s hs i).2.2 (by omega))
  have hθwin : ∀ s ∈ Icc tin c, ∀ k q : Fin (n + 1), k ≤ q → q.val < n →
      0 ≤ thetaIdx Sset.P (x s) k q ∧ thetaIdx Sset.P (x s) k q ≤ 1 / 6 := fun s hs ↦
    theta_window_of_tilts Sset.P (x s) (tiltScaleAt pd) hcv hCv hscale (hvthS s hs) hsumP hCvεs
  intro t ht
  have htin_le : tin ≤ t := ht.1
  have htI : tin ∈ Icc tin c := ⟨le_rfl, ht.1.trans ht.2⟩
  refine ⟨fun j hj2 hjn ↦ ?_, ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
    have hi1 : 1 ≤ i := by omega
    have hin : i < n := by omega
    set I : Fin (n + 1) := ⟨i, by omega⟩ with hI
    have eI : i + 1 = I.val + 1 := rfl
    rw [eI, AffineCore.Leaves.SteerOlderLayersUpperStatement.c3_R_vartheta_succ,
        c3v_x0_vartheta W P N1 k n hH hidx I, ← hx0, c3v_S_sTilt_succ]
    constructor
    · have hanc := c3v_anchor_floor W L P N1 k n x hH hidx hx0 i hi1 hin
      set B := S.sigma i * S.sTilt P N1 k (i + 1) +
          (if 3 ≤ i + 1 then S.sTilt P N1 k i * S.sigma (i - 1) else 0) with hB
      set c₀ := (2 / 3 - L.kVarthetaLand * εs) *
          Real.exp (-(L.kVarthetaRate * B * (tin - S.tB (i + 1)))) with hc0
      have ha0 : 0 ≤ 2 / 3 - L.kVarthetaLand * εs := by linarith [hsmall.vthLand_small]
      have hc0nn : 0 ≤ c₀ := mul_nonneg ha0 (Real.exp_pos _).le
      have hcs : (⟨i, hin⟩ : Fin n).castSucc = I := Fin.ext rfl
      have h0 : c₀ * tiltScaleAt pd i ≤ varthetaIdx Sset.P (x tin) (⟨i, hin⟩ : Fin n).castSucc ∧
          varthetaIdx Sset.P (x tin) (⟨i, hin⟩ : Fin n).castSucc ≤
            2 * W.Cvth * tiltScaleAt pd i := by
        rw [hcs]
        constructor
        · calc c₀ * tiltScaleAt pd i
              = (2 / 3 - L.kVarthetaLand * εs) * tiltScaleAt pd i *
                  Real.exp (-(L.kVarthetaRate * B * (tin - S.tB (i + 1)))) := by rw [hc0]; ring
            _ ≤ varthetaIdx Sset.P (x tin) I := hanc
        · rw [RecoverBPampBoxes.varthetaIdx_eq_relTilt]; exact (hvthS tin htI I hin).2
      set R := c3VthRate (2 * W.CW) (2 * W.Cvth) pd n ⟨i, hin⟩
      have hB0 : 0 ≤ B := by
        have h1 : 0 ≤ S.sigma i := (hH.1.sigma_pos i (by omega)).le
        have h2 : 0 ≤ S.sTilt P N1 k (i + 1) := (hsT (i + 1) (by omega) (by omega)).1.le
        have h4 : 0 ≤ S.sigma (i - 1) := (hH.1.sigma_pos (i - 1) (by omega)).le
        rw [hB]; split_ifs with h3
        · have : 0 ≤ S.sTilt P N1 k i := (hsT i (by omega) (by omega)).1.le
          positivity
        · positivity
      have hnum_lo : 2 / 3 - L.kVarthetaFloor * εs ≤ c₀ * Real.exp (-R * (c - tin)) :=
        c3v_floor_num hL hDom hεs ha0 hB0 (hrate ⟨i, hin⟩ hi1) (hspan ⟨i, hin⟩ hi1)
          (CloseCarry.tB_le_tIn hH.1 (i + 1) (by omega) (by omega)) (ht.1.trans ht.2)
      have hw := c3_vthOld_window_gen (pd := pd) (j := n) hxF (vlo := W.cvth / 2)
          (vhi := 2 * W.Cvth)
        (olo := W.cW / 2) (ohi := 2 * W.CW)
        (fun s hs l _ hln ↦ hvthS s hs l hln) (fun s hs k hk ↦ homS s hs k hk) hrampR (half_pos hcv)
        (half_pos hcW).le (fun l hl ↦ hscale l (by omega)) hσ ⟨i, hin⟩ (by simp; omega)
        (fun s hs k hk ↦ hchart s hs k (by have := Fin.le_def.1 hk; simp at this; omega))
        (ell := c - tin) le_rfl h0 hc0nn (lo' := 2 / 3 - L.kVarthetaFloor * εs)
        (hi' := 2 * W.Cvth * Real.exp (c3VthK (2 * W.CW) (2 * W.Cvth) pd n ⟨i, hin⟩ * (c - tin)))
        hnum_lo le_rfl ht
      rw [hcs] at hw
      exact hw.1
    · have hanti := c3_vartheta_antitone hxF I (by simp [hI]; omega) hramp
        (fun s hs k hk ↦ le_trans (mul_nonneg (by linarith) (hσ k (by omega)))
          (homS s (Ioo_subset_Icc_self hs) k
            (by have := Fin.lt_def.1 hk; simp [hI] at this; omega)).1)
        (fun s hs k _ ↦ hζne s hs k)
        (fun s hs k hk ↦ hchart s (Ioo_subset_Icc_self hs) k
          (by have := Fin.le_def.1 hk; simp [hI] at this; omega))
        (fun s hs k hk ↦ theta_steps_of_window Sset.P (x s) (tiltScaleAt pd) hcv hscale
          (hvthS s (Ioo_subset_Icc_self hs)) (hθwin s (Ioo_subset_Icc_self hs)) I
          (by simp [hI]; omega) hin k hk)
      exact hanti htI ht htin_le
  · have e1 : (1 : ℕ) = (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).val + 1 := rfl
    have hv := AffineCore.Leaves.SteerOlderLayersUpperStatement.c3_R_vartheta_succ
        (frameOf P pd) Sset.P x ⟨0, Nat.succ_pos n⟩ t
    rw [← e1] at hv
    rw [hv, c3_varthetaIdx_first_const hxF (fun s hs ↦ hchart s hs _ (by simp; omega)) ht, hx0,
      ← c3v_x0_vartheta W P N1 k n hH hidx ⟨0, Nat.succ_pos n⟩]
    exact InitGrowth.vartheta_one_at_tIn hH.1

/-- The lowest layer has no layer below it, so its rate cap `dRhoRate 0` is `0`. -/
theorem RecCtx.d_rhoRate_zero (Q : RecCtx) : Q.dRhoRate 0 = 0 := by cas

/-- For a layer `i` whose covector and those below it point upward, `N_i |ζ_i| |a_i|` is at most
`|A₀|` plus the sum over `k < i` of `|η_k| |A_k| |θ_{k,i}|`: the growth coefficient of a layer is
fed by the base gradient and by the older gradients, each weighted by its angle to the layer. -/
theorem e_mul_abs_acoef_le_mixed {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i : Fin m) (hN : 0 < P.Nlay i) (hchart : ∀ k : Fin m, k ≤ i → 0 < Readings.zeta P y k 1) :
    P.Nlay i * ‖Readings.zeta P y i‖ * |Readings.acoef eta P t y i| ≤
      |P.A0| + ∑ k : Fin m, if k < i then
        |Readings.ramp eta P t k| * |Readings.Aamp P y k| * |OldStrainState.thetaIdx P y k
            i| else 0 := by
  have hi := hchart i le_rfl
  have hz : Readings.zeta P y i ≠ 0 := fun h ↦ by rw [h] at hi; exact lt_irrefl _ hi
  have hn : 0 < ‖Readings.zeta P y i‖ := norm_pos_iff.2 hz
  have ha : P.Nlay i * ‖Readings.zeta P y i‖ * |Readings.acoef eta P t y i| =
      |inner ℝ (Mat2.perp (Readings.zeta P y i)) (Readings.Gbelow eta P t y (i.val + 1))| /
        ‖Readings.zeta P y i‖ := by
    unfold Readings.acoef
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < P.Nlay i * ‖Readings.zeta P y i‖ ^ 2)]
    field_simp
  rw [ha, div_le_iff₀ hn, CarriedDrift.c3_inner_perp_zeta_Gbelow]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
  · rw [abs_neg, abs_mul]
    have hb : |inner ℝ (Mat2.perp (Readings.zeta P y i)) (Readings.baseDir y)| ≤
        ‖Readings.zeta P y i‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Mat2.norm_perp_eq, CarriedDrift.c3_norm_baseDir, mul_one]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  · by_cases hk : k < i
    · rw [ite_eq_left hk, ite_eq_left hk, abs_mul, abs_mul, abs_mul]
      have hik := CarriedDrift.c3_abs_inner_perp_zeta_zeta_le P y i k hi (hchart k hk.le)
      have hAk : |y.Theta k| * |P.Nlay k| * ‖Readings.zeta P y k‖ = |Readings.Aamp P y k| := by
        unfold Readings.Aamp Readings.Pamp
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (norm_nonneg _)]
        ring
      calc |Readings.ramp eta P t k| * |y.Theta k| * |P.Nlay k| *
            |inner ℝ (Mat2.perp (Readings.zeta P y i)) (Readings.zeta P y k)|
          ≤ |Readings.ramp eta P t k| * |y.Theta k| * |P.Nlay k| *
              (‖Readings.zeta P y i‖ * ‖Readings.zeta P y k‖ * |OldStrainState.thetaIdx P y k i|) :=
            mul_le_mul_of_nonneg_left hik (by positivity)
        _ = |Readings.ramp eta P t k| * (|y.Theta k| * |P.Nlay k| * ‖Readings.zeta P y k‖) *
              |OldStrainState.thetaIdx P y k i| * ‖Readings.zeta P y i‖ := by ring
        _ = |Readings.ramp eta P t k| * |Readings.Aamp P y k| * |OldStrainState.thetaIdx P y k i| *
              ‖Readings.zeta P y i‖ := by rw [hAk]
    · rw [ite_eq_right hk, ite_eq_right hk, abs_zero, zero_mul]

end OldStrainDriftAlongStatement
end AffineCore.StageAnalysis
end
