/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.SelectedSteer

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
public import AffineCore.Skeleton.Framework.StageAux.SteerAlong
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam
import AffineCore.Skeleton.Framework.StageAux.ClosureGlue
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.SteerControlBound
import AffineCore.Skeleton.Framework.StageAux.BlendReadings
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets

/-!
# The ceiling on the stirring rate

We prove `PsidotCeilingClosed`: at every stage in standing, given the stage index and family facts,
the closure, the root, the steer masses and the landing values, `|ψ'| ≤ C_ψ` on the stage. The proof
bounds the feedback through the vorticities and angles of the older layers (`abs_feedback_le`) and
the steer correction through the profile constants `H₁'` and `H₂'` (`zdot_arith`).
-/

public section

namespace AffineCore.StageAnalysis
open Set Skeleton.StageAux
namespace PsidotCeilingClosed

/-- If each older layer contributes at most `b_i` to the feedback sum, then
`|feedback| ≤ (∑ b_i) ‖ζ_j‖ / ζ_{j,1}`. -/
private theorem abs_feedback_le (S : SkeletonReadout) {P : DesignParams}
    (hP : P.Admissible) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ} {t : ℝ}
    (hz2 : 0 < (S.zeta j t) 1)
    (hpol : S.zeta j t = ‖S.zeta j t‖ • Mat2.unitAt (S.phi j t)) {b : ℕ → ℝ}
    (hb : ∀ i ∈ Finset.Ico 1 j,
      |S.Omega i t| * (|Real.sin (S.phi i t)| * |Real.sin (S.phi j t - S.phi i t)|) ≤ b i) :
    |S.feedback P N1 k j t| ≤ (∑ i ∈ Finset.Ico 1 j, b i) * ‖S.zeta j t‖ / (S.zeta j t) 1 := by
  unfold SkeletonReadout.feedback
  rw [abs_div, abs_neg, abs_of_pos hz2, div_le_div_iff_of_pos_right hz2, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi ↦ ?_))
  have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have he : S.ehat i t = Mat2.unitAt (S.phi i t) := by
    unfold SkeletonReadout.ehat; rw [ite_eq_right (by omega)]
  have hinner : inner ℝ (Mat2.perp (S.ehat i t)) (S.zeta j t) =
      -(‖S.zeta j t‖ * Real.sin (S.phi j t - S.phi i t)) := by
    conv_lhs => rw [hpol]
    rw [inner_smul_right, he, SteerAlong.inner_perp_unitAt_unitAt]; ring
  have he0 : (S.ehat i t) 0 = Real.sin (S.phi i t) := by rw [he, (Mat2.unitAt_coord _).1]
  rw [hinner, he0]
  have hr : |S.ramp P N1 k i t| ≤ 1 := by
    unfold SkeletonReadout.ramp
    rw [ite_eq_right (by omega)]
    have h0 : 0 ≤ P.eta (S.Gam P N1 k i * (t - S.tIn i)) := by
      rcases le_or_gt (S.Gam P N1 k i * (t - S.tIn i)) 0 with h | h
      · rw [hP.eta_zero _ h]
      · rw [← hP.eta_zero 0 le_rfl]; exact hP.eta_mono h.le
    have h1 : P.eta (S.Gam P N1 k i * (t - S.tIn i)) ≤ 1 := by
      rcases le_or_gt 1 (S.Gam P N1 k i * (t - S.tIn i)) with h | h
      · rw [hP.eta_one _ h]
      · rw [← hP.eta_one 1 le_rfl]; exact hP.eta_mono h.le
    rw [abs_of_nonneg h0]; exact h1
  have hn : 0 ≤ ‖S.zeta j t‖ := norm_nonneg _
  calc |S.ramp P N1 k i t * S.Omega i t * Real.sin (S.phi i t) *
        -(‖S.zeta j t‖ * Real.sin (S.phi j t - S.phi i t))|
      = |S.ramp P N1 k i t| * (|S.Omega i t| * (|Real.sin (S.phi i t)| *
          |Real.sin (S.phi j t - S.phi i t)|)) * ‖S.zeta j t‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg hn]; ring
    _ ≤ 1 * b i * ‖S.zeta j t‖ := by
        apply mul_le_mul_of_nonneg_right _ hn
        exact mul_le_mul hr (hb i hi) (by positivity) zero_le_one
    _ = b i * ‖S.zeta j t‖ := by ring

/-- On `[t_in, t_b]` of a stage, a covector of a family readout with positive second component is
in polar form `‖ζ‖ e(φ)`. -/
private theorem polar (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (l : ℝ) {n : ℕ} {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n) (j : Fin (n + 1))
    (hz2 : 0 < ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (j.val + 1) t) 1) :
    (Protocol.familyReadout W P N1 k (n + 1) l).zeta (j.val + 1) t =
      ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta (j.val + 1) t‖ •
        Mat2.unitAt ((Protocol.familyReadout W P N1 k (n + 1) l).phi (j.val + 1) t) := by
  rw [Bridge.familyReadout_phi_eq W P N1 k l hw j]
  rw [Bridge.familyReadout_zeta_eq W P N1 k l hw j] at hz2 ⊢
  unfold Readings.ehat
  rw [Skeleton.ReadoutDict.unitAt_arcsin_unitVec hz2, Skeleton.ReadoutDict.norm_smul_unitVec]

/-- The arithmetic bound on the steer correction `Z`: under the clock and smallness conditions it is
at most `(4 H₁' (C_φ + 2 C_ϑ) + 2 c_Λ H₂') εs`. -/
private theorem zdot_arith
    {Z z1 chi1 lam Gam L s vpi sig Cphi Cvth cLam H1p H2p εs : ℝ}
    (hZ : |Z| ≤ |z1| * H1p * Gam + lam * chi1 * H2p * (L * Gam))
    (hz1 : |z1| ≤ 2 * (2 * (Cphi + Cvth) * vpi + 2 * Cvth * s)) (hchi1 : chi1 ≤ 2)
    (hchi0 : 0 ≤ chi1)
    (hGam : Gam ≤ sig * s) (hGam0 : 0 ≤ Gam) (hlam : lam ≤ cLam * L * s) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (hcLam : 0 ≤ cLam) (hH1p : 0 ≤ H1p) (hH2p : 0 ≤ H2p) (hCφv : 0 ≤ Cphi + Cvth)
    (hCv : 0 ≤ Cvth) (hvpi : 0 ≤ vpi)
    (hleg1 : sig * s ^ 2 ≤ εs) (hleg2 : L ^ 2 * Gam * s ≤ εs) (hleg3 : vpi * sig * s ≤ εs) :
    |Z| ≤ (4 * H1p * (Cphi + 2 * Cvth) + 2 * cLam * H2p) * εs := by
  have hT1 : |z1| * H1p * Gam ≤ 4 * H1p * (Cphi + 2 * Cvth) * εs := by
    have h2pos : 0 ≤ 2 * (2 * (Cphi + Cvth) * vpi + 2 * Cvth * s) := by positivity
    have h1 := mul_le_mul hz1 hGam hGam0 h2pos
    have e : 2 * (2 * (Cphi + Cvth) * vpi + 2 * Cvth * s) * (sig * s) =
        4 * (Cphi + Cvth) * (vpi * sig * s) + 4 * Cvth * (sig * s ^ 2) := by ring
    rw [e] at h1
    have a := mul_le_mul_of_nonneg_left hleg3 (by positivity : (0 : ℝ) ≤ 4 * (Cphi + Cvth))
    have b := mul_le_mul_of_nonneg_left hleg1 (by positivity : (0 : ℝ) ≤ 4 * Cvth)
    have h12 : 4 * (Cphi + Cvth) * (vpi * sig * s) + 4 * Cvth * (sig * s ^ 2) ≤
        4 * (Cphi + 2 * Cvth) * εs := by linarith only [a, b]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h12) hH1p
    nlinarith only [h3]
  have hT2 : lam * chi1 * H2p * (L * Gam) ≤ 2 * cLam * H2p * εs := by
    have h1 : lam * chi1 ≤ cLam * L * s * 2 := mul_le_mul hlam hchi1 hchi0 (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ H2p * (L * Gam))
    have e : cLam * L * s * 2 * (H2p * (L * Gam)) = 2 * cLam * H2p * (L ^ 2 * Gam * s) := by ring
    have h3 := mul_le_mul_of_nonneg_left hleg2 (by positivity : (0 : ℝ) ≤ 2 * cLam * H2p)
    have e0 : lam * chi1 * H2p * (L * Gam) = lam * chi1 * (H2p * (L * Gam)) := by ring
    rw [e0]; exact h2.trans (e.le.trans h3)
  calc |Z| ≤ _ := hZ
    _ ≤ 4 * H1p * (Cphi + 2 * Cvth) * εs + 2 * cLam * H2p * εs := add_le_add hT1 hT2
    _ = (4 * H1p * (Cphi + 2 * Cvth) + 2 * cLam * H2p) * εs := by ring

/-- `|F_- + w (F_+ - F_-) - Z / z₂| ≤ A + B + 4 C` for `w ∈ [0, 1]`, `z₂ ≥ 1/4` and the three
bounds, the last step of the ceiling. -/
private theorem final_arith {Fm Fp Z z2 w A B C : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hz2 : 1 / 4 ≤ z2) (hFm : |Fm| ≤ A) (hFp : |Fp| ≤ B) (hZ : |Z| ≤ C) :
    |Fm + w * (Fp - Fm) - Z / z2| ≤ A + B + 4 * C := by
  have hz2pos : 0 < z2 := by linarith
  have hsplit : |Fm + w * (Fp - Fm) - Z / z2| ≤ (1 - w) * |Fm| + w * |Fp| + |Z| / z2 := by
    have e : Fm + w * (Fp - Fm) - Z / z2 = (1 - w) * Fm + w * Fp - Z / z2 := by ring
    rw [e]
    calc |(1 - w) * Fm + w * Fp - Z / z2| ≤ |(1 - w) * Fm + w * Fp| + |Z / z2| := abs_sub _ _
      _ ≤ |(1 - w) * Fm| + |w * Fp| + |Z / z2| := by grind
      _ = (1 - w) * |Fm| + w * |Fp| + |Z| / z2 := by
          rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by linarith only [hw1]), abs_of_nonneg hw0,
            abs_of_pos hz2pos]
  have hZz : |Z| / z2 ≤ 4 * C := by
    rw [div_le_iff₀ hz2pos]
    have hC : 0 ≤ C := le_trans (abs_nonneg _) hZ
    have h1 := mul_le_mul_of_nonneg_left hz2 hC
    linarith only [hZ, h1]
  have hFm1 : (1 - w) * |Fm| ≤ |Fm| := by
    have := mul_le_mul_of_nonneg_right (show 1 - w ≤ 1 by linarith only [hw0]) (abs_nonneg Fm)
    linarith only [this]
  have hFp1 : w * |Fp| ≤ |Fp| := by
    have := mul_le_mul_of_nonneg_right hw1 (abs_nonneg Fp)
    linarith only [this]
  linarith only [hsplit, hZz, hFm1, hFp1, hFm, hFp]

/-- One older layer contributes at most `15 CW Cϑ² σ s²` to the feedback sum when its vorticity
lies in `[0, 2 CW σ]`, its polar angle satisfies `|φ| ≤ 3 Cϑ s` and the tilt `θ` lies in
`[0, 2 Cϑ (1 + ε) s]` with `ε ≤ 1/4`. -/
private theorem old_term_arith {Ω φ θ CW Cvth σ s ε : ℝ} (hΩ0 : 0 ≤ Ω) (hΩu : Ω ≤ 2 * CW * σ)
    (hφ : |φ| ≤ 3 * Cvth * s) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2 * Cvth * (1 + ε) * s) (hε : ε ≤ 1 / 4)
    (hCv : 0 ≤ Cvth) (hs : 0 ≤ s) :
    |Ω| * (|Real.sin φ| * |Real.sin θ|) ≤ 15 * CW * Cvth ^ 2 * (σ * s ^ 2) := by
  have hθabs : |θ| ≤ 5 / 2 * Cvth * s := by
    rw [abs_of_nonneg hθ0]
    have hCs : 0 ≤ 2 * Cvth * s := mul_nonneg (by linarith) hs
    have h5 := mul_le_mul_of_nonneg_left (show 1 + ε ≤ 5 / 4 by linarith) hCs
    linarith only [hθ, h5]
  have h1 : |Real.sin φ| ≤ 3 * Cvth * s := Real.abs_sin_le_abs.trans hφ
  have h2 : |Real.sin θ| ≤ 5 / 2 * Cvth * s := Real.abs_sin_le_abs.trans hθabs
  have h3 : |Ω| ≤ 2 * CW * σ := by rw [abs_of_nonneg hΩ0]; exact hΩu
  calc |Ω| * (|Real.sin φ| * |Real.sin θ|)
      ≤ (2 * CW * σ) * ((3 * Cvth * s) * (5 / 2 * Cvth * s)) :=
        mul_le_mul h3 (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans hφ))
          (by positivity) (hΩ0.trans hΩu)
    _ = 15 * CW * Cvth ^ 2 * (σ * s ^ 2) := by ring

/-- The layer below the newest contributes at most `8 CWall Cϑ (Cφ + Cϑ) ϖ σ s` to the feedback
sum when its vorticity lies in `[-2ε σ, 2 CWall σ]` with `ε ≤ CWall`, its polar angle satisfies
`|φ| ≤ 2 (Cφ + Cϑ) ϖ` and the relative tilt `θ` lies in `[0, 2 Cϑ s]`. -/
private theorem par_term_arith {Ω φ θ CWall Cphi Cvth σ ϖ s ε : ℝ} (hlo : -(2 * ε * σ) ≤ Ω)
    (hhi : Ω ≤ 2 * CWall * σ) (hεW : ε ≤ CWall) (hσ : 0 ≤ σ) (hφ : |φ| ≤ 2 * (Cphi + Cvth) * ϖ)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2 * Cvth * s) :
    |Ω| * (|Real.sin φ| * |Real.sin θ|) ≤ 8 * CWall * Cvth * (Cphi + Cvth) * (ϖ * σ * s) := by
  have hΩabs : |Ω| ≤ 2 * CWall * σ := by
    have := mul_le_mul_of_nonneg_right hεW hσ
    rw [abs_le]; constructor <;> linarith
  have h1 : |Real.sin φ| ≤ 2 * (Cphi + Cvth) * ϖ := Real.abs_sin_le_abs.trans hφ
  have h2 : |Real.sin θ| ≤ 2 * Cvth * s := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_of_nonneg hθ0]; exact hθ
  calc |Ω| * (|Real.sin φ| * |Real.sin θ|)
      ≤ (2 * CWall * σ) * ((2 * (Cphi + Cvth) * ϖ) * (2 * Cvth * s)) :=
        mul_le_mul hΩabs (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans hφ))
          (by positivity) ((abs_nonneg _).trans hΩabs)
    _ = 8 * CWall * Cvth * (Cphi + Cvth) * (ϖ * σ * s) := by ring

/-- A covector in polar form `‖v‖ e(a)` has second component `‖v‖ cos a`. -/
private theorem coord_one_of_polar {v : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    (h : v = ‖v‖ • Mat2.unitAt a) : v 1 = ‖v‖ * Real.cos a := by
  have : v 1 = (‖v‖ • Mat2.unitAt a) 1 := by rw [← h]
  rw [this, PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord a).2]

/-- If each older layer contributes at most `b_i` to the feedback sum, the `b_i` sum to at most
`K` and `cos φ_j ≥ 1/2`, then `|feedback_j| ≤ 2 K`. -/
private theorem abs_feedback_le_two_mul (S : SkeletonReadout) {P : DesignParams}
    (hP : P.Admissible) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ} {t : ℝ}
    (hz2 : 0 < (S.zeta j t) 1)
    (hpol : S.zeta j t = ‖S.zeta j t‖ • Mat2.unitAt (S.phi j t)) {b : ℕ → ℝ}
    (hb : ∀ i ∈ Finset.Ico 1 j,
      |S.Omega i t| * (|Real.sin (S.phi i t)| * |Real.sin (S.phi j t - S.phi i t)|) ≤ b i)
    {K : ℝ} (hK : ∑ i ∈ Finset.Ico 1 j, b i ≤ K) (hcos : 1 / 2 ≤ Real.cos (S.phi j t)) :
    |S.feedback P N1 k j t| ≤ 2 * K := by
  refine (abs_feedback_le S hP N1 k hz2 hpol hb).trans ?_
  rw [div_le_iff₀ hz2, coord_one_of_polar hpol]
  have hS0 : 0 ≤ ∑ i ∈ Finset.Ico 1 j, b i :=
    Finset.sum_nonneg (fun i hi ↦ le_trans (by positivity) (hb i hi))
  have hn := norm_nonneg (S.zeta j t)
  have h1 := mul_le_mul_of_nonneg_right hK hn
  have hK0 : 0 ≤ K * ‖S.zeta j t‖ := mul_nonneg (hS0.trans hK) hn
  have h2 := mul_le_mul_of_nonneg_left hcos hK0
  linarith only [h1, h2]

/-- At a time `t` of stage `n + 2` where the bootstrap boxes and Lemma 4.13 (a) hold for `R`, the
feedback of the newest layer is at most `2 (15 CW Cϑ² + 8 CWall Cϑ (Cφ + Cϑ)) εs`, that of the
layer below at most `2 · 15 CW Cϑ² εs`, and the newest covector has second component at least
`1/4`. -/
private theorem feedback_bounds (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (R : SkeletonReadout) (t t' : ℝ) (hW : W.Valid)
    (hP : P.Admissible) (hPW : P.Compatible W) (hε14 : ε ≤ 1 / 4)
    (hsmall : SmallEnough W L P ε εs) (hCphi : 0 ≤ W.Cphi) (hboot : BootB W P ε N1 k R (n + 2) t')
    (hA : OldStrainAngles W L P ε εs N1 k R (n + 2) t') (hJ : BootBJ W R (n + 2) t')
    (hHR : hypH W L P ε εs N1 k R (n + 2)) (ht : t ∈ Icc (R.tIn (n + 2)) t')
    (hz2m : 0 < (R.zeta (n + 2) t) 1) (hz2p : 0 < (R.zeta (n + 1) t) 1)
    (hpolm : R.zeta (n + 2) t = ‖R.zeta (n + 2) t‖ • Mat2.unitAt (R.phi (n + 2) t))
    (hpolp : R.zeta (n + 1) t = ‖R.zeta (n + 1) t‖ • Mat2.unitAt (R.phi (n + 1) t))
    (hσpos : ∀ j : ℕ, j < n + 2 → 0 < R.sigma j)
    (hsT : ∀ i : ℕ, 1 ≤ i → i ≤ n → 0 ≤ R.sTilt P N1 k (i + 1))
    (hs : 0 < R.sTilt P N1 k (n + 2)) (hsε : R.sTilt P N1 k (n + 2) ≤ εs)
    (hϖε : R.varpi P N1 k (n + 2) ≤ εs)
    (hsum : ∑ i ∈ Finset.Ico 1 (n + 1), R.sigma i * R.sTilt P N1 k (i + 1) ^ 2 ≤ εs)
    (hparSmall : R.varpi P N1 k (n + 2) * R.sigma (n + 1) * R.sTilt P N1 k (n + 2) ≤ εs) :
    |R.feedback P N1 k (n + 2) t| ≤
        2 * ((15 * W.CW * W.Cvth ^ 2 + 8 * W.CWall * W.Cvth * (W.Cphi + W.Cvth)) * εs) ∧
      |R.feedback P N1 k (n + 1) t| ≤ 2 * (15 * W.CW * W.Cvth ^ 2 * εs) ∧
      1 / 4 ≤ (R.zeta (n + 2) t) 1 := by
  obtain ⟨hφprev, hφtop, hϑ0, hϑhi, hΩlo, hΩhi, -, hζlo, -⟩ := hboot.1 t ht
  have hB2 := hboot.2 t ht
  have h13t := hA (by omega) hJ hHR hboot t ht
  have e21 : n + 2 - 1 = n + 1 := by omega
  rw [e21] at hφprev hΩlo hΩhi
  set s := R.sTilt P N1 k (n + 2)
  set ϖ := R.varpi P N1 k (n + 2)
  have hCv : 0 ≤ W.Cvth := by linarith [hW.Cvth_gt]
  have hCφv : 0 ≤ W.Cphi + W.Cvth := by linarith [hCphi, hW.Cvth_gt]
  have hCW0 : 0 ≤ W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCWall : 0 ≤ W.CWall := by linarith [hPW.CWall_gt, hP.cLam_pos]
  have hold : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ j : ℕ, (j = n + 1 ∨ j = n + 2) →
      |R.Omega i t| * (|Real.sin (R.phi i t)| * |Real.sin (R.phi j t - R.phi i t)|) ≤
        15 * W.CW * W.Cvth ^ 2 * (R.sigma i * R.sTilt P N1 k (i + 1) ^ 2) := by
    intro i hi1 hin j hj
    obtain ⟨hΩl, hΩu, -⟩ := hB2.1 i hi1 (by omega)
    have hΩ0 : 0 ≤ R.Omega i t := le_trans (by
      have := hW.cW_pos; exact mul_nonneg (by positivity) (hσpos i (by omega)).le) hΩl
    obtain ⟨-, hneg, -, hφhi⟩ := h13t.2.2.2.1 i hi1 (by omega)
    obtain ⟨hθlo, hθhi⟩ := h13t.2.1 i j hi1 (by omega) (by omega) (by omega)
    have hθeq : R.thetaPair i j t = R.phi j t - R.phi i t := by
      change R.tilt j t - R.tilt i t = _
      unfold SkeletonReadout.tilt; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hs1 := hsT i hi1 hin
    have hθ0 : 0 ≤ R.thetaPair i j t :=
      le_trans (mul_nonneg (mul_nonneg (by norm_num) hW.cvth_pos.le) hs1) hθlo
    rw [← hθeq]
    exact old_term_arith hΩ0 hΩu (by rw [abs_of_neg hneg]; exact hφhi) hθ0 hθhi hε14 hCv hs1
  have hpar : |R.Omega (n + 1) t| * (|Real.sin (R.phi (n + 1) t)| *
      |Real.sin (R.phi (n + 2) t - R.phi (n + 1) t)|) ≤
        8 * W.CWall * W.Cvth * (W.Cphi + W.Cvth) * (ϖ * R.sigma (n + 1) * s) :=
    par_term_arith (θ := R.phi (n + 2) t - R.phi (n + 1) t) hΩlo hΩhi
      (by linarith [hPW.CWall_gt, hP.cLam_pos, hε14]) (hσpos (n + 1) (by omega)).le hφprev
      hϑ0 hϑhi
  have hKold : 0 ≤ 15 * W.CW * W.Cvth ^ 2 := by positivity
  have hKpar : 0 ≤ 8 * W.CWall * W.Cvth * (W.Cphi + W.Cvth) := by positivity
  have hbm : ∀ i ∈ Finset.Ico 1 (n + 2),
      |R.Omega i t| * (|Real.sin (R.phi i t)| * |Real.sin (R.phi (n + 2) t - R.phi i t)|) ≤
        (fun i ↦ if i = n + 1 then 8 * W.CWall * W.Cvth * (W.Cphi + W.Cvth) *
          (ϖ * R.sigma (n + 1) * s) else
          15 * W.CW * W.Cvth ^ 2 * (R.sigma i * R.sTilt P N1 k (i + 1) ^ 2)) i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    by_cases hin : i = n + 1
    · subst hin
      change _ ≤ (if n + 1 = n + 1 then _ else _)
      rw [ite_eq_left rfl]; exact hpar
    · change _ ≤ (if i = n + 1 then _ else _)
      rw [ite_eq_right hin]; exact hold i hi1 (by omega) (n + 2) (Or.inr rfl)
  have hSumBm : (∑ i ∈ Finset.Ico 1 (n + 2), (fun i ↦ if i = n + 1 then
      8 * W.CWall * W.Cvth * (W.Cphi + W.Cvth) * (ϖ * R.sigma (n + 1) * s) else
      15 * W.CW * W.Cvth ^ 2 * (R.sigma i * R.sTilt P N1 k (i + 1) ^ 2)) i) ≤
      (15 * W.CW * W.Cvth ^ 2 + 8 * W.CWall * W.Cvth * (W.Cphi + W.Cvth)) * εs := by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), ite_eq_left rfl]
    have hcongr : ∑ i ∈ Finset.Ico 1 (n + 1), (fun i ↦ if i = n + 1 then
        8 * W.CWall * W.Cvth * (W.Cphi + W.Cvth) * (ϖ * R.sigma (n + 1) * s) else
        15 * W.CW * W.Cvth ^ 2 * (R.sigma i * R.sTilt P N1 k (i + 1) ^ 2)) i =
        ∑ i ∈ Finset.Ico 1 (n + 1), 15 * W.CW * W.Cvth ^ 2 *
          (R.sigma i * R.sTilt P N1 k (i + 1) ^ 2) :=
      Finset.sum_congr rfl (fun i hi ↦ by
        have : i ≠ n + 1 := by have := (Finset.mem_Ico.1 hi).2; omega
        simp only [ite_eq_right this])
    rw [hcongr, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hsum hKold
    have h2 := mul_le_mul_of_nonneg_left hparSmall hKpar
    linarith only [h1, h2]
  have hbp : ∀ i ∈ Finset.Ico 1 (n + 1),
      |R.Omega i t| * (|Real.sin (R.phi i t)| * |Real.sin (R.phi (n + 1) t - R.phi i t)|) ≤
        (fun i ↦ 15 * W.CW * W.Cvth ^ 2 * (R.sigma i * R.sTilt P N1 k (i + 1) ^ 2)) i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    exact hold i hi1 (by omega) (n + 1) (Or.inl rfl)
  have hSumBp : (∑ i ∈ Finset.Ico 1 (n + 1), (fun i ↦ 15 * W.CW * W.Cvth ^ 2 *
      (R.sigma i * R.sTilt P N1 k (i + 1) ^ 2)) i) ≤ 15 * W.CW * W.Cvth ^ 2 * εs := by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum hKold
  have hsmallTilt : 2 * (W.Cphi + W.Cvth) * ϖ + 2 * W.Cvth * s ≤ 1 / 3 := by
    have h1 := hsmall.oldTilt_neg; have h2 := hW.cvth_lt
    have h3 : 2 * (W.Cphi + W.Cvth) * ϖ ≤ 2 * (W.Cphi + W.Cvth) * εs :=
      mul_le_mul_of_nonneg_left hϖε (by linarith)
    have h4 : 2 * W.Cvth * s ≤ 2 * W.Cvth * εs := mul_le_mul_of_nonneg_left hsε (by linarith)
    have h5 : 0 ≤ W.Cphi * εs := mul_nonneg hCphi (hs.le.trans hsε)
    linarith only [h1, h2, h3, h4, h5]
  have hcosm : 1 / 2 ≤ Real.cos (R.phi (n + 2) t) := by
    have hb : |R.phi (n + 2) t| ≤ 1 / 3 := hφtop.trans hsmallTilt
    have h := Real.one_sub_sq_div_two_le_cos (x := R.phi (n + 2) t)
    have h2 : R.phi (n + 2) t ^ 2 ≤ (1 / 3) ^ 2 := by cega
    linarith only [h, h2]
  have hcosp : 1 / 2 ≤ Real.cos (R.phi (n + 1) t) := by
    have hb : |R.phi (n + 1) t| ≤ 1 / 3 := by
      have h1 : 0 ≤ 2 * W.Cvth * s := mul_nonneg (by linarith) hs.le
      linarith only [hφprev, h1, hsmallTilt]
    have h := Real.one_sub_sq_div_two_le_cos (x := R.phi (n + 1) t)
    have h2 : R.phi (n + 1) t ^ 2 ≤ (1 / 3) ^ 2 := by cega
    linarith only [h, h2]
  refine ⟨abs_feedback_le_two_mul R hP N1 k hz2m hpolm hbm hSumBm hcosm,
    abs_feedback_le_two_mul R hP N1 k hz2p hpolp hbp hSumBp hcosp, ?_⟩
  rw [coord_one_of_polar hpolm]
  have := mul_le_mul hζlo hcosm (by norm_num) (norm_nonneg _)
  linarith only [this]

/-- The steer correction `Ż` of stage `n + 2` for a kick `lam ∈ [0, λmax]` whose family member
satisfies the bootstrap box up to `t_b` with positive second component of the newest covector is
at most `(4 H₁' (C_φ + 2 C_ϑ) + 2 c_Λ H₂') εs` at every time. -/
private theorem abs_Zdot_le (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (lam t : ℝ) (hW : W.Valid) (hP : P.Admissible)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 2))
    (hnd : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)))
    (hboot : BootB W P ε N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2)
      ((Protocol.readout W P N1 k).tB (n + 2)))
    (hz2 : ∀ τ ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 2))
      ((Protocol.readout W P N1 k).tB (n + 2)),
      0 < ((Protocol.familyReadout W P N1 k (n + 2) lam).zeta (n + 2) τ) 1)
    (hCφv : 0 ≤ W.Cphi + W.Cvth) (hCv : 0 ≤ W.Cvth) :
    |StageField.Zdot (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam) t| ≤
      (4 * P.H1p * (W.Cphi + 2 * W.Cvth) + 2 * P.cLam * P.H2p) * εs := by
  set S : SkeletonReadout := Protocol.readout W P N1 k
  set R : SkeletonReadout := Protocol.familyReadout W P N1 k (n + 2) lam
  set pd := Protocol.protocolData W.CS P N1 k
  set Sset := Protocol.Readout.stageSetup pd (n + 1)
  obtain ⟨hσ1, hΓS, ⟨hspos, -⟩, -, hΛS, hordK⟩ :=
    ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hH
  obtain ⟨H, -, h1b', -, -⟩ :=
    ClosureGlue.stage_setup_kit W L P ε εs N1 k n hW hP hsmall hsched hH
  have hclk : SchedClockLaw W P N1 S.sigma (n + 2 - 1) :=
    ⟨hH.1.sigma_zero, fun j hj hjm ↦
      ⟨hH.1.sigma_pos j (by omega), (hH.1.clock_all j hj (by omega)).1,
        (hH.1.clock_all j hj (by omega)).2⟩⟩
  have hleg := ScheduleFacts.steer_leg_small hsched hclk hεs hsmall.epss_le_half
    (j := n + 2) (by omega) le_rfl
  obtain ⟨-, -, hS3, -, hS5, -⟩ := hsched (n + 2) hclk
  have hS3m := hS3.1 (n + 2) (by omega) le_rfl
  have hLpos : 0 < logGain P N1 k (n + 2) := (hS5.1 (n + 2) (by omega) le_rfl).1
  have hϖ0 : 0 ≤ S.varpi P N1 k (n + 2) := by
    have e : S.varpi P N1 k (n + 2) = logGain P N1 k (n + 2) * S.sTilt P N1 k (n + 2) :=
      hS3m.2.2.1
    rw [e]; exact mul_nonneg hLpos.le hspos.le
  set s := S.sTilt P N1 k (n + 2)
  set ϖ := S.varpi P N1 k (n + 2)
  have e21 : n + 2 - 1 = n + 1 := by omega
  have hpr : Regularity.ProfileFacts pd.pr := ReadoutAlong.profileFacts_protocolData hP N1 k
  have hlam' : lam ∈ Icc 0 Sset.inp.lamMax := by
    have e := Skeleton.ReadoutDict.readout_lamMax_succ W P N1 k (n + 1)
    exact e ▸ hlam
  have hΓeq : Sset.clock.Gam = S.Gam P N1 k (n + 2) :=
    (Skeleton.ReadoutDict.readout_Gam_succ W P N1 k (n + 1)).symm
  have hΛeq : Sset.clock.Lam = SkeletonReadout.Lam P N1 k (n + 2) :=
    (Skeleton.ReadoutDict.readout_Lam_succ W P N1 k (n + 1)).symm
  have ht1eq : (Sset.frozenAt pd.pr pd.th lam).t1 = S.tOne (n + 2) :=
    (Skeleton.ReadoutDict.readout_tOne_succ_eq W P N1 k (n + 1)).symm
  have hH1p : 0 ≤ P.H1p := (abs_nonneg _).trans (hP.eta_deriv_bound 0)
  have hH2p : 0 ≤ P.H2p := (abs_nonneg _).trans (hP.eta2_deriv_bound 0)
  have hKZ : 0 ≤ (4 * P.H1p * (W.Cphi + 2 * W.Cvth) + 2 * P.cLam * P.H2p) * εs :=
    mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hH1p)
      (by linarith)) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hP.cLam_pos.le) hH2p))
      hεs.le
  rcases le_or_gt t (S.tOne (n + 2)) with ht1 | _
  · rw [Regularity.Zdot_eq_zero hpr (by rw [hΓeq]; exact hΓS.le) (by rw [hΛeq]; exact hΛS.le)
      (by rw [ht1eq]; exact ht1), abs_zero]
    exact hKZ
  have htOneW : S.tOne (n + 2) ∈ Icc (S.tIn (n + 2)) (S.tB (n + 2)) :=
    ⟨hordK.1.trans hordK.2.1, by linarith [hordK.2.2.1, hordK.2.2.2]⟩
  have hw1 : Protocol.Readout.tIn pd (n + 1) ≤ S.tOne (n + 2) ∧
      S.tOne (n + 2) ≤ Protocol.Readout.tB pd (n + 1) := by
    rw [← Bridge.readout_tIn_succ W P N1 k (n + 1), ← Bridge.readout_tB_succ W P N1 k (n + 1)]
    exact ⟨htOneW.1, htOneW.2⟩
  have hpre : Sset.family pd.pr pd.th lam (Sset.t1 pd.pr pd.th) =
      Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th) := by
    have ht1' : Sset.tin ≤ Sset.t1 pd.pr pd.th := by
      have := hw1.1; rw [Skeleton.ReadoutDict.readout_tOne_succ_eq W P N1 k (n + 1)] at this
      exact (Bridge.stage_times_eq pd (n + 1)).1 ▸ this
    exact RunGlue.family_eqOn_preSteer H hnd h1b' hlam' ⟨ht1', le_rfl⟩
  have hζ1 : R.zeta (n + 2) (S.tOne (n + 2)) =
      Readings.zeta Sset.P (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th))
        (Fin.last (n + 1)) := by
    have h := Bridge.familyReadout_zeta_eq W P N1 k lam hw1 (Fin.last (n + 1))
    rw [Fin.val_last] at h
    rw [h, ← hpre, ← Skeleton.ReadoutDict.readout_tOne_succ_eq W P N1 k (n + 1)]
    rfl
  obtain ⟨-, hφtop1, -, -, -, -, -, _, hζhi1⟩ := hboot.1 (S.tOne (n + 2)) htOneW
  have hpol1 := polar W P N1 k lam hw1 (Fin.last (n + 1))
    (by rw [Fin.val_last]; exact hz2 _ htOneW)
  rw [Fin.val_last] at hpol1
  have hz1abs : |(Sset.frozenAt pd.pr pd.th lam).z1| ≤
      2 * (2 * (W.Cphi + W.Cvth) * ϖ + 2 * W.Cvth * s) := by
    change |(Readings.zeta Sset.P (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th))
      (Fin.last (n + 1))) 0| ≤ _
    rw [← hζ1]
    have : (R.zeta (n + 2) (S.tOne (n + 2))) 0 =
        ‖R.zeta (n + 2) (S.tOne (n + 2))‖ * Real.sin (R.phi (n + 2) (S.tOne (n + 2))) := by
      have h0 : (R.zeta (n + 2) (S.tOne (n + 2))) 0 =
          (‖R.zeta (n + 2) (S.tOne (n + 2))‖ •
            Mat2.unitAt (R.phi (n + 2) (S.tOne (n + 2)))) 0 := by rw [← hpol1]
      rw [h0, PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord _).1]
    rw [this, abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul hζhi1 ((Real.abs_sin_le_abs).trans hφtop1) (abs_nonneg _) zero_le_two
  have hχ1le : (Sset.frozenAt pd.pr pd.th lam).chi1 ≤ 2 := by
    change ‖Readings.zeta Sset.P (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th))
      (Fin.last (n + 1))‖ ≤ 2
    rw [← hζ1]; exact hζhi1
  have hχ10 : 0 ≤ (Sset.frozenAt pd.pr pd.th lam).chi1 := norm_nonneg _
  have hlam0 : 0 ≤ (Sset.frozenAt pd.pr pd.th lam).lam := hlam.1
  have hZle := SteerControlBound.abs_Zdot_le hpr hP.eta_deriv_bound hP.eta2_deriv_bound
    Sset.clock (Sset.frozenAt pd.pr pd.th lam) (by rw [hΓeq]; exact hΓS.le)
    (by rw [hΛeq]; exact hΛS.le) hlam0 hχ10 t
  rw [hΓeq, hΛeq] at hZle
  have hΓle : S.Gam P N1 k (n + 2) ≤ S.sigma (n + 1) * s := by
    change S.sigma (n + 2 - 1) * Real.sin (S.sTilt P N1 k (n + 2)) ≤ _
    rw [e21]
    exact mul_le_mul_of_nonneg_left (Real.sin_le hspos.le) hσ1.le
  have hlamle : (Sset.frozenAt pd.pr pd.th lam).lam ≤
      P.cLam * SkeletonReadout.Lam P N1 k (n + 2) * s := by
    change lam ≤ _
    refine hlam.2.trans ?_
    change (if n + 2 ≤ 1 then P.cLam * P.Lambda1 * Real.sin P.sStar else
      P.cLam * logGain P N1 k (n + 2) * Real.sin (S.sTilt P N1 k (n + 2))) ≤ _
    rw [ite_eq_right (by omega)]
    change P.cLam * logGain P N1 k (n + 2) * Real.sin s ≤
      P.cLam * (if n + 2 ≤ 1 then P.Lambda1 else logGain P N1 k (n + 2)) * s
    rw [ite_eq_right (by omega)]
    exact mul_le_mul_of_nonneg_left (Real.sin_le hspos.le)
      (mul_nonneg hP.cLam_pos.le hLpos.le)
  have hΛL : SkeletonReadout.Lam P N1 k (n + 2) = logGain P N1 k (n + 2) := by rfl
  have hleg1 : S.sigma (n + 1) * s ^ 2 ≤ εs := by have h := hleg.1; rw [e21] at h; exact h
  have hleg2 : logGain P N1 k (n + 2) ^ 2 * S.Gam P N1 k (n + 2) * s ≤ εs := hleg.2.1
  have hleg3 : ϖ * S.sigma (n + 1) * s ≤ εs := by have h := hleg.2.2; rw [e21] at h; exact h
  rw [hΛL] at hlamle hZle
  exact zdot_arith hZle hz1abs hχ1le hχ10 hΓle hΓS.le hlamle hLpos.le
    hspos.le hP.cLam_pos.le hH1p hH2p hCφv hCv hϖ0 hleg1 hleg2 hleg3

end PsidotCeilingClosed
open StageAnalysis.PsidotCeilingClosed Skeleton.StageAux.FamilyAtLam in
/-- Under the standing hypotheses the ceiling `|ψ'| ≤ C_ψ` holds at every stage without default. -/
theorem PsidotCeilingClosed.proof : PsidotCeilingClosed := by
  intro W L P ε εs N1 k hW hL hDom hP hPW hε hεr hεs hsmall _ _ hsched m hm hnd _ _ hH hidx
    hidxb hGeb hGh hBbox hS h413 h414 h414m h414s hcl hroot hmass hlandV
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  set S : SkeletonReadout := Protocol.readout W P N1 k
  have hlam : S.lam (n + 2) ∈ Icc 0 (S.lamMax P N1 k (n + 2)) := hroot.2.2.2.2.1.1
  have hAt : FamilyAtLam W P N1 k (n + 2) := hroot.2.2.2.2.2.2
  set R : SkeletonReadout := Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2))
  obtain ⟨-, -, ⟨hspos, -⟩, -, -, hordK⟩ :=
    ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hH
  have hnd' : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    simpa using hnd
  obtain ⟨hbootR, -, -⟩ := hcl (S.lam (n + 2)) hlam
  have htIn_lt : S.tIn (n + 2) < S.tB (n + 2) := by
    linarith [hordK.1, hordK.2.1, hordK.2.2.1, hordK.2.2.2]
  have hHR : hypH W L P ε εs N1 k R (n + 2) :=
    HypHTransport.hypH_familyReadout_of_readout W L P ε εs N1 k (by omega) (S.lam (n + 2))
      (by have := hidx (S.tIn (n + 2)) ⟨le_rfl, htIn_lt⟩; simpa using this)
      (HypHTransport.one_le_tIn W L P ε εs N1 k hH) hH
  have hJ : BootBJ W S (n + 2) (S.tB (n + 2)) :=
    ClosureGlue.bootB_J_tB_family W L P ε εs N1 k n hW hP hsmall hsched hnd' hH hHR hcl hroot
      (hGh (S.lam (n + 2)) hlam)
  obtain ⟨-, -, -, ⟨-, -, hdV⟩, -⟩ := hlandV
  set pd := Protocol.protocolData W.CS P N1 k
  set Sset := Protocol.Readout.stageSetup pd (n + 1)
  have hclk : SchedClockLaw W P N1 S.sigma (n + 2 - 1) :=
    ⟨hH.1.sigma_zero, fun j hj hjm ↦
      ⟨hH.1.sigma_pos j (by omega), (hH.1.clock_all j hj (by omega)).1,
        (hH.1.clock_all j hj (by omega)).2⟩⟩
  have hsum := ScheduleFacts.sum_sigma_s2_le_eps hsched hclk hεs hsmall.epss_le_half
  have hleg := ScheduleFacts.steer_leg_small hsched hclk hεs hsmall.epss_le_half
    (j := n + 2) (by omega) le_rfl
  intro t ht'
  have hlt : t < S.tB (n + 2) := ht'.2
  have ht : t ∈ Icc (S.tIn (n + 2)) (S.tB (n + 2)) := ⟨ht'.1, hlt.le⟩
  rw [← atLam_psidot_eq hAt ⟨ht.1, hlt⟩]
  have hw : Protocol.Readout.tIn pd (n + 1) ≤ t ∧ t ≤ Protocol.Readout.tB pd (n + 1) := by
    rw [← Bridge.readout_tIn_succ W P N1 k (n + 1), ← Bridge.readout_tB_succ W P N1 k (n + 1)]
    exact ⟨ht.1, ht.2⟩
  rw [Bridge.familyReadout_psidot_eq W P N1 k (S.lam (n + 2)) hw]
  set x := Sset.family pd.pr pd.th (S.lam (n + 2)) t
  change |(StageField.field pd.pr Sset.P Sset.clock (Sset.frozenAt pd.pr pd.th (S.lam (n + 2))) t
    x).psi| ≤ P.Cpsi
  delta StageField.field
  rw [StageField.fieldWith_psi]
  have hz2top : ∀ τ ∈ Icc (S.tIn (n + 2)) (S.tB (n + 2)), 0 < (R.zeta (n + 2) τ) 1 := by
    intro τ hτ
    have h := (hdV τ hτ).2.2
    rw [← atLam_zeta_eq hAt hτ (show 1 ≤ n + 2 by omega) le_rfl] at h
    have h1 := hsmall.chart_window; have h2 := hW.zeta2Lo_pos
    exact lt_of_lt_of_le (by linarith only [h1, h2]) h
  have hz2old : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → 0 < (R.zeta j t) 1 := by
    intro j hj hjm
    have h := ((h413 (S.lam (n + 2)) hlam (S.tB (n + 2))).2.2.2 hm hJ hHR hbootR t ht).2.2.2.2.1 j
      hj (by omega)
    have h1 := hsmall.chart_window; have h2 := hW.zeta2Lo_pos
    exact lt_of_lt_of_le (by linarith only [h1, h2]) h
  have hpolm := polar W P N1 k (S.lam (n + 2)) hw (Fin.last (n + 1))
    (by rw [Fin.val_last]; exact hz2top t ht)
  rw [Fin.val_last] at hpolm
  have hpolp := polar W P N1 k (S.lam (n + 2)) hw (⟨n, by omega⟩ : Fin (n + 2))
    (hz2old (n + 1) (by omega) le_rfl)
  have hFm : Readings.feedback P.eta Sset.P t x (n + 2) = R.feedback P N1 k (n + 2) t := by
    have h := SelectedSteer.familyReadout_feedback_eq W P N1 k (S.lam (n + 2)) hw (Fin.last (n + 1))
      (fun i hi ↦ hz2old (i.val + 1) (by omega) (by omega))
    rw [Fin.val_last] at h
    exact h.symm
  have hFp : Readings.feedback P.eta Sset.P t x (n + 1) = R.feedback P N1 k (n + 1) t := by
    have h := SelectedSteer.familyReadout_feedback_eq W P N1 k (S.lam (n + 2)) hw
      (⟨n, by omega⟩ : Fin (n + 2)) (fun i hi ↦ hz2old (i.val + 1) (by omega) (by omega))
    exact h.symm
  obtain ⟨-, -, hS3, -, -, -⟩ := hsched (n + 2) hclk
  have hS3m := hS3.1 (n + 2) (by omega) le_rfl
  have hε14 : ε ≤ 1 / 4 := (le_min_iff.1 (le_min_iff.1 hεr).1).1
  have hCphi : 0 ≤ W.Cphi := by
    have hH2 : 0 ≤ P.H2 := (abs_nonneg _).trans (hP.eta2_bound 0)
    have hK : 0 ≤ L.kPhiSteer * εs := (mul_pos hL.kPhiSteer_pos hεs).le
    exact le_trans (mul_nonneg (mul_nonneg hP.cLam_pos.le hH2) (by linarith)) hsmall.phi_window
  have hCv : 0 ≤ W.Cvth := by linarith [hW.Cvth_gt]
  have hparSmall : S.varpi P N1 k (n + 2) * S.sigma (n + 1) * S.sTilt P N1 k (n + 2) ≤ εs := by
    have h := hleg.2.2; rw [show n + 2 - 1 = n + 1 by omega] at h; exact h
  obtain ⟨hFmAbs, hFpAbs, hz2ge⟩ := feedback_bounds W L P ε εs N1 k n R t (S.tB (n + 2)) hW hP
    hPW hε14 hsmall hCphi hbootR (h413 (S.lam (n + 2)) hlam (S.tB (n + 2))).1 hJ hHR ht
    (hz2top t ht) (hz2old (n + 1) (by omega) le_rfl) hpolm hpolp hH.1.sigma_pos
    (fun i hi1 hin ↦ (hS3.1 (i + 1) (by omega) (by omega)).1.le) hspos hS3m.2.1 hS3m.2.2.2.1
    (hsum (n + 1) (by omega) (by omega)) hparSmall
  have hZ := abs_Zdot_le W L P ε εs N1 k n (S.lam (n + 2)) t hW hP hεs hsmall hsched hH hnd' hlam
    hbootR hz2top (by linarith [hCphi, hW.Cvth_gt]) hCv
  have hSig : 60 * W.CW * W.Cvth ^ 2 + 16 * W.CWall * W.Cvth * (W.Cphi + W.Cvth) +
      16 * P.H1p * (W.Cphi + 2 * W.Cvth) + 8 * P.cLam * P.H2p ≤ L.kSigmaSum := hDom.kSigmaSum_dom2
  have hH1p : 0 ≤ P.H1p := (abs_nonneg _).trans (hP.eta_deriv_bound 0)
  have hH2p : 0 ≤ P.H2p := (abs_nonneg _).trans (hP.eta2_deriv_bound 0)
  have hω :=
    BlendReadings.omega1_mem_unit hP Sset.clock (Sset.frozenAt pd.pr pd.th (S.lam (n + 2))) t
  have htop : StageField.topZeta2 Sset.P x = (R.zeta (n + 2) t) 1 := by
    unfold StageField.topZeta2
    rw [dite_eq_left (by omega)]
    have h := Bridge.familyReadout_zeta_eq W P N1 k (S.lam (n + 2)) hw (Fin.last (n + 1))
    rw [Fin.val_last] at h
    rw [h]
    rfl
  have hFm' : Readings.feedback pd.pr.eta Sset.P t x (n + 2) = R.feedback P N1 k (n + 2) t := hFm
  have hFp' : Readings.feedback pd.pr.eta Sset.P t x (n + 2 - 1) = R.feedback P N1 k (n + 1) t :=
    hFp
  unfold StageField.control
  rw [hFm', hFp', htop]
  have hsmallψ := hsmall.psidot_small
  have hCpsi : 1 ≤ P.Cpsi := by
    change 1 ≤ 1 + 2 * max 1 P.sigma0 * P.sStar ^ 2 * (P.H1p + P.cLam * P.Lambda1 ^ 2 * P.H2p)
    have h1 : 0 ≤ max 1 P.sigma0 := le_trans zero_le_one (le_max_left _ _)
    have h2 : 0 ≤ P.cLam * P.Lambda1 ^ 2 * P.H2p :=
      mul_nonneg (mul_nonneg hP.cLam_pos.le (sq_nonneg _)) hH2p
    have h3 : 0 ≤ 2 * max 1 P.sigma0 * P.sStar ^ 2 * (P.H1p + P.cLam * P.Lambda1 ^ 2 * P.H2p) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1) (sq_nonneg _))
        (add_nonneg hH1p h2)
    linarith only [h3]
  have hK : (60 * W.CW * W.Cvth ^ 2 + 16 * W.CWall * W.Cvth * (W.Cphi + W.Cvth) +
      16 * P.H1p * (W.Cphi + 2 * W.Cvth) + 8 * P.cLam * P.H2p) * εs ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hSig hεs.le
    have h2 : L.kSigmaSum ≤ P.cLam * (P.H1p + P.H2p + 1) + L.kSigmaSum :=
      le_add_of_nonneg_left (mul_nonneg hP.cLam_pos.le (by linarith only [hH1p, hH2p]))
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 hεs.le).trans hsmallψ)
  refine (final_arith hω.1 hω.2 hz2ge hFmAbs hFpAbs hZ).trans ?_
  have e : 2 * ((15 * W.CW * W.Cvth ^ 2 + 8 * W.CWall * W.Cvth * (W.Cphi + W.Cvth)) * εs) +
      2 * (15 * W.CW * W.Cvth ^ 2 * εs) +
      4 * ((4 * P.H1p * (W.Cphi + 2 * W.Cvth) + 2 * P.cLam * P.H2p) * εs) =
      (60 * W.CW * W.Cvth ^ 2 + 16 * W.CWall * W.Cvth * (W.Cphi + W.Cvth) +
        16 * P.H1p * (W.Cphi + 2 * W.Cvth) + 8 * P.cLam * P.H2p) * εs := by ring
  rw [e]
  exact hK.trans hCpsi

end AffineCore.StageAnalysis
