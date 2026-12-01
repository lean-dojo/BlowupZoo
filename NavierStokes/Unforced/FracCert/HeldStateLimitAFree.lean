/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.HeldStateLimitADefect
public import NavierStokes.Unforced.FracCert.GradientOrthogonal
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# A uniform L² bound for the free part of the defect of the approximate profile

## Motivation

The defect of the approximate profile is small only in a norm modulo gradients. For the
limit along a sequence of parameters one needs a plain `L²` bound, uniform in the
parameter, of its free part `F_p = D(W_p) + Λ_p`, the drift field plus the weak
fractional power of the profile. This module proves it, the proposition
`ProfileFreeBoundStatement`. It serves the analogue with fractional dissipation of the
step "a certificate gives a weak profile" (question `unforced`).

## The idea

The field `F_p` is solenoidal. The defect is `F_p + X + S`, with `X = (∇W_p)W_p` and `S`
the actuators times the multipliers. The condition `defect_norm` of the certificate gives
a gradient field `Q'` with `‖defect + Q'‖ ≤ defectBound + 1`. Put
`Z = defect + Q' - X - S`, so that `F_p = Z - Q'`. Since `Q'` is orthogonal to the
solenoidal field `F_p`, `‖F_p‖² = ⟨F_p, Z⟩`, hence `‖F_p‖ ≤ ‖Z‖`. The term `X` is bounded
by `C² (1+|y|)⁻³`, and the multipliers are bounded on the compact box.

## Main results

* **all** `Breakdown.SteadyCert.profileFreeBound_of`: the proposition
  `ProfileFreeBoundStatement`: for a certificate there is `C` with
  `∫ |driftField α (d.rotationRate p) (d.profile p) (d.gradProfile p) + d.profilePower p|²
  ≤ C` for all `p` in the box. Hypothesis: `DriftPowerSolenoidalStatement`.
* **general lemma** `Breakdown.SteadyCert.l2_add_le` (in
  `NavierStokes.Unforced.FracCert.DefsLemmas`), `Breakdown.SteadyCert.norm_smul'` (in
  `NavierStokes.Unforced.FracCert.DefsLemmas`), `Breakdown.SteadyCert.FreeBoundInternal.l2_sum_le`:
  the triangle inequality and the homogeneity of `l2Norm`, and the bound of a finite linear
  combination.
* and 2 further lemmas: `l2Norm` as the norm in `L²`, and the zero field is a gradient
  field.

The module also has one private lemma: the box of parameters is compact.

## Relations

`Breakdown.SteadyCert.ProfileFreeBoundStatement` is defined in
`NavierStokes.Unforced.FracCert.HeldStateLimitADefect`. The proof uses
`Breakdown.SteadyCert.gradientOrthogonal` and
`Breakdown.SteadyCert.CrossTestInternal.profile_second_order`.
`NavierStokes.Unforced.FracCert.HeldResidualLimit` closes the hypothesis with
`Breakdown.SteadyCert.driftPowerSolenoidal` and passes the bound to
`Breakdown.SteadyCert.profileFreePairingLimit_of`.

## What stays open

Nothing inside the module. The bound of the defect modulo gradients is the condition
`defect_norm` of `Breakdown.SteadyCert.IsFracCert`, which only a certificate supplies.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace FreeBoundInternal

theorem l2_sum_le {k : ℕ} (s : Finset (Fin k)) (c : Fin k → ℝ) (b : Fin k → Space → Space)
    (hb : ∀ i, MemLp (b i) 2 volume) :
    l2Norm (fun y => ∑ i ∈ s, c i • b i y) ≤ ∑ i ∈ s, |c i| * l2Norm (b i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [l2Norm]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have e : (fun y => ∑ i ∈ insert j s, c i • b i y) = fun y => c j • b j y + ∑ i ∈ s, c i • b i y := by
      funext y
      rw [Finset.sum_insert hj]
    rw [e]
    have h := l2_add_le (f := fun y => c j • b j y) (g := fun y => ∑ i ∈ s, c i • b i y)
      ((hb j).const_smul (c j)) (memLp_finsetSum s fun i _ => (hb i).const_smul (c i))
    rw [norm_smul'] at h
    linarith

end FreeBoundInternal

open FreeBoundInternal in
theorem profileFreeBound_of (hsol : DriftPowerSolenoidalStatement) : ProfileFreeBoundStatement := by
  intro α hα1 hα2 k N d hd
  obtain ⟨C, hC⟩ := ActiveEnclosureInternal.profile_bounds_of hd
  obtain ⟨Λ, hΛ⟩ := (box_compact d.radius).exists_bound_of_continuousOn hd.multiplier_continuous
  set D6 := ∫ y : Space, ((1 + ‖y‖)⁻¹) ^ 6
  refine ⟨(Real.sqrt (C ^ 4 * D6) + ∑ i, Λ * l2Norm (d.actuator i) + d.defectBound + 1) ^ 2, fun p hp => ?_⟩
  have hemb := profileEmbedData α hα1 hα2 d hd p hp
  set F : Space → Space := fun y => driftField α (d.rotationRate p) (d.profile p) (d.gradProfile p) y
    + d.profilePower p y with hFdef
  have hF2 : MemLp F 2 volume := (hd.profile_drift p hp).add (hd.profile_power p hp).1
  have hFs : IsSolenoidalL2 F := hsol α hα1 hα2 (d.rotationRate p) d.order _ _ _ _
    (CrossTestInternal.profile_second_order hα1 hα2 hd hp) (hd.profile_power p hp) (hd.profile_drift p hp)
  set X : Space → Space := fun y => d.gradProfile p y (d.profile p y) with hXdef
  have mX : MemLp X 2 volume :=
    ActiveEnclosureInternal.decay_apply_memLp ((hd.profile_smooth p hp).continuous_fderiv one_ne_zero)
      (fun y => (hC p hp y).2) hemb.1 (hemb.2.1.integrable_norm_pow (p := 6) (by norm_num))
  set S : Space → Space := fun y => ∑ i, d.multiplier p i • d.actuator i y with hSdef
  have mS : MemLp S 2 volume := memLp_finsetSum _ fun i _ => (hd.actuator_two i).const_smul (d.multiplier p i)
  have hdf := ActiveEnclosureInternal.defect_memLp hd hp
  have hne : {r | ∃ Q, IsGradientField Q ∧ MemLp (fun y => d.defect α p y + Q y) 2 volume ∧
      r = l2Norm (fun y => d.defect α p y + Q y)}.Nonempty :=
    ⟨_, fun _ => 0, grad_zero, by simpa using hdf, rfl⟩
  obtain ⟨r, ⟨Q', hQ'g, hQ'2, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne one_pos
  have hpn := hd.defect_norm p hp
  unfold projectedNorm at hpn
  set Y : Space → Space := fun y => d.defect α p y + Q' y with hYdef
  have hQ'L : MemLp Q' 2 volume := by
    have : Q' = fun y => Y y - d.defect α p y := by funext y; simp [hYdef]
    rw [this]
    exact hQ'2.sub hdf
  have o2 := gradientOrthogonal Q' F hQ'g hQ'L hFs
  set Z : Space → Space := fun y => Y y - X y - S y with hZdef
  have mZ : MemLp Z 2 volume := (hQ'2.sub mX).sub mS
  have iFZ := MeasureTheory.integrable_inner_of_memLp_two hF2 mZ
  have iQ'F := MeasureTheory.integrable_inner_of_memLp_two hQ'L hF2
  have hkey : ∫ y, inner ℝ (F y) (F y) = (∫ y, inner ℝ (F y) (Z y)) - ∫ y, inner ℝ (Q' y) (F y) := by
    rw [← integral_sub iFZ iQ'F]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have e : F y = Z y - Q' y := by
      simp only [hZdef, hYdef, hXdef, hSdef, hFdef, FracCertData.defect]
      abel
    show inner ℝ (F y) (F y) = inner ℝ (F y) (Z y) - inner ℝ (Q' y) (F y)
    have h' : inner ℝ (F y) (F y) = inner ℝ (F y) (Z y - Q' y) := by rw [← e]
    rw [h', inner_sub_right, real_inner_comm (Q' y) (F y)]
  rw [o2, sub_zero] at hkey
  have hFF : l2Norm F ^ 2 = ∫ y, inner ℝ (F y) (F y) := by
    rw [l2Norm, Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)]
    exact integral_congr_ae (Eventually.of_forall fun y => (real_inner_self_eq_norm_sq _).symm)
  have hCst : ∫ y, inner ℝ (F y) (Z y) ≤ l2Norm F * l2Norm Z := by
    have := abs_pair hF2 mZ
    exact (le_abs_self _).trans this
  have hXn : l2Norm X ≤ Real.sqrt (C ^ 4 * D6) := by
    refine Real.sqrt_le_sqrt ?_
    calc ∫ y, ‖X y‖ ^ 2 ≤ ∫ y, C ^ 4 * ((1 + ‖y‖)⁻¹) ^ 6 :=
          integral_mono (mX.integrable_norm_pow (p := 2) (by norm_num))
            (ActiveEnclosureInternal.decay_six.const_mul _) fun y => by
            have h1 : ‖X y‖ ≤ C * ((1 + ‖y‖)⁻¹) ^ 2 * ‖d.profile p y‖ :=
              ((d.gradProfile p y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC p hp y).2 (norm_nonneg _))
            have h2 : ‖d.profile p y‖ ≤ C * (1 + ‖y‖)⁻¹ := (hC p hp y).1
            have h0 : 0 ≤ (1 + ‖y‖)⁻¹ := by positivity
            have hC0 : 0 ≤ C := le_trans (norm_nonneg _) ((hC p hp 0).1.trans (by simp))
            have h3 : ‖X y‖ ≤ C * ((1 + ‖y‖)⁻¹) ^ 2 * (C * (1 + ‖y‖)⁻¹) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
            have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
            calc ‖X y‖ ^ 2 ≤ (C * ((1 + ‖y‖)⁻¹) ^ 2 * (C * (1 + ‖y‖)⁻¹)) ^ 2 := h4
              _ = C ^ 4 * ((1 + ‖y‖)⁻¹) ^ 6 := by ring
      _ = C ^ 4 * D6 := integral_const_mul _ _
  have hSn : l2Norm S ≤ ∑ i, Λ * l2Norm (d.actuator i) := by
    refine (l2_sum_le Finset.univ (d.multiplier p) d.actuator hd.actuator_two).trans ?_
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact (norm_le_pi_norm (d.multiplier p) i).trans (hΛ p hp) |>.trans_eq' (Real.norm_eq_abs _).symm
  have hYn : l2Norm Y ≤ d.defectBound + 1 := by linarith
  have hZn : l2Norm Z ≤ Real.sqrt (C ^ 4 * D6) + ∑ i, Λ * l2Norm (d.actuator i) + d.defectBound + 1 := by
    have h1 := l2_add_le (f := fun y => Y y - X y) (g := fun y => -S y) (hQ'2.sub mX) mS.neg
    have h2 := l2_add_le (f := Y) (g := fun y => -X y) hQ'2 mX.neg
    have e1 : (fun y => Y y - X y + -S y) = Z := by funext y; simp [hZdef, sub_eq_add_neg]
    have e2 : (fun y => Y y + -X y) = fun y => Y y - X y := by funext y; rw [sub_eq_add_neg]
    have n1 : l2Norm (fun y => -S y) = l2Norm S := by
      have := norm_smul' (-1) S
      simpa using this
    have n2 : l2Norm (fun y => -X y) = l2Norm X := by
      have := norm_smul' (-1) X
      simpa using this
    rw [e1, n1] at h1
    rw [e2, n2] at h2
    linarith
  have hF0 : 0 ≤ l2Norm F := Real.sqrt_nonneg _
  have hZ0 : 0 ≤ l2Norm Z := Real.sqrt_nonneg _
  have hFZ : l2Norm F ≤ l2Norm Z := by
    by_contra hc
    push Not at hc
    nlinarith
  have hfin : l2Norm F ^ 2 ≤ (Real.sqrt (C ^ 4 * D6) + ∑ i, Λ * l2Norm (d.actuator i) + d.defectBound + 1) ^ 2 :=
    pow_le_pow_left₀ hF0 (hFZ.trans hZn) 2
  rwa [l2Norm, Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)] at hfin

end SteadyCert

end Breakdown
