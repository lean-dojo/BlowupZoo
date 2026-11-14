/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import CAS.ExactTactic
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The slot phase and its transport defect

The phase of Section 7.1, equation (7.3), is `Φ = pθ + p_z Z/ε + x₀R - v(pF + p_zG)`, written on
independent slot coordinates `((R,(Z,T)),(θ,v))`. The base frequencies `F, G` depend only on the
slow coordinates `(R,Z,T)`, and the pulse coordinate `v` carries the fast part of the chart time
derivative `t* = -ε∂_T + c_i N_i` of (6.6). The full Fréchet differential of `Φ`, the normal
`n_Φ = ∇*Φ` of (7.4) in closed form, and the transport defect `(t* + bD_r + F∂_θ + GD_z)Φ` of (7.9)
are computed, for either sign of the slow-time term. The complex carriers `exp(ikjΦ)` are
`2π`-periodic in `θ` once `kp` is an integer, which is the angular periodicity condition stated
before (7.3).

## Main definitions

* `phase`: the phase `Φ` of (7.3).
* `phaseNormal`: the normal `n_Φ` of (7.4).
* `signedMaterialOp`, `backwardMaterialOp`: the transport operator of (7.9).
* `harmonic`: the complex carrier `exp(ikjΦ)`.

## Main results

* `fderiv_phase_apply`: the Fréchet differential of `Φ`.
* `phaseNormal_formula`: the closed form of `n_Φ`.
* `backwardMaterialOp_phase`: the transport defect of `Φ`.
* `harmonic_theta_periodic`: `2π`-periodicity in `θ`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.1: equations (7.3) and (7.4), and the transport defect of equation (7.9).
-/

public section

noncomputable section

namespace NavierStokes.PhaseCalculus

open scoped ContDiff

/-- Slow coordinates `(R, (Z, T))`. -/
abbrev Slow := ℝ × (ℝ × ℝ)
/-- Slot coordinates `((R, (Z, T)), (θ, v))`: slow variables, angle, and pulse coordinate. -/
abbrev Slot := Slow × (ℝ × ℝ)

/-- Unit slot direction in `R`. -/
def eR : Slot := ((1, (0, 0)), (0, 0))
/-- Unit slot direction in `Z`. -/
def eZ : Slot := ((0, (1, 0)), (0, 0))
/-- Unit slot direction in the slow time `T`. -/
def eT : Slot := ((0, (0, 1)), (0, 0))
/-- Unit slot direction in the angle `θ`. -/
def eTheta : Slot := ((0, (0, 0)), (1, 0))
/-- Unit slot direction in the pulse coordinate `v`. -/
def eV : Slot := ((0, (0, 0)), (0, 1))

/-- The partial derivative `∂_R F` of a slow function. -/
@[expose] def slowR (F : Slow → ℝ) (s : Slow) : ℝ := fderiv ℝ F s (1, (0, 0))
/-- The partial derivative `∂_Z F` of a slow function. -/
@[expose] def slowZ (F : Slow → ℝ) (s : Slow) : ℝ := fderiv ℝ F s (0, (1, 0))
/-- The partial derivative `∂_T F` of a slow function. -/
def slowT (F : Slow → ℝ) (s : Slow) : ℝ := fderiv ℝ F s (0, (0, 1))

/-- The phase `Φ = pθ + p_z Z/ε + x₀R - v(pF + p_zG)` of (7.3), on slot coordinates. -/
def phase (ε p pz x0 : ℝ) (F G : Slow → ℝ) (q : Slot) : ℝ :=
  p * q.2.1 + (pz / ε) * q.1.2.1 + x0 * q.1.1 -
    q.2.2 * (p * F q.1 + pz * G q.1)

/-- The Fréchet differential of `Φ` applied to a slot direction `w`, in closed form. -/
private theorem fderiv_phase_apply (ε p pz x0 : ℝ) (F G : Slow → ℝ) (q w : Slot)
    (hF : DifferentiableAt ℝ F q.1) (hG : DifferentiableAt ℝ G q.1) :
    fderiv ℝ (phase ε p pz x0 F G) q w =
      p * w.2.1 + (pz / ε) * w.1.2.1 + x0 * w.1.1 -
        (w.2.2 * (p * F q.1 + pz * G q.1) +
          q.2.2 * (p * fderiv ℝ F q.1 w.1 + pz * fderiv ℝ G q.1 w.1)) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) q
  have hFl := hF.hasFDerivAt.comp q hi.fst
  have hGl := hG.hasFDerivAt.comp q hi.fst
  have hd := (((hi.snd.fst.const_mul p).fun_add
    (hi.fst.snd.fst.const_mul (pz / ε))).fun_add (hi.fst.fst.const_mul x0)).fun_sub
      (hi.snd.snd.fun_mul ((hFl.const_mul p).fun_add (hGl.const_mul pz)))
  dsimp only [id_eq, Function.comp_apply] at hd
  unfold phase
  rw [hd.fderiv]
  simp only [_root_.sub_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  dsimp
  ring

/-- The normal `n_Φ = ∇*Φ = (∂_RΦ, R⁻¹∂_θΦ, ε∂_ZΦ)` of (7.4), with `D_z = ε∂_Z` as in (6.6). -/
def phaseNormal (ε p pz x0 : ℝ) (F G : Slow → ℝ) (q : Slot) : ℝ^3 :=
  !₂[fderiv ℝ (phase ε p pz x0 F G) q eR,
    fderiv ℝ (phase ε p pz x0 F G) q eTheta / q.1.1,
    ε * fderiv ℝ (phase ε p pz x0 F G) q eZ]

/-- The closed form of (7.4): `n_Φ = (x₀ - v(pF_R + p_zG_R), p/R, p_z - εv(pF_Z + p_zG_Z))`. -/
theorem phaseNormal_formula (ε p pz x0 : ℝ) (F G : Slow → ℝ) (q : Slot)
    (hε : ε ≠ 0) (hF : DifferentiableAt ℝ F q.1) (hG : DifferentiableAt ℝ G q.1) :
    phaseNormal ε p pz x0 F G q =
      !₂[x0 - q.2.2 * (p * slowR F q.1 + pz * slowR G q.1),
        p / q.1.1,
        pz - ε * q.2.2 * (p * slowZ F q.1 + pz * slowZ G q.1)] := by
  have h0 (H : Slow → ℝ) : fderiv ℝ H q.1 (0, 0, 0) = 0 := map_zero _
  ext i
  fin_cases i <;> simp [phaseNormal, fderiv_phase_apply ε p pz x0 F G q _ hF hG, eR, eTheta, eZ,
    slowR, slowZ, h0]
  field_simp

/-- The phase is `Cⁿ` in all slot coordinates whenever `F` and `G` are `Cⁿ`. -/
theorem contDiff_phase {n : WithTop ℕ∞} (ε p pz x0 : ℝ) (F G : Slow → ℝ)
    (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (phase ε p pz x0 F G) := by
  unfold phase
  exact (((contDiff_const.mul contDiff_snd.fst).add
    (contDiff_const.mul contDiff_fst.snd.fst)).add
      (contDiff_const.mul contDiff_fst.fst)).sub
        (contDiff_snd.snd.mul
          ((contDiff_const.mul (hF.comp contDiff_fst)).add
            (contDiff_const.mul (hG.comp contDiff_fst))))

/-- The background angular velocity `V = RF`, so that `(V/R)∂_θ = F∂_θ`. -/
def baseV (F : Slow → ℝ) (s : Slow) : ℝ := s.1 * F s

/-- The transport operator `∂_v + σε∂_T + b∂_R + (V/R)∂_θ + εG∂_Z` on slot functions.
For `σ = -1` this is `t* + bD_r + F∂_θ + GD_z` from (7.9), with `t* = -ε∂_T + c_iN_i` of (6.6)
and the fast time term normalized to `∂_v`; `σ = 1` is the forward slow-time variant. -/
def signedMaterialOp (σ ε : ℝ) (b F G : Slow → ℝ) (f : Slot → ℝ) (q : Slot) : ℝ :=
  fderiv ℝ f q eV + σ * ε * fderiv ℝ f q eT +
    b q.1 * fderiv ℝ f q eR + (baseV F q.1 / q.1.1) * fderiv ℝ f q eTheta +
      ε * G q.1 * fderiv ℝ f q eZ

/-- The transport operator of (7.9), i.e. `signedMaterialOp` with `σ = -1`. -/
def backwardMaterialOp (ε : ℝ) (b F G : Slow → ℝ) (f : Slot → ℝ) (q : Slot) : ℝ :=
  signedMaterialOp (-1) ε b F G f q

/-- The transport defect `E_ik` of (7.9) in closed form. The backward convention
`t* = -ε∂_T + …` puts a minus sign on the slow-time term in the bracket, i.e. a term
`+εv(pF_T + p_zG_T)` after expansion. -/
theorem backwardMaterialOp_phase (ε p pz x0 : ℝ) (b F G : Slow → ℝ) (q : Slot)
    (hε : ε ≠ 0) (hR : 0 < q.1.1)
    (hF : DifferentiableAt ℝ F q.1) (hG : DifferentiableAt ℝ G q.1) :
    backwardMaterialOp ε b F G (phase ε p pz x0 F G) q =
      b q.1 * x0 - q.2.2 *
        (b q.1 * (p * slowR F q.1 + pz * slowR G q.1) -
          ε * (p * slowT F q.1 + pz * slowT G q.1) +
          ε * G q.1 * (p * slowZ F q.1 + pz * slowZ G q.1)) := by
  simp only [backwardMaterialOp, signedMaterialOp, fderiv_phase_apply ε p pz x0 F G q _ hF hG]
  have h0 (H : Slow → ℝ) : fderiv ℝ H q.1 (0, 0, 0) = 0 := map_zero _
  simp only [eV, mul_zero, add_zero, one_mul, h0, zero_sub, neg_add_rev, neg_mul, eT, zero_mul,
    zero_add, mul_neg, neg_neg, eR, mul_one, baseV, eTheta, sub_zero, eZ, slowR, slowT, slowZ]
  cas

/-- The complex carrier `exp(ikjΦ)` of integer harmonic `j`. -/
def harmonic (k : ℝ) (j : ℤ) (ε p pz x0 : ℝ) (F G : Slow → ℝ) (q : Slot) : ℂ :=
  Complex.exp ((↑(k * (j : ℝ) * phase ε p pz x0 F G q) : ℂ) * Complex.I)

/-- If `kp = m ∈ ℤ`, each harmonic `exp(ikjΦ)` is `2π`-periodic in `θ`. -/
theorem harmonic_theta_periodic (k : ℝ) (j m : ℤ) (ε p pz x0 : ℝ)
    (F G : Slow → ℝ) (s : Slow) (v : ℝ) (hkp : k * p = (m : ℝ)) :
    Function.Periodic (fun θ ↦ harmonic k j ε p pz x0 F G (s, (θ, v))) (2 * Real.pi) := by
  intro θ
  have ha : k * (j : ℝ) * phase ε p pz x0 F G (s, (θ + 2 * Real.pi, v)) =
      k * (j : ℝ) * phase ε p pz x0 F G (s, (θ, v)) + ((j * m : ℤ) : ℝ) * (2 * Real.pi) := by cas
  simp only [harmonic]
  rw [ha, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hexp : Complex.exp
      ((↑(((j * m : ℤ) : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I) = 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat,
      mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (j * m)
  rw [hexp, mul_one]

/-- The pulse derivative `n_Φ' = ∂_v n_Φ = (-(pF_R + p_zG_R), 0, -ε(pF_Z + p_zG_Z))`. -/
@[expose] def normalSlotDerivative (ε p pz : ℝ) (F G : Slow → ℝ) (s : Slow) : ℝ^3 :=
  !₂[-(p * slowR F s + pz * slowR G s), 0,
    -ε * (p * slowZ F s + pz * slowZ G s)]

/-- `n_Φ` is affine in the pulse coordinate `v`, with derivative `normalSlotDerivative`. -/
theorem hasDerivAt_phaseNormal_slot (ε p pz x0 θ v : ℝ) (F G : Slow → ℝ) (s : Slow)
    (hε : ε ≠ 0) (hF : DifferentiableAt ℝ F s) (hG : DifferentiableAt ℝ G s) :
    HasDerivAt (fun w ↦ phaseNormal ε p pz x0 F G (s, (θ, w)))
      (normalSlotDerivative ε p pz F G s) v := by
  let n0 : ℝ^3 := !₂[x0, p / s.1, pz]
  have heq : (fun w ↦ phaseNormal ε p pz x0 F G (s, (θ, w))) =
      (fun w ↦ n0 + w • normalSlotDerivative ε p pz F G s) := by
    funext w
    rw [phaseNormal_formula ε p pz x0 F G (s, (θ, w)) hε hF hG]
    ext i
    fin_cases i <;> simp [n0, normalSlotDerivative] <;> ring
  rw [heq]
  simpa only [one_smul, zero_add, id_eq] using (hasDerivAt_const v n0).fun_add
    ((hasDerivAt_id v).smul_const (normalSlotDerivative ε p pz F G s))

/-- The squared Euclidean norm in three components. -/
theorem vec3_norm_sq (w : ℝ^3) :
    ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

end NavierStokes.PhaseCalculus
