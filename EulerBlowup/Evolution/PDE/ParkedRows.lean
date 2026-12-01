/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.TowerEstimates.PDE.SiteJet
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates

public import EulerBlowup.Evolution.PDE.ParkedRows.ParkedNode

/-!
# The `C^2` bridge between layers and row 13

Above a threshold, the node background gradient of layer `k` is a model gradient up to small errors
(`row11_C2_bridge_ring_s_pr_2_aux_decomp`), and its frame coefficients along the window have the
bounds of the `C^2` bridge between consecutive layers (`row11_C2_bridge_ring`). We also define the
threshold `row13Thr` above which row 13 holds for the growing child (`nodeRows13_spec`). Row 11 for
a parked layer and the floors `row11Floor`, `row13Floor` are in
`EulerBlowup.Evolution.PDE.ParkedRows.ParkedNode`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
section NodeRowsIface
variable (g : RingGeom) (κc : ℝ) (Pr : Layer.Profiles) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (b : RingBaseParams g) (Cr Cd E₀ Nrow : ℝ → ℝ)

/-- Pairing identities of the rotation `⊥` on `R2`, and `⟪v, w⟫² + ⟪v, w^⊥⟫² = ‖v‖²‖w‖²`. -/
private theorem row11_C2_bridge_ring_s_ba_2_aux_perp_inner (v w : R2) :
    inner ℝ (Layer.perp v) w = -inner ℝ v (Layer.perp w) ∧
    inner ℝ (Layer.perp v) (Layer.perp w) = inner ℝ v w ∧
    inner ℝ v (Layer.perp v) = 0 ∧
      inner ℝ v w ^ 2 + inner ℝ v (Layer.perp w) ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  obtain ⟨hv0, hv1⟩ := Tower.frame2D_facts_aux_perp_coord v
  obtain ⟨hw0, hw1⟩ := Tower.frame2D_facts_aux_perp_coord w
  simp only [BoussinesqBlowup.inner_coord,
      BoussinesqBlowup.normSq_coord, hv0, hv1, hw0, hw1]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The rotation part `J` drops out of the symmetric and normal frame pairings. -/
private theorem row11_C2_bridge_ring_s_ba_2_aux_J_drops (v : R2) :
    inner ℝ (Tower.Jop (Layer.perp v)) v + inner ℝ (Layer.perp v) (Tower.Jop v) = 0 ∧
    inner ℝ (Layer.perp v) (Tower.Jop (Layer.perp v)) = 0 := by
  obtain ⟨h0, h1⟩ := Tower.frame2D_facts_aux_perp_coord v
  obtain ⟨h0', h1'⟩ := Tower.frame2D_facts_aux_perp_coord (Layer.perp v)
  rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux,
      BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]
  simp only [BoussinesqBlowup.inner_coord, h0, h1, h0', h1']
  constructor <;> ring

/-- A matrix entry `⟪x, A y⟫` with unit vectors is at most `‖A‖`. -/
private theorem row11_C2_bridge_ring_s_ba_2_aux_entry_le_opNorm (A : R2 →L[ℝ] R2)
    (x y : R2) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) :
    |inner ℝ x (A y)| ≤ ‖A‖ := by
  calc |inner ℝ x (A y)| ≤ ‖x‖ * ‖A y‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖A‖ * ‖y‖) := mul_le_mul hx (A.le_opNorm y) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖A‖ * 1) := by gcongr
    _ = ‖A‖ := by ring

/-- `shearCLM ξ = ξ̂^⊥⟨ξ̂, ·⟩`. -/
private theorem row11_C2_bridge_ring_s_ba_2_aux_shearCLM_unitVec (ξ : R2) :
    Layer.shearCLM ξ = ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec ξ))
      (Layer.perp (Tower.unitVec ξ)) := by
  have h : Tower.unitVec ξ = ‖ξ‖⁻¹ • ξ := by unfold Tower.unitVec; rw [one_div]
  rw [h, BoussinesqBlowup.TowerEstimates.R1primeRow_above_auxCLM]

/-- When `c Ω = -Ω_R`, the scaled shear `c Ω ξ̂^⊥⟨ξ̂, ·⟩` is `-Ω_R shearCLM ξ`. -/
private theorem row11_C2_bridge_ring_s_ba_2_aux_own_shear_cancels (ξ : R2) (c Ω ΩR : ℝ)
    (h : c * Ω = -ΩR) :
    (c * Ω) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec ξ))
      (Layer.perp (Tower.unitVec ξ)) =
      -(ΩR • Layer.shearCLM ξ) := by
  rw [h, ← row11_C2_bridge_ring_s_ba_2_aux_shearCLM_unitVec, neg_smul]

/-- `xiHat` is the unit wave vector, `xiHatPerp` its rotation, and `xiHat` has length 1 when
`ξ ≠ 0`. -/
private theorem row11_C2_bridge_ring_s_ba_2_aux_xiHat_names {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : TowerData g κc Pr) (k : ℕ) (u : ℝ) :
    T.xiHat k u = Tower.unitVec (T.pl.xi k u) ∧ T.xiHatPerp k u = Layer.perp (T.xiHat k u) ∧
      (T.pl.xi k u ≠ 0 → ‖T.xiHat k u‖ = 1) := by
  have h1 : T.xiHat k u = Tower.unitVec (T.pl.xi k u) := by
    unfold TowerData.xiHat TowerData.Nprime Tower.unitVec; rw [one_div]
  refine ⟨h1, ?_, fun hne ↦ ?_⟩
  · obtain ⟨h0, h1'⟩ := Tower.frame2D_facts_aux_perp_coord (T.xiHat k u)
    ext i
    fin_cases i <;> simp [TowerData.xiHatPerp, h0, h1']
  · unfold TowerData.xiHat TowerData.Nprime
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]

/-- Lipschitz bound `‖DV(x) - DV(0)‖ ≤ M ‖x‖` on the ball of radius `r`, from the second derivative
bound. -/
private theorem row11_C2_bridge_ring_s_lit3_2_aux_fderiv_lip (V : R2 → R2) (r M : ℝ) (hr : 0 ≤ r)
    (hV : ∀ y ∈ Metric.closedBall (0 : R2) r, DifferentiableAt ℝ (fderiv ℝ V) y ∧
      ‖fderiv ℝ (fderiv ℝ V) y‖ ≤ M)
    (x : R2) (hx : ‖x‖ ≤ r) : ‖fderiv ℝ V x - fderiv ℝ V 0‖ ≤ M * ‖x‖ := by
  have hconv : Convex ℝ (Metric.closedBall (0 : R2) r) := convex_closedBall 0 r
  have hmem0 : (0 : R2) ∈ Metric.closedBall (0 : R2) r := by
    rw [Metric.mem_closedBall, dist_self]; exact hr
  have hmemx : x ∈ Metric.closedBall (0 : R2) r := by rwa [Metric.mem_closedBall, dist_zero_right]
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le (fun y hy ↦ (hV y hy).1)
      (fun y hy ↦ (hV y hy).2) hmem0 hmemx
  rwa [sub_zero] at h

/-- The derivative at 0 of a translate `x ↦ v(x - p)` is the derivative of `v` at `-p`. -/
private theorem row11_C2_bridge_ring_s_lit3_2_aux_fderiv_translate (v w : R2 → R2) (p : R2)
    (hw : ∀ x, w x = v (x - p))
    (hv : DifferentiableAt ℝ v (-p)) :
    DifferentiableAt ℝ w 0 ∧ fderiv ℝ w 0 = fderiv ℝ v (-p) := by
  have hfun : w = fun x ↦ v (x - p) := funext hw
  subst hfun
  have h0 : (0 : R2) - p = -p := zero_sub p
  refine ⟨?_, ?_⟩
  · rw [differentiableAt_comp_sub, h0]; exact hv
  · rw [fderiv_comp_sub, h0]

/-- Triangle bookkeeping: `‖F_x - D_k‖ ≤ ε_T + res + disp` from the three pieces. -/
private theorem row11_C2_bridge_ring_s_lit3_2_aux_remainder {E : Type*} [NormedAddCommGroup E]
    (Fx F0 W0 Dk cS Sh : E) (εT res disp : ℝ)
    (h4 : ‖(F0 + W0) - Dk - cS‖ ≤ εT) (hres : ‖W0 + Sh‖ ≤ res) (hcanc : cS = -Sh)
    (hdisp : ‖Fx - F0‖ ≤ disp) :
    ‖Fx - Dk‖ ≤ εT + res + disp := by
  subst hcanc
  have hid : Fx - Dk = (Fx - F0) + ((F0 + W0) - Dk - -Sh) - (W0 + Sh) := by abel
  have h1 := norm_sub_le ((Fx - F0) + ((F0 + W0) - Dk - -Sh)) (W0 + Sh)
  have h2 := norm_add_le (Fx - F0) ((F0 + W0) - Dk - -Sh)
  rw [hid]
  linarith

/-- The derivative at 0 of a sum is the sum of the derivatives. -/
private theorem row11_C2_bridge_ring_s_lit3_2_aux_fderiv_sum (V w S : R2 → R2)
    (hV : DifferentiableAt ℝ V 0)
    (hw : DifferentiableAt ℝ w 0)
    (hS : ∀ x, S x = V x + w x) : fderiv ℝ S 0 = fderiv ℝ V 0 + fderiv ℝ w 0 := by
  have hfun : S = fun x ↦ V x + w x := funext hS
  subst hfun
  exact fderiv_fun_add hV hw

/-- Arithmetic: `R_n d ≤ 1/20 + 1/200` from `R_n ≤ ε_T + 1/400`, `d ≤ 2` and `ε_T d ≤ 1/20`. -/
private theorem row11_C2_bridge_ring_s_lit3_2_aux_Rn_d (Rn εT d : ℝ) (hRn : Rn ≤ εT + 1 / 400)
    (hd0 : 0 ≤ d) (hd2 : d ≤ 2)
    (hεT : εT * d ≤ 1 / 20) : Rn * d ≤ 1 / 20 + 1 / 200 := by nlinarith

/-- Arithmetic bound `|Λ| d ≤ L_O + 1.11` on the along-crest coefficient over the window. -/
private theorem row11_C2_bridge_ring_s_lit3_2_aux_Lambda_pt (Λ S E Rn d LO εT : ℝ)
    (hΛ : |Λ| ≤ S + 2 * E + 2 * Rn) (hd0 : 0 ≤ d) (hd2 : d ≤ 2)
    (hS : S * d ≤ LO) (hE : E * d ≤ 1 / 2) (hRn : Rn ≤ εT + 1 / 400)
    (hεT : εT * d ≤ 1 / 20) : |Λ| * d ≤ LO + 111 / 100 := by
  nlinarith

/-- Arithmetic bound `|α| d ≤ 0.805` on the normal coefficient over the window, with zero trace. -/
private theorem row11_C2_bridge_ring_s_lit3_2_aux_alpha_pt (α tr F E Rn d εT : ℝ)
    (hα : |α| ≤ |tr| + F + E + Rn) (htr : tr = 0) (hd0 : 0 ≤ d) (hd2 : d ≤ 2)
    (hF : F * d ≤ 1 / 4) (hE : E * d ≤ 1 / 2) (hRn : Rn ≤ εT + 1 / 400)
    (hεT : εT * d ≤ 1 / 20) : |α| * d ≤ 805 / 1000 := by
  subst htr
  rw [abs_zero, zero_add] at hα
  have h := mul_le_mul_of_nonneg_right hα hd0
  have h' : (F + E + Rn) * d = F * d + E * d + Rn * d := by ring
  rw [h'] at h
  have h5 := row11_C2_bridge_ring_s_lit3_2_aux_Rn_d Rn εT d hRn hd0 hd2 hεT
  linarith

/-- Arithmetic: `I₁ + I₂ ≤ 20/ψ` from `I₁ ≤ (1 + 2·10⁻⁷) L_I`, `I₂ ≤ L_O + 1.11`, `L_I ≤ 13/ψ`,
`L_O ≤ 4`. -/
private theorem row11_C2_bridge_ring_s_lit3_2_aux_total (I1 I2 LI LO ψ : ℝ)
    (hψ0 : 0 < ψ) (hψ1 : ψ ≤ 1)
    (h1 : I1 ≤ (1 + 2e-7) * LI)
    (h2 : I2 ≤ LO + 111 / 100) (hLI : LI ≤ 13 / ψ) (hLO : LO ≤ 4) : I1 + I2 ≤ 20 / ψ := by
  rw [le_div_iff₀ hψ0] at hLI ⊢
  have e : (2e-7 : ℝ) = 2 / 10000000 := by norm_num
  rw [e] at h1
  nlinarith [mul_le_mul_of_nonneg_right h1 hψ0.le, mul_le_mul_of_nonneg_right h2 hψ0.le,
    mul_le_mul_of_nonneg_right hLO hψ0.le, hLI, hψ1]

/-- The integral of a constant `c ≤ 5·10⁻⁷` over an interval of length at most 2 is at most
`10⁻⁶`. -/
private theorem row11_C2_bridge_ring_s_lit3_2_aux_epsJ (c a b : ℝ) (hab : a ≤ b) (hlen : b - a ≤ 2)
    (hc : c ≤ 5e-7) :
    (∫ _u in a..b, c) ≤ 1e-6 := by cas

/-- The frame pairings of an older shear `f^⊥⟨f, ·⟩` with `‖f‖ ≤ 1` against a unit `v` are at most
1, and at most `|⟪f, v^⊥⟫|` in the normal slot. -/
private theorem row11_C2_bridge_ring_s_asm_6_aux_older_shear_le (v f : R2) (hv : ‖v‖ = 1)
    (hf : ‖f‖ ≤ 1) :
    |inner ℝ (ContinuousLinearMap.smulRight (innerSL ℝ f) (Layer.perp f) (Layer.perp v)) v +
        inner ℝ (Layer.perp v) (ContinuousLinearMap.smulRight (innerSL ℝ f) (Layer.perp f) v)| ≤ 1 ∧
      |inner ℝ (Layer.perp v) (ContinuousLinearMap.smulRight (innerSL ℝ f)
          (Layer.perp f) (Layer.perp v))| ≤
          |inner ℝ f (Layer.perp v)| := by
  obtain ⟨hfl, -, -, hlag⟩ := row11_C2_bridge_ring_s_ba_2_aux_perp_inner f v
  obtain ⟨-, hvf, -, -⟩ := row11_C2_bridge_ring_s_ba_2_aux_perp_inner v f
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_smul_left, inner_smul_right]
  rw [hfl, hvf, real_inner_comm f v]
  rw [hv] at hlag
  have hf2 : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
  have hlag' : inner ℝ f v ^ 2 + inner ℝ f (Layer.perp v) ^ 2 ≤ 1 := by nlinarith [hlag]
  have ha : |inner ℝ f v| ≤ 1 := by
    have h := abs_real_inner_le_norm f v; rw [hv, mul_one] at h; exact h.trans hf
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (inner ℝ f v), sq_nonneg (inner ℝ f (Layer.perp v)), hlag']
  · rw [abs_mul]
    calc |inner ℝ f (Layer.perp v)| * |inner ℝ f v| ≤ |inner ℝ f (Layer.perp v)| * 1 :=
          mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ = |inner ℝ f (Layer.perp v)| := mul_one _

/-- Frame bounds for a gradient made of a rotation, a trace, older shears and two errors: the
symmetric pairing is at most `∑|c_j| + 2‖E_k‖ + 2‖R_k‖` and the normal pairing at most
`|tr| + ∑ |c_j| |⟪f_j, e^⊥⟫| + ‖E_k‖ + ‖R_k‖`. -/
private theorem row11_C2_bridge_ring_s_asm_6_aux_strain_bounds (k : ℕ) (e : R2)
    (he : ‖e‖ = 1) (f : ℕ → R2)
    (hf : ∀ j ∈ Finset.range k, ‖f j‖ ≤ 1) (a tr : ℝ) (c : ℕ → ℝ) (Ek Rk D : R2 →L[ℝ] R2)
    (hD : D = a • Tower.Jop + tr • ContinuousLinearMap.id ℝ R2 +
      (∑ j ∈ Finset.range k, c j • ContinuousLinearMap.smulRight
        (innerSL ℝ (f j)) (Layer.perp (f j))) + Ek + Rk) :
    |inner ℝ (D (Layer.perp e)) e + inner ℝ (Layer.perp e) (D e)| ≤ (∑ j ∈ Finset.range k, |c j|) +
        2 * ‖Ek‖ + 2 * ‖Rk‖ ∧
    |inner ℝ (Layer.perp e) (D (Layer.perp e))| ≤
      |tr| + (∑ j ∈ Finset.range k, |c j| * |inner ℝ (f j) (Layer.perp e)|) + ‖Ek‖ + ‖Rk‖ := by
  subst hD
  set S : ℕ → (R2 →L[ℝ] R2) :=
    fun j ↦ ContinuousLinearMap.smulRight (innerSL ℝ (f j)) (Layer.perp (f j))
  have hpe := Tower.frame2D_facts_aux_norm_perp e
  have hpe0 := Tower.frame2D_facts_aux_inner_perp_self e
  rw [he] at hpe
  have hpe1 : ‖Layer.perp e‖ ≤ 1 := hpe.le
  have he1 : ‖e‖ ≤ 1 := he.le
  obtain ⟨hJ1, hJ2⟩ := row11_C2_bridge_ring_s_ba_2_aux_J_drops e
  have hee : inner ℝ (Layer.perp e) (Layer.perp e) = 1 := by
    rw [real_inner_self_eq_norm_sq, hpe, one_pow]
  have hSj : ∀ j ∈ Finset.range k, |inner ℝ (S j (Layer.perp e)) e +
      inner ℝ (Layer.perp e) (S j e)| ≤ 1 ∧
      |inner ℝ (Layer.perp e) (S j (Layer.perp e))| ≤ |inner ℝ (f j) (Layer.perp e)| :=
    fun j hj ↦ row11_C2_bridge_ring_s_asm_6_aux_older_shear_le e (f j) he (hf j hj)
  have hE1 := row11_C2_bridge_ring_s_ba_2_aux_entry_le_opNorm Ek e (Layer.perp e) he1 hpe1
  have hE2 := row11_C2_bridge_ring_s_ba_2_aux_entry_le_opNorm Ek (Layer.perp e) e hpe1 he1
  have hE3 := row11_C2_bridge_ring_s_ba_2_aux_entry_le_opNorm Ek (Layer.perp e)
      (Layer.perp e) hpe1 hpe1
  have hR1 := row11_C2_bridge_ring_s_ba_2_aux_entry_le_opNorm Rk e (Layer.perp e) he1 hpe1
  have hR2 := row11_C2_bridge_ring_s_ba_2_aux_entry_le_opNorm Rk (Layer.perp e) e hpe1 he1
  have hR3 := row11_C2_bridge_ring_s_ba_2_aux_entry_le_opNorm Rk (Layer.perp e)
      (Layer.perp e) hpe1 hpe1
  rw [real_inner_comm (Ek (Layer.perp e)) e] at hE1
  rw [real_inner_comm (Rk (Layer.perp e)) e] at hR1
  have hexpΛ :
      inner ℝ ((a • Tower.Jop + tr • ContinuousLinearMap.id ℝ R2 +
        (∑ j ∈ Finset.range k, c j • S j) + Ek + Rk) (Layer.perp e)) e +
      inner ℝ (Layer.perp e) ((a • Tower.Jop + tr • ContinuousLinearMap.id ℝ R2 +
        (∑ j ∈ Finset.range k, c j • S j) + Ek + Rk) e) =
      a * (inner ℝ (Tower.Jop (Layer.perp e)) e + inner ℝ (Layer.perp e) (Tower.Jop e)) +
        2 * tr * inner ℝ (Layer.perp e) e +
      ((∑ j ∈ Finset.range k, c j * inner ℝ (S j (Layer.perp e)) e) + ∑ j ∈ Finset.range k,
        c j * inner ℝ (Layer.perp e) (S j e)) +
      (inner ℝ (Ek (Layer.perp e)) e + inner ℝ (Layer.perp e) (Ek e)) +
        (inner ℝ (Rk (Layer.perp e)) e + inner ℝ (Layer.perp e) (Rk e)) := by
    simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply,
      ContinuousLinearMap.coe_id', id_eq, inner_add_left, inner_add_right, sum_inner, inner_sum,
        real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hexpα : inner ℝ (Layer.perp e)
      ((a • Tower.Jop + tr • ContinuousLinearMap.id ℝ R2 +
        (∑ j ∈ Finset.range k, c j • S j) + Ek + Rk) (Layer.perp e)) =
      a * inner ℝ (Layer.perp e) (Tower.Jop (Layer.perp e)) +
        tr * inner ℝ (Layer.perp e) (Layer.perp e) +
      (∑ j ∈ Finset.range k, c j * inner ℝ (Layer.perp e) (S j (Layer.perp e))) +
      inner ℝ (Layer.perp e) (Ek (Layer.perp e)) + inner ℝ (Layer.perp e) (Rk (Layer.perp e)) := by
    simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply,
      ContinuousLinearMap.coe_id', id_eq, inner_add_right, inner_sum, real_inner_smul_right]
  have hsumΛ : |(∑ j ∈ Finset.range k, c j * inner ℝ (S j (Layer.perp e)) e) + ∑ j ∈ Finset.range k,
      c j * inner ℝ (Layer.perp e) (S j e)| ≤
      ∑ j ∈ Finset.range k, |c j| := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [← mul_add, abs_mul]
    calc |c j| * |inner ℝ (S j (Layer.perp e)) e + inner ℝ (Layer.perp e) (S j e)| ≤ |c j| * 1 :=
          mul_le_mul_of_nonneg_left (hSj j hj).1 (abs_nonneg _)
      _ = |c j| := mul_one _
  have hsumα : |∑ j ∈ Finset.range k, c j * inner ℝ (Layer.perp e) (S j (Layer.perp e))| ≤
      ∑ j ∈ Finset.range k, |c j| * |inner ℝ (f j) (Layer.perp e)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hSj j hj).2 (abs_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [hexpΛ, hJ1, hpe0, mul_zero, mul_zero, zero_add, zero_add]
    have h1 := abs_le.1 hsumΛ; have h2 := abs_le.1 hE1; have h3 := abs_le.1 hE2; have h4 :=
      abs_le.1 hR1; have h5 := abs_le.1 hR2
    rw [abs_le]; constructor <;> linarith
  · rw [hexpα, hJ2, hee, mul_zero, zero_add, mul_one]
    have h1 := abs_le.1 hsumα; have h3 := abs_le.1 hE3; have h5 := abs_le.1 hR3
    have ht := le_abs_self tr; have ht' := neg_abs_le tr
    rw [abs_le]; constructor <;> linarith

/-- With continuous gradient and nonvanishing continuous wave vector, the frame vectors and frame
pairings are continuous. -/
private theorem row11_C2_bridge_ring_s_pot_6_aux_frame_cont {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    {T : Tower.TowerData g κc Pr}
    (k : ℕ) (a s : ℝ) (D : ℝ → (R2 →L[ℝ] R2)) (hD : ContinuousOn D (Icc a s))
    (hξ : ContinuousOn (T.pl.xi k) (Icc a s)) (hξ0 : ∀ u ∈ Icc a s, T.pl.xi k u ≠ 0) :
    ContinuousOn (T.xiHat k) (Icc a s) ∧ ContinuousOn (T.xiHatPerp k) (Icc a s) ∧
    ContinuousOn (fun u ↦ inner ℝ (D u (T.xiHatPerp k u)) (T.xiHat k u) +
      inner ℝ (T.xiHatPerp k u) (D u (T.xiHat k u))) (Icc a s) ∧
    ContinuousOn (fun u ↦ inner ℝ (T.xiHatPerp k u) (D u (T.xiHatPerp k u))) (Icc a s) := by
  have exiHat : T.xiHat k = fun u ↦ (‖T.pl.xi k u‖)⁻¹ • T.pl.xi k u := funext fun u ↦ rfl
  have hcN : ContinuousOn (fun u ↦ ‖T.pl.xi k u‖) (Icc a s) := hξ.norm
  have hcH : ContinuousOn (T.xiHat k) (Icc a s) := by
    rw [exiHat]; exact (hcN.inv₀ (fun u hu ↦ norm_ne_zero_iff.2 (hξ0 u hu))).smul hξ
  have hcJ : ContinuousOn (T.xiHatPerp k) (Icc a s) := by
    have e : T.xiHatPerp k = fun u ↦ Frame.rotJ (T.xiHat k u) := funext fun u ↦ rfl
    rw [e]
    have hrot : Continuous (Frame.rotJ : R2 → R2) := by
      have : (Frame.rotJ : R2 → R2) = fun v ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(v 1), v 0] := by
        rfl
      rw [this]
      refine (PiLp.continuous_toLp 2 _).comp ?_
      refine continuous_pi (fun i ↦ ?_)
      fin_cases i
      · exact ((PiLp.continuous_apply 2 _ 1)).neg
      · exact (PiLp.continuous_apply 2 _ 0)
    exact hrot.comp_continuousOn hcH
  have hDJ : ContinuousOn (fun u ↦ D u (T.xiHatPerp k u)) (Icc a s) := hD.clm_apply hcJ
  have hDH : ContinuousOn (fun u ↦ D u (T.xiHat k u)) (Icc a s) := hD.clm_apply hcH
  exact ⟨hcH, hcJ, (hDJ.inner hcH).add (hcJ.inner hDH), hcJ.inner hDJ⟩

/-- The frame pairings of the node background gradient are continuous and integrable on the
window. -/
private theorem row11_C2_bridge_ring_s_pot_6_aux_frame_int {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    {T : Tower.TowerData g κc Pr}
    (k : ℕ) (a s : ℝ) (has : a ≤ s) (hD : ContinuousOn (fun u ↦ (T.nbg k u).D u) (Icc a s))
    (hξ : ContinuousOn (T.pl.xi k) (Icc a s)) (hξ0 : ∀ u ∈ Icc a s, T.pl.xi k u ≠ 0) :
    IntervalIntegrable (fun u ↦
        inner ℝ ((T.nbg k u).D u (T.xiHatPerp k u)) (T.xiHat k u) +
          inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHat k u)))
      MeasureTheory.volume a s ∧
    ContinuousOn (fun u ↦
        inner ℝ ((T.nbg k u).D u (T.xiHatPerp k u)) (T.xiHat k u) +
          inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHat k u)))
      (Icc a s) ∧
    IntervalIntegrable (fun u ↦ inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHatPerp k u)))
      MeasureTheory.volume a s ∧
    ContinuousOn (fun u ↦ inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHatPerp k u))) (Icc a s) ∧
    IntervalIntegrable (fun u ↦ |inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHatPerp k u))|)
      MeasureTheory.volume a s ∧
    IntervalIntegrable (fun u ↦
        |inner ℝ ((T.nbg k u).D u (T.xiHatPerp k u)) (T.xiHat k u) +
            inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHat k u))|)
      MeasureTheory.volume a s := by
  obtain ⟨-, -, hΛ, hα⟩ := row11_C2_bridge_ring_s_pot_6_aux_frame_cont (T := T) k a s
      (fun u ↦ (T.nbg k u).D u) hD hξ hξ0
  refine ⟨hΛ.intervalIntegrable_of_Icc has, hΛ, hα.intervalIntegrable_of_Icc has, hα, ?_, ?_⟩
  · exact (continuous_abs.comp_continuousOn hα).intervalIntegrable_of_Icc has
  · exact (continuous_abs.comp_continuousOn hΛ).intervalIntegrable_of_Icc has

/-- For a dressed recipe the accumulated stretching `∫μ` is continuous on the window. -/
private theorem row11_C2_bridge_ring_s_pot_6_aux_imu_cont {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    {R : Layer.NodeRecipeKin κ M B} {εr : ℝ} (hD : Layer.DressHyp R εr) (hτ : B.tIn ≤ B.τ) :
    ContinuousOn B.imu (Icc B.tIn B.τ) := by
  have e : B.imu = fun t ↦ ∫ x in B.tIn..t, B.mu x := funext fun t ↦ rfl
  have hint : MeasureTheory.IntegrableOn B.mu (Set.uIcc B.tIn B.τ) MeasureTheory.volume :=
    (intervalIntegrable_iff' (μ := MeasureTheory.volume)).1 hD.mu_int
  have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume) hint
  rw [Set.uIcc_of_le hτ] at h
  rw [e]; exact h

/-- The shear of layer `k`, written through the recipe as `sgn · e^(-∫μ) R.Omega`, is continuous and
`|Ω|` is integrable. -/
private theorem row11_C2_bridge_ring_s_pot_6_aux_Omega_int {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    {T : Tower.TowerData g κc Pr}
    (k : ℕ) (a s : ℝ) (R : Layer.NodeRecipeKin κc (T.pl.P k).M (T.nbg k s))
    (hΩid : ∀ t' ∈ Icc (T.pl.tIn k) s, T.pl.Omega k t' =
      Tower.TowerData.sgnAmp * Real.exp (-(T.nbg k s).imu t') *
        R.Omega (T.pl.P k).N (Layer.ramp Pr (T.nbg k s) (T.pl.N (k - 1))) (T.pl.P k).thetaSeed t')
    (hΩc : ContinuousOn (fun u ↦
      R.Omega (T.pl.P k).N (Layer.ramp Pr (T.nbg k s) (T.pl.N (k - 1)))
      (T.pl.P k).thetaSeed u) (Icc a s))
    (himu : ContinuousOn (T.nbg k s).imu (Icc (T.pl.tIn k) s))
    (ha : T.pl.tIn k ≤ a) (has : a ≤ s) :
    ContinuousOn (T.pl.Omega k) (Icc a s) ∧
    IntervalIntegrable (fun u ↦ |T.pl.Omega k u|) MeasureTheory.volume a s := by
  have hsub : Icc a s ⊆ Icc (T.pl.tIn k) s := Icc_subset_Icc_left ha
  have hexp : ContinuousOn (fun t' ↦ Real.exp (-(T.nbg k s).imu t')) (Icc a s) :=
    Real.continuous_exp.comp_continuousOn ((himu.mono hsub).neg)
  have hprod : ContinuousOn (fun t' ↦ Tower.TowerData.sgnAmp * Real.exp (-(T.nbg k s).imu t') *
      R.Omega (T.pl.P k).N (Layer.ramp Pr (T.nbg k s) (T.pl.N (k - 1))) (T.pl.P k).thetaSeed
        t') (Icc a s) :=
    (continuousOn_const.mul hexp).mul hΩc
  have hΩ : ContinuousOn (T.pl.Omega k) (Icc a s) :=
    hprod.congr (fun t' ht' ↦ hΩid t' (hsub ht'))
  exact ⟨hΩ, (continuous_abs.comp_continuousOn hΩ).intervalIntegrable_of_Icc has⟩

/-- `∫ |f| ≤ C L_I` when `|f| ≤ C φ` with `∫ φ = L_I`. -/
private theorem row11_C2_bridge_ring_s_pr_1_aux_B1 (g φ f : ℝ → ℝ) (a b C LI : ℝ)
    (hab : a ≤ b) (hC : 0 ≤ C)
    (hg0 : g a = 0)
    (hmono : MonotoneOn g (Icc a b)) (hderiv : ∀ u ∈ Icc a b, HasDerivWithinAt g (φ u) (Icc a b) u)
    (hgb : g b ≤ LI)
    (hf : ∀ u ∈ Icc a b, |f u| ≤ C * φ u) : (∫ u in a..b, |f u|) ≤ C * LI := by
  have hLI : 0 ≤ LI := by
    have := hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    linarith
  rcases hab.eq_or_lt with heq | hlt
  · subst heq; simp only [intervalIntegral.integral_same, ge_iff_le]; positivity
  have hφ0 : ∀ u ∈ Icc a b, 0 ≤ φ u := by
    intro u hu
    have h1 := (hderiv u hu).derivWithin (uniqueDiffOn_Icc hlt u hu)
    rw [← h1]; exact hmono.derivWithin_nonneg
  have hcont : ContinuousOn g (Icc a b) := fun u hu ↦ (hderiv u hu).continuousWithinAt
  have hdAt : ∀ u ∈ Ioo a b, HasDerivAt g (φ u) u :=
    fun u hu ↦ (hderiv u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hφint : IntegrableOn φ (Ioc a b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hdAt (fun u hu ↦
      hφ0 u (Ioo_subset_Icc_self hu))
  have hφi : IntervalIntegrable φ volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hφint
  have hFTC : (∫ u in a..b, φ u) = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont
      (fun u hu ↦ (hdAt u hu).hasDerivWithinAt) hφi
  by_cases hfi : IntervalIntegrable (fun u ↦ |f u|) volume a b
  · calc (∫ u in a..b, |f u|) ≤ ∫ u in a..b, C * φ u :=
          intervalIntegral.integral_mono_on hab hfi (hφi.const_mul C) (fun u hu ↦ hf u hu)
      _ = C * (g b - g a) := by rw [intervalIntegral.integral_const_mul, hFTC]
      _ ≤ C * LI := by rw [hg0, sub_zero]; exact mul_le_mul_of_nonneg_left hgb hC
  · rw [intervalIntegral.integral_undef hfi]; positivity

/-- `∫_a^b |f| ≤ B` when `|f| (b - a) ≤ B` pointwise. -/
private theorem row11_C2_bridge_ring_s_pr_1_aux_B2 (f : ℝ → ℝ) (a b B : ℝ)
    (hab : a ≤ b) (hB : 0 ≤ B)
    (h : ∀ u ∈ Icc a b, |f u| * (b - a) ≤ B) : (∫ u in a..b, |f u|) ≤ B := by
  rcases hab.eq_or_lt with heq | hlt
  · subst heq; simp only [intervalIntegral.integral_same]; exact hB
  have hpos : 0 < b - a := sub_pos.2 hlt
  have hbd : ∀ u ∈ Set.uIoc a b, ‖|f u|‖ ≤ B / (b - a) := by
    intro u hu
    rw [Set.uIoc_of_le hab] at hu
    rw [Real.norm_eq_abs, abs_abs, le_div_iff₀ hpos]
    exact h u (Ioc_subset_Icc_self hu)
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne'] at hn
  exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hn)

/-- With `c = e^μ` and `Ω = sgn · e^(-μ) Ω_R`, `c Ω = -Ω_R`. -/
private theorem row11_C2_bridge_ring_s_pr_2_aux_conj_id (c Ω ΩR μ : ℝ) (hc : c = Real.exp μ)
    (hΩ : Ω = Tower.TowerData.sgnAmp * Real.exp (-μ) * ΩR) : c * Ω = -ΩR := by
  have he : Real.exp μ * Real.exp (-μ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hc, hΩ]; unfold Tower.TowerData.sgnAmp; linear_combination (-ΩR) * he

/-- With `|μ| ≤ 10⁻⁷`, `|Ω| ≤ (1 + 2·10⁻⁷) |c Ω|`. -/
private theorem row11_C2_bridge_ring_s_pr_2_aux_Omega_abs (c Ω ΩR μ : ℝ) (hc : c = Real.exp μ)
    (hΩ : Ω = Tower.TowerData.sgnAmp * Real.exp (-μ) * ΩR) (hμ : |μ| ≤ 1e-7) : |Ω| ≤
      (1 + 2e-7) * |c * Ω| := by
  rw [row11_C2_bridge_ring_s_pr_2_aux_conj_id c Ω ΩR μ hc hΩ, abs_neg, hΩ]
  unfold Tower.TowerData.sgnAmp
  rw [abs_mul, abs_mul, Real.abs_exp, show |(-1 : ℝ)| = 1 by norm_num, one_mul]
  have hx : |(-μ)| ≤ 1 := by rw [abs_neg]; linarith
  have h2 := Real.abs_exp_sub_one_le hx
  rw [abs_neg] at h2
  have h3 : Real.exp (-μ) ≤ 1 + 2e-7 := by have := (abs_le.1 h2).2; linarith
  exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

/-- Arithmetic: `ε_T d ≤ 1/20` from `ε_T d (10/ψ) ≤ 1/2` and `ψ ≤ 1`. -/
private theorem row11_C2_bridge_ring_s_pr_2_aux_epsT (εT d ψ : ℝ) (hψ0 : 0 < ψ) (hψ1 : ψ ≤ 1)
    (hε : 0 ≤ εT) (hd : 0 ≤ d)
    (h : εT * d * (10 / ψ) ≤ 1 / 2) : εT * d ≤ 1 / 20 := by
  have h10 : 10 ≤ 10 / ψ := by rw [le_div_iff₀ hψ0]; nlinarith
  have hx : 0 ≤ εT * d := mul_nonneg hε hd
  nlinarith [mul_le_mul_of_nonneg_left h10 hx]

/-- The residual shear term `C_sh (log N)^(C_sh) σ N^(-3β/2)` is at most `1/800` once
`4800 (log N)^(|C_sh|+1) ≤ N^(β/2)`. -/
private theorem row11_C2_bridge_ring_s_pr_2_aux_resid_small (Csh N β σ G : ℝ) (hN : 0 < N)
    (hL1 : 1 ≤ Real.log N)
    (hCL : |Csh| ≤ Real.log N) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 6 * N ^ (β / 2) * G ^ 2) (hG0 : 0 ≤ G)
    (hG : G ≤ N ^ (β / 4))
    (hpoly : 4800 * Real.log N ^ (|Csh| + 1) ≤ N ^ (β / 2)) :
    Csh * Real.log N ^ Csh * σ * N ^ (-(3 * β / 2)) ≤ 1 / 800 := by
  set L := Real.log N
  have hL0 : 0 < L := by linarith
  have hA : Csh * L ^ Csh ≤ L ^ (|Csh| + 1) := by
    have h1 : Csh * L ^ Csh ≤ |Csh| * L ^ |Csh| := by
      calc Csh * L ^ Csh ≤ |Csh * L ^ Csh| := le_abs_self _
        _ = |Csh| * L ^ Csh := by rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hL0 _)]
        _ ≤ |Csh| * L ^ |Csh| :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self _)) (abs_nonneg _)
    calc _ ≤ |Csh| * L ^ |Csh| := h1
      _ ≤ L * L ^ |Csh| := mul_le_mul_of_nonneg_right hCL (Real.rpow_nonneg hL0.le _)
      _ = L ^ (|Csh| + 1) := by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
  have hG2 : G ^ 2 ≤ N ^ (β / 2) := by
    calc G ^ 2 ≤ (N ^ (β / 4)) ^ 2 := pow_le_pow_left₀ hG0 hG 2
      _ = N ^ (β / 4 * (2 : ℕ)) := (Real.rpow_mul_natCast hN.le _ 2).symm
      _ = N ^ (β / 2) := by congr 1; push_cast; ring
  have hσ' : σ ≤ 6 * N ^ β := by
    calc σ ≤ 6 * N ^ (β / 2) * G ^ 2 := hσ
      _ ≤ 6 * N ^ (β / 2) * N ^ (β / 2) := mul_le_mul_of_nonneg_left hG2 (by positivity)
      _ = 6 * N ^ (β / 2 + β / 2) := by rw [mul_assoc, ← Real.rpow_add hN]
      _ = 6 * N ^ β := by congr 1; congr 1; ring
  have hNe : 0 ≤ N ^ (-(3 * β / 2)) := Real.rpow_nonneg hN.le _
  have hprod : N ^ (β / 2) * N ^ (-(β / 2)) = 1 := by
    rw [← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero]
  have hLc : L ^ (|Csh| + 1) ≤ N ^ (β / 2) / 4800 := by rw [le_div_iff₀ (by norm_num)]; linarith
  calc Csh * L ^ Csh * σ * N ^ (-(3 * β / 2)) ≤
        L ^ (|Csh| + 1) * (6 * N ^ β) * N ^ (-(3 * β / 2)) := by
        apply mul_le_mul_of_nonneg_right _ hNe
        exact mul_le_mul hA hσ' hσ0 (Real.rpow_nonneg hL0.le _)
    _ = 6 * L ^ (|Csh| + 1) * (N ^ β * N ^ (-(3 * β / 2))) := by ring
    _ = 6 * L ^ (|Csh| + 1) * N ^ (-(β / 2)) := by
        rw [← Real.rpow_add hN, show β + -(3 * β / 2) = -(β / 2) by ring]
    _ ≤ 6 * (N ^ (β / 2) / 4800) * N ^ (-(β / 2)) := by
        have h0 : 0 ≤ N ^ (-(β / 2)) := Real.rpow_nonneg hN.le _
        nlinarith [hLc, h0]
    _ = 6 / 4800 * (N ^ (β / 2) * N ^ (-(β / 2))) := by ring
    _ = 1 / 800 := by rw [hprod]; norm_num

/-- The displacement term `8 G³ N^(-2+9β/4)` is at most `1/800` for `N ≥ 6400` and `G ≤ N^(β/4)`. -/
private theorem row11_C2_bridge_ring_s_pr_2_aux_disp_small (N β G : ℝ) (hN : 6400 ≤ N) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 80)
    (hG0 : 0 ≤ G) (hG : G ≤ N ^ (β / 4)) : 8 * G ^ 3 * N ^ (-2 + 9 / 4 * β) ≤ 1 / 800 := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hG3 : G ^ 3 ≤ N ^ (3 * β / 4) := by
    calc G ^ 3 ≤ (N ^ (β / 4)) ^ 3 := pow_le_pow_left₀ hG0 hG 3
      _ = N ^ (β / 4 * (3 : ℕ)) := (Real.rpow_mul_natCast hN0.le _ 3).symm
      _ = N ^ (3 * β / 4) := by congr 1; push_cast; ring
  have h1 : G ^ 3 * N ^ (-2 + 9 / 4 * β) ≤ N⁻¹ := by
    calc G ^ 3 * N ^ (-2 + 9 / 4 * β) ≤ N ^ (3 * β / 4) * N ^ (-2 + 9 / 4 * β) :=
          mul_le_mul_of_nonneg_right hG3 (Real.rpow_nonneg hN0.le _)
      _ = N ^ (-2 + 3 * β) := by rw [← Real.rpow_add hN0]; congr 1; ring
      _ ≤ N ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N⁻¹ := Real.rpow_neg_one N
  have h2 : N⁻¹ ≤ (6400 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN
  calc 8 * G ^ 3 * N ^ (-2 + 9 / 4 * β) = 8 * (G ^ 3 * N ^ (-2 + 9 / 4 * β)) := by ring
    _ ≤ 8 * (6400 : ℝ)⁻¹ := by nlinarith [h1.trans h2]
    _ = 1 / 800 := by norm_num

/-- The node background gradient of layer `k` is a model gradient `D_k` up to `ε_T`, the residual
shear and `8 P³ ‖x_k - x_c‖`, given that `D Vlt (k + 1)` at the centre is `D_k` plus the scaled
shear of layer `k` up to `ε_T`. -/
private theorem row11_C2_bridge_ring_s_pr_2_aux_decomp {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (K : KOp) (χ₀ : R2 → ℝ)
    (T : TowerData g κc Pr) (Cr : ℝ → ℝ) (k : ℕ) (hk : k ≠ 0) (s : ℝ) (hNpos : 0 < T.pl.N k)
    (R : Layer.NodeRecipeKin κc (T.pl.P k).M (T.nbg k s)) (tv Csh : ℝ) (Csz : ℕ → ℝ)
    (hSO : Layer.StageOutputRing K Pr (T.pl.P k) (T.nbg k s) R (T.pl.N (k - 1)) χ₀
      tv (T.pl.t k) Csz Csh)
    (hσ : Layer.sigmaNext κc Pr (T.pl.P k) R (T.pl.N (k - 1)) (T.pl.t k) = T.pl.sigmaFlat k)
    (hxiN : ∀ u ∈ Icc (T.pl.tIn k) s, R.xiN u = T.pl.xiN k u)
    (htk : T.pl.tIn (k + 1) = T.pl.t k) (htin : T.pl.tIn k ≤ T.pl.t k)
    (hdiff : ∀ u ∈ Icc (T.pl.tIn (k + 1)) s, ∀ δ : R2, ‖δ‖ ≤
      T.pl.N k ^ (-2 + 9 / 4 * (T.pl.P k).β) →
      DifferentiableAt ℝ (Layer.vLayer K Pr (T.pl.P k) R (T.pl.N (k - 1)) χ₀ u) δ)
    (huL : ∀ t' ∈ Icc (T.pl.tIn k) s, ∀ x,
      T.pl.uL k t' x = Layer.vLayer K Pr (T.pl.P k) R (T.pl.N (k - 1)) χ₀ t' (x - T.nodeRel k t'))
    (hΩid : ∀ t' ∈ Icc (T.pl.tIn k) s, T.pl.Omega k t' =
      Tower.TowerData.sgnAmp * Real.exp (-(T.nbg k s).imu t') *
        R.Omega (T.pl.P k).N (Layer.ramp Pr (T.nbg k s) (T.pl.N (k - 1))) (T.pl.P k).thetaSeed t')
    (hcf : ∀ u ∈ Icc (T.pl.t k) s, T.conjFactor k u = Real.exp ((T.nbg k s).imu u))
    (hV : ∀ u ∈ Icc (T.pl.tIn k) s,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N k ^ (-2 + 9 / 4 * (T.pl.P k).β)),
        DifferentiableAt ℝ (T.Vlt k u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt k u)) x ∧
        ‖fderiv ℝ (T.Vlt k u) x‖ ≤ 4 * T.gaugeL Cr k ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt k u)) x‖ ≤
          8 * T.gaugeL Cr k ^ 3)
    (hcont : ∀ u ∈ Icc (T.pl.t k) s, ‖T.nodeRel k u‖ ≤ T.pl.N k ^ (-2 + 9 / 4 * (T.pl.P k).β))
    (u : ℝ) (hu : u ∈ Icc (T.pl.t k) s) (Dk : R2 →L[ℝ] R2) (εT : ℝ)
    (h4 : ‖fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk -
        (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T.pl.xi k u)))
          (Layer.perp (Tower.unitVec (T.pl.xi k u)))‖ ≤ εT) :
    ‖(T.nbg k u).D u - Dk‖ ≤ εT + Csh * Real.log (T.pl.N k) ^ Csh * T.pl.sigmaFlat k * T.pl.N k ^
      (-(3 * (T.pl.P k).β / 2)) +
      8 * T.gaugeL Cr k ^ 3 * ‖T.nodeRel k u‖ := by
  set ρk : ℝ := T.pl.N k ^ (-2 + 9 / 4 * (T.pl.P k).β)
  set v := Layer.vLayer K Pr (T.pl.P k) R (T.pl.N (k - 1)) χ₀ u with hv
  have hu0 : u ∈ Icc (T.pl.tIn k) s := ⟨htin.trans hu.1, hu.2⟩
  have hu' : u ∈ Icc (T.pl.tIn (k + 1)) s := by rw [htk]; exact hu
  have hρ0 : 0 ≤ ρk := Real.rpow_nonneg hNpos.le _
  have hpark : T.pl.t k ≤ T.pl.tIn (k + 1) := le_of_eq htk.symm
  have htin' : T.pl.tIn k ≤ T.pl.tIn (k + 1) := htin.trans hpark
  have hD : (T.nbg k u).D u = fderiv ℝ (T.Vlt k u) (T.nodeRel k u) :=
    row11_Lnode_ring_s_unq_2_aux_D T k u hu0.1
  have hVsucc : T.Vlt (k + 1) u = fun x ↦ T.Vlt k u x + T.pl.uL k u x := by
    funext x; unfold Tower.TowerData.Vlt; rw [Finset.sum_range_succ]; abel
  have hx0 : (0 : R2) ∈ Metric.closedBall (0 : R2) (2 * ρk) := by
    rw [Metric.mem_closedBall, dist_self]; positivity
  have hV0 := hV u hu0 0 hx0
  have huL' : ∀ x, T.pl.uL k u x = v (x - T.nodeRel k u) := fun x ↦ by rw [huL u hu0]
  have hδ : ‖-T.nodeRel k u‖ ≤ ρk := by rw [norm_neg]; exact hcont u hu
  have hvd : DifferentiableAt ℝ v (-T.nodeRel k u) := hdiff u hu' _ hδ
  obtain ⟨huLd, hW0⟩ := row11_C2_bridge_ring_s_lit3_2_aux_fderiv_translate v (T.pl.uL k u)
      (T.nodeRel k u) huL' hvd
  have hF1 : fderiv ℝ (T.Vlt (k + 1) u) 0 = fderiv ℝ (T.Vlt k u) 0 +
      fderiv ℝ v (-T.nodeRel k u) := by
    rw [← hW0]
    exact row11_C2_bridge_ring_s_lit3_2_aux_fderiv_sum (T.Vlt k u) (T.pl.uL k u)
        (T.Vlt (k + 1) u) hV0.1 huLd
      (fun x ↦ congrFun hVsucc x)
  have hres :=
    (row11_Lnode_parked_ring_s_ba_2_aux_residShear K χ₀ T k hk s htin' R tv Csh Csz hSO hσ
        hxiN hdiff u hu'
    (-T.nodeRel k u) hδ).2
  have hcΩ : T.conjFactor k u * T.pl.Omega k u =
      -R.Omega (T.pl.P k).N (Layer.ramp Pr (T.nbg k s) (T.pl.N (k - 1))) (T.pl.P k).thetaSeed u :=
    row11_C2_bridge_ring_s_pr_2_aux_conj_id _ _ _ _ (hcf u hu) (hΩid u hu0)
  have hcanc := row11_C2_bridge_ring_s_ba_2_aux_own_shear_cancels (T.pl.xi k u) _ _ _ hcΩ
  have hdisp : ‖fderiv ℝ (T.Vlt k u) (T.nodeRel k u) - fderiv ℝ (T.Vlt k u) 0‖ ≤
      8 * T.gaugeL Cr k ^ 3 * ‖T.nodeRel k u‖ :=
    row11_C2_bridge_ring_s_lit3_2_aux_fderiv_lip (T.Vlt k u) (2 * ρk) (8 * T.gaugeL Cr k ^ 3)
      (by positivity)
      (fun y hy ↦ ⟨(hV u hu0 y hy).2.1, (hV u hu0 y hy).2.2.2⟩) (T.nodeRel k u)
        (by linarith [hcont u hu])
  rw [hD]
  rw [hF1] at h4
  exact row11_C2_bridge_ring_s_lit3_2_aux_remainder _ _ _ _ _ _ _ _ _ h4 hres hcanc hdisp

/-- The `C²` bridge between consecutive layers: above a threshold, the frame coefficients of the
node background of layer `k` along the window of layer `k + 1` integrate to at most `20/ψ₀(k + 1)`
and `0.9`, they are continuous and integrable, and the jet tolerances integrate to at most
`10⁻⁶`. -/
theorem row11_C2_bridge_ring :
    ∃ thr : ℝ → ℝ, ∀ (T : Tower.TowerData g κc Pr) (Cε : ℝ → ℝ) (k : ℕ) (s : ℝ), 1 ≤ k →
    T.pl.tIn k ≤ T.pl.t k → T.pl.tIn (k + 1) = T.pl.t k →
    T.pl.t k ≤ s →
    0 ≤ T.pl.t k → s - T.pl.t k ≤ 2 →
    (0 < (T.pl.P k).β ∧ (T.pl.P k).β ≤ 1 / 80) →
    (0 < (T.pl.P (k + 1)).β ∧ (T.pl.P (k + 1)).β ≤ 1 / 80) →
    thr (T.pl.P k).β ≤ T.pl.N k → thr (T.pl.P (k + 1)).β ≤ T.pl.N (k + 1) →
    T.gaugeL Cr k ≤ T.pl.N k ^ ((T.pl.P k).β / 4) → T.gaugeL Cr (k + 1) ≤
      T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 4) →
    (T.pl.P k).psi0 ≤ 1 → T.pl.psi0 (k + 1) ≤ 1 →
    (∀ (R : Layer.NodeRecipeKin κc (T.pl.P k).M (T.nbg k s)), T.IsKinOnRing k s R →
      (∃ Kc : Layer.S4Const, Layer.RecipeHyp (T.pl.P k) R Kc (T.pl.N (k - 1)) (Cr (T.pl.P k).β)) →
      (∃ ε : ℝ, ε ≤ 1e-5 ∧ Layer.DressHyp R ε) →
      Tower.IsDualTransported (fun u ↦ (T.nbg k u).D u) (Icc (T.pl.tIn k) s) (T.pl.xi k) →
      T.StageSizesAtRing K hK χ₀ hχ Cr k s → (∀ u ∈ Icc (T.pl.tIn k) s, T.pl.H2m k u) →
      (∀ u ∈ Icc (T.pl.t k) s, T.conjFactor k u = Real.exp ((T.nbg k s).imu u)) →
      (∀ u ∈ Icc (T.pl.tIn k) s,
        ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N k ^ (-2 + 9 / 4 * (T.pl.P k).β)),
        DifferentiableAt ℝ (T.Vlt k u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt k u)) x ∧
        ‖fderiv ℝ (T.Vlt k u) x‖ ≤ 4 * T.gaugeL Cr k ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt k u)) x‖ ≤
          8 * T.gaugeL Cr k ^ 3) →
      (∀ u ∈ Icc (T.pl.t k) s, ‖T.nodeRel k u‖ ≤ T.pl.N k ^ (-2 + 9 / 4 * (T.pl.P k).β)) →
      T.NodeKinematics k s →
      (Real.exp 1 ≤ T.pl.N k ∧ 1 ≤ T.gaugeL Cr k ∧ 0 < T.pl.sigmaFlat k ∧
        1 ≤ T.pl.sigmaFlat k * T.pl.N k ∧
        0 < T.pl.psi0 k ∧ 0 < T.pl.psi0 (k + 1) ∧
        T.pl.sigmaFlat k ≤ 6 * T.pl.N k ^ ((T.pl.P k).β / 2) * T.gaugeL Cr k ^ 2 ∧
        (T.pl.psi0 k)⁻¹ ≤ T.gaugeL Cr k ∧
        (T.pl.psi0 (k + 1))⁻¹ ≤ T.pl.N k ^ ((T.pl.P k).β / 2) * T.gaugeL Cr k) →
      ∀ εT εN LO LI : ℝ, 0 ≤ εT → 0 ≤ εN → 0 ≤ LO → 0 ≤ LI →
        (∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt (T.pl.xi k)
            (-(ContinuousLinearMap.adjoint (Dk u)) (T.pl.xi k u)) (Icc (T.pl.t k) s) u) ∧
          (∀ u ∈ Icc (T.pl.t k) s, Dk u = (deriv T.pl.ψ u) • Tower.Jop +
            (trk u) • ContinuousLinearMap.id ℝ R2 +
            (∑ j ∈ Finset.range k, (T.conjFactor j u * T.pl.Omega j u) •
              ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi j u)))
                (Layer.perp (Tower.unitVec (T.pl.xi j u)))) + Ek u) ∧
          (∀ u ∈ Icc (T.pl.t k) s, ‖Ek u‖ * (s - T.pl.t k) ≤ 1 / 2) ∧
          (∀ u ∈ Icc (T.pl.t k) s, ‖fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk u -
            (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
              (innerSL ℝ (Tower.unitVec (T.pl.xi k u)))
                (Layer.perp (Tower.unitVec (T.pl.xi k u)))‖ ≤ εT) ∧
          (∀ u ∈ Icc (T.pl.t k) s, |inner ℝ (Tower.unitVec (T.pl.xi k u))
            ((fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk u -
            (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
              (innerSL ℝ (Tower.unitVec (T.pl.xi k u))) (Layer.perp (Tower.unitVec (T.pl.xi k u))))
            (Layer.perp (Tower.unitVec (T.pl.xi k u))))| ≤ εN) ∧
          (∀ u ∈ Icc (T.pl.t k) s, trk u = 0)) →
        εT * (s - T.pl.t k) * (T.pl.P k).gammaStar ≤ 1 / 2 →
        (∀ u ∈ Icc (T.pl.t k) s, (∑ j ∈ Finset.range k,
          |T.conjFactor j u * T.pl.Omega j u|) * (s - T.pl.t k) ≤ LO) →
        (∃ Λk : ℝ → ℝ, Λk (T.pl.t k) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t k) s) ∧
          (∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt Λk |T.conjFactor k u *
            T.pl.Omega k u| (Icc (T.pl.t k) s) u) ∧ Λk s ≤ LI) →
        LO ≤ 4 → LI ≤ 13 / (T.pl.P (k + 1)).psi0 →
        εN * (s - T.pl.t k) * (1 + LO + LI) * (T.pl.P k).gammaStar ≤ 1 / 16 →
        (∀ u ∈ Icc (T.pl.t k) s, (∑ j ∈ Finset.range k, |T.conjFactor j u * T.pl.Omega j u| *
          |inner ℝ (Tower.unitVec (T.pl.xi j u)) (Layer.perp (Tower.unitVec (T.pl.xi k u)))|) * (s -
              T.pl.t k) ≤ 1 / 4) →
        (∀ u ∈ Icc (T.pl.t k) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN k u‖ ∧
              ‖T.pl.xiN k u‖ ≤ 6.5 / (T.pl.P k).psi0) →
      (∑ j ∈ Finset.range (k + 1), T.epsJRing Cε j * T.pl.sigmaFlat j) ≤ 5e-7 →
      (T.pl.tIn (k + 1) ≤ s →
        IntervalIntegrable (fun u ↦ |T.pl.Omega k u|) MeasureTheory.volume (T.pl.tIn (k + 1)) s ∧
        IntervalIntegrable (fun u ↦
          inner ℝ ((T.nbg k u).D u (T.xiHatPerp k u)) (T.xiHat k u) +
              inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHat k u)))
          MeasureTheory.volume (T.pl.tIn (k + 1)) s ∧
        (∫ u in (T.pl.tIn (k + 1))..s, (|T.pl.Omega k u| +
          |inner ℝ ((T.nbg k u).D u (T.xiHatPerp k u)) (T.xiHat k u) +
              inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHat k u))|))
            ≤ 20 / T.pl.psi0 (k + 1) ∧
        IntervalIntegrable (fun u ↦ inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHatPerp k u)))
          MeasureTheory.volume (T.pl.tIn (k + 1)) s ∧
        ContinuousOn (fun u ↦ inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHatPerp k u)))
              (Icc (T.pl.tIn (k + 1)) s) ∧
        (∫ u in (T.pl.tIn (k + 1))..s,
              |inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHatPerp k u))|) ≤ 0.9 ∧
        (∫ _ in (T.pl.tIn (k + 1))..s, ∑ j ∈ Finset.range (k + 1),
              T.epsJRing Cε j * T.pl.sigmaFlat j) ≤ 1e-6)) := by
  refine ⟨fun β ↦ if hb : 0 < β then
      max (max (Real.exp (max 2 |CshRingOf g K hK Pr β (Cr β) χ₀ hχ|)) (2 / g.r₀ + 1))
        (max 6400 (Classical.choose
          (Layer.polylog_absorb 4800 (|CshRingOf g K hK Pr β (Cr β) χ₀ hχ| + 1)
            (β / 2) (by positivity))))
    else 0, ?_⟩
  intro T Cε k s hk1 hera htk hts ht0 hlen hβ _hβ1 hthr _hthr1 hGq _hGq1 hψk1 hψk1' R _ hRH hdress
      hxiT hsz hH2 hcf hV hcont hNK
    hGA εT εN LO LI hεT0 _hεN0 hLO0 _hLI0 hT12 hεTγ hLO hΛk hLO4 hLI13 _hεN hfan _hwin hεJ
  have hk0 : k ≠ 0 := by omega
  simp only [dite_eq_left hβ.1] at hthr
  set Csh : ℝ := CshRingOf g K hK Pr (T.pl.P k).β (Cr (T.pl.P k).β) χ₀ hχ
  obtain ⟨hNe, hG1, hσ0, _hσN, hψ0, hψ1, hσle, _hψ0le, _hψ1le⟩ := hGA
  have hNpos : 0 < T.pl.N k := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ T.pl.N k := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hG0 : 0 ≤ T.gaugeL Cr k := by linarith
  have hthrE : Real.exp (max 2 |Csh|) ≤ T.pl.N k :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hthr
  have hthrR : 2 / g.r₀ + 1 ≤ T.pl.N k := ((le_max_right _ _).trans (le_max_left _ _)).trans hthr
  have hthr64 : (6400 : ℝ) ≤ T.pl.N k := ((le_max_left _ _).trans (le_max_right _ _)).trans hthr
  have hthrP := ((le_max_right _ _).trans (le_max_right _ _)).trans hthr
  have hlog : max 2 |Csh| ≤ Real.log (T.pl.N k) := by
    have h := Real.log_le_log (Real.exp_pos _) hthrE
    rwa [Real.log_exp] at h
  have hL1 : 1 ≤ Real.log (T.pl.N k) := by linarith [(le_max_left _ _).trans hlog]
  have hLC : |Csh| ≤ Real.log (T.pl.N k) := (le_max_right _ _).trans hlog
  have hpoly : 4800 * Real.log (T.pl.N k) ^ (|Csh| + 1) ≤ T.pl.N k ^ ((T.pl.P k).β / 2) :=
    Classical.choose_spec (Layer.polylog_absorb 4800 (|Csh| + 1) ((T.pl.P k).β / 2)
      (by linarith [hβ.1])) _ hthrP
  have hres_small : Csh * Real.log (T.pl.N k) ^ Csh * T.pl.sigmaFlat k * T.pl.N k ^
      (-(3 * (T.pl.P k).β / 2)) ≤ 1 / 800 :=
    row11_C2_bridge_ring_s_pr_2_aux_resid_small Csh (T.pl.N k) (T.pl.P k).β (T.pl.sigmaFlat k)
      (T.gaugeL Cr k) hNpos hL1 hLC
      hσ0.le hσle hG0 hGq hpoly
  have hdisp_small : 8 * T.gaugeL Cr k ^ 3 * T.pl.N k ^ (-2 + 9 / 4 * (T.pl.P k).β) ≤ 1 / 800 :=
    row11_C2_bridge_ring_s_pr_2_aux_disp_small (T.pl.N k) (T.pl.P k).β (T.gaugeL Cr k) hthr64
      hβ.1 hβ.2 hG0 hGq
  have htin : T.pl.tIn k ≤ T.pl.tIn (k + 1) := by rw [htk]; exact hera
  have h0 : 0 ≤ T.pl.tIn (k + 1) := by rw [htk]; exact ht0
  have hs0 : T.pl.tIn k ≤ s := hera.trans hts
  have hd0 : 0 ≤ s - T.pl.t k := sub_nonneg.2 hts
  obtain ⟨R'', hkin'', tv, hSO, hσ'', hΩ'', -, -, huL, hsmooth''⟩ := hsz
  have hxiN'' : ∀ u ∈ Icc (T.pl.tIn k) s, R''.xiN u = T.pl.xiN k u :=
    fun u hu ↦ (hkin''.xiN_eq u hu).symm
  obtain ⟨Kc, hRH'⟩ := hRH
  have hNsmall : (T.pl.N k)⁻¹ ≤ g.r₀ / 2 := by
    rw [inv_le_comm₀ hNpos (by linarith [g.r₀_pos])]
    have : (g.r₀ / 2)⁻¹ = 2 / g.r₀ := by rw [inv_div]
    linarith [this ▸ hthrR]
  obtain ⟨-, -, hcD, hΩc, hdiffv⟩ :=
    row11_Lnode_ring_s_unq_2_aux_cont K χ₀ T k s hNK le_rfl R'' hs0 htin h0 hβ.2 hN1
    hNsmall hRH'.wf (fun u hu ↦ (hsmooth'' u hu).2.2) huL
  rw [htk] at hcD hΩc
  have hξ0 : ∀ u ∈ Icc (T.pl.tIn k) s, T.pl.xi k u ≠ 0 := by
    intro u hu
    have h1 := ((hH2 s ⟨hs0, le_rfl⟩).2 u hu).1
    have hp : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T.pl.N k := by positivity
    exact norm_pos_iff.1 (lt_of_lt_of_le hp h1)
  have hξc : ContinuousOn (T.pl.xi k) (Icc (T.pl.t k) s) :=
    fun u hu ↦ ((hxiT u ⟨hera.trans hu.1, hu.2⟩).continuousWithinAt).mono (Icc_subset_Icc_left hera)
  obtain ⟨εr, -, hdress'⟩ := hdress
  have himu : ∀ u ∈ Icc (T.pl.tIn k) s, |(T.nbg k s).imu u| ≤ 1e-7 :=
    fun u hu ↦ R1primeRowRing_above_s_pot_0_aux_imu _ hdress' hu
  have himu_c : ContinuousOn (T.nbg k s).imu (Icc (T.pl.tIn k) s) :=
    row11_C2_bridge_ring_s_pot_6_aux_imu_cont hdress' hs0
  obtain ⟨hΛi, _hΛc, hαi, hαc, _hαabs, hΛabs⟩ :=
    row11_C2_bridge_ring_s_pot_6_aux_frame_int (T := T) k (T.pl.t k) s hts hcD hξc
    (fun u hu ↦ hξ0 u ⟨hera.trans hu.1, hu.2⟩)
  obtain ⟨_hΩcont, hΩi⟩ := row11_C2_bridge_ring_s_pot_6_aux_Omega_int (T := T) k (T.pl.t k) s R''
      (hΩ'' hk1) hΩc himu_c hera hts
  obtain ⟨Dk, Ek, trk, -, hDk, hEk, h4, -, htrk⟩ := hT12
  obtain ⟨Λk, hΛk0, hΛkmono, hΛkd, hΛkLI⟩ := hΛk
  have hεT : εT * (s - T.pl.t k) ≤ 1 / 20 := by
    unfold Layer.LayerParams.gammaStar at hεTγ
    exact row11_C2_bridge_ring_s_pr_2_aux_epsT εT (s - T.pl.t k) (T.pl.P k).psi0 hψ0
        hψk1 hεT0 hd0 hεTγ
  have hRk : ∀ u ∈ Icc (T.pl.t k) s, ‖(T.nbg k u).D u - Dk u‖ ≤ εT + 1 / 400 := by
    intro u hu
    have h := row11_C2_bridge_ring_s_pr_2_aux_decomp K χ₀ T Cr k hk0 s hNpos R'' tv Csh _ hSO
        (hσ'' hts) hxiN'' htk hera hdiffv
      huL (hΩ'' hk1) hcf hV hcont u hu (Dk u) εT (h4 u hu)
    have hx : 8 * T.gaugeL Cr k ^ 3 * ‖T.nodeRel k u‖ ≤ 1 / 800 := by
      refine le_trans ?_ hdisp_small
      exact mul_le_mul_of_nonneg_left (hcont u hu) (by positivity)
    linarith
  have hΩabs : ∀ u ∈ Icc (T.pl.t k) s, |T.pl.Omega k u| ≤
      (1 + 2e-7) * |T.conjFactor k u * T.pl.Omega k u| := by
    intro u hu
    have hu0 : u ∈ Icc (T.pl.tIn k) s := ⟨hera.trans hu.1, hu.2⟩
    exact row11_C2_bridge_ring_s_pr_2_aux_Omega_abs _ _ _ _ (hcf u hu) (hΩ'' hk1 u hu0) (himu u hu0)
  have hstrain : ∀ u ∈ Icc (T.pl.t k) s,
      |inner ℝ ((T.nbg k u).D u (T.xiHatPerp k u)) (T.xiHat k u) +
          inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHat k u))| *
          (s - T.pl.t k) ≤ LO + 111 / 100 ∧
      |inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHatPerp k u))| * (s - T.pl.t k) ≤
          805 / 1000 := by
    intro u hu
    have hu0 : u ∈ Icc (T.pl.tIn k) s := ⟨hera.trans hu.1, hu.2⟩
    obtain ⟨he, hperp, hunit⟩ := row11_C2_bridge_ring_s_ba_2_aux_xiHat_names T k u
    have he1 : ‖Tower.unitVec (T.pl.xi k u)‖ = 1 := by rw [← he]; exact hunit (hξ0 u hu0)
    rw [hperp, he]
    have hDeq : (T.nbg k u).D u = (deriv T.pl.ψ u) • Tower.Jop +
        (trk u) • ContinuousLinearMap.id ℝ R2 +
        (∑ j ∈ Finset.range k, (T.conjFactor j u * T.pl.Omega j u) •
          ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi j u)))
            (Layer.perp (Tower.unitVec (T.pl.xi j u)))) + Ek u +
        ((T.nbg k u).D u - Dk u) := by cas
    obtain ⟨hΛ, hα⟩ := row11_C2_bridge_ring_s_asm_6_aux_strain_bounds k
        (Tower.unitVec (T.pl.xi k u)) he1
      (fun j ↦ Tower.unitVec (T.pl.xi j u)) (fun j _ ↦ row13_growing_ring_s_lit3_4_aux_unit_le _)
        (deriv T.pl.ψ u) (trk u)
      (fun j ↦ T.conjFactor j u * T.pl.Omega j u) (Ek u) ((T.nbg k u).D u - Dk u)
        ((T.nbg k u).D u) hDeq
    exact ⟨row11_C2_bridge_ring_s_lit3_2_aux_Lambda_pt _ _ _ _ (s - T.pl.t k) LO εT hΛ hd0 hlen
        (hLO u hu) (hEk u hu) (hRk u hu) hεT,
      row11_C2_bridge_ring_s_lit3_2_aux_alpha_pt _ (trk u) _ _ _ (s - T.pl.t k) εT hα (htrk u hu)
        hd0 hlen (hfan u hu) (hEk u hu)
        (hRk u hu) hεT⟩
  have hIΩ : (∫ u in (T.pl.t k)..s, |T.pl.Omega k u|) ≤ (1 + 2e-7) * LI :=
    row11_C2_bridge_ring_s_pr_1_aux_B1 Λk (fun u ↦ |T.conjFactor k u * T.pl.Omega k u|)
      (T.pl.Omega k) (T.pl.t k) s (1 + 2e-7) LI
      hts (by norm_num) hΛk0 hΛkmono hΛkd hΛkLI hΩabs
  have hIΛ : (∫ u in (T.pl.t k)..s,
      |inner ℝ ((T.nbg k u).D u (T.xiHatPerp k u)) (T.xiHat k u) +
          inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHat k u))|) ≤
        LO + 111 / 100 :=
    row11_C2_bridge_ring_s_pr_1_aux_B2 (fun u ↦
      inner ℝ ((T.nbg k u).D u (T.xiHatPerp k u)) (T.xiHat k u) +
          inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHat k u)))
      (T.pl.t k) s (LO + 111 / 100) hts (by linarith) (fun u hu ↦ (hstrain u hu).1)
  have hIα : (∫ u in (T.pl.t k)..s,
      |inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHatPerp k u))|) ≤ 805 / 1000 :=
    row11_C2_bridge_ring_s_pr_1_aux_B2 (fun u ↦
      inner ℝ (T.xiHatPerp k u) ((T.nbg k u).D u (T.xiHatPerp k u)))
      (T.pl.t k) s (805 / 1000) hts (by norm_num) (fun u hu ↦ (hstrain u hu).2)
  rw [htk]
  intro _
  refine ⟨hΩi, hΛi, ?_, hαi, hαc, hIα.trans (by norm_num), ?_⟩
  · rw [intervalIntegral.integral_add hΩi hΛabs]
    exact row11_C2_bridge_ring_s_lit3_2_aux_total _ _ LI LO (T.pl.P (k + 1)).psi0 hψ1 hψk1'
        hIΩ hIΛ hLI13 hLO4
  · exact row11_C2_bridge_ring_s_lit3_2_aux_epsJ _ (T.pl.t k) s hts hlen hεJ

/-- The frequency threshold of row 13, chosen from `row13_growing_ring` for the gauge `Cd`. -/
def row13Thr (hCd13 : ∀ β', 0 < β' → β' ≤ 1 / 80 → row13Floor g κc Pr K hK χ₀ hχ Cr β' ≤ Cd β') :
    ℝ → ℝ :=
  Classical.choose (Classical.choose_spec (row13_growing_ring g κc Pr K hK χ₀ hχ Cr) Cd hCd13)

/-- Row 13 above its threshold: with `Cd` above the row 13 floor, the growing child satisfies
`LnodeGrow` under the hypotheses of `row13_growing_ring`. -/
theorem nodeRows13_spec
    (hCd13 : ∀ β', 0 < β' → β' ≤ 1 / 80 → row13Floor g κc Pr K hK χ₀ hχ Cr β' ≤ Cd β') :
    ∀ (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ) (k : ℕ) (s : ℝ), T.pl.t k ≤ s →
    (0 < (T.pl.P (k + 1)).β ∧ (T.pl.P (k + 1)).β ≤ 1 / 80) →
    row13Thr g κc Pr K hK χ₀ hχ Cr Cd hCd13 (T.pl.P (k + 1)).β ≤ T.pl.N (k + 1) →
    (∀ β, Cr β ≤ Cg β) → T.gaugeL Cg (k + 1) ≤ T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 4) →
    T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) →
    T.pl.tIn (k + 1) = T.pl.t k → 0 ≤ T.pl.t k → s - T.pl.t k ≤ 2 * T.gaugeL Cr (k + 1) →
    (∀ m, m ≤ k → T.pl.tIn m ≤ T.pl.t k) →
    (∀ (R : Layer.NodeRecipeKin κc (T.pl.P (k + 1)).M (T.nbg (k + 1) s)),
      T.IsKinOnRing (k + 1) s R →
      (∃ Kc : Layer.S4Const, Layer.RecipeHyp (T.pl.P (k + 1)) R Kc (T.pl.N k)
        (Cr (T.pl.P (k + 1)).β)) →
      (T.LandedR (k + 1) → T.pl.t (k + 1) ≤ s → T.StageSizesAtRing K hK χ₀ hχ Cr (k + 1) s) →
      (∀ R' : Layer.NodeRecipeKin κc (T.pl.P (k + 1)).M (T.nbg (k + 1) s),
        T.IsKinOnRing (k + 1) s R' →
        (∀ u ∈ Icc (T.pl.t k) s, ∀ x : R2, T.pl.uL (k + 1) u x =
          Layer.vLayer K Pr (T.pl.P (k + 1)) R' (T.pl.N k) χ₀ u (x - T.nodeRel (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) s, ‖Layer.vLayer K Pr (T.pl.P (k + 1)) R' (T.pl.N k) χ₀ u 0‖ ≤
          NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β (Cr (T.pl.P (k + 1)).β) χ₀ hχ *
            Real.log (T.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β
            (Cr (T.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 2) * T.gaugeL Cr (k + 1)) * T.pl.N (k + 1) ^
              (-2 + 3 / 2 * (T.pl.P (k + 1)).β)) ∧
        (∀ u ∈ Icc (T.pl.t k) s, ∀ δ : R2, ‖δ‖ ≤
          T.pl.N (k + 1) ^ (-2 + 9 / 4 * (T.pl.P (k + 1)).β) →
          |inner ℝ ((‖R'.xi (T.pl.P (k + 1)).N u‖)⁻¹ • R'.xi (T.pl.P (k + 1)).N u)
            (Layer.vLayer K Pr (T.pl.P (k + 1)) R' (T.pl.N k) χ₀ u δ)| ≤
          NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β (Cr (T.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β
              (Cr (T.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 2) * T.gaugeL Cr (k + 1)) * T.pl.N (k + 1) ^
              (-2 + (T.pl.P (k + 1)).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) s, |ωk1 u| ≤
              6 * (T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 2) * T.gaugeL Cr (k + 1)) *
              T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 2) *
            (NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β (Cr (T.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β
              (Cr (T.pl.P (k + 1)).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T.pl.t k) s, ∀ δ : R2, ‖δ‖ ≤
              T.pl.N (k + 1) ^ (-2 + 9 / 4 * (T.pl.P (k + 1)).β) →
            ‖Layer.vLayer K Pr (T.pl.P (k + 1)) R' (T.pl.N k) χ₀ u δ -
              Layer.vLayer K Pr (T.pl.P (k + 1)) R' (T.pl.N k) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight
                  (innerSL ℝ (Tower.unitVec (T.pl.xi (k + 1) u)))
                  (Layer.perp (Tower.unitVec (T.pl.xi (k + 1) u))) δ‖ ≤
              6 * (T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 2) * T.gaugeL Cr (k + 1)) *
                (NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β (Cr (T.pl.P (k + 1)).β) χ₀ hχ *
                  Real.log (T.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T.pl.P (k + 1)).β
                  (Cr (T.pl.P (k + 1)).β) χ₀ hχ) *
                (T.pl.N (k + 1) ^ (-(3 / 2 * (T.pl.P (k + 1)).β)) * ‖δ‖ +
                  T.pl.N (k + 1) ^ (1 + (T.pl.P (k + 1)).β / 2) * ‖δ‖ ^ 2))) ∧
        Layer.sigmaNext κc Pr (T.pl.P (k + 1)) R' (T.pl.N k) s ≤
              T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 2) * T.gaugeL Cr (k + 1)) →
      (∀ u ∈ Icc (T.pl.t k) s, ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N (k + 1) ^
              (-2 + 9 / 4 * (T.pl.P (k + 1)).β)),
        DifferentiableAt ℝ (T.Vlt (k + 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt (k + 1) u)) x ∧
        ‖fderiv ℝ (T.Vlt (k + 1) u) x‖ ≤ 4 * T.gaugeL Cr (k + 1) ^ 2 ∧
        ‖fderiv ℝ (fderiv ℝ (T.Vlt (k + 1) u)) x‖ ≤ 8 * T.gaugeL Cr (k + 1) ^ 3) →
      (∀ u ∈ Icc (T.pl.t k) s, T.vSt u (T.xc u) = 0) →
      (∀ εT εN LO LI : ℝ, 0 ≤ εT → 0 ≤ εN → 0 ≤ LO → 0 ≤ LI →
        (∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt (T.pl.xi (k + 1))
          (-(ContinuousLinearMap.adjoint (fderiv ℝ (T.Vlt (k + 1) u) (T.nodeRel (k + 1) u)))
              (T.pl.xi (k + 1) u)) (Icc (T.pl.t k) s) u) →
        (∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt (T.pl.xi k)
              (-(ContinuousLinearMap.adjoint (Dk u)) (T.pl.xi k u)) (Icc (T.pl.t k) s) u) ∧
          (∀ u ∈ Icc (T.pl.t k) s, Dk u = (deriv T.pl.ψ u) • Tower.Jop +
              (trk u) • ContinuousLinearMap.id ℝ R2 +
            (∑ j ∈ Finset.range k, (T.conjFactor j u * T.pl.Omega j u) •
              ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi j u)))
                (Layer.perp (Tower.unitVec (T.pl.xi j u)))) + Ek u) ∧
          (∀ u ∈ Icc (T.pl.t k) s, ‖Ek u‖ * (s - T.pl.t k) ≤ 1 / 2) ∧
          (∀ u ∈ Icc (T.pl.t k) s, ‖fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk u -
            (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
              (innerSL ℝ (Tower.unitVec (T.pl.xi k u)))
                (Layer.perp (Tower.unitVec (T.pl.xi k u)))‖ ≤ εT) ∧
          (∀ u ∈ Icc (T.pl.t k) s, |inner ℝ (Tower.unitVec (T.pl.xi k u))
              ((fderiv ℝ (T.Vlt (k + 1) u) 0 - Dk u -
            (T.conjFactor k u * T.pl.Omega k u) • ContinuousLinearMap.smulRight
              (innerSL ℝ (Tower.unitVec (T.pl.xi k u))) (Layer.perp (Tower.unitVec (T.pl.xi k u))))
            (Layer.perp (Tower.unitVec (T.pl.xi k u))))| ≤ εN) ∧
          (∀ u ∈ Icc (T.pl.t k) s, trk u = 0)) →
        εT * (s - T.pl.t k) * (T.pl.P k).gammaStar ≤ 1 / 2 →
        (∀ u ∈ Icc (T.pl.t k) s, (∑ j ∈ Finset.range k,
              |T.conjFactor j u * T.pl.Omega j u|) * (s - T.pl.t k) ≤ LO) →
        (∃ Λk : ℝ → ℝ, Λk (T.pl.t k) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t k) s) ∧
          (∀ u ∈ Icc (T.pl.t k) s, HasDerivWithinAt Λk |T.conjFactor k u *
              T.pl.Omega k u| (Icc (T.pl.t k) s) u) ∧ Λk s ≤ LI) →
        LO ≤ 4 → LI ≤ 13 / (T.pl.P (k + 1)).psi0 →
        εN * (s - T.pl.t k) * (1 + LO + LI) * (T.pl.P k).gammaStar ≤ 1 / 16 →
        (∀ u ∈ Icc (T.pl.t k) s, (∑ j ∈ Finset.range k, |T.conjFactor j u * T.pl.Omega j u| *
          |inner ℝ (Tower.unitVec (T.pl.xi j u)) (Layer.perp (Tower.unitVec (T.pl.xi k u)))|) * (s -
              T.pl.t k) ≤ 1 / 4) →
        (∀ u ∈ Icc (T.pl.t k) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN k u‖ ∧
              ‖T.pl.xiN k u‖ ≤ 6.5 / (T.pl.P k).psi0) →
      T.NodeKinematics k s →
      (∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t k) s, T.cwt m u = 1) →
      (T.pl.P (k + 1)).psi0 ≤ (T.pl.P k).psi0 →
      (∀ u ∈ Icc 0 s, T.dTot 0 u ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) →
      (Real.exp 1 ≤ T.pl.N (k + 1) ∧ 1 ≤ T.gaugeL Cr (k + 1) ∧ 0 < T.pl.sigmaFlat k ∧
        T.pl.sigmaFlat k ≤ T.pl.N (k + 1) ^ ((T.pl.P (k + 1)).β / 4) ∧
              T.pl.N k ^ 2 ≤ T.pl.N (k + 1)) →
      T.LnodeGrow Cd (k + 1) (T.pl.tIn (k + 1)) s)) := by
  intro T Cg k s hs hβ hN
  unfold row13Thr at hN
  exact Classical.choose_spec
      (Classical.choose_spec (row13_growing_ring g κc Pr K hK χ₀ hχ Cr) Cd hCd13) T Cg k s hs hβ hN

end NodeRowsIface
end Tower
end EulerBlowup.Ring
