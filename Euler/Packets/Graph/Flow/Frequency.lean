/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.Flow.Regularity.TimeGevrey

/-!
# Frequency thresholds for the graph-flow estimates

The graph-flow estimates bound five products of the source constants
`K, R, T, C1` and the gradient size `B ≲ k^(-1/2)` against powers of the
frequency `k`. Each product is a fixed polynomial in the inputs, so once the
inputs are at most `k^η` the products lose at most a fixed power of `k^η`.
Choosing `η = min(ε/6, 1/4)` turns that loss into `k^ε`. The source constants
then only move the frequency threshold, and the loss `ε` can be as small as
we like, independently of any truncation order.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section


namespace Euler.PacketGraphFlowFrequency

open Filter Real Euler.SmoothFlowGevrey

/-- Once every input is at most `w ≥ 71` and `B w ≤ 1`, both flow radii are
bounded by `w³ - 1`. -/
private theorem flow_radius_polynomial (B R T w : ℝ)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hT : 0 ≤ T) (hw : 71 ≤ w)
    (hRw : R ≤ w) (hTw : T ≤ w) (hsmall : B * w ≤ 1) :
    1+flowRadius B R T R ≤ w^3 ∧ 1+flowRadius B R T (6*R) ≤ w^3 := by
  have hBT : B*T ≤ 1 := (mul_le_mul_of_nonneg_left hTw hB).trans hsmall
  have hleft : 4*R+1 ≤ 5*w := by linarith
  have hright : (1+B*T)*(6*R)+2 ≤ 14*w := by nlinarith
  have hlarge : flowRadius B R T (6*R) ≤ 70*w^2 := by
    have h :=
        mul_le_mul hleft hright (by positivity : 0 ≤ (1+B*T)*(6*R)+2) (by positivity : 0 ≤ 5*w)
    simpa only [flowRadius] using h.trans_eq (by ring)
  have hsmallR : flowRadius B R T R ≤ flowRadius B R T (6*R) := by
    unfold flowRadius
    gcongr
    nlinarith
  have hsq : 1 ≤ w^2 := by nlinarith
  have h71 : 71*w^2 ≤ w^3 := by nlinarith
  have hb : 1+flowRadius B R T (6*R) ≤ w^3 := by nlinarith
  exact ⟨(add_le_add le_rfl hsmallR).trans hb, hb⟩

/-- The five graph-flow products are bounded by fixed powers of `w`,
uniformly in the inputs below `w`. -/
private theorem physical_polynomial_bounds (K B R T C1 k ell w : ℝ)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hT : 0 ≤ T) (hC1 : 0 ≤ C1)
    (hk : 1 ≤ k) (hell : 0 < ell) (hw : 71 ≤ w)
    (hKw : K ≤ w) (hRw : R ≤ w) (hTw : T ≤ w) (hCw : C1 ≤ w)
    (hsmall : B * w ≤ 1) :
    K*(T*B)*(1+flowRadius B R T R) ≤ B*w^5 ∧
    K*B*(1+flowRadius B R T R) ≤ B*w^5 ∧
    K*(C1+3*B^2*R)*(1+flowRadius B R T (6*R)) ≤ w^6 ∧
    ell⁻¹*(4*flowRadius B R T R*(1+k)) ≤ ell⁻¹*k*w^4 ∧
    ell⁻¹*(4*flowRadius B R T (6*R)*(1+k)) ≤ ell⁻¹*k*w^4 := by
  have hw0 : 0 ≤ w := by linarith
  have hB1 : B ≤ 1 := by nlinarith
  obtain ⟨hv, ha⟩ := flow_radius_polynomial B R T w hB hR hT hw hRw hTw hsmall
  have hVr := flowRadius_nonneg hB hR hT hR
  have hAr : 0 ≤ flowRadius B R T (6*R) := flowRadius_nonneg hB hR hT (by positivity)
  have hd : K*(T*B)*(1+flowRadius B R T R) ≤ B*w^5 := by
    calc
      _ ≤ w*(w*B)*w^3 := by gcongr
      _ = _ := by ring
  have hvb : K*B*(1+flowRadius B R T R) ≤ B*w^5 := by
    calc
      _ ≤ w*B*w^3 := by gcongr
      _ ≤ (w*B*w^3)*w := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring
  have hb2 : B^2 ≤ 1 := by nlinarith
  have hac : C1+3*B^2*R ≤ 4*w := by nlinarith
  have hab : K*(C1+3*B^2*R)*(1+flowRadius B R T (6*R)) ≤ w^6 := by
    calc
      _ ≤ w*(4*w)*w^3 := by gcongr
      _ = 4*w^5 := by ring
      _ ≤ w*w^5 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hw0 5)
      _ = _ := by ring
  have hradius (r : ℝ) (hr : 0 ≤ r) (hrw : 1+r ≤ w^3) :
      ell⁻¹*(4*r*(1+k)) ≤ ell⁻¹*k*w^4 := by
    have hrw' : r ≤ w^3 := by linarith
    calc
      _ ≤ ell⁻¹*(4*w^3*(2*k)) := by gcongr; linarith
      _ = ell⁻¹*k*(8*w^3) := by ring
      _ ≤ ell⁻¹*k*(w*w^3) := by gcongr; linarith
      _ = _ := by ring
  exact ⟨hd, hvb, hab, hradius _ hVr hv, hradius _ hAr ha⟩

/-- With `w = k^η`, the five graph-flow products lose at most `k^ε` against
their model powers of `k`. -/
theorem physical_bounds_of_power (ε η K k B R T C1 ell : ℝ)
    (hη : 0 < η) (hηε : 6 * η ≤ ε)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hT : 0 ≤ T) (hC1 : 0 ≤ C1)
    (hk : 1 ≤ k) (hell : 0 < ell)
    (hw : 71 ≤ k ^ η) (hKw : K ≤ k ^ η) (hRw : R ≤ k ^ η)
    (hTw : T ≤ k ^ η) (hCw : C1 ≤ k ^ η)
    (hroot : 2 ≤ k ^ (1 / 2 - η)) (hsmall : B ≤ 2 * k ^ (-(1 / 2 : ℝ))) :
    K*(T*B)*(1+flowRadius B R T R) ≤ k^(-(1/2 : ℝ)+ε) ∧
    K*B*(1+flowRadius B R T R) ≤ k^(-(1/2 : ℝ)+ε) ∧
    K*(C1+3*B^2*R)*(1+flowRadius B R T (6*R)) ≤ k^ε ∧
    ell⁻¹*(4*flowRadius B R T R*(1+k)) ≤ ell⁻¹*k^(1+ε) ∧
    ell⁻¹*(4*flowRadius B R T (6*R)*(1+k)) ≤ ell⁻¹*k^(1+ε) := by
  have hk0 : 0 < k := by linarith
  have hw0 : 0 ≤ k^η := Real.rpow_nonneg hk0.le _
  have hBw : B*k^η ≤ 1 := by
    have hp : 0 < k^(1/2-η) := Real.rpow_pos_of_pos hk0 _
    calc
      _ ≤ (2*k^(-(1/2 : ℝ)))*k^η := mul_le_mul_of_nonneg_right hsmall hw0
      _ = 2/k^(1/2-η) := by
        rw [mul_assoc, ← Real.rpow_add hk0]
        have he : -(1/2 : ℝ)+η = -(1/2-η) := by ring
        rw [he, Real.rpow_neg hk0.le]
        ring
      _ ≤ 1 := (div_le_one hp).mpr hroot
  obtain ⟨hd, hv, ha, hr, hr1⟩ := physical_polynomial_bounds K B R T C1 k ell (k^η)
    hB hR hT hC1 hk hell hw hKw hRw hTw hCw hBw
  have h6 : (k^η)^6 ≤ k^ε := by
    rw [← Real.rpow_mul_natCast hk0.le]
    exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num; nlinarith)
  have hdisp : B*(k^η)^5 ≤ k^(-(1/2 : ℝ)+ε) := by
    calc
      _ ≤ (2*k^(-(1/2 : ℝ)))*(k^η)^5 :=
        mul_le_mul_of_nonneg_right hsmall (pow_nonneg hw0 5)
      _ ≤ (k^η*k^(-(1/2 : ℝ)))*(k^η)^5 := by gcongr; linarith
      _ = k^(-(1/2 : ℝ))*(k^η)^6 := by ring
      _ ≤ k^(-(1/2 : ℝ))*k^ε := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hk0.le _)
      _ = _ := (Real.rpow_add hk0 _ _).symm
  have hrad : ell⁻¹*k*(k^η)^4 ≤ ell⁻¹*k^(1+ε) := by
    have h4 : (k^η)^4 ≤ k^ε := by
      rw [← Real.rpow_mul_natCast hk0.le]
      exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num; nlinarith)
    calc
      _ ≤ ell⁻¹*k*k^ε := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ell⁻¹*(k^(1 : ℝ)*k^ε) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hk0]
  exact ⟨hd.trans hdisp, hv.trans hdisp, ha.trans h6, hr.trans hrad, hr1.trans hrad⟩

end Euler.PacketGraphFlowFrequency
