/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.TimeRates.Force.Total
import EulerBlowup.Layer.TimeRates.Kinematics.RowO3
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import EulerBlowup.Layer.TimeRates.Transport.Smoothness

/-!
# Time rates of the transport term

The transport term of the good force has time rates on the ring
(`time_rates_force_good_transport_ring`). The background velocity is cut off by a smooth bump in
the half plane, its Taylor polynomial and remainder have rows on the ball of radius `2`, and the
vorticity transport is assembled from the transport by the remainder and three weight terms. The
smoothness of the parts of the good force, `time_rates_force_good_smooth_ring`, is in
`EulerBlowup.Layer.TimeRates.Transport.Smoothness`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- The background velocity cut off by a smooth bump supported in `Ring3D.halfPlane (3 r₀ / 4)` is
jointly smooth. -/
private theorem time_rates_force_good_transport_ring_s_asm_1_aux_UcSmooth {g : RingGeom}
    (B : NodeBackground g)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)))
    (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Ring3D.halfPlane (3 * g.r₀ / 4)) (d : Fin 2) :
    Layer.EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ χ y * B.U s y d) := by
  have hO : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  intro z hz
  change ContDiffWithinAt ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2 * B.U z.1 z.2 d) (Icc B.tIn B.τ ×ˢ univ) z
  by_cases hy : z.2 ∈ Ring3D.halfPlane (3 * g.r₀ / 4)
  · have h1 : ContDiffWithinAt ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2 * B.U z.1 z.2 d)
        (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) z := by
      have hUd : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 d)
          (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.comp_contDiffOn hU).congr fun z _ ↦ rfl
      exact ((hχ.comp contDiff_snd).contDiffWithinAt).mul (hUd z ⟨hz.1, hy⟩)
    refine h1.mono_of_mem_nhdsWithin ?_
    have hmem : (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) = (Icc B.tIn B.τ ×ˢ univ) ∩
        (Prod.snd ⁻¹' Ring3D.halfPlane (3 * g.r₀ / 4)) := by
      grind
    rw [hmem]
    exact Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((hO.preimage continuous_snd).mem_nhds hy))
  · have hn : z.2 ∉ tsupport χ := fun h ↦ hy (hχs h)
    have hev : χ =ᶠ[𝓝 z.2] fun _ ↦ 0 := by
      have ho : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
      exact Filter.eventuallyEq_of_mem (ho.mem_nhds hn) fun y hy' ↦
          image_eq_zero_of_notMem_tsupport hy'
    have hev2 : (fun z : ℝ × R2 ↦ χ z.2 * B.U z.1 z.2 d) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      have := (continuous_snd.tendsto z).eventually hev
      filter_upwards [this] with w hw
      have hw' : χ w.2 = 0 := hw
      rw [hw', zero_mul]
    have h0 : χ z.2 = 0 := hev.self_of_nhds
    exact contDiffWithinAt_const.congr_of_eventuallyEq (hev2.filter_mono nhdsWithin_le_nhds) (by
      grind)

/-- Rows on the ball of radius `2` of the cut off velocity `χ U`: if `U` has `C^k'` norms
`P ^ (k' + 1) L ^ i1` there and the derivatives of `χ` are at most `Cχ`, then `χ U` has `C^k'` norms
at most `2 ^ k' Cχ P ^ (k' + 1) L ^ i1`. -/
private theorem time_rates_force_good_transport_ring_s_asm_1_aux_UcRows {tIn τ : ℝ} (hab : tIn < τ)
    (Uf : ℝ → R2 → ℝ) (χ χ' : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (K : ℕ) (Cχ : ℝ) (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ u : List (Fin 2), u.length ≤ K →
      ∀ y, |iteratedPartialDeriv u χ y| ≤ Cχ)
    (O : Set R2) (hO : IsOpen O) (hχO : tsupport χ ⊆ O) (hχ'O : ∀ y ∈ O, χ' y = 1)
    (hUt : Layer.EnvSmooth (Icc tIn τ) (fun s y ↦ χ' y * Uf s y)) (P L : ℝ) (hP : 1 ≤ P)
    (hL : 0 ≤ L) (i1 : ℕ)
    {t : ℝ} (ht : t ∈ Icc tIn τ)
    (hrows : ∀ k' ≤ K, Analysis.cnormOn (Metric.ball (0 : R2) 2) k'
      (fun y ↦ iteratedDerivWithin i1 (fun s ↦ Uf s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal (P ^ (k' + 1) * L ^ i1)) :
    ∀ k' ≤ K, Analysis.cnormOn (Metric.ball (0 : R2) 2) k'
      (fun y ↦ iteratedDerivWithin i1 (fun s ↦ χ y * Uf s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal (2 ^ k' * (Cχ * (P ^ (k' + 1) * L ^ i1))) := by
  intro k' hk'
  set Un : R2 → ℝ := fun y ↦ iteratedDerivWithin i1 (fun s ↦ Uf s y) (Icc tIn τ) t
  set Vn : R2 → ℝ := fun y ↦ iteratedDerivWithin i1 (fun s ↦ χ' y * Uf s y) (Icc tIn τ) t
  have hVs : ContDiff ℝ ∞ Vn := Layer.timeRows_mul_fun_aux_xsmooth hab _ hUt i1 t ht
  have hfun : (fun y ↦ iteratedDerivWithin i1 (fun s ↦ χ y * Uf s y) (Icc tIn τ) t) = fun y ↦
      χ y * Vn y := by
    funext y
    by_cases hyO : y ∈ tsupport χ
    · have h1 : χ' y = 1 := hχ'O y (hχO hyO)
      change iteratedDerivWithin i1 (fun s ↦ χ y * Uf s y) (Icc tIn τ) t =
          χ y * iteratedDerivWithin i1 (fun s ↦ χ' y * Uf s y) (Icc tIn τ) t
      rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_const_mul_field, h1, one_mul]
    · have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hyO
      change iteratedDerivWithin i1 (fun s ↦ χ y * Uf s y) (Icc tIn τ) t = χ y * Vn y
      rw [iteratedDerivWithin_const_mul_field, h0, zero_mul, zero_mul]
  rw [hfun]
  refine Analysis.cnormOn_le_of_forall fun w hw y hy ↦ ?_
  have hb := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod (Metric.ball (0 : R2) 2) w χ Vn
      (Cχ * (P ^ (k' + 1) * L ^ i1))
    (hχ.of_le (by exact_mod_cast le_top)) (hVs.of_le (by exact_mod_cast le_top)) ?_ y hy
  · exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (by positivity))
  intro u v huv z hz
  by_cases hzO : z ∈ tsupport χ
  · have hEq : ∀ z' ∈ O, Vn z' = Un z' := fun z' hz' ↦ by grind
    rw [Layer.iteratedPartialDeriv_congr_of_eqOn hO hEq v z (hχO hzO)]
    have h2 : |iteratedPartialDeriv v Un z| ≤ P ^ (k' + 1) * L ^ i1 := by
      have hvk : v.length ≤ k' := by omega
      refine (Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity)
          (hrows v.length (hvk.trans hk')) v le_rfl z hz).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (by omega)) (pow_nonneg hL _)
    exact mul_le_mul (hCχ u (by omega) z) h2 (abs_nonneg _) hCχ0
  · have h0 : iteratedPartialDeriv u χ z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hzO ((tsupport_iteratedPartialDeriv_subset u _) h)
    rw [h0, abs_zero, zero_mul]; positivity

/-- The bound on one weight term `(A B) Fω` of the vorticity transport: the weights have rows sized
by `aA CrS P ^ (M + 2) L ^ i (4 ℓ₀) ^ (M + 1)` on the ball of radius `4 ℓ₀`, and the vorticity `Fω`
is supported in the ball of radius `ℓ₀`. -/
private theorem time_rates_force_good_transport_ring_s_asm_1_aux_wTerm {tIn τ : ℝ} (hab : tIn < τ)
    (k j' Mβ : ℕ) (hj'k : j' ≤ k)
    (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ4 : 4 * ℓ₀ ≤ 1) (Λ : ℝ) (hΛ : (2 * (2 * ℓ₀))⁻¹ ≤ Λ)
    (Gz : ℕ → ℝ) (hGz0 : ∀ i, 0 ≤ Gz i) (P L CrS aA : ℝ) (hP0 : 0 ≤ P) (hL0 : 0 ≤ L)
    (hCrS0 : 0 ≤ CrS) (haA : 0 ≤ aA)
    (Fω : ℝ → R2 → ℝ) (hFωs : Layer.EnvSmooth (Icc tIn τ) Fω)
    (hFωsupp : ∀ s ∈ Icc tIn τ, Function.support (Fω s) ⊆ Metric.ball (0 : R2) ℓ₀) {t : ℝ}
    (ht : t ∈ Icc tIn τ)
    (hcnω : ∀ i2 ≤ j', ∀ n ≤ k - j' + 1,
      Analysis.cn n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fω s y) (Icc tIn τ) t) ≤ Gz i2 * Λ ^ n)
    (Af Bf : ℝ → R2 → ℝ) (hAs : Layer.EnvSmooth (Icc tIn τ) Af)
    (hBs : Layer.EnvSmooth (Icc tIn τ) Bf)
    (KA KB : ℕ → ℝ) (hKA0 : ∀ i, 0 ≤ KA i) (hKB0 : ∀ i, 0 ≤ KB i)
    (hAr : ∀ i ≤ j', ∀ v : List (Fin 2), v.length ≤ k - j' →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (2 * ℓ₀)),
      |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i (fun s ↦ Af s y) (Icc tIn τ) t) y| ≤
          KA i * ((2 * (2 * ℓ₀))⁻¹) ^ v.length)
    (hBr : ∀ i ≤ j', ∀ v : List (Fin 2), v.length ≤ k - j' →
          ∀ y ∈ Metric.ball (0 : R2) (2 * (2 * ℓ₀)),
      |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i (fun s ↦ Bf s y) (Icc tIn τ) t) y| ≤
          KB i * ((2 * (2 * ℓ₀))⁻¹) ^ v.length)
    (hprodb : ∀ i i2, i2 ≤ i → i ≤ j' → KA i2 * KB (i - i2) ≤
          aA * CrS * P ^ (Mβ + 2) * L ^ i * (2 * (2 * ℓ₀)) ^ (Mβ + 1)) :
    Analysis.cnorm (k - j') (fun x ↦
          iteratedDerivWithin j' (fun s ↦ (Af s x * Bf s x) * Fω s x) (Icc tIn τ) t) ≤
      ENNReal.ofReal (∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) *
        (2 * (2 ^ (k - j') * ((4 ^ k * aA * CrS) * (P ^ (Mβ + 2) * L ^ n1) *
          (2 * (2 * ℓ₀)) ^ (Mβ + 1)) *
          ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1)))))) := by
  set T2 : ℝ := 2 * (2 * ℓ₀) with hT2
  have hT2pos : 0 < T2 := by rw [hT2]; positivity
  have h2T : T2 ≤ 1 := by rw [hT2]; linarith
  have hμge1 : 1 ≤ T2⁻¹ := (one_le_inv₀ hT2pos).mpr h2T
  have hΛ1 : 1 ≤ Λ := hμge1.trans hΛ
  have hΛpow0 : ∀ n : ℕ, 0 ≤ Λ ^ n := fun n ↦ pow_nonneg (zero_le_one.trans hΛ1) n
  have hWs : Layer.EnvSmooth (Icc tIn τ) (fun s x ↦ Af s x * Bf s x) := hAs.mul hBs
  have hP := time_rates_force_good_transport_ring_s_asm_1_aux_prodRows hab Af Bf hAs hBs j' (k - j')
      (Metric.ball (0 : R2) T2) KA KB T2⁻¹ hμge1 hKA0 hKB0 ht hAr hBr
  set KT : ℕ → ℝ := fun i ↦ 2 ^ (k - j') * ∑ i2 ∈ Finset.range (i + 1),
      (i.choose i2 : ℝ) * (KA i2 * KB (i - i2)) with hKT
  have hKT0 : ∀ i, 0 ≤ KT i := fun i ↦ by
    rw [hKT]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i2 _ ↦ by
      have := hKA0 i2; have := hKB0 (i - i2); positivity)
  have hR :=
    (time_rates_force_good_transport_ring_s_asm_1_aux_remTerm hab (k - j') j'
        (fun s x ↦ Af s x * Bf s x) hWs KT hKT0 Fω hFωs ℓ₀ hℓ₀ hℓ4
    hFωsupp Gz Λ hGz0 hΛ ht (fun i1 hi1 v hv y hy ↦ by rw [hKT]; exact hP i1 hi1 v hv y hy) hcnω).2
  refine hR.trans (ENNReal.ofReal_le_ofReal ?_)
  refine Finset.sum_le_sum fun n1 hn1 ↦ ?_
  have hn1' : n1 ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (Nat.cast_nonneg _)
  have hsum : ∑ i2 ∈ Finset.range (n1 + 1), (n1.choose i2 : ℝ) * (KA i2 * KB (n1 - i2)) ≤
      2 ^ n1 * (aA * CrS * P ^ (Mβ + 2) * L ^ n1 * T2 ^ (Mβ + 1)) := by
    calc ∑ i2 ∈ Finset.range (n1 + 1), (n1.choose i2 : ℝ) * (KA i2 * KB (n1 - i2))
        ≤ ∑ i2 ∈ Finset.range (n1 + 1),
          (n1.choose i2 : ℝ) * (aA * CrS * P ^ (Mβ + 2) * L ^ n1 * T2 ^ (Mβ + 1)) :=
          Finset.sum_le_sum fun i2 hi2 ↦ mul_le_mul_of_nonneg_left
            (hprodb n1 i2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi2)) hn1') (Nat.cast_nonneg _)
      _ = (∑ i2 ∈ Finset.range (n1 + 1), (n1.choose i2 : ℝ)) *
          (aA * CrS * P ^ (Mβ + 2) * L ^ n1 * T2 ^ (Mβ + 1)) := by
          rw [Finset.sum_mul]
      _ = _ := by congr 1; exact_mod_cast Nat.sum_range_choose n1
  have h2pow : (2 : ℝ) ^ (k - j') * 2 ^ n1 ≤ 4 ^ k := by
    rw [← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hY0 : 0 ≤ (((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1)) := by
    have := hGz0 (j' - n1); have := hΛpow0 (k - j' + 1); positivity
  calc 2 ^ (k - j') * KT n1 * ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1)))
      ≤ 2 ^ (k - j') * (2 ^ (k - j') *
        (2 ^ n1 * (aA * CrS * P ^ (Mβ + 2) * L ^ n1 * T2 ^ (Mβ + 1)))) *
          ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1))) := by
        apply mul_le_mul_of_nonneg_right _ hY0
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hKT]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 ^ (k - j') * (((2 ^ (k - j') * 2 ^ n1) * aA * CrS) *
        (P ^ (Mβ + 2) * L ^ n1) * T2 ^ (Mβ + 1)) *
          ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1))) := by ring
    _ ≤ 2 ^ (k - j') * ((4 ^ k * aA * CrS) * (P ^ (Mβ + 2) * L ^ n1) * T2 ^ (Mβ + 1)) *
          ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1))) := by
        apply mul_le_mul_of_nonneg_right _ hY0
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hT2pos.le _)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2pow haA) hCrS0

/-- Rows of the Taylor remainder `U - P_M U` and of the Taylor polynomial `P_M U` of a jointly
smooth field on the ball of radius `2 ℓ''`, from `C^k'` rows `P ^ (k' + 1) L ^ i1` of `U` on the
ball of radius `2`: the remainder gains `(2 ℓ'') ^ (M + 1)`. -/
private theorem time_rates_force_good_transport_ring_s_asm_1_aux_TcRows {tIn τ : ℝ} (hab : tIn < τ)
    (Mβ j' : ℕ) (U : ℝ → R2 → ℝ) (hU : Layer.EnvSmooth (Icc tIn τ) U)
    (P L : ℝ) (hP1 : 1 ≤ P) (hL0 : 0 ≤ L)
    (hUb : ∀ i1 ≤ j', ∀ t ∈ Icc tIn τ, ∀ k' ≤ Mβ + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k' (fun y ↦
        iteratedDerivWithin i1 (fun s ↦ U s y) (Icc tIn τ) t) ≤
        ENNReal.ofReal (P ^ (k' + 1) * L ^ i1))
    (CT : ℝ) (hCT0 : 0 ≤ CT)
    (hCT : ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ f →
      (∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k f ≤ ENNReal.ofReal A) →
      ∀ w : List (Fin 2), w.length ≤ Mβ + 1 → ∀ y : R2, ‖y‖ ≤ 1 →
        |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc Mβ f x) y| ≤
            CT * A * ‖y‖ ^ (Mβ + 1 - w.length))
    (ℓ'' : ℝ) (hℓ''pos : 0 < ℓ'') (h2ℓ : 2 * ℓ'' ≤ 1) {t : ℝ} (ht : t ∈ Icc tIn τ) :
    (∀ i1 ≤ j', ∀ v : List (Fin 2), v.length ≤ Mβ + 1 → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ''),
      |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i1 (fun s ↦ U s y - Analysis.taylorTrunc Mβ (U s) y)
            (Icc tIn τ) t) y| ≤
        (CT * (P ^ (Mβ + 2) * L ^ i1) * (2 * ℓ'') ^ (Mβ + 1)) * ((2 * ℓ'')⁻¹) ^ v.length) ∧
    (∀ i1 ≤ j', ∀ v : List (Fin 2), v.length ≤ Mβ + 1 → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ''),
      |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i1 (fun s ↦ Analysis.taylorTrunc Mβ (U s) y) (Icc tIn τ) t) y| ≤
        ((1 + CT) * P ^ (Mβ + 2) * L ^ i1) * ((2 * ℓ'')⁻¹) ^ v.length) := by
  have hUq := uniqueDiffOn_Icc hab
  set T2 : ℝ := 2 * ℓ'' with hT2
  have hT2pos : 0 < T2 := by rw [hT2]; positivity
  have hμ1 : ∀ n : ℕ, 1 ≤ (T2⁻¹) ^ n :=
    fun n ↦ one_le_pow₀ ((one_le_inv₀ hT2pos).mpr (by rw [hT2]; exact h2ℓ))
  obtain ⟨hTays, hTayd⟩ := Layer.timeRows_rowTh_taylor_aux_tayComm hab U hU Mβ
  constructor
  · intro i1 hi1 v hv y hy
    set Un : R2 → ℝ := fun y ↦ iteratedDerivWithin i1 (fun s ↦ U s y) (Icc tIn τ) t
    have hUns : ContDiff ℝ ∞ Un := Layer.timeRows_mul_fun_aux_xsmooth hab _ hU i1 t ht
    have hT :
        (fun y ↦ iteratedDerivWithin i1 (fun s ↦
          U s y - Analysis.taylorTrunc Mβ (U s) y) (Icc tIn τ) t) =
        fun y ↦ Un y - Analysis.taylorTrunc Mβ Un y := by
      funext x
      have h1 : ContDiffWithinAt ℝ i1 (fun s ↦ U s x) (Icc tIn τ) t :=
        ((Layer.timeRows_mul_fun_aux_tslice hab _ hU x) t ht).of_le (by exact_mod_cast le_top)
      have h2 : ContDiffWithinAt ℝ i1 (fun s ↦ Analysis.taylorTrunc Mβ (U s) x) (Icc tIn τ) t :=
        ((Layer.timeRows_mul_fun_aux_tslice hab _ hTays x) t ht).of_le (by exact_mod_cast le_top)
      change iteratedDerivWithin i1 ((fun s ↦ U s x) - fun s ↦ Analysis.taylorTrunc Mβ (U s) x)
          (Icc tIn τ) t = _
      rw [iteratedDerivWithin_sub ht hUq h1 h2, hTayd i1 t ht x]
    rw [hT]
    obtain ⟨-, hRb⟩ := Layer.time_rates_force_good_transport_aux_remE Mβ CT hCT0 hCT Un
        hUns P (L ^ i1) hP1
      (pow_nonneg hL0 _) (fun k' hk' ↦ hUb i1 hi1 t ht k' hk') ℓ'' hℓ''pos h2ℓ (Mβ + 1) le_rfl
    exact hRb v hv y hy
  · intro i1 hi1 v hv y hy
    set Un : R2 → ℝ := fun y ↦ iteratedDerivWithin i1 (fun s ↦ U s y) (Icc tIn τ) t with hUn
    have hUns : ContDiff ℝ (⊤ : ℕ∞) Un :=
      (Layer.timeRows_mul_fun_aux_xsmooth hab _ hU i1 t ht).of_le (by exact_mod_cast le_top)
    have hPs : ContDiff ℝ (⊤ : ℕ∞) (Analysis.taylorTrunc Mβ Un) :=
      (Layer.brace_split_aux_taylor Mβ Un).of_le (by exact_mod_cast le_top)
    have e1 :
        (fun y ↦ iteratedDerivWithin i1 (fun s ↦ Analysis.taylorTrunc Mβ (U s) y) (Icc tIn τ) t) =
        Analysis.taylorTrunc Mβ Un := by
      grind
    rw [e1]
    have hy1 : ‖y‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hy; linarith
    have hy2 : y ∈ Metric.ball (0 : R2) 2 := by rw [Metric.mem_ball, dist_zero_right]; linarith
    have hA : ∀ k' ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k' Un ≤
        ENNReal.ofReal (P ^ (Mβ + 2) * L ^ i1) := by
      intro k' hk'
      refine (hUb i1 hi1 t ht k' hk').trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega)) (pow_nonneg hL0 _)
    have h1 : |iteratedPartialDeriv v Un y| ≤ P ^ (Mβ + 2) * L ^ i1 :=
      Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity)
        (hA v.length hv) v le_rfl y hy2
    have h2 : |iteratedPartialDeriv v (fun x ↦ Un x - Analysis.taylorTrunc Mβ Un x) y| ≤
        CT * (P ^ (Mβ + 2) * L ^ i1) * ‖y‖ ^ (Mβ + 1 - v.length) :=
      hCT Un _ (by positivity) (hUns.of_le (by exact_mod_cast le_top)) hA v hv y hy1
    have h3 : ‖y‖ ^ (Mβ + 1 - v.length) ≤ 1 := pow_le_one₀ (norm_nonneg _) hy1
    have e2 : iteratedPartialDeriv v (Analysis.taylorTrunc Mβ Un) y =
        iteratedPartialDeriv v Un y - iteratedPartialDeriv v (fun x ↦
          Un x - Analysis.taylorTrunc Mβ Un x) y := by
      have :=
        Analysis.iterPartial_add (hPs.of_le
          (by exact_mod_cast le_top) : ContDiff ℝ (v.length : ℕ∞) _)
        ((hUns.sub hPs).of_le (by exact_mod_cast le_top)) v le_rfl
      have e3 : (fun x ↦ Analysis.taylorTrunc Mβ Un x + (Un x - Analysis.taylorTrunc Mβ Un x)) =
          Un := by funext x; ring
      rw [e3] at this
      have h4 : iteratedPartialDeriv v Un y =
          iteratedPartialDeriv v (Analysis.taylorTrunc Mβ Un) y +
          iteratedPartialDeriv v (fun x ↦ Un x - Analysis.taylorTrunc Mβ Un x) y := congrFun this y
      linarith
    rw [e2]
    calc |iteratedPartialDeriv v Un y - iteratedPartialDeriv v (fun x ↦
          Un x - Analysis.taylorTrunc Mβ Un x) y|
        ≤ |iteratedPartialDeriv v Un y| + |iteratedPartialDeriv v (fun x ↦
          Un x - Analysis.taylorTrunc Mβ Un x) y| := abs_sub _ _
      _ ≤ P ^ (Mβ + 2) * L ^ i1 + CT * (P ^ (Mβ + 2) * L ^ i1) * 1 := by
          refine add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      _ = (1 + CT) * P ^ (Mβ + 2) * L ^ i1 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (hμ1 _)

/-- The assembly of the vorticity transport bound: when `FgO` is the transport `Tc · ∇Fω` minus
three weight terms `W_i Fω`, with the transport bounded by `X` and each weight term by `Y` in
`C^(k - j')`, its velocity norm is at most `CK (X + 3 Y)`. -/
private theorem time_rates_force_good_transport_ring_s_asm_1_aux_omAssemble {g : RingGeom}
    (Kop : (R2 → ℝ) → R2 → R2)
    {tIn τ : ℝ} (hab : tIn < τ) (k j' : ℕ) {t : ℝ} (ht : t ∈ Icc tIn τ) (xc : R2)
    (Tc : Fin 2 → ℝ → R2 → ℝ) (Fω W1 W2 W3 FgO : ℝ → R2 → ℝ)
    (hTcs : ∀ d : Fin 2, Layer.EnvSmooth (Icc tIn τ) (Tc d))
    (hGωs : ∀ d : Fin 2, Layer.EnvSmooth (Icc tIn τ) (fun s x ↦ pd d (Fω s) x))
    (hFωs : Layer.EnvSmooth (Icc tIn τ) Fω) (hW1s : Layer.EnvSmooth (Icc tIn τ) W1)
    (hW2s : Layer.EnvSmooth (Icc tIn τ) W2)
    (hW3s : Layer.EnvSmooth (Icc tIn τ) W3)
    (hfunω : ∀ s ∈ Icc tIn τ, ∀ x, FgO s x =
      (Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x) -
        (W1 s x * Fω s x + W2 s x * Fω s x + W3 s x * Fω s x))
    (ℓ₀ : ℝ) (hℓ₀R : ℓ₀ ≤ g.R₀ / 2)
    (hFωts : ∀ s ∈ Icc tIn τ, tsupport (Fω s) ⊆ Metric.ball (0 : R2) ℓ₀)
    (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hsumω' : Analysis.cnorm (k - j') (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x) (Icc tIn τ) t) ≤
        ENNReal.ofReal X)
    (hW1b : Analysis.cnorm (k - j') (fun x ↦
      iteratedDerivWithin j' (fun s ↦ W1 s x * Fω s x) (Icc tIn τ) t) ≤ ENNReal.ofReal Y)
    (hW2b : Analysis.cnorm (k - j') (fun x ↦
      iteratedDerivWithin j' (fun s ↦ W2 s x * Fω s x) (Icc tIn τ) t) ≤ ENNReal.ofReal Y)
    (hW3b : Analysis.cnorm (k - j') (fun x ↦
      iteratedDerivWithin j' (fun s ↦ W3 s x * Fω s x) (Icc tIn τ) t) ≤ ENNReal.ofReal Y)
    (CK : ℝ≥0) (hCK : ∀ Q : R2 → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      tsupport Q ⊆ Metric.closedBall 0 g.R₀ →
      velCnormRing g xc (k - j') (KN Kop xc Q) ≤ CK * Analysis.cnorm (k - j') Q) :
    velCnormRing g xc (k - j')
      (velFormRing Kop xc (fun x ↦ iteratedDerivWithin j' (fun s ↦ FgO s x) (Icc tIn τ) t)) ≤
      ENNReal.ofReal ((CK : ℝ) * (X + 3 * Y)) := by
  have hU : UniqueDiffOn ℝ (Icc tIn τ) := uniqueDiffOn_Icc hab
  set advω : R2 → ℝ := fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x) (Icc tIn τ) t
  set Wt1 : R2 → ℝ := fun x ↦ iteratedDerivWithin j' (fun s ↦ W1 s x * Fω s x) (Icc tIn τ) t
  set Wt2 : R2 → ℝ := fun x ↦ iteratedDerivWithin j' (fun s ↦ W2 s x * Fω s x) (Icc tIn τ) t
  set Wt3 : R2 → ℝ := fun x ↦ iteratedDerivWithin j' (fun s ↦ W3 s x * Fω s x) (Icc tIn τ) t
  have hadvs' : Layer.EnvSmooth (Icc tIn τ) (fun s x ↦
      Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x) :=
    ((hTcs 0).mul (hGωs 0)).add ((hTcs 1).mul (hGωs 1))
  have hadvs : ContDiff ℝ ∞ advω := Layer.timeRows_mul_fun_aux_xsmooth hab _ hadvs' j' t ht
  have hWF1 : Layer.EnvSmooth (Icc tIn τ) (fun s x ↦ W1 s x * Fω s x) := hW1s.mul hFωs
  have hWF2 : Layer.EnvSmooth (Icc tIn τ) (fun s x ↦ W2 s x * Fω s x) := hW2s.mul hFωs
  have hWF3 : Layer.EnvSmooth (Icc tIn τ) (fun s x ↦ W3 s x * Fω s x) := hW3s.mul hFωs
  have hWt1s : ContDiff ℝ ∞ Wt1 := Layer.timeRows_mul_fun_aux_xsmooth hab _ hWF1 j' t ht
  have hWt2s : ContDiff ℝ ∞ Wt2 := Layer.timeRows_mul_fun_aux_xsmooth hab _ hWF2 j' t ht
  have hWt3s : ContDiff ℝ ∞ Wt3 := Layer.timeRows_mul_fun_aux_xsmooth hab _ hWF3 j' t ht
  have hQeq : (fun x ↦ iteratedDerivWithin j' (fun s ↦ FgO s x) (Icc tIn τ) t) = fun x ↦
      advω x - (Wt1 x + Wt2 x + Wt3 x) := by
    funext x
    rw [iteratedDerivWithin_congr (fun s hs ↦ hfunω s hs x) ht]
    have cA : ContDiffWithinAt ℝ j' (fun s ↦ Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x)
        (Icc tIn τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ hadvs' x) t ht).of_le (by exact_mod_cast le_top)
    have c1 : ContDiffWithinAt ℝ j' (fun s ↦ W1 s x * Fω s x) (Icc tIn τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ hWF1 x) t ht).of_le (by exact_mod_cast le_top)
    have c2 : ContDiffWithinAt ℝ j' (fun s ↦ W2 s x * Fω s x) (Icc tIn τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ hWF2 x) t ht).of_le (by exact_mod_cast le_top)
    have c3 : ContDiffWithinAt ℝ j' (fun s ↦ W3 s x * Fω s x) (Icc tIn τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ hWF3 x) t ht).of_le (by exact_mod_cast le_top)
    change iteratedDerivWithin j' ((fun s ↦ Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x) -
      fun s ↦ W1 s x * Fω s x + W2 s x * Fω s x + W3 s x * Fω s x) (Icc tIn τ) t = _
    have c12 : ContDiffWithinAt ℝ j' (fun s ↦ W1 s x * Fω s x + W2 s x * Fω s x) (Icc tIn τ) t :=
      c1.add c2
    have c123 : ContDiffWithinAt ℝ j' (fun s ↦ W1 s x * Fω s x + W2 s x * Fω s x + W3 s x * Fω s x)
        (Icc tIn τ) t :=
      c12.add c3
    rw [iteratedDerivWithin_sub ht hU cA c123]
    change advω x - iteratedDerivWithin j' (fun s ↦
        W1 s x * Fω s x + W2 s x * Fω s x + W3 s x * Fω s x) (Icc tIn τ) t = _
    rw [iteratedDerivWithin_fun_add ht hU c12 c3, iteratedDerivWithin_fun_add ht hU c1 c2]
  have hQs : ContDiff ℝ ∞ (fun x ↦ advω x - (Wt1 x + Wt2 x + Wt3 x)) :=
    hadvs.sub ((hWt1s.add hWt2s).add hWt3s)
  have hQb : Analysis.cnorm (k - j') (fun x ↦ advω x - (Wt1 x + Wt2 x + Wt3 x)) ≤
      ENNReal.ofReal (X + 3 * Y) := by
    have h1 := Layer.cnorm_add_le_ofReal (hWt1s.add hWt2s) hWt3s (by positivity) hY
      (Layer.cnorm_add_le_ofReal hWt1s hWt2s hY hY hW1b hW2b) hW3b
    have h2 := Layer.cnorm_neg_le (by positivity) h1
    have h3 := Layer.cnorm_add_le_ofReal hadvs (((hWt1s.add hWt2s).add hWt3s).neg) hX
        (by positivity) hsumω' h2
    have e : (fun x ↦ advω x + -((fun x ↦ Wt1 x + Wt2 x) x + Wt3 x)) = fun x ↦
        advω x - (Wt1 x + Wt2 x + Wt3 x) := by
      rfl
    rw [e] at h3
    refine h3.trans (le_of_eq ?_); ring_nf
  have hQsupp : tsupport (fun x ↦ iteratedDerivWithin j' (fun s ↦ FgO s x) (Icc tIn τ) t) ⊆
      Metric.closedBall (0 : R2) g.R₀ := by
    refine (Layer.time_rates_force_good_transport_aux_suppT (fun s x ↦ FgO s x) ℓ₀
        (fun s hs x hx ↦ ?_) j' ht).trans
      (Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos]))
    by_contra hxb
    apply hx
    have hxt : x ∉ tsupport (Fω s) := fun h ↦ hxb (hFωts s hs h)
    have hz0 : Fω s x = 0 := image_eq_zero_of_notMem_tsupport hxt
    have hz : ∀ d : Fin 2, pd d (Fω s) x = 0 := fun d ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hxt ((tsupport_iteratedPartialDeriv_subset [d] _) h)
    change FgO s x = 0
    rw [hfunω s hs x, hz 0, hz 1, hz0]; ring
  have hQc : HasCompactSupport (fun x ↦ iteratedDerivWithin j' (fun s ↦ FgO s x) (Icc tIn τ) t) :=
    (isCompact_closedBall (0 : R2) g.R₀).of_isClosed_subset (isClosed_tsupport _) hQsupp
  have hKb := hCK _ (by rw [hQeq]; exact hQs) hQc hQsupp
  refine hKb.trans ?_
  rw [hQeq]
  calc (CK : ℝ≥0∞) * Analysis.cnorm (k - j') (fun x ↦ advω x - (Wt1 x + Wt2 x + Wt3 x))
      ≤ (CK : ℝ≥0∞) * ENNReal.ofReal (X + 3 * Y) := mul_le_mul_right hQb _
    _ = ENNReal.ofReal ((CK : ℝ) * (X + 3 * Y)) := by norm_num

/-- The arithmetic that closes `time_rates_force_good_transport_ring`: under the stated sizes of the
remainder, the rates and the envelope rows, and past the absorption condition on `N ^ (7/4)`, the
Leibniz sum is at most `L ^ j' N ^ (-1/4) / 16`. -/
private theorem time_rates_force_good_transport_ring_s_asm_1_aux_book (k j' Mβ jp : ℕ)
    (hj'k : j' ≤ k)
    (hjMβ : jp ≤ Mβ)
    (N lg G Cg β L P γ CT Crp0 CωS Cbj Cbk κ Af ν σ E₁ T2 Φ Λ MX Lb1 : ℝ) (Cω Aω Gz : ℕ → ℝ)
    (hN1 : 1 ≤ N) (hlog1 : 1 ≤ lg) (hGdef : G = lg ^ Cg) (hGg1 : 1 ≤ G) (hβ0 : 0 < β)
    (hβ80 : β ≤ 1 / 80)
    (hexpo : (k : ℝ) + 1 - 2 * β * Mβ ≤ -2 - 4 * β) (hL1 : 1 ≤ L) (hP1 : 1 ≤ P) (hPG : P ≤ G)
    (hγ1 : 1 ≤ γ) (hγG : γ ≤ G) (hCT0 : 0 ≤ CT) (hCrp1 : 1 ≤ Crp0) (hCω0 : ∀ i, 0 ≤ Cω i)
    (hCωle : ∀ i ≤ 2 * k + 2, Cω i ≤ CωS) (hCωS0 : 0 ≤ CωS) (hCb0 : 0 ≤ Cbj) (hCbjk : Cbj ≤ Cbk)
    (hkG : κ ≤ G) (hA1 : 1 ≤ Af) (hAG : Af ≤ G)
    (hνdef : ν = N * Real.sqrt (κ / Af)) (hσdef : σ = Real.sqrt (κ * Af))
    (hE0 : 0 ≤ E₁) (hE : E₁ ≤ 2 * N ^ (-1 + β))
    (hT20 : 0 ≤ T2) (hT2 : T2 = 4 * γ * N ^ (-(2 * β))) (hMXdef : MX = G ^ 2)
    (hLb1 : Lb1 = 2 ^ jp + 1)
    (hΦdef : Φ = N ^ (1 - 2 * β) * Lb1 * γ * (MX + 1) * (L + P ^ 2))
    (hΛdef : Λ = N * Lb1 * (MX + 1))
    (hAωdef : ∀ i, Aω i = ν * 2 ^ jp *
      (((1 : ℕ) : ℝ) * (Cω i * lg ^ Cω i * (L + Cbj * lg ^ Cbj * L * σ) ^ i * E₁ *
      N ^ (2 * β * (i : ℝ)))))
    (hGzdef : ∀ i2, Gz i2 = Crp0 * Lb1 * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * Aω (i2 - a))
    (hΦ0 : 0 ≤ Φ) (hAω0 : ∀ i, 0 ≤ Aω i) (hGz0 : ∀ i, 0 ≤ Gz i)
    (habs : 16 * (2 ^ (k + 2) * ((k : ℝ) + 1) ^ 2 * CT * Crp0 * ((2 : ℝ) ^ Mβ + 1) * 4 ^ (Mβ + 1) *
      (2 * 2 ^ Mβ) * CωS *
        (4 * ((2 : ℝ) ^ Mβ + 1) + 1 + Cbk) ^ k * (2 * ((2 : ℝ) ^ Mβ + 1)) ^ (k + 1)) *
        lg ^ (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6) + CωS + Cbk * k) ≤ N ^ (7 / 4 : ℝ)) :
    ∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) *
        (2 * (2 ^ (k - j') * (CT * (P ^ (Mβ + 2) * L ^ n1) * T2 ^ (Mβ + 1)) *
          ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1))))) ≤
      L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by
  have hG0 : 0 ≤ G := zero_le_one.trans hGg1
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hApos : 0 < Af := zero_lt_one.trans_le hA1
  have hσ0 : 0 ≤ σ := by rw [hσdef]; exact Real.sqrt_nonneg _
  have hσG : σ ≤ G := by
    rw [hσdef]
    calc Real.sqrt (κ * Af) ≤ Real.sqrt (G * G) :=
          Real.sqrt_le_sqrt (mul_le_mul hkG hAG hApos.le hG0)
      _ = G := Real.sqrt_mul_self hG0
  have hνG : ν ≤ N * G := by
    rw [hνdef]
    refine mul_le_mul_of_nonneg_left ?_ hN0
    calc Real.sqrt (κ / Af) ≤ Real.sqrt (G * G) := by
          refine Real.sqrt_le_sqrt ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul hkG (((inv_le_one₀ hApos).2 hA1).trans hGg1) (by positivity) hG0
      _ = G := Real.sqrt_mul_self hG0
  exact Layer.time_rates_force_good_transport_aux_glue k j' Mβ jp hj'k hjMβ N lg G Cg
      β L P γ CT Crp0
      CωS Cbj Cbk ν σ E₁ T2
    Φ Λ MX Lb1 Cω Aω Gz hN1 hlog1 hGdef hβ0 hβ80 hexpo hL1 hP1 hPG hγ1 hγG hCT0 hCrp1 hCω0
      hCωle hCωS0 hCb0 hCbjk
    hνG hσ0 hσG hE0 hE hT20 hT2 hMXdef hLb1 hΦdef hΛdef hAωdef hGzdef hΦ0 hAω0 hGz0 habs

set_option maxHeartbeats 1600000 in
-- 578643 heartbeats: 38 `positivity`, 37 `linarith`, 18 `omega`; 717-line proof, 20-line statement
/-- Time rows of the transport term on the ring. Above a threshold, under the hypotheses of Lemma
4.8 and background time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀`, each
piece `1 ≤ jp ≤ M` and each time of the stage, the `j'`-th time derivative of the transport of the
piece by the Taylor remainders of the background velocity and of the axial weights has swirl
`C^(m₀ - j')` norm plus velocity norm of its vorticity part at most `L ^ j' N ^ (-1/4) / 8`. -/
theorem time_rates_force_good_transport_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
              velCnormRing g (B.xc t) (p.m0 - j')
                (velFormRing Kop (B.xc t) (fun x ↦
                  iteratedDerivWithin j' (fun s ↦
                    Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev jp) jp s x)
                  (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨CT, hCT0, hCT⟩ := Layer.taylor_rem_ball Mβ
  obtain ⟨Crp, hCrp1, hCrpm, N₁, hrp⟩ := timeRows_realPacket_ring g β Cg
  obtain ⟨Cω, hCω0, N₂, hkit⟩ := rpk_s_for_2_aux_kit g Pr β Cg hCg (k + 1)
  obtain ⟨Cx, Cb, hCxb1, hCbm, N₃, hamp⟩ := timeRows_kin_ring g β Cg hCg
  obtain ⟨c, _, N₄, hpf⟩ := timeRows_phaseFactors_ring g β Cg
  have hKN := fun m ↦ vM_ring_s_cyl_4_aux_p9_KN_cbound (g := g) hK m
  choose CK hCK using hKN
  set CKs : ℝ := ∑ m ∈ Finset.range (k + 1), (CK m : ℝ)
  have hCKle : ∀ m ≤ k, (CK m : ℝ) ≤ CKs := fun m hm ↦
    Finset.single_le_sum (f := fun m ↦ (CK m : ℝ)) (fun i _ ↦ (CK i).val_nonneg)
      (Finset.mem_range.mpr (by omega))
  have hWR := fun jm ↦ time_rates_force_good_transport_ring_s_asm_1_aux_weightRem g jm Mβ
  choose Crf hCrf0 hCrf using hWR
  set CrS : ℝ := ∑ jm ∈ Finset.range (k + 1), Crf jm
  have hCrS0 : 0 ≤ CrS := Finset.sum_nonneg fun jm _ ↦ hCrf0 jm
  have hCrle : ∀ jm ≤ k, Crf jm ≤ CrS := fun jm hjm ↦
    Finset.single_le_sum (f := Crf) (fun i _ ↦ hCrf0 i) (Finset.mem_range.mpr (by omega))
  set ρ₀ : ℝ := min 1 (g.r₀ / 4) with hρ₀
  have hρ₀pos : 0 < ρ₀ := lt_min one_pos (by have := g.r₀_pos; positivity)
  have hρ₀r : ρ₀ ≤ g.r₀ / 4 := min_le_right _ _
  let χb : ContDiffBump (0 : R2) := ⟨2 * ρ₀, 9 * ρ₀ / 4, by positivity, by linarith⟩
  let χb' : ContDiffBump (0 : R2) := ⟨5 * ρ₀ / 2, 11 * ρ₀ / 4, by positivity, by linarith⟩
  set χ : R2 → ℝ := fun y ↦ χb y
  set χ' : R2 → ℝ := fun y ↦ χb' y
  have hχs : ContDiff ℝ ∞ χ := χb.contDiff
  have hχ's : ContDiff ℝ ∞ χ' := χb'.contDiff
  have hχts : tsupport χ = Metric.closedBall (0 : R2) (9 * ρ₀ / 4) := χb.tsupport_eq
  have hχ'ts : tsupport χ' = Metric.closedBall (0 : R2) (11 * ρ₀ / 4) := χb'.tsupport_eq
  have hχ1 : ∀ y : R2, ‖y‖ ≤ 2 * ρ₀ → χ y = 1 := fun y hy ↦
    χb.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_zero_right])
  have hχ'1 : ∀ y : R2, ‖y‖ ≤ 5 * ρ₀ / 2 → χ' y = 1 := fun y hy ↦
    χb'.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_zero_right])
  have hHP : ∀ y : R2, ‖y‖ ≤ 11 * ρ₀ / 4 → y ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro y hy
    change -(3 * g.r₀ / 4) < y 1
    have h1 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at this
    have := (abs_le.mp h1).1; have := g.r₀_pos; linarith
  have hχsupp : tsupport χ ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := fun y hy ↦ by
    rw [hχts, Metric.mem_closedBall, dist_zero_right] at hy
    exact hHP y (by linarith)
  have hχ'supp : tsupport χ' ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := fun y hy ↦ by
    rw [hχ'ts, Metric.mem_closedBall, dist_zero_right] at hy
    exact hHP y hy
  have hχO : tsupport χ ⊆ Metric.ball (0 : R2) (5 * ρ₀ / 2) := fun y hy ↦ by
    rw [hχts, Metric.mem_closedBall, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hχ'O : ∀ y ∈ Metric.ball (0 : R2) (5 * ρ₀ / 2), χ' y = 1 := fun y hy ↦
    hχ'1 y (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le)
  have hχc : HasCompactSupport χ := χb.hasCompactSupport
  set Cχ : ℝ := Analysis.cn (Mβ + 1) χ with hCχ
  have hCχ0 : 0 ≤ Cχ := by rw [hCχ]; unfold Analysis.cn; exact ENNReal.toReal_nonneg
  have hCχb : ∀ u : List (Fin 2), u.length ≤ Mβ + 1 → ∀ y, |iteratedPartialDeriv u χ y| ≤
      Cχ := fun u hu y ↦
    Analysis.abs_iterPartial_le_cn
      (Analysis.cnorm_lt_top (hχs.of_le (by exact_mod_cast le_top)) hχc).ne u hu y
  set CP : ℝ := 2 ^ (Mβ + 1) * max Cχ 1 with hCP
  have hCP1 : 1 ≤ CP := by
    rw [hCP]; have h1 : (1 : ℝ) ≤ 2 ^ (Mβ + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ max Cχ 1 := le_max_right _ _
    nlinarith
  set Cfin : ℝ := CT + CKs * (CT + 4 ^ k * (3 * ((2 + 2 * CT) * CrS))) with hCfin
  have hCK0' : 0 ≤ CKs * (CT + 4 ^ k * (3 * ((2 + 2 * CT) * CrS))) := by positivity
  have hexpo := Layer.m0_add_one_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  set CωS : ℝ := ∑ a ∈ Finset.range (2 * k + 3), Cω a with hCωS
  have hCωS0 : 0 ≤ CωS := Finset.sum_nonneg fun a _ ↦ hCω0 a
  have hCωle : ∀ a ≤ 2 * k + 2, Cω a ≤ CωS := fun a ha ↦ by
    rw [hCωS]; exact Finset.single_le_sum (f := Cω) (fun i _ ↦ hCω0 i)
        (Finset.mem_range.mpr (by omega))
  obtain ⟨N₅, hN₅f⟩ := Layer.polylog_absorb 8 Cg (2 * β) (by positivity)
  obtain ⟨N₆, hN₆f⟩ := Layer.polylog_absorb 1 Cg 1 one_pos
  obtain ⟨N₇, hN₇f⟩ :=
    Layer.polylog_absorb (16 * (2 ^ (k + 2) * ((k : ℝ) + 1) ^ 2 * (64 * Cfin * CP ^ (Mβ + 2)) *
        Crp (2 * k + 2) * ((2 : ℝ) ^ Mβ + 1) *
      4 ^ (Mβ + 1) * (2 * 2 ^ Mβ) * CωS * (4 * ((2 : ℝ) ^ Mβ + 1) + 1 + Cb k) ^ k *
        (2 * ((2 : ℝ) ^ Mβ + 1)) ^ (k + 1)))
    (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6) + CωS + Cb k * k) (7 / 4) (by norm_num)
  obtain ⟨N₈, hN₈f⟩ := Layer.polylog_absorb (32 / g.R₀) Cg (2 * β) (by positivity)
  refine ⟨max (max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆)) (max N₇ N₈), ?_⟩
  intro p hp hN κ B R K Nprev hH _ hA _ _ j L hBT hNL j' hj' hj'm t ht jp hjp hjpM
  have hN₇ : N₇ ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hN
  have hN₈ : N₈ ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hN
  have hN' := le_trans (le_max_left _ _) hN
  have hNa := le_trans (le_max_left _ _) hN'
  have hNb := le_trans (le_max_right _ _) hN'
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNa
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNa
  have hN₃ : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNa
  have hN₄ : N₄ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNa
  have hN₅ : N₅ ≤ p.N := le_trans (le_max_left _ _) hNb
  have hN₆ : N₆ ≤ p.N := le_trans (le_max_right _ _) hNb
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hjMβ : jp ≤ Mβ := hM ▸ hjpM
  have hj'k : j' ≤ k := hm0 ▸ hj'm
  have hBT' : BgTimeDataRing κ p B K j' L := bgTimeDataRing_mono hBT hj'
  have hG := hH.gauge
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hPL : K.P ≤ L := hBT.planar.P_le
  set Pb : ℝ := CP * K.P with hPb
  have hPb1 : 1 ≤ Pb := by rw [hPb]; nlinarith
  have hPb0 : 0 ≤ Pb := zero_le_one.trans hPb1
  have hPPb : K.P ≤ Pb := by rw [hPb]; nlinarith
  have hGg1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    have h1 := hG.psi0_pos; have h2 := hG.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hkM : k ≤ Mβ + 1 := by
    have : (k : ℝ) ≤ (Mβ : ℝ) + 1 := by nlinarith
    exact_mod_cast this
  set ℓ₀ : ℝ := p.gammaStar * p.ell with hℓ₀def
  set ℓ'' : ℝ := 2 * ℓ₀ with hℓ''def
  have hell : p.ell = p.N ^ (-(2 * β)) := by unfold Layer.LayerParams.ell; rw [hp]
  have hℓ₀pos : 0 < ℓ₀ := by
    rw [hℓ₀def, hell]; exact mul_pos (by linarith) (Real.rpow_pos_of_pos hNpos _)
  have hℓ''pos : 0 < ℓ'' := by rw [hℓ''def]; linarith
  have h4ℓ : 4 * ℓ'' ≤ 1 := by
    have h1 := hN₅f p.N hN₅
    have e1 : 4 * ℓ'' = (8 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ''def, hℓ₀def, hell]; ring
    rw [e1, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
    calc 8 * p.gammaStar ≤ 8 * Real.log p.N ^ Cg := by rw [← hGdef]; linarith
      _ ≤ _ := h1
  have h2ℓ : 2 * ℓ'' ≤ 1 := by linarith
  have hTρ : 2 * ℓ'' ≤ min (g.R₀ / 4) 1 := by
    refine le_min ?_ (by linarith)
    have h1 := hN₈f p.N hN₈
    have hR₀ := g.R₀_pos
    have e1 : 2 * ℓ'' = (4 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ''def, hℓ₀def, hell]; ring
    rw [e1, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]
    have h2 : 32 / g.R₀ * Real.log p.N ^ Cg ≤ p.N ^ (2 * β) := h1
    have h3 : p.gammaStar ≤ Real.log p.N ^ Cg := by rw [← hGdef]; exact hγG
    have h4 : 4 * p.gammaStar ≤ g.R₀ / 4 * (32 / g.R₀ * Real.log p.N ^ Cg) := by
      rw [show g.R₀ / 4 * (32 / g.R₀ * Real.log p.N ^ Cg) =
          8 * Real.log p.N ^ Cg by field_simp; ring]
      linarith
    exact h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hℓ₀R : ℓ₀ ≤ g.R₀ / 2 :=
    (hH.phase t ht).ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  set Lsc : ℝ := (2 * ℓ'')⁻¹ with hLsc
  have hLsc1 : 1 ≤ Lsc := (one_le_inv₀ (by positivity)).mpr h2ℓ
  have hLscN : Lsc ≤ p.N := by
    rw [hLsc, inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * β)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : p.N ^ (-(2 * β)) ≤ ℓ₀ := by
      rw [hℓ₀def, hell]; exact le_mul_of_one_le_left (by positivity) hγ1
    rw [hℓ''def]; linarith
  set bbar : ℝ := Cb j' * Real.log p.N ^ Cb j' * L with hbbar
  have hCb0 : 0 ≤ Cb j' := zero_le_one.trans (hCxb1 j').2
  have hbbar0 : 0 ≤ bbar := by positivity
  have hB : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    have h := (hamp p hp hN₃ R K Nprev hH hA j' L hBT').2.2 a ha s hs
    have h1 := hCbm a j' ha
    have h2 := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    calc _ ≤ Cb a * Real.log p.N ^ Cb a * L ^ (a + 1) := h
      _ ≤ Cb j' * Real.log p.N ^ Cb j' * L ^ (a + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCb0)
            (pow_nonneg hL0 _)
      _ = bbar * L ^ a := by rw [hbbar, pow_succ]; ring
  have hMX := Xt_le_gauge_ring g Cg p R K Nprev hH
  have hXs : Layer.EnvSmooth (Icc B.tIn B.τ) R.X :=
    (hpf p hp hN₄ R K Nprev hH hA j' L hBT' (p.gauge Cg ^ 2) hMX hL1).1
  obtain ⟨hΛ1, hΛN, hPcs⟩ := hkit p hp hN₂ R K Nprev hH hA j' L hBT' hNL bbar hbbar0 hB
  set P : Layer.Pres2 := pieceFam Pr p R Nprev jp jp with hPdef
  obtain ⟨-, hLP, -, hEsm, hsuppP, hθ0, hω0, hrows⟩ := hPcs jp hjp hjpM 1 P (Or.inl ⟨rfl, rfl⟩)
  set Aker : ℕ → ℝ → ℝ := fun i t ↦
    Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t) 0 *
      Layer.lamPow p i with hAker
  have hRP := hrp p hp hN₁ R K Nprev hH hA j' L hBT' (p.gauge Cg ^ 2) hMX P (k + 1)
      (p.N ^ (2 * p.β))
    (fun i t ↦ ((1 : ℕ) : ℝ) * Aker i t) (fun i t ↦
      B.nu κ p.N * 2 ^ jp * (((1 : ℕ) : ℝ) * Aker i t)) hΛ1 hΛN
    hθ0 hω0 hEsm hrows hsuppP
  set Fθ : ℝ → R2 → ℝ := fun s x ↦ Layer.Pres2.realTh R.X p.N P s x with hFθ
  set Fω : ℝ → R2 → ℝ := fun s x ↦ Layer.Pres2.realOm R.X p.N P s x with hFω
  obtain ⟨hFθs, hFωs⟩ := Layer.time_rates_fields_aux_realSmooth R.X hXs p.N P hEsm
  have hFts := Layer.time_rates_force_good_transport_aux_realSupp R.X p.N P ℓ₀ hsuppP
  have hFθts : ∀ s ∈ Icc B.tIn B.τ, tsupport (Fθ s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦ (hFts s hs).1
  have hFωts : ∀ s ∈ Icc B.tIn B.τ, tsupport (Fω s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦ (hFts s hs).2
  have hFθsupp : ∀ s ∈ Icc B.tIn B.τ, Function.support (Fθ s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦
    (subset_tsupport _).trans (hFθts s hs)
  have hFωsupp : ∀ s ∈ Icc B.tIn B.τ, Function.support (Fω s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦
    (subset_tsupport _).trans (hFωts s hs)
  have hHPN : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∈ Ring3D.halfPlane (3 * g.r₀ / 4), x ∈
      halfPlaneN g (B.xc s) := by
    intro s hs x hx
    have hn : ‖B.xc s‖ ≤ g.R₀ / 2 := hwf.node_ok s hs
    have h1 : |B.xc s 1| ≤ ‖B.xc s‖ := by
      have := PiLp.norm_apply_le (B.xc s) 1; rwa [Real.norm_eq_abs] at this
    have hx' : -(3 * g.r₀ / 4) < x 1 := hx
    change 0 < g.radN (B.xc s) x
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]
    have := (abs_le.mp h1).1; have := g.R₀_le; have := g.r₀_pos; linarith
  have hUsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hwf.smoothU.mono (fun z hz ↦ ⟨hz.1, hHPN z.1 hz.1 z.2 hz.2⟩)
  set Uc : Fin 2 → ℝ → R2 → ℝ := fun d s y ↦ χ y * B.U s y d with hUc
  have hUd : ∀ d : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (Uc d) := fun d ↦
    time_rates_force_good_transport_ring_s_asm_1_aux_UcSmooth B hUsm χ hχs hχsupp d
  have hUd' : ∀ d : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ χ' y * B.U s y d) := fun d ↦
    time_rates_force_good_transport_ring_s_asm_1_aux_UcSmooth B hUsm χ' hχ's hχ'supp d
  have hTr : ∀ (d : Fin 2) (s : ℝ), Analysis.taylorTrunc Mβ (fun y ↦ Uc d s y) =
      Analysis.taylorTrunc Mβ (fun y ↦ B.U s y d) :=
    fun d s ↦ Layer.taylor_rem_ball_aux_trunc_congr Mβ Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity : (0 : ℝ) < 2 * ρ₀))
      fun y hy ↦ by
        change χ y * B.U s y d = B.U s y d;
            rw [hχ1 y (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le), one_mul]
  set Tc : Fin 2 → ℝ → R2 → ℝ :=
    fun d s x ↦ Uc d s x - Analysis.taylorTrunc Mβ (fun y ↦ Uc d s y) x with hTc
  have hTay : ∀ d : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      Analysis.taylorTrunc Mβ (fun y ↦ Uc d s y) x) ∧
      ∀ (n' : ℕ), ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        iteratedDerivWithin n' (fun s ↦ Analysis.taylorTrunc Mβ (fun y ↦ Uc d s y) x)
          (Icc B.tIn B.τ) t =
          Analysis.taylorTrunc Mβ (fun y ↦
            iteratedDerivWithin n' (fun s ↦ Uc d s y) (Icc B.tIn B.τ) t) x :=
    fun d ↦ Layer.timeRows_rowTh_taylor_aux_tayComm hab _ (hUd d) Mβ
  have hTcs : ∀ d : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (Tc d) := fun d ↦ (hUd d).sub (hTay d).1
  have hℓρ : ℓ₀ ≤ 2 * ρ₀ := by
    rw [hρ₀]; rcases le_total 1 (g.r₀ / 4) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [hℓ₀R, g.R₀_le]
  have hTcEq : ∀ (d : Fin 2) (s : ℝ) (x : R2), ‖x‖ ≤ 2 * ρ₀ →
      Tc d s x = (B.U s x - B.PMU p.M s x) d := by
    intro d s x hx
    change χ x * B.U s x d - Analysis.taylorTrunc Mβ (fun y ↦ Uc d s y) x = _
    rw [hχ1 x hx, one_mul, hTr, PiLp.sub_apply, Layer.PMU_apply_eq_taylorTrunc, hM]
  have hfunθ : ∀ s ∈ Icc B.tIn B.τ, ∀ x,
      Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev jp) jp s x =
      Tc 0 s x * pd 0 (Fθ s) x + Tc 1 s x * pd 1 (Fθ s) x := by
    intro s hs x
    have e0 : Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev jp) jp s x =
        (B.U s x - B.PMU p.M s x) 0 * pd 0 (Fθ s) x + (B.U s x - B.PMU p.M s x) 1 *
          pd 1 (Fθ s) x := rfl
    rw [e0]
    by_cases hx : ‖x‖ ≤ 2 * ρ₀
    · rw [hTcEq 0 s x hx, hTcEq 1 s x hx]
    · have hz : ∀ d : Fin 2, pd d (Fθ s) x = 0 := fun d ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (by
          have := (((tsupport_iteratedPartialDeriv_subset [d] _).trans (hFθts s hs)) h)
          rw [Metric.mem_ball, dist_zero_right] at this; linarith)
      rw [hz 0, hz 1]; ring
  obtain ⟨h1f, c1f, c3f, crf, hh1s, hc1s, -, hcrs, hagreeW, hh1rows, hWrows⟩ :=
    hCrf j' p K L hwf hBT' hL1 hPL
  have hμs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s (_ : R2) ↦ B.mu s) :=
    hBT.smoothMu.comp contDiff_fst.contDiffOn fun z hz ↦ hz.1
  set PMU1 : ℝ → R2 → ℝ := fun s x ↦ Analysis.taylorTrunc Mβ (fun y ↦ Uc 1 s y) x with hPMU1
  set W1 : ℝ → R2 → ℝ := fun s x ↦ Tc 1 s x * h1f s x with hW1
  set W2 : ℝ → R2 → ℝ := fun s x ↦ PMU1 s x * c1f s x with hW2
  set W3 : ℝ → R2 → ℝ := fun s x ↦ B.mu s * crf s x with hW3
  have hW1s : Layer.EnvSmooth (Icc B.tIn B.τ) W1 := (hTcs 1).mul hh1s
  have hW2s : Layer.EnvSmooth (Icc B.tIn B.τ) W2 := (hTay 1).1.mul hc1s
  have hW3s : Layer.EnvSmooth (Icc B.tIn B.τ) W3 := hμs.mul hcrs
  have hfunω : ∀ s ∈ Icc B.tIn B.τ, ∀ x,
      Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev jp) jp s x =
      (Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x) -
        (W1 s x * Fω s x + W2 s x * Fω s x + W3 s x * Fω s x) := by
    intro s hs x
    have e0 : Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev jp) jp s x =
        ((B.U s x - B.PMU p.M s x) 0 * pd 0 (Fω s) x +
          (B.U s x - B.PMU p.M s x) 1 * pd 1 (Fω s) x) -
          ((B.U s x 1 / B.rad s x - B.PMU p.M s x 1 * B.PMinvR p.M s x) +
            B.mu s * (B.rc s / B.rad s x - B.PMrcOverR p.M s x)) * Fω s x := rfl
    rw [e0]
    have hPM1 : ∀ x, PMU1 s x = B.PMU p.M s x 1 := fun x ↦ by
      change Analysis.taylorTrunc Mβ (fun y ↦ Uc 1 s y) x =
          _; rw [hTr, Layer.PMU_apply_eq_taylorTrunc, hM]
    by_cases hx : ‖x‖ < min (g.R₀ / 2) (2 * ρ₀)
    · have hx1 : x ∈ Metric.ball (0 : R2) (g.R₀ / 2) := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hx (min_le_left _ _)
      have hx2 : ‖x‖ ≤ 2 * ρ₀ := (lt_of_lt_of_le hx (min_le_right _ _)).le
      obtain ⟨e1, e2, -, e4⟩ := hagreeW s hs x hx1
      rw [hTcEq 0 s x hx2, hTcEq 1 s x hx2]
      simp only [hW1, hW2, hW3, hPM1, e1, e2, e4, hTcEq 1 s x hx2, hM, PiLp.sub_apply]
      ring
    · have hxn : x ∉ tsupport (Fω s) := fun h ↦ hx (by
        have h1 := hFωts s hs h; rw [Metric.mem_ball, dist_zero_right] at h1
        exact lt_min (lt_of_lt_of_le h1 hℓ₀R) (lt_of_lt_of_le h1 hℓρ))
      have hz : Fω s x = 0 := image_eq_zero_of_notMem_tsupport hxn
      have hzd : ∀ d : Fin 2, pd d (Fω s) x = 0 := fun d ↦
        image_eq_zero_of_notMem_tsupport fun h ↦
          hxn ((tsupport_iteratedPartialDeriv_subset [d] _) h)
      rw [hz, hzd 0, hzd 1]; ring
  set T2 : ℝ := 2 * ℓ'' with hT2
  have hT2pos : 0 < T2 := by rw [hT2]; positivity
  have hUb0 : ∀ (d : Fin 2), ∀ i1 ≤ j', ∀ t ∈ Icc B.tIn B.τ, ∀ k' ≤ Mβ + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k'
      (fun y ↦ iteratedDerivWithin i1 (fun s ↦ B.U s y d) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k' + 1) * L ^ i1) := by
    intro d i1 hi1 t ht k' hk'
    have hk'' : k' ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by
      rw [hM]; have : Mβ + 1 ≤ (Mβ + 1) * (2 * Mβ + 2) :=
        Nat.le_mul_of_pos_right _ (by omega); omega
    exact hBT'.planar.dtU' i1 hi1 t ht d k' hk''
  have hUb : ∀ (d : Fin 2), ∀ i1 ≤ j', ∀ t ∈ Icc B.tIn B.τ, ∀ k' ≤ Mβ + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k'
      (fun y ↦ iteratedDerivWithin i1 (fun s ↦ Uc d s y) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Pb ^ (k' + 1) * L ^ i1) := by
    intro d i1 hi1 t ht k' hk'
    have h := time_rates_force_good_transport_ring_s_asm_1_aux_UcRows hab (fun s y ↦ B.U s y d) χ χ'
        hχs (Mβ + 1) Cχ hCχ0 hCχb
      (Metric.ball (0 : R2) (5 * ρ₀ / 2)) Metric.isOpen_ball hχO hχ'O (hUd' d) K.P L hP1 hL0 i1 ht
      (fun k'' hk'' ↦ hUb0 d i1 hi1 t ht k'' hk'') k' hk'
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (2 : ℝ) ^ k' * Cχ ≤ CP := by
      rw [hCP]
      calc (2 : ℝ) ^ k' * Cχ ≤ 2 ^ (Mβ + 1) * max Cχ 1 :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) hk') (le_max_left _ _) hCχ0 (by positivity)
        _ = _ := rfl
    have h2 : CP ≤ CP ^ (k' + 1) := le_self_pow₀ hCP1 (by omega)
    calc (2 : ℝ) ^ k' * (Cχ * (K.P ^ (k' + 1) * L ^ i1)) =
          (2 ^ k' * Cχ) * (K.P ^ (k' + 1) * L ^ i1) := by ring
      _ ≤ CP ^ (k' + 1) * (K.P ^ (k' + 1) * L ^ i1) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = Pb ^ (k' + 1) * L ^ i1 := by rw [hPb, mul_pow]; ring
  have hRowsU := fun (d : Fin 2) ↦
      time_rates_force_good_transport_ring_s_asm_1_aux_TcRows hab Mβ j' (Uc d) (hUd d) Pb L hPb1 hL0
      (hUb d) CT hCT0 hCT
    ℓ'' hℓ''pos h2ℓ ht
  have hTcRows : ∀ (d : Fin 2), ∀ i1 ≤ j', ∀ v : List (Fin 2), v.length ≤ Mβ + 1 →
      ∀ y ∈ Metric.ball (0 : R2) T2,
      |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i1 (fun s ↦ Tc d s y) (Icc B.tIn B.τ) t) y| ≤
        (CT * (Pb ^ (Mβ + 2) * L ^ i1) * T2 ^ (Mβ + 1)) * (T2⁻¹) ^ v.length :=
    fun d i1 hi1 v hv y hy ↦ (hRowsU d).1 i1 hi1 v hv y hy
  have hPMUrows : ∀ i1 ≤ j', ∀ v : List (Fin 2), v.length ≤ Mβ + 1 → ∀ y ∈ Metric.ball (0 : R2) T2,
      |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i1 (fun s ↦ PMU1 s y) (Icc B.tIn B.τ) t) y| ≤
        ((1 + CT) * Pb ^ (Mβ + 2) * L ^ i1) * (T2⁻¹) ^ v.length :=
    fun i1 hi1 v hv y hy ↦ (hRowsU 1).2 i1 hi1 v hv y hy
  have hconst : ∀ (cc : ℝ) (v : List (Fin 2)), ∃ c' : ℝ, iteratedPartialDeriv v (fun _ : R2 ↦ cc) =
      (fun _ ↦ c') ∧ |c'| ≤ |cc| := by
    intro cc v
    induction v with
    | nil => exact ⟨cc, rfl, le_rfl⟩
    | cons d w ih =>
        obtain ⟨c', hc', _⟩ := ih
        refine ⟨0, ?_, by simp⟩
        change PDE.partialDeriv d (iteratedPartialDeriv w (fun _ : R2 ↦ cc)) = _
        rw [hc']; funext y
        change fderiv ℝ (fun _ : R2 ↦ c') y (e d) = 0
        simp
  have hμrows : ∀ i1 ≤ j', ∀ v : List (Fin 2), v.length ≤ Mβ + 1 → ∀ y ∈ Metric.ball (0 : R2) T2,
      |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i1 (fun s ↦ (fun s (_ : R2) ↦ B.mu s) s y) (Icc B.tIn B.τ) t) y| ≤
        (Pb ^ (Mβ + 2) * L ^ i1) * (T2⁻¹) ^ v.length := by
    intro i1 hi1 v _ y _
    obtain ⟨c', hc', hcb⟩ := hconst (iteratedDerivWithin i1 B.mu (Icc B.tIn B.τ) t) v
    have e1 :
        (fun y : R2 ↦ iteratedDerivWithin i1 (fun s ↦
          (fun s (_ : R2) ↦ B.mu s) s y) (Icc B.tIn B.τ) t) =
        fun _ ↦ iteratedDerivWithin i1 B.mu (Icc B.tIn B.τ) t := rfl
    rw [e1, hc']
    have hμ1 : 1 ≤ (T2⁻¹) ^ v.length :=
      one_le_pow₀ ((one_le_inv₀ hT2pos).mpr (by rw [hT2]; exact h2ℓ))
    refine hcb.trans ((hBT'.dtMu i1 hi1 t ht).trans ?_)
    calc K.P * L ^ i1 ≤ Pb ^ (Mβ + 2) * L ^ i1 :=
          mul_le_mul_of_nonneg_right (hPPb.trans (le_self_pow₀ hPb1 (by omega))) (pow_nonneg hL0 _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hμ1
  have hGωs : ∀ d : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ pd d (Fω s) x) := fun d ↦
    (Kit.iterPartial_slice_contDiffOn Fω _ _ hFωs [d]).1
  have hGθs : ∀ d : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ pd d (Fθ s) x) := fun d ↦
    (Kit.iterPartial_slice_contDiffOn Fθ _ _ hFθs [d]).1
  clear hrp hkit hamp hpf hPcs hEsm hFts
  set Lb1 : ℝ := (2 : ℝ) ^ jp + 1 with hLb1
  set MX : ℝ := p.gauge Cg ^ 2 with hMXdef
  set Λ : ℝ := p.N * Lb1 * (MX + 1) with hΛdef
  set Φ : ℝ := p.N ^ (1 - 2 * p.β) * Lb1 * p.gammaStar * (MX + 1) * (L + K.P ^ 2) with hΦdef
  set Aω : ℕ → ℝ := fun i ↦ B.nu κ p.N * 2 ^ jp * (((1 : ℕ) : ℝ) * Aker i t) with hAωdef
  set Gz : ℕ → ℝ := fun i2 ↦ Crp (2 * k + 2) * Lb1 *
      ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * Aω (i2 - a) with hGzdef
  have hMX0 : 0 ≤ MX := by positivity
  have hLb1ge : (1 : ℝ) ≤ Lb1 := by
    rw [hLb1]; have : (0 : ℝ) ≤ 2 ^ jp := pow_nonneg zero_le_two jp; linarith
  have hLb10 : (0 : ℝ) ≤ Lb1 := zero_le_one.trans hLb1ge
  have hLθ : ((P.th.L : ℕ) : ℝ) + 1 ≤ Lb1 := by
    rw [hLb1]; exact_mod_cast Nat.add_le_add_right hLP.1 1
  have hLω : ((P.om.L : ℕ) : ℝ) + 1 ≤ Lb1 := by
    rw [hLb1]; exact_mod_cast Nat.add_le_add_right hLP.2 1
  have hAker0 : ∀ i, 0 ≤ Aker i t := fun i ↦ by
    have h := hθ0 i t; rw [Nat.cast_one, one_mul] at h; exact h
  have hAω0 : ∀ i, 0 ≤ Aω i := fun i ↦ hω0 i t
  have hνge : 1 ≤ B.nu κ p.N * 2 ^ jp := by
    have h3 : p.gauge Cg ≤ p.N := by
      have := hN₆f p.N hN₆; rw [one_mul, Real.rpow_one] at this; rwa [hGdef]
    exact Layer.time_rates_force_good_transport_aux_nu p.N (p.gauge Cg) κ B.Aflat jp hNpos hGg1 h3
        hG.kappa.1 hG.kappa.2.2
      hG.Aflat.1 hG.Aflat.2
  have hθω : ∀ i, ((1 : ℕ) : ℝ) * Aker i t ≤ Aω i := fun i ↦ by
    rw [hAωdef]; exact le_mul_of_one_le_left (by rw [Nat.cast_one, one_mul]; exact hAker0 i) hνge
  have hΦ0 : 0 ≤ Φ := by rw [hΦdef]; positivity
  have hGz0 : ∀ i2, 0 ≤ Gz i2 := fun i2 ↦ by
    rw [hGzdef]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (hCrp1 _)) hLb10)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg hΦ0 _) (hAω0 _))
  have hΛ1 : Lsc ≤ Λ := by
    rw [hΛdef]
    calc Lsc ≤ p.N := hLscN
      _ = p.N * 1 * 1 := by ring
      _ ≤ p.N * Lb1 * (MX + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLb1ge hNpos.le) (by linarith) zero_le_one
            (mul_nonneg hNpos.le hLb10)
  have hNle0 : 0 ≤ p.N := hNpos.le
  have hN12β : 0 ≤ p.N ^ (1 - 2 * p.β) := Real.rpow_nonneg hNle0 _
  have hΦr : ∀ Lr : ℝ, 0 ≤ Lr → Lr ≤ Lb1 →
      0 ≤ p.N ^ (1 - 2 * p.β) * Lr * p.gammaStar * (MX + 1) * (L + K.P ^ 2) ∧
      p.N ^ (1 - 2 * p.β) * Lr * p.gammaStar * (MX + 1) * (L + K.P ^ 2) ≤ Φ := by
    intro Lr hLr0 hLr
    have hγ0 : 0 ≤ p.gammaStar := by linarith
    have hLP0 : 0 ≤ L + K.P ^ 2 := by positivity
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hN12β hLr0) hγ0) (by linarith)) hLP0, ?_⟩
    rw [hΦdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLr hN12β) hγ0) (by linarith)) hLP0
  have hLθ0 : (0 : ℝ) ≤ (P.th.L : ℝ) + 1 := by positivity
  have hLω0 : (0 : ℝ) ≤ (P.om.L : ℝ) + 1 := by positivity
  have hΛpow0 : ∀ n : ℕ, 0 ≤ (p.N * Lb1 * (MX + 1)) ^ n := fun n ↦
    pow_nonneg (mul_nonneg (mul_nonneg hNle0 hLb10) (by linarith)) n
  have hcnθ : ∀ i2 ≤ j', ∀ n ≤ k - j' + 1,
      Analysis.cn n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fθ s y) (Icc B.tIn B.τ) t) ≤
        Gz i2 * Λ ^ n := by
    intro i2 hi2 n hn
    have h := (hRP i2 (by omega) n (by omega) t ht).1
    have hmaj := Layer.time_rates_force_good_transport_aux_cnmaj i2 n (Crp (i2 + n))
        (Crp (2 * k + 2))
        ((P.th.L : ℝ) + 1) Lb1
      p.N MX _ Φ (fun i ↦ ((1 : ℕ) : ℝ) * Aker i t) Aω (zero_le_one.trans (hCrp1 _))
        (hCrpm _ _ (by omega)) hLθ0 hLθ
      hNle0 hMX0 (hΦr _ hLθ0 hLθ).1 (hΦr _ hLθ0 hLθ).2 (fun i ↦ by
        rw [Nat.cast_one, one_mul]; exact hAker0 i) hθω
    have hrhs0 : 0 ≤ (Crp (2 * k + 2) * Lb1 * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * Aω (i2 - a)) *
        (p.N * Lb1 * (MX + 1)) ^ n :=
          mul_nonneg (by have := hGz0 i2; rwa [hGzdef] at this) (hΛpow0 n)
    have h' := Layer.cn_le_of_cnorm_le hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hmaj))
    rw [hGzdef, hΛdef]; exact h'
  have hcnω : ∀ i2 ≤ j', ∀ n ≤ k - j' + 1,
      Analysis.cn n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fω s y) (Icc B.tIn B.τ) t) ≤
        Gz i2 * Λ ^ n := by
    intro i2 hi2 n hn
    have h := (hRP i2 (by omega) n (by omega) t ht).2
    have hmaj := Layer.time_rates_force_good_transport_aux_cnmaj i2 n (Crp (i2 + n))
        (Crp (2 * k + 2))
        ((P.om.L : ℝ) + 1) Lb1
      p.N MX _ Φ Aω Aω (zero_le_one.trans (hCrp1 _)) (hCrpm _ _ (by omega)) hLω0 hLω
      hNle0 hMX0 (hΦr _ hLω0 hLω).1 (hΦr _ hLω0 hLω).2 hAω0 (fun i ↦ le_rfl)
    have hrhs0 : 0 ≤ (Crp (2 * k + 2) * Lb1 * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * Aω (i2 - a)) *
        (p.N * Lb1 * (MX + 1)) ^ n :=
          mul_nonneg (by have := hGz0 i2; rwa [hGzdef] at this) (hΛpow0 n)
    have h' := Layer.cn_le_of_cnorm_le hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hmaj))
    rw [hGzdef, hΛdef]; exact h'
  set bdc : ℝ → ℕ → ℝ := fun cc i1 ↦
      2 ^ (k - j') * (cc * (Pb ^ (Mβ + 2) * L ^ i1) * T2 ^ (Mβ + 1)) *
      ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - i1) * Λ ^ (k - j' + 1))) with hbdc
  set Totc : ℝ → ℝ := fun cc ↦ ∑ n1 ∈ Finset.range (j' + 1),
      (j'.choose n1 : ℝ) * (2 * bdc cc n1) with hTotc
  have hbdc0 : ∀ cc, 0 ≤ cc → ∀ i1, 0 ≤ bdc cc i1 := fun cc hcc i1 ↦ by
    rw [hbdc]; have := hGz0 (j' - i1)
    have : 0 ≤ Λ ^ (k - j' + 1) := hΛpow0 _
    have : 0 ≤ T2 ^ (Mβ + 1) := pow_nonneg hT2pos.le _
    have : 0 ≤ K.P := by linarith
    positivity
  have hTot0 : ∀ cc, 0 ≤ cc → 0 ≤ Totc cc := fun cc hcc ↦ by
    rw [hTotc]; exact Finset.sum_nonneg fun n1 _ ↦ by have := hbdc0 cc hcc n1; positivity
  have hbdlin : ∀ cc i1, bdc cc i1 = cc * bdc 1 i1 := fun cc i1 ↦ by simp only [hbdc]; ring
  have hTotlin : ∀ cc, Totc cc = cc * Totc 1 := fun cc ↦ by
    simp only [hTotc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n1 _ ↦ ?_
    rw [hbdlin cc n1]; ring
  have hbdmono : ∀ cc cc', 0 ≤ cc → cc ≤ cc' → ∀ i1, bdc cc i1 ≤ bdc cc' i1 :=
    fun cc cc' _ hle i1 ↦ by
    rw [hbdlin cc, hbdlin cc']; exact mul_le_mul_of_nonneg_right hle (hbdc0 1 zero_le_one i1)
  have hTerm : ∀ (Fr : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc B.tIn B.τ) Fr →
      (∀ s ∈ Icc B.tIn B.τ, Function.support (Fr s) ⊆ Metric.ball (0 : R2) ℓ₀) →
      (∀ i2 ≤ j', ∀ n ≤ k - j' + 1,
        Analysis.cn n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fr s y) (Icc B.tIn B.τ) t) ≤
          Gz i2 * Λ ^ n) →
      ∀ (d : Fin 2), ∀ i1 ≤ j', Analysis.cnorm (k - j') (fun x ↦
        iteratedDerivWithin i1 (fun s ↦ Tc d s x) (Icc B.tIn B.τ) t *
          iteratedDerivWithin (j' - i1) (fun s ↦ pd d (Fr s) x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (bdc CT i1) :=
    fun Fr hFrs hFrsupp hcn d i1 hi1 ↦
      Layer.time_rates_force_good_transport_aux_term hab Mβ (k - j') j' (by omega) (Uc d)
        (hUd d) Pb L hPb1 hL0
        (hUb d) CT hCT0 hCT Fr hFrs ℓ₀ hℓ₀pos (by rw [hℓ''def] at h4ℓ; linarith) hFrsupp Gz Λ hGz0
        (by simpa only [hLsc, hℓ''def] using hΛ1) ht hcn d i1 hi1
  have hsumθ := Layer.timeRows_rowOm_transport_aux_leib hab Tc
      (fun d s x ↦ pd d (Fθ s) x) hTcs hGθs j'
      (k - j') ht (bdc CT)
    (hbdc0 CT hCT0) (hTerm Fθ hFθs hFθsupp hcnθ)
  have hsumω := Layer.timeRows_rowOm_transport_aux_leib hab Tc
      (fun d s x ↦ pd d (Fω s) x) hTcs hGωs j'
      (k - j') ht (bdc CT)
    (hbdc0 CT hCT0) (hTerm Fω hFωs hFωsupp hcnω)
  have hsumθ' : Analysis.cnorm (k - j') (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Tc 0 s x * pd 0 (Fθ s) x + Tc 1 s x * pd 1 (Fθ s) x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Totc CT) := by
    omega
  have hsumω' : Analysis.cnorm (k - j') (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Tc 0 s x * pd 0 (Fω s) x + Tc 1 s x * pd 1 (Fω s) x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Totc CT) := by
    omega
  clear hsumθ hsumω hTerm hcnθ hrows hRP hsuppP hΦr hCT hUb hRowsU hconst
  clear_value Totc bdc
  have hT2e : T2 = 2 * (2 * ℓ₀) := by rw [hT2, hℓ''def]
  have hT2le : T2 ≤ min (g.R₀ / 4) 1 := by rw [hT2]; exact hTρ
  have hμge1 : 1 ≤ T2⁻¹ := (one_le_inv₀ hT2pos).mpr (by rw [hT2]; exact h2ℓ)
  have hballT : Metric.ball (0 : R2) T2 ⊆ Metric.ball (0 : R2) (g.R₀ / 2) :=
    Metric.ball_subset_ball
      (by have h1 := hT2le.trans (min_le_left (g.R₀ / 4) 1); have h2 := g.R₀_pos; linarith)
  have hkM' : k - j' ≤ Mβ + 1 := by omega
  have hCrj : Crf j' ≤ CrS := hCrle j' hj'k
  have hℓ4 : 4 * ℓ₀ ≤ 1 := by rw [hℓ''def] at h4ℓ; linarith
  have hΛ' : (2 * (2 * ℓ₀))⁻¹ ≤ Λ := by simpa only [hLsc, hℓ''def] using hΛ1
  have hWbound : ∀ (Wf Af Bf : ℝ → R2 → ℝ) (aA : ℝ), 0 ≤ aA → Wf = (fun s x ↦ Af s x * Bf s x) →
      Layer.EnvSmooth (Icc B.tIn B.τ) Af → Layer.EnvSmooth (Icc B.tIn B.τ) Bf →
      ∀ (KA KB : ℕ → ℝ), (∀ i, 0 ≤ KA i) → (∀ i, 0 ≤ KB i) →
      (∀ i ≤ j', ∀ v : List (Fin 2), v.length ≤ k - j' → ∀ y ∈ Metric.ball (0 : R2) T2,
        |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i (fun s ↦ Af s y) (Icc B.tIn B.τ) t)
            y| ≤ KA i * (T2⁻¹) ^ v.length) →
      (∀ i ≤ j', ∀ v : List (Fin 2), v.length ≤ k - j' → ∀ y ∈ Metric.ball (0 : R2) T2,
        |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i (fun s ↦ Bf s y) (Icc B.tIn B.τ) t)
            y| ≤ KB i * (T2⁻¹) ^ v.length) →
      (∀ i i2, i2 ≤ i → i ≤ j' → KA i2 * KB (i - i2) ≤
            aA * CrS * Pb ^ (Mβ + 2) * L ^ i * T2 ^ (Mβ + 1)) →
      Analysis.cnorm (k - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦ Wf s x * Fω s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Totc (4 ^ k * aA * CrS)) := by
    intro Wf Af Bf aA haA hWf hAs hBs KA KB hKA0 hKB0 hAr hBr hprodb
    rw [hWf, hTotc]
    have hT2e : T2 = 2 * (2 * ℓ₀) := by rw [hT2, hℓ''def]
    have h := time_rates_force_good_transport_ring_s_asm_1_aux_wTerm hab k j' Mβ hj'k ℓ₀ hℓ₀pos hℓ4
        Λ hΛ' Gz hGz0 Pb L CrS aA hPb0 hL0 hCrS0 haA Fω hFωs hFωsupp ht
      hcnω Af Bf hAs hBs KA KB hKA0 hKB0 (by rw [← hT2e]; exact hAr) (by rw [← hT2e]; exact hBr)
        (by rw [← hT2e]; exact hprodb)
    rw [← hT2e] at h
    simp only [hbdc]
    exact h
  have hvM : ∀ v : List (Fin 2), v.length ≤ k - j' → v.length ≤ Mβ + 1 := fun v hv ↦ hv.trans hkM'
  set aW : ℝ := 2 + 2 * CT with haW
  have hTotmono : ∀ cc cc', 0 ≤ cc → cc ≤ cc' → Totc cc ≤ Totc cc' := fun cc cc' _ hle ↦ by
    rw [hTotlin cc, hTotlin cc']; exact mul_le_mul_of_nonneg_right hle (hTot0 1 zero_le_one)
  have hKBw : ∀ i ≤ j', ∀ v : List (Fin 2), v.length ≤ k - j' → ∀ y ∈ Metric.ball (0 : R2) T2,
      |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i (fun s ↦ h1f s y) (Icc B.tIn B.τ) t) y| ≤
        (Crf j' * L ^ i) * (T2⁻¹) ^ v.length := fun i hi v hv y hy ↦
    (hh1rows i hi t ht v (hvM v hv) y (hballT hy)).trans
      (le_mul_of_one_le_right (by have := hCrf0 j'; positivity) (one_le_pow₀ hμge1))
  have hKA1 : ∀ i : ℕ, 0 ≤ CT * (Pb ^ (Mβ + 2) * L ^ i) * T2 ^ (Mβ + 1) := fun i ↦ by positivity
  have hKB1 : ∀ i : ℕ, 0 ≤ Crf j' * L ^ i := fun i ↦ mul_nonneg (hCrf0 j') (pow_nonneg hL0 i)
  have hKA2 : ∀ i : ℕ, 0 ≤ (1 + CT) * Pb ^ (Mβ + 2) * L ^ i := fun i ↦ by positivity
  have hKB2 : ∀ i : ℕ, 0 ≤ Crf j' * L ^ i * T2 ^ (Mβ + 1) :=
    fun i ↦ mul_nonneg (hKB1 i) (pow_nonneg hT2pos.le _)
  have hKA3 : ∀ i : ℕ, 0 ≤ Pb ^ (Mβ + 2) * L ^ i := fun i ↦ by positivity
  have h1CT : (0 : ℝ) ≤ 1 + CT := by positivity
  have hW1b : Analysis.cnorm (k - j') (fun x ↦
      iteratedDerivWithin j' (fun s ↦ W1 s x * Fω s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (Totc (4 ^ k * aW * CrS)) := by
    refine (hWbound W1 (Tc 1) h1f CT hCT0 rfl (hTcs 1) hh1s
      (fun i ↦ CT * (Pb ^ (Mβ + 2) * L ^ i) * T2 ^ (Mβ + 1)) (fun i ↦ Crf j' * L ^ i) hKA1 hKB1
      (fun i hi v hv y hy ↦ hTcRows 1 i hi v (hvM v hv) y hy) hKBw
      (fun i i2 hi2 _ ↦ ?_)).trans (ENNReal.ofReal_le_ofReal (hTotmono _ _ (by positivity) ?_))
    · have e : L ^ i2 * L ^ (i - i2) = L ^ i := by rw [← pow_add, Nat.add_sub_cancel' hi2]
      calc CT * (Pb ^ (Mβ + 2) * L ^ i2) * T2 ^ (Mβ + 1) * (Crf j' * L ^ (i - i2))
          = CT * Crf j' * Pb ^ (Mβ + 2) * (L ^ i2 * L ^ (i - i2)) * T2 ^ (Mβ + 1) := by ring
        _ ≤ CT * CrS * Pb ^ (Mβ + 2) * L ^ i * T2 ^ (Mβ + 1) := by
            rw [e]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hCrle j' hj'k) hCT0) (pow_nonneg hPb0 _)) (pow_nonneg hL0
                _)) (pow_nonneg hT2pos.le _)
    · have hle : CT ≤ aW := by rw [haW]; linarith only [hCT0]
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (pow_nonneg (by norm_num) _)) hCrS0
  have hW2b : Analysis.cnorm (k - j') (fun x ↦
      iteratedDerivWithin j' (fun s ↦ W2 s x * Fω s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (Totc (4 ^ k * aW * CrS)) := by
    refine (hWbound W2 PMU1 c1f (1 + CT) h1CT rfl (hTay 1).1 hc1s
      (fun i ↦ (1 + CT) * Pb ^ (Mβ + 2) * L ^ i) (fun i ↦ Crf j' * L ^ i * T2 ^ (Mβ + 1)) hKA2 hKB2
      (fun i hi v hv y hy ↦ hPMUrows i hi v (hvM v hv) y hy)
      (fun i hi v hv y hy ↦ (hWrows T2 hT2pos hT2le i hi t ht v (hvM v hv) y hy).1)
      (fun i i2 hi2 _ ↦ ?_)).trans (ENNReal.ofReal_le_ofReal (hTotmono _ _ (by positivity) ?_))
    · have e : L ^ i2 * L ^ (i - i2) = L ^ i := by rw [← pow_add, Nat.add_sub_cancel' hi2]
      calc (1 + CT) * Pb ^ (Mβ + 2) * L ^ i2 * (Crf j' * L ^ (i - i2) * T2 ^ (Mβ + 1))
          = (1 + CT) * Crf j' * Pb ^ (Mβ + 2) * (L ^ i2 * L ^ (i - i2)) * T2 ^ (Mβ + 1) := by ring
        _ ≤ (1 + CT) * CrS * Pb ^ (Mβ + 2) * L ^ i * T2 ^ (Mβ + 1) := by
            rw [e]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hCrle j' hj'k) (by linarith only [hCT0]))
                (pow_nonneg hPb0 _)) (pow_nonneg hL0 _))
              (pow_nonneg hT2pos.le _)
    · have hle : 1 + CT ≤ aW := by rw [haW]; linarith only [hCT0]
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (pow_nonneg (by norm_num) _)) hCrS0
  have hW3b : Analysis.cnorm (k - j') (fun x ↦
      iteratedDerivWithin j' (fun s ↦ W3 s x * Fω s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (Totc (4 ^ k * aW * CrS)) := by
    refine (hWbound W3 (fun s (_ : R2) ↦ B.mu s) crf 1 zero_le_one rfl hμs hcrs
      (fun i ↦ Pb ^ (Mβ + 2) * L ^ i) (fun i ↦ Crf j' * L ^ i * T2 ^ (Mβ + 1)) hKA3 hKB2
      (fun i hi v hv y hy ↦ hμrows i hi v (hvM v hv) y hy)
      (fun i hi v hv y hy ↦ (hWrows T2 hT2pos hT2le i hi t ht v (hvM v hv) y hy).2.2)
      (fun i i2 hi2 _ ↦ ?_)).trans (ENNReal.ofReal_le_ofReal (hTotmono _ _ (by positivity) ?_))
    · have e : L ^ i2 * L ^ (i - i2) = L ^ i := by rw [← pow_add, Nat.add_sub_cancel' hi2]
      calc Pb ^ (Mβ + 2) * L ^ i2 * (Crf j' * L ^ (i - i2) * T2 ^ (Mβ + 1))
          = 1 * Crf j' * Pb ^ (Mβ + 2) * (L ^ i2 * L ^ (i - i2)) * T2 ^ (Mβ + 1) := by ring
        _ ≤ 1 * CrS * Pb ^ (Mβ + 2) * L ^ i * T2 ^ (Mβ + 1) := by
            rw [e]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hCrle j' hj'k) zero_le_one) (pow_nonneg hPb0 _))
                (pow_nonneg hL0 _)) (pow_nonneg hT2pos.le _)
    · have hle : (1 : ℝ) ≤ aW := by rw [haW]; linarith only [hCT0]
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (pow_nonneg (by norm_num) _)) hCrS0
  have hvel : velCnormRing g (B.xc t) (k - j')
      (velFormRing Kop (B.xc t) (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t)) ≤
      ENNReal.ofReal (CKs * (Totc CT + 3 * Totc (4 ^ k * aW * CrS))) := by
    have hX0 : 0 ≤ Totc CT := hTot0 CT hCT0
    have hY0 : 0 ≤ Totc (4 ^ k * aW * CrS) := hTot0 _ (by positivity)
    have h := time_rates_force_good_transport_ring_s_asm_1_aux_omAssemble Kop hab k j' ht
        (B.xc t) Tc Fω W1 W2 W3
      (fun s x ↦ Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev jp) jp s x) hTcs hGωs hFωs hW1s
        hW2s hW3s hfunω
      ℓ₀ hℓ₀R hFωts (Totc CT) (Totc (4 ^ k * aW * CrS)) hX0 hY0 hsumω' hW1b hW2b hW3b (CK (k - j'))
      (hCK (k - j') (B.xc t) (hwf.node_ok t ht))
    exact h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hCKle (k - j') (by omega)) (by positivity)))
  have hbook : Totc (2 * Cfin) ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16 := by
    have hE16 : max (envScale p R 1 t) 0 ≤ 64 * p.N ^ (-1 + p.β) := by
      refine max_le ?_ (by positivity)
      have h0 := (hA t ht).2
      have h : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
        have hθ : 0 ≤ p.thetaPark := p.thetaPark_pos.le
        linarith
      simp only [envScale, Layer.LayerParams.thetaPark] at h ⊢
      have : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
      rw [this, mul_one]; exact h
    have hE : max (envScale p R 1 t) 0 / 32 ≤ 2 * p.N ^ (-1 + p.β) := by linarith
    have hexpo' : (k : ℝ) + 1 - 2 * p.β * Mβ ≤ -2 - 4 * p.β := by rw [hp]; exact hexpo
    have h2Cfin : 0 ≤ 64 * Cfin * CP ^ (Mβ + 2) := by positivity
    have hT2eq : T2 = 4 * p.gammaStar * p.N ^ (-(2 * p.β)) := by
      rw [hT2, hℓ''def, hℓ₀def, hell, hp]; ring
    have hAωeq : ∀ i, Aω i / 32 =
        B.nu κ p.N * 2 ^ jp * (((1 : ℕ) : ℝ) * (Cω i * Real.log p.N ^ Cω i *
        (L + Cb j' * Real.log p.N ^ Cb j' * L * B.sigma κ) ^ i * (max (envScale p R 1 t) 0 / 32) *
          p.N ^ (2 * p.β * (i : ℝ)))) :=
      fun i ↦ by simp only [hAωdef, hAker, hbbar, Layer.lamPow]; ring
    have hGzeq : ∀ i2, Gz i2 / 32 = Crp (2 * k + 2) * Lb1 * ∑ a ∈ Finset.range (i2 + 1),
        Φ ^ a * (Aω (i2 - a) / 32) :=
      fun i2 ↦ by
        rw [hGzdef]; simp only [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl
            fun a _ ↦ ?_; ring
    have hAω0' : ∀ i, 0 ≤ Aω i / 32 := fun i ↦ div_nonneg (hAω0 i) (by norm_num)
    have hGz0' : ∀ i, 0 ≤ Gz i / 32 := fun i ↦ div_nonneg (hGz0 i) (by norm_num)
    have habs := hN₇f p.N hN₇
    have hg := time_rates_force_good_transport_ring_s_asm_1_aux_book k j' Mβ jp hj'k hjMβ p.N
        (Real.log p.N) (p.gauge Cg) Cg p.β L K.P
      p.gammaStar (64 * Cfin * CP ^ (Mβ + 2)) (Crp (2 * k + 2)) CωS (Cb j') (Cb k) κ B.Aflat
        (B.nu κ p.N) (B.sigma κ) (max (envScale p R 1 t) 0 / 32) T2
      Φ Λ MX Lb1 Cω (fun i ↦ Aω i / 32) (fun i ↦ Gz i / 32) hN1 hlog1 rfl hGg1 p.β_pos p.β_le hexpo'
        hL1 hP1 hG.P hγ1 hγG h2Cfin
      (hCrp1 _) hCω0 hCωle hCωS0 hCb0 (hCbm _ _ hj'k) hG.kappa.2.1 hG.Aflat.1 hG.Aflat.2 rfl rfl
      (div_nonneg (le_max_right _ _) (by norm_num)) hE hT2pos.le hT2eq hMXdef hLb1 hΦdef hΛdef hAωeq
        hGzeq hΦ0 hAω0' hGz0' habs
    refine le_of_eq_of_le ?_ hg
    simp only [hTotc, hbdc]
    refine Finset.sum_congr rfl fun n1 _ ↦ ?_
    rw [hPb, mul_pow]; ring
  rw [hm0]
  have hθfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦ Tc 0 s x * pd 0 (Fθ s) x + Tc 1 s x * pd 1 (Fθ s) x)
        (Icc B.tIn B.τ) t := by
    funext x; exact iteratedDerivWithin_congr (fun s hs ↦ hfunθ s hs x) ht
  rw [hθfun]
  have hfin : Totc CT + CKs * (Totc CT + 3 * Totc (4 ^ k * aW * CrS)) ≤
      L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8 := by
    have e : Totc CT + CKs * (Totc CT + 3 * Totc (4 ^ k * aW * CrS)) = Totc Cfin := by
      rw [hTotlin CT, hTotlin (4 ^ k * aW * CrS), hTotlin Cfin, hCfin, haW]; ring
    have e2 : Totc (2 * Cfin) = 2 * Totc Cfin := by rw [hTotlin (2 * Cfin), hTotlin Cfin]; ring
    rw [e]
    have e3 : Totc Cfin = Totc (2 * Cfin) / 2 := by rw [e2]; ring
    rw [e3]
    have h0 : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) := by positivity
    linarith only [hbook, h0]
  have hsum0 : 0 ≤ CKs * (Totc CT + 3 * Totc (4 ^ k * aW * CrS)) := by
    have := hTot0 CT hCT0; have := hTot0 (4 ^ k * aW * CrS) (by positivity); positivity
  calc _ ≤ ENNReal.ofReal (Totc CT) +
        ENNReal.ofReal (CKs * (Totc CT + 3 * Totc (4 ^ k * aW * CrS))) := add_le_add hsumθ' hvel
    _ = ENNReal.ofReal (Totc CT + CKs * (Totc CT + 3 * Totc (4 ^ k * aW * CrS))) :=
      (ENNReal.ofReal_add (hTot0 CT hCT0) hsum0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

end Layer
end Ring
end EulerBlowup
