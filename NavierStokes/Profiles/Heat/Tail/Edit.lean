/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Radial.HeatProfile
public import NavierStokes.Profiles.Outgoing.Tail.Basic

/-!
# The terminal heat edit and its integral debts

The terminal replacement (A.39) of Proposition A.7, built on the outgoing tail. With
`K = X_K` the edit multiplies the profile by `1 + χ_K (H(2ν/X) - 1)`, where `H` is the radial
heat profile of Lemma A.6 and `χ_K` is a smooth step in `log (X / K)` that vanishes before tail
time `0.2` and equals one from tail time `0.5`. The switch is `sigma (log (X / K) / 0.3)`, so its
support in logarithmic time has length `0.3`. The multiplier differs from one by at most
`2νh(1+h)/X`, which is the heat constant times `1/X` in (A.36). An exact power integral turns this
pointwise bound into the three debt bounds (A.40) to (A.42): the pressure debt, the energy debt
`ΔS(∞)`, and the angular debt of `∫ (H - H_pow) dX`. The last section specializes these bounds to
the constructed outgoing tail, whose profile past `K` is a power law times a bounded flat shape.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition A.7: the replacement (A.39), the bound (A.36) on its multiplier and the
  debt bounds (A.40) to (A.42).
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.HeatTailEdit

/-- The heat-law exponent `1/2 + h` of the power tail `E ∼ x^{-1/2-h}`. -/
@[expose] noncomputable def exponent (h : ℝ) : ℝ := 1 / 2 + h

/-- The heat constant `2νh(1+h)`, which bounds `|H(2ν/X) - 1| · X` by (A.36). -/
noncomputable def heatConstant (h ν : ℝ) : ℝ := 2 * ν * h * (1 + h)

/-- The smooth step `χ_K`: zero for `X ≤ K` and one once `log (X / K) ≥ 0.3`. -/
@[expose] noncomputable def switch (K X : ℝ) : ℝ :=
  OutgoingSchedule.sigma (Real.log (X / K) / (3 / 10))

/-- The multiplier `1 + χ_K (H(2ν/X) - 1)` of the terminal replacement (A.39). -/
@[expose] noncomputable def multiplier (h ν K X : ℝ) : ℝ :=
  1 + switch K X * (RadialHeatProfile.profile (1 + h) (2 * ν / X) - 1)

/-- The edited profile `E · (1 + χ_K (H(2ν/X) - 1))` of (A.39). -/
@[expose] noncomputable def edit (E : ℝ → ℝ) (h ν K X : ℝ) : ℝ :=
  E X * multiplier h ν K X

/-- The pointwise change `edit E - E` caused by the replacement. -/
@[expose] noncomputable def change (E : ℝ → ℝ) (h ν K X : ℝ) : ℝ :=
  edit E h ν K X - E X

/-- The pointwise change of the square, `(edit E)^2 - E^2`. -/
@[expose] noncomputable def squareChange (E : ℝ → ℝ) (h ν K X : ℝ) : ℝ :=
  edit E h ν K X ^ 2 - E X ^ 2

/-- The switch takes values in `[0, 1]`. -/
theorem switch_bounds (K X : ℝ) : 0 ≤ switch K X ∧ switch K X ≤ 1 :=
  ⟨OutgoingSchedule.sigma_nonneg _, OutgoingSchedule.sigma_le_one _⟩

/-- The switch vanishes for `X ≤ K`. -/
theorem switch_zero {K X : ℝ} (hK : 0 < K) (hX : 0 < X) (hXK : X ≤ K) :
    switch K X = 0 := by
  apply OutgoingSchedule.sigma_zero
  exact div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (div_pos hX hK).le ((div_le_one hK).mpr hXK)) (by norm_num)

/-- The switch equals one once `log (X / K) ≥ 0.3`. -/
theorem switch_one {K X : ℝ} (h : 3 / 10 ≤ Real.log (X / K)) : switch K X = 1 := by
  apply OutgoingSchedule.sigma_one
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 10)).mpr (by simpa using h)

/-- Before the switch starts the edit leaves the profile unchanged. -/
theorem edit_before (E : ℝ → ℝ) (h ν : ℝ) {K X : ℝ}
    (hK : 0 < K) (hX : 0 < X) (hXK : X ≤ K) : edit E h ν K X = E X := by
  simp only [edit, multiplier, switch_zero hK hX hXK, zero_mul, add_zero, mul_one]

/-- For `h > 0` and `ν ≥ 0` the multiplier lies in `(0, 1]`. -/
theorem multiplier_bounds {h ν K X : ℝ} (hh : 0 < h) (hν : 0 ≤ ν) (hX : 0 < X) :
    0 < multiplier h ν K X ∧ multiplier h ν K X ≤ 1 := by
  have hz : 0 ≤ 2 * ν / X := div_nonneg (mul_nonneg (by norm_num) hν) hX.le
  have hH := RadialHeatProfile.profile_pos (a := 1 + h) (by linarith) hz
  have hH1 := RadialHeatProfile.profile_le_one (a := 1 + h) (by linarith) hz
  have hs := switch_bounds K X
  have hp := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hH1)
  have hn := mul_nonpos_of_nonneg_of_nonpos hs.1 (sub_nonpos.mpr hH1)
  dsimp [multiplier]
  constructor <;> nlinarith

/-- The switch is smooth on `X > 0`. -/
theorem switch_contDiffOn {K : ℝ} (hK : 0 < K) :
    ContDiffOn ℝ ∞ (switch K) (Ioi 0) := by
  intro X hX
  have hl : ContDiffAt ℝ ∞ (fun X : ℝ ↦ Real.log (X / K)) X :=
    (Real.contDiffAt_log.mpr (div_pos hX hK).ne').comp X (contDiffAt_id.div_const K)
  exact (OutgoingSchedule.sigma_contDiff.contDiffAt.comp X
    (hl.div_const (3 / 10))).contDiffWithinAt

/-- The edit of a profile smooth on `X > 0` is smooth there. -/
private theorem edit_contDiffOn {E : ℝ → ℝ} {h ν K : ℝ} (hh : 0 < h) (hν : 0 < ν)
    (hK : 0 < K) (hE : ContDiffOn ℝ ∞ E (Ioi 0)) :
    ContDiffOn ℝ ∞ (edit E h ν K) (Ioi 0) := by
  have hm : ContDiffOn ℝ ∞ (multiplier h ν K) (Ioi 0) := by
    apply contDiffOn_const.add
    apply (switch_contDiffOn hK).mul
    apply ContDiffOn.sub _ contDiffOn_const
    apply (RadialHeatProfile.profile_contDiffOn (a := 1 + h) (by linarith)).comp
      (contDiffOn_const.div contDiffOn_id (fun X hX ↦ (show 0 < X from hX).ne'))
    intro X hX
    exact (div_pos (mul_pos (by norm_num) hν) hX).le
  exact hE.mul hm

/-- The heat constant is positive for `h > 0` and `ν > 0`. -/
private theorem heatConstant_pos {h ν : ℝ} (hh : 0 < h) (hν : 0 < ν) :
    0 < heatConstant h ν := by unfold heatConstant; positivity

/-- The multiplier differs from one by at most `heatConstant h ν / X`, from (A.36). -/
private theorem multiplier_sub_one_bound {h ν K X : ℝ} (hh : 0 < h) (hν : 0 ≤ ν)
    (hX : 0 < X) : |multiplier h ν K X - 1| ≤ heatConstant h ν / X := by
  have hz : 0 ≤ 2 * ν / X := div_nonneg (mul_nonneg (by norm_num) hν) hX.le
  have hb := RadialHeatProfile.profile_h_sub_one_bound hh hz
  have hs := switch_bounds K X
  have he : multiplier h ν K X - 1 =
      switch K X * (RadialHeatProfile.profile (1 + h) (2 * ν / X) - 1) := by cas
  rw [he, abs_mul, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans
    (hb.trans_eq (by unfold heatConstant; ring))

/-! ## One exact weighted power integral -/

/-- The kernel `X^q (X/K)^p / X` whose integral over `X > K` is computed exactly. -/
@[expose] noncomputable def weightedKernel (K p q X : ℝ) : ℝ :=
  X ^ q * (X / K) ^ p / X

/-- For positive `K` and `X` the kernel is the single power `X^{p+q-1} / K^p`. -/
private theorem weightedKernel_eq {K X : ℝ} (hK : 0 < K) (hX : 0 < X) (p q : ℝ) :
    weightedKernel K p q X = X ^ (p + q - 1) / K ^ p := by
  unfold weightedKernel
  rw [Real.div_rpow hX.le hK.le, Real.rpow_sub hX, Real.rpow_one,
    Real.rpow_add hX]
  ring

/-- The kernel is integrable on `X > K` when `p + q < 0`. -/
theorem weightedKernel_integrable {K p q : ℝ} (hK : 0 < K) (hpq : p + q < 0) :
    IntegrableOn (weightedKernel K p q) (Ioi K) := by
  apply ((integrableOn_Ioi_rpow_of_lt (a := p + q - 1) (by linarith) hK).div_const
    (K ^ p)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
  exact (weightedKernel_eq hK (hK.trans hX) p q).symm

/-- The exact integral `∫_{X > K} X^q (X/K)^p / X dX = K^q / (-p-q)` for `p + q < 0`. -/
theorem integral_weightedKernel {K p q : ℝ} (hK : 0 < K) (hpq : p + q < 0) :
    (∫ X in Ioi K, weightedKernel K p q X) = K ^ q / (-p - q) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun X hX ↦ weightedKernel_eq hK (hK.trans hX) p q), integral_div,
    integral_Ioi_rpow_of_lt (by linarith) hK, show p + q - 1 + 1 = p + q by ring,
    Real.rpow_add hK]
  have hk : K ^ p ≠ 0 := (Real.rpow_pos_of_pos hK p).ne'
  have hd' : -p - q ≠ 0 := by linarith
  field_simp [hk, hpq.ne, hd']; ring

/-- A continuous function dominated by `B (X/K)^p / X` has `X^q g` integrable on `X > K`, with
integral at most `B K^q / (-p-q)` in absolute value. -/
private theorem weighted_integral_bound {K p q B : ℝ} {g : ℝ → ℝ} (hK : 0 < K)
    (hpq : p + q < 0) (hg : ContinuousOn g (Ioi K))
    (hb : ∀ X ∈ Ioi K, |g X| ≤ B * (X / K) ^ p / X) :
    IntegrableOn (fun X ↦ X ^ q * g X) (Ioi K) ∧
      |∫ X in Ioi K, X ^ q * g X| ≤ B * K ^ q / (-p - q) := by
  have hw := (weightedKernel_integrable hK hpq).const_mul B
  have hc : ContinuousOn (fun X ↦ X ^ q * g X) (Ioi K) :=
    ((continuousOn_id.rpow_const (fun X hX ↦ Or.inl (hK.trans hX).ne')).mul hg)
  have hbound : ∀ X ∈ Ioi K, ‖X ^ q * g X‖ ≤ B * weightedKernel K p q X := by
    intro X hX
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hK.trans hX) q)]
    have h := mul_le_mul_of_nonneg_left (hb X hX) (Real.rpow_nonneg (hK.trans hX).le q)
    convert! h using 1; unfold weightedKernel; ring
  have hi : IntegrableOn (fun X ↦ X ^ q * g X) (Ioi K) :=
    hw.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX; exact hbound X hX)
  refine ⟨hi, ?_⟩
  have h := norm_integral_le_of_norm_le hw
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX; exact hbound X hX)
  simpa only [Real.norm_eq_abs, integral_const_mul, integral_weightedKernel hK hpq,
    mul_div_assoc] using h

/-! ## Quantitative debts for a prescribed bounded terminal shape -/

/-- The power tail `e (X/K)^{-1/2-h} f(log (X / K))` with amplitude `e` and shape `f`. -/
@[expose] noncomputable def powerTail (h e K : ℝ) (f : ℝ → ℝ) (X : ℝ) : ℝ :=
  e * (X / K) ^ (-exponent h) * f (Real.log (X / K))

/-- A power tail with smooth shape is smooth on `X > 0`. -/
theorem powerTail_contDiffOn {K : ℝ} (hK : 0 < K) (h e : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (powerTail h e K f) (Ioi 0) := by
  intro X hX
  have hp : ContDiffAt ℝ ∞ (fun X : ℝ ↦ (X / K) ^ (-exponent h)) X :=
    (contDiffAt_id.div_const K).rpow_const_of_ne (div_pos hX hK).ne'
  have hl : ContDiffAt ℝ ∞ (fun X : ℝ ↦ Real.log (X / K)) X :=
    (Real.contDiffAt_log.mpr (div_pos hX hK).ne').comp X (contDiffAt_id.div_const K)
  exact ((contDiffAt_const.mul hp).mul (hf.contDiffAt.comp X hl)).contDiffWithinAt

/-- A power tail whose shape is bounded by `M` is at most `e M (X/K)^{-1/2-h}` past `K`. -/
theorem powerTail_bound {K e M X : ℝ} (hK : 0 < K) (he : 0 ≤ e) (hX : K ≤ X)
    (h : ℝ) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → |f t| ≤ M) :
    |powerTail h e K f X| ≤ e * M * (X / K) ^ (-exponent h) := by
  have hp := div_pos (hK.trans_le hX) hK
  have hlog : 0 ≤ Real.log (X / K) :=
    Real.log_nonneg ((one_le_div hK).mpr hX)
  unfold powerTail
  rw [abs_mul, abs_mul, abs_of_nonneg he, abs_of_pos (Real.rpow_pos_of_pos hp _)]
  exact (mul_le_mul_of_nonneg_left (hf _ hlog)
    (mul_nonneg he (Real.rpow_pos_of_pos hp _).le)).trans_eq (by ring)

/-- The square of such a power tail is at most `e^2 M^2 (X/K)^{-1-2h}` past `K`. -/
theorem powerTail_square_bound {K e M X : ℝ} (hK : 0 < K) (he : 0 ≤ e)
    (hM : 0 ≤ M) (hX : K ≤ X) (h : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → |f t| ≤ M) :
    powerTail h e K f X ^ 2 ≤ e ^ 2 * M ^ 2 * (X / K) ^ (-2 * exponent h) := by
  have hb := powerTail_bound hK he hX h hf
  have hp := div_pos (hK.trans_le hX) hK
  have hnon : 0 ≤ e * M * (X / K) ^ (-exponent h) := by positivity
  have hs := (sq_le_sq₀ (abs_nonneg _) hnon).mpr hb
  rw [sq_abs, mul_pow, mul_pow, ← Real.rpow_mul_natCast hp.le] at hs
  convert! hs using 1
  congr 2
  ring

/-- The `X^q`-weighted change of a bounded power tail is integrable past `K`, and its integral is
bounded by `heatConstant h ν · e M K^q / (1/2 + h - q)`. -/
private theorem powerTail_weighted_change {h ν K e M q : ℝ} (hh : 0 < h) (hν : 0 < ν)
    (hK : 0 < K) (he : 0 ≤ e) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ t, 0 ≤ t → |f t| ≤ M) (hq : q < exponent h) :
    IntegrableOn (fun X ↦ X ^ q * change (powerTail h e K f) h ν K X) (Ioi K) ∧
      |∫ X in Ioi K, X ^ q * change (powerTail h e K f) h ν K X| ≤
        heatConstant h ν * e * M * K ^ q / (exponent h - q) := by
  have hE := powerTail_contDiffOn hK h e hf
  have hg := ((edit_contDiffOn hh hν hK hE).continuousOn.fun_sub hE.continuousOn).mono
    (Ioi_subset_Ioi hK.le)
  have hC := (heatConstant_pos hh hν).le
  have hres := weighted_integral_bound (p := -exponent h) (q := q)
    (B := heatConstant h ν * e * M) hK (by linarith) hg ?_
  · unfold change
    simpa only [neg_neg] using hres
  · intro X hX
    calc
      _ ≤ |powerTail h e K f X| * (heatConstant h ν / X) := by
        rw [(by unfold edit; ring : edit (powerTail h e K f) h ν K X - powerTail h e K f X =
          powerTail h e K f X * (multiplier h ν K X - 1)), abs_mul]
        exact mul_le_mul_of_nonneg_left (multiplier_sub_one_bound hh hν.le (hK.trans hX))
          (abs_nonneg _)
      _ = heatConstant h ν * |powerTail h e K f X| / X := by ring
      _ ≤ heatConstant h ν * (e * M * (X / K) ^ (-exponent h)) / X :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (powerTail_bound hK he hX.le h hbound) hC)
          (hK.trans hX).le
      _ = _ := by ring

/-- The `X^q`-weighted change of the square of a bounded power tail is integrable past `K`, with
integral bounded by `2 · heatConstant h ν · e^2 M^2 K^q / (1 + 2h - q)`. -/
private theorem powerTail_weighted_squareChange {h ν K e M q : ℝ} (hh : 0 < h) (hν : 0 < ν)
    (hK : 0 < K) (he : 0 ≤ e) (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ t, 0 ≤ t → |f t| ≤ M) (hq : q < 2 * exponent h) :
    IntegrableOn (fun X ↦ X ^ q * squareChange (powerTail h e K f) h ν K X) (Ioi K) ∧
      |∫ X in Ioi K, X ^ q * squareChange (powerTail h e K f) h ν K X| ≤
        2 * heatConstant h ν * e ^ 2 * M ^ 2 * K ^ q / (2 * exponent h - q) := by
  have hE := powerTail_contDiffOn hK h e hf
  have hg := (((edit_contDiffOn hh hν hK hE).continuousOn.fun_pow 2).fun_sub
    (hE.continuousOn.fun_pow 2)).mono (Ioi_subset_Ioi hK.le)
  have hC : 0 ≤ 2 * heatConstant h ν :=
    mul_nonneg (by norm_num) (heatConstant_pos hh hν).le
  have hres := weighted_integral_bound (p := -2 * exponent h) (q := q)
    (B := 2 * heatConstant h ν * e ^ 2 * M ^ 2) hK (by linarith) hg ?_
  · unfold squareChange
    simpa only [neg_mul, neg_neg] using hres
  · intro X hX
    calc
      _ ≤ powerTail h e K f X ^ 2 * (2 * (heatConstant h ν / X)) := by
        have hm := multiplier_bounds (K := K) hh hν.le (hK.trans hX)
        have hb := multiplier_sub_one_bound (K := K) hh hν.le (hK.trans hX)
        rw [abs_of_nonpos (sub_nonpos.mpr hm.2)] at hb
        have hs : multiplier h ν K X ^ 2 ≤ 1 := by nlinarith
        rw [(by unfold edit; ring : edit (powerTail h e K f) h ν K X ^ 2 - powerTail h e K f X ^ 2 =
          powerTail h e K f X ^ 2 * (multiplier h ν K X ^ 2 - 1)), abs_mul,
          abs_of_nonneg (sq_nonneg _), abs_of_nonpos (sub_nonpos.mpr hs)]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (multiplier h ν K X - 1)]) (sq_nonneg _)
      _ = 2 * heatConstant h ν * powerTail h e K f X ^ 2 / X := by ring
      _ ≤ (2 * heatConstant h ν) * (e ^ 2 * M ^ 2 * (X / K) ^ (-2 * exponent h)) / X :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (powerTail_square_bound hK he hM hX.le h hbound) hC)
          (hK.trans hX).le
      _ = _ := by ring

/-- The pressure debt `∫_{X > K} Δ(E^2) / X dX` of (A.40). -/
@[expose] noncomputable def pressureDebt (E : ℝ → ℝ) (h ν K : ℝ) : ℝ :=
  ∫ X in Ioi K, squareChange E h ν K X / X

/-- The energy debt `∫_{X > K} Δ(E^2) dX`, the change `ΔS(∞)` of (A.41). -/
@[expose] noncomputable def energyDebt (E : ℝ → ℝ) (h ν K : ℝ) : ℝ :=
  ∫ X in Ioi K, squareChange E h ν K X

/-- The angular debt `∫_{X > K} √(2X) ΔE dX`, the change of `∫ (H - H_pow) dX` in (A.42). -/
@[expose] noncomputable def angularDebt (E : ℝ → ℝ) (h ν K : ℝ) : ℝ :=
  ∫ X in Ioi K, Real.sqrt (2 * X) * change E h ν K X

/-- Bound (A.40) for a bounded power tail: the pressure debt is at most
`2 · heatConstant h ν · e^2 M^2 / (K (2 + 2h))`. -/
private theorem powerTail_pressure {h ν K e M : ℝ} (hh : 0 < h) (hν : 0 < ν)
    (hK : 0 < K) (he : 0 ≤ e) (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ t, 0 ≤ t → |f t| ≤ M) :
    IntegrableOn (fun X ↦ squareChange (powerTail h e K f) h ν K X / X) (Ioi K) ∧
      |pressureDebt (powerTail h e K f) h ν K| ≤
        2 * heatConstant h ν * e ^ 2 * M ^ 2 / (K * (2 * exponent h + 1)) := by
  rcases powerTail_weighted_squareChange (q := -1) hh hν hK he hM hf hbound
    (by unfold exponent; linarith) with ⟨hi, hb⟩
  constructor
  · simpa only [Real.rpow_neg_one, div_eq_mul_inv, mul_comm] using hi
  · rw [show pressureDebt (powerTail h e K f) h ν K =
        ∫ X in Ioi K, X ^ (-1 : ℝ) * squareChange (powerTail h e K f) h ν K X by
      simp only [pressureDebt, Real.rpow_neg_one, div_eq_mul_inv, mul_comm]]
    convert! hb using 1;
      simp only [Real.rpow_neg_one, sub_neg_eq_add, div_eq_mul_inv, mul_inv_rev]; ring

/-- Bound (A.41) for a bounded power tail: the energy debt is at most
`2 · heatConstant h ν · e^2 M^2 / (1 + 2h)`. -/
private theorem powerTail_energy {h ν K e M : ℝ} (hh : 0 < h) (hν : 0 < ν)
    (hK : 0 < K) (he : 0 ≤ e) (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ t, 0 ≤ t → |f t| ≤ M) :
    IntegrableOn (squareChange (powerTail h e K f) h ν K) (Ioi K) ∧
      |energyDebt (powerTail h e K f) h ν K| ≤
        2 * heatConstant h ν * e ^ 2 * M ^ 2 / (2 * exponent h) := by
  simpa only [energyDebt, Real.rpow_zero, one_mul, mul_one, sub_zero] using
    (powerTail_weighted_squareChange (q := 0) hh hν hK he hM hf hbound
      (by unfold exponent; linarith))

/-- Bound (A.42) for a bounded power tail: the angular debt is at most
`√2 · heatConstant h ν · e M √K / h`. -/
private theorem powerTail_angular {h ν K e M : ℝ} (hh : 0 < h) (hν : 0 < ν)
    (hK : 0 < K) (he : 0 ≤ e) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ t, 0 ≤ t → |f t| ≤ M) :
    IntegrableOn (fun X ↦ Real.sqrt (2 * X) * change (powerTail h e K f) h ν K X) (Ioi K) ∧
      |angularDebt (powerTail h e K f) h ν K| ≤
        Real.sqrt 2 * heatConstant h ν * e * M * Real.sqrt K / h := by
  rcases powerTail_weighted_change (q := 1 / 2) hh hν hK he hf hbound
    (by unfold exponent; linarith) with ⟨hi, hb⟩
  have heq : (fun X ↦ Real.sqrt (2 * X) * change (powerTail h e K f) h ν K X) =
      (fun X ↦ Real.sqrt 2 * (X ^ (1 / 2 : ℝ) * change (powerTail h e K f) h ν K X)) := by
    funext X
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow X]
    ring
  constructor
  · rw [heq]
    exact hi.const_mul (Real.sqrt 2)
  · rw [angularDebt, heq, integral_const_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    refine (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg 2)).trans_eq ?_
    rw [← Real.sqrt_eq_rpow K, show exponent h - 1 / 2 = h by unfold exponent; ring]
    ring

/-! ## The outgoing schedule -/

open OutgoingTail

/-- The switch start `X_K`, at tail logarithmic time `0.2`. -/
@[expose] noncomputable def switchStart (d : TailData) : ℝ := tailStart d + 1 / 5

/-- The carrier amplitude `e_K` at `X_K`, fixed by the schedule and independent of `K`. -/
@[expose] noncomputable def outgoingAmplitude (d : TailData) : ℝ :=
  powerConstant d * Real.exp (-exponent d.h * switchStart d)

/-- The flat terminal shape seen from the switch start, `tailShape` shifted by `0.2`. -/
noncomputable def outgoingShape (d : TailData) (t : ℝ) : ℝ := tailShape d (t + 1 / 5)

/-- The outgoing profile in the tail chart centered at `X = K`. -/
@[expose] noncomputable def outgoingProfile (d : TailData) (K eta X : ℝ) : ℝ :=
  finalAngular d (switchStart d + Real.log (X / K), eta)

/-- The heat-edited outgoing profile of (A.39). -/
@[expose] noncomputable def outgoingEdit (d : TailData) (ν K eta X : ℝ) : ℝ :=
  edit (outgoingProfile d K eta) d.h ν K X

/-- The carrier amplitude is positive. -/
theorem outgoingAmplitude_pos (d : TailData) : 0 < outgoingAmplitude d :=
  mul_pos (powerConstant_pos d) (Real.exp_pos _)

/-- The shifted terminal shape is smooth. -/
theorem outgoingShape_contDiff (d : TailData) : ContDiff ℝ ∞ (outgoingShape d) :=
  (tailShape_contDiff d).comp (contDiff_id.add contDiff_const)

/-- The shifted terminal shape is bounded by one. -/
theorem outgoingShape_bound (d : TailData) (t : ℝ) : |outgoingShape d t| ≤ 1 := by
  rw [outgoingShape, abs_of_pos (tailShape_pos d _)]
  exact (tailShape_bounds d _).2

/-- Past `K` the outgoing profile is the power tail with amplitude `e_K` and the shifted shape. -/
private theorem outgoingProfile_eq_powerTail_of_log (d : TailData) {K X : ℝ}
    (hK : 0 < K) (hX : 0 < X) (hlog : 0 ≤ Real.log (X / K)) (eta : ℝ) :
    outgoingProfile d K eta X =
      powerTail d.h (outgoingAmplitude d) K (outgoingShape d) X := by
  have hy : tailStart d ≤ switchStart d + Real.log (X / K) := by unfold switchStart; linarith
  have hshape : switchStart d + Real.log (X / K) - tailStart d = Real.log (X / K) + 1 / 5 := by cas
  have hex : Real.exp (-exponent d.h * (switchStart d + Real.log (X / K))) =
      Real.exp (-exponent d.h * switchStart d) * (X / K) ^ (-exponent d.h) := by
    rw [Real.rpow_def_of_pos (div_pos hX hK), ← Real.exp_add]
    congr 1
    ring
  unfold outgoingProfile
  rw [finalAngular_tail d eta hy, hshape]
  change powerConstant d * Real.exp (-exponent d.h * (switchStart d + Real.log (X / K))) *
      tailShape d (Real.log (X / K) + 1 / 5) = _
  rw [hex]
  unfold powerTail outgoingAmplitude outgoingShape
  ring

/-- For `X ≥ K` the outgoing profile is the power tail with amplitude `e_K`. -/
theorem outgoingProfile_eq_powerTail (d : TailData) {K X : ℝ}
    (hK : 0 < K) (hX : K ≤ X) (eta : ℝ) :
    outgoingProfile d K eta X =
      powerTail d.h (outgoingAmplitude d) K (outgoingShape d) X :=
  outgoingProfile_eq_powerTail_of_log d hK (hK.trans_le hX)
    (Real.log_nonneg ((one_le_div hK).mpr hX)) eta

/-- From tail logarithmic time `0.5` the outgoing profile carries the full heat factor. -/
private theorem outgoingEdit_full (d : TailData) (ν eta : ℝ) {K X : ℝ}
    (hK : 0 < K) (hX : 0 < X) (hfull : 1 / 2 ≤ Real.log (X / K) + 1 / 5) :
    outgoingEdit d ν K eta X =
      outgoingAmplitude d * (X / K) ^ (-exponent d.h) *
        tailShape d (Real.log (X / K) + 1 / 5) *
          RadialHeatProfile.profile (1 + d.h) (2 * ν / X) := by
  have hs := switch_one (K := K) (X := X) (by linarith)
  simp only [outgoingEdit, edit, multiplier, hs, one_mul, add_sub_cancel]
  rw [outgoingProfile_eq_powerTail_of_log d hK hX (by linarith) eta]
  rfl

/-- Past `K` the change of the outgoing profile equals the change of its power tail. -/
private theorem outgoing_change_eq (d : TailData) (ν eta : ℝ) {K X : ℝ}
    (hK : 0 < K) (hX : K ≤ X) :
    change (outgoingProfile d K eta) d.h ν K X =
      change (powerTail d.h (outgoingAmplitude d) K (outgoingShape d)) d.h ν K X := by
  simp only [change, edit, outgoingProfile_eq_powerTail d hK hX eta]

/-- Past `K` the change of the square of the outgoing profile equals that of its power tail. -/
private theorem outgoing_squareChange_eq (d : TailData) (ν eta : ℝ) {K X : ℝ}
    (hK : 0 < K) (hX : K ≤ X) :
    squareChange (outgoingProfile d K eta) d.h ν K X =
      squareChange (powerTail d.h (outgoingAmplitude d) K (outgoingShape d)) d.h ν K X := by
  simp only [squareChange, edit, outgoingProfile_eq_powerTail d hK hX eta]

/-- The pressure debt of the outgoing profile equals that of its power tail. -/
private theorem outgoing_pressureDebt_eq (d : TailData) (ν eta : ℝ) {K : ℝ} (hK : 0 < K) :
    pressureDebt (outgoingProfile d K eta) d.h ν K =
      pressureDebt (powerTail d.h (outgoingAmplitude d) K (outgoingShape d)) d.h ν K :=
  setIntegral_congr_fun measurableSet_Ioi fun X hX ↦ by
    simp only [outgoing_squareChange_eq d ν eta hK hX.le]

/-- The energy debt of the outgoing profile equals that of its power tail. -/
private theorem outgoing_energyDebt_eq (d : TailData) (ν eta : ℝ) {K : ℝ} (hK : 0 < K) :
    energyDebt (outgoingProfile d K eta) d.h ν K =
      energyDebt (powerTail d.h (outgoingAmplitude d) K (outgoingShape d)) d.h ν K :=
  setIntegral_congr_fun measurableSet_Ioi fun X hX ↦ by
    simp only [outgoing_squareChange_eq d ν eta hK hX.le]

/-- The angular debt of the outgoing profile equals that of its power tail. -/
private theorem outgoing_angularDebt_eq (d : TailData) (ν eta : ℝ) {K : ℝ} (hK : 0 < K) :
    angularDebt (outgoingProfile d K eta) d.h ν K =
      angularDebt (powerTail d.h (outgoingAmplitude d) K (outgoingShape d)) d.h ν K :=
  setIntegral_congr_fun measurableSet_Ioi fun X hX ↦ by
    simp only [outgoing_change_eq d ν eta hK hX.le]

/-- Bound (A.40) for the outgoing tail, with constant `2 · heatConstant · e_K^2 / (K (2 + 2h))`. -/
theorem outgoing_pressure (d : TailData) {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) (eta : ℝ) :
    IntegrableOn (fun X ↦ squareChange (outgoingProfile d K eta) d.h ν K X / X) (Ioi K) ∧
      |pressureDebt (outgoingProfile d K eta) d.h ν K| ≤
        2 * heatConstant d.h ν * outgoingAmplitude d ^ 2 / (K * (2 * exponent d.h + 1)) := by
  have h := powerTail_pressure d.h_pos hν hK (outgoingAmplitude_pos d).le
    (show (0 : ℝ) ≤ 1 by norm_num) (outgoingShape_contDiff d) (fun t _ ↦ outgoingShape_bound d t)
  constructor
  · apply h.1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    rw [outgoing_squareChange_eq d ν eta hK hX.le]
  · rw [outgoing_pressureDebt_eq d ν eta hK]
    simpa only [one_pow, mul_one] using h.2

/-- Bound (A.41) for the outgoing tail, with constant `2 · heatConstant · e_K^2 / (1 + 2h)`. -/
theorem outgoing_energy (d : TailData) {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) (eta : ℝ) :
    IntegrableOn (squareChange (outgoingProfile d K eta) d.h ν K) (Ioi K) ∧
      |energyDebt (outgoingProfile d K eta) d.h ν K| ≤
        2 * heatConstant d.h ν * outgoingAmplitude d ^ 2 / (2 * exponent d.h) := by
  have h := powerTail_energy d.h_pos hν hK (outgoingAmplitude_pos d).le
    (show (0 : ℝ) ≤ 1 by norm_num) (outgoingShape_contDiff d) (fun t _ ↦ outgoingShape_bound d t)
  constructor
  · apply h.1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    rw [outgoing_squareChange_eq d ν eta hK hX.le]
  · rw [outgoing_energyDebt_eq d ν eta hK]
    simpa only [one_pow, mul_one] using h.2

/-- Bound (A.42) for the outgoing tail, with constant `√2 · heatConstant · e_K √K / h`. -/
theorem outgoing_angular (d : TailData) {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) (eta : ℝ) :
    IntegrableOn (fun X ↦ Real.sqrt (2 * X) * change (outgoingProfile d K eta) d.h ν K X)
      (Ioi K) ∧
      |angularDebt (outgoingProfile d K eta) d.h ν K| ≤
        Real.sqrt 2 * heatConstant d.h ν * outgoingAmplitude d * Real.sqrt K / d.h := by
  have h := powerTail_angular d.h_pos hν hK (outgoingAmplitude_pos d).le
    (outgoingShape_contDiff d) (M := 1) (fun t _ ↦ outgoingShape_bound d t)
  constructor
  · apply h.1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    rw [outgoing_change_eq d ν eta hK hX.le]
  · rw [outgoing_angularDebt_eq d ν eta hK]
    simpa only [mul_one] using h.2

/-- Once the switch is complete the edited profile is `e_K K^{1/2+h}` times the spatial heat profile
times the flat terminal shape. -/
theorem outgoingEdit_heat_factorization (d : TailData) (ν eta : ℝ) {K X : ℝ}
    (hK : 0 < K) (hX : 0 < X) (hfull : 1 / 2 ≤ Real.log (X / K) + 1 / 5) :
    outgoingEdit d ν K eta X =
      (outgoingAmplitude d * K ^ exponent d.h) *
        RadialHeatProfile.spatialProfile (1 + d.h) ν X *
          tailShape d (Real.log (X / K) + 1 / 5) := by
  rw [outgoingEdit_full d ν eta hK hX hfull]
  have hexp : RadialHeatProfile.spatialExponent (1 + d.h) = -exponent d.h := by
    unfold RadialHeatProfile.spatialExponent exponent
    ring
  rw [RadialHeatProfile.spatialProfile, hexp, Real.div_rpow hX.le hK.le,
    Real.rpow_neg hK.le]
  simp only [div_inv_eq_mul]
  ring

end NavierStokes.HeatTailEdit
