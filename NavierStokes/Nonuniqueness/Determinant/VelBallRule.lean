/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.VelBallDerivs
public import NavierStokes.Nonuniqueness.Determinant.OddBallRule

/-!
# The ball cross integrals of the compensated odd fields with the frozen velocities

For the compensated odd field `q_a = Q ψ̄_a` and the frozen field `F_b = -σ B b` of a stored
field `B b` whose data the kernel `K` holds (`IsVelData K B`), the cross integral
`∫_{B(0,32)} ⟪q_a, F_b⟫` is the radial rule of the smooth function

`f_ab(r) = -σ ∑ᵢ ∑_l R_{bil}(r) ∫₀^π (Q c)ᵢ Θ_{il} sin θ`

(`velCrossRadial K`; `R_{bil} = velRadialFactor K`, `Θ_{il} = velTheta`), which is
`r² ∫₀^π ⟪q_a, F_b⟫ (point r θ 0) sin θ` on `(0, 32)` (`sq_mul_integral_velCross_eq`). Its
derivatives on `[0, 32]` are at most `3 · 10^122` (order `64`) and `2 · 10^12` (order `1`)
(`abs_iteratedDeriv_velCrossRadial_le`): the Leibniz convolution of the bounds of `R` with those
of the angular pairings of `Q ψ̄_a` (`Ball.iteratedDerivBoundOn_oddFrameAngularPairing`, scaled
by `|Θ_{il}| ≤ famL1`) and the checked size `∑_l ‖d_{bil}‖₁ famL1 ≤ 1000` of the velocity series
(`IsVelData.budget_le`). With node values `y` within `e`:
`|∫_{B(0,32)} ⟪q_a, F_b⟫ - 2π V(y)| ≤ 2π (∑ₚ (32/40/2) ∑ᵢ |wᵢ| e p i + 3 · 10⁻¹⁰)`
(**`abs_integral_ball_velCross_sub_le`**).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory Set Metric Real Finset PDE.Analysis PDE.CoordinateSystems
open PDE.CoordinateSystems.Spherical NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
open CAS.Numerics (natSum_eq_sum)
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients axisymmetricField_axisRotation
  panelNode_mem_Ioo radialConv_le gramQBudget_nonneg eigenvectorNormalization_le)
open scoped RealInnerProductSpace ContDiff

variable {K : ResidualKernel} {B : ℕ → OddCoefficients 300 150}

/-! ### Rotations and integrability -/

/-- Away from the symmetry axis, an odd finite-rank velocity commutes with rotations about the axis,
by its spherical-frame representation. -/
theorem cartesianVelocity_axisRotation (F : OddCoefficients 300 150) (φ : ℝ) {x : ℝ^3}
    (hx : x ∉ symmetryAxis) :
    F.cartesianVelocity (axisRotation φ x) = axisRotation φ (F.cartesianVelocity x) := by
  have hu := eqOn_axisymmetricField (u := F.cartesianVelocity)
    (fun _ θ φ hr _ ↦ F.cartesianVelocity_point_eq_frameVector hr θ φ)
  have hx' : axisRotation φ x ∉ symmetryAxis := by
    intro h
    apply hx
    change cylindricalRadius x = 0
    have h' : cylindricalRadius (axisRotation φ x) = 0 := h
    rwa [cylindricalRadius_axisRotation] at h'
  rw [hu hx', hu hx, axisymmetricField_axisRotation _ φ hx]

/-- **The density of `⟪q_a, F⟫` is invariant under the rotations about the axis.** -/
theorem isInvariantUnderAxisRotation_velCross (a : Fin 25) (F : OddCoefficients 300 150) :
    IsInvariantUnderAxisRotation fun x ↦ ⟪compensatedOddEigenfunction publishedCompensation a x,
      F.cartesianVelocity x⟫ := by
  intro φ x
  by_cases hx : x ∈ symmetryAxis
  · simp only [axisRotation_of_mem_symmetryAxis hx]
  · simp only [compensatedOddEigenfunction_axisRotation a φ hx,
      cartesianVelocity_axisRotation F φ hx]
    rw [← coe_axialRotation, LinearIsometryEquiv.inner_map_map]

/-- The compensated odd eigenfunction pairs integrably with any finite-rank odd velocity on the
radius-32 ball: the velocity is continuous and bounded there, and the compensated field is in
L². -/
theorem integrableOn_velCross (a : Fin 25) {F : OddCoefficients 300 150} :
    IntegrableOn (fun x ↦ ⟪compensatedOddEigenfunction publishedCompensation a x,
      F.cartesianVelocity x⟫) (ball 0 32) := by
  -- The velocity is continuous, so bounded on the ball, which has finite measure.
  have hc := F.continuous_cartesianVelocity
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℝ^3) 32).exists_bound_of_continuousOn hc.continuousOn
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℝ^3) 32)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine integrable_inner_of_memLp_two (memLp_compensatedOddEigenfunction publishedCompensation a)
    (MemLp.of_bound hc.aestronglyMeasurable C ?_)
  exact (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ hC x (ball_subset_closedBall hx)

/-! ### The radial function -/

/-- The smooth radial function of `⟪q_a, F_b⟫`. -/
def velCrossRadial (K : ResidualKernel) (a : Fin 25) (b : ℕ) (r : ℝ) : ℝ :=
  -eigenvectorNormalization * ∑ i : Fin 3, ∑ l ∈ range 150, velRadialFactor K b i l r *
    ∫ θ in (0 : ℝ)..π, oddQRow a r θ i * velTheta i l θ * sin θ

/-- Pairing a spherical frame vector with an arbitrary vector is the sum of its frame coefficients
times the corresponding frame pairings. -/
theorem inner_frameVector_left (θ φ : ℝ) (c : Fin 3 → ℝ) (w : ℝ^3) :
    ⟪frameVector θ φ c, w⟫ = ∑ i, c i * ⟪frame θ φ i, w⟫ := by
  rw [frameVector, Fintype.linearCombination_apply, sum_inner]
  exact sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _

/-- **The radial function on the meridian.** -/
theorem sq_mul_integral_velCross_eq (hK : IsVelData K B) (a : Fin 25) {b : ℕ} (hb : b < 25)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 32) :
    r ^ 2 * ∫ θ in (0 : ℝ)..π, ⟪compensatedOddEigenfunction publishedCompensation a (point r θ 0),
        ((-eigenvectorNormalization) • B b).cartesianVelocity (point r θ 0)⟫ * sin θ =
      velCrossRadial K a b r := by
  have hq := continuous_oddQRow a r
  have hpt : ∀ θ ∈ Ioo 0 π, ⟪compensatedOddEigenfunction publishedCompensation a (point r θ 0),
      ((-eigenvectorNormalization) • B b).cartesianVelocity (point r θ 0)⟫ * sin θ =
      ∑ i : Fin 3, ∑ l : Fin 150, (-eigenvectorNormalization *
        (Real.cos (arctan (r / 22)) * energyStageOne (B b) (velVec i) l (arctan (r / 22)))) *
        (oddQRow a r θ i * velTheta i l θ * sin θ) := by
    intro θ hθ
    rw [compensatedOddEigenfunction_point a hr.1 hr.2.le hθ, inner_frameVector_left, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_frame_frozenVelocity_eq_sum (hK.scale_eq b) i hr.1, mul_sum, mul_sum, sum_mul]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [intervalIntegral_congr_Ioo pi_pos.le hpt]
  have hc (i : Fin 3) (l : ℕ) : Continuous fun θ ↦ oddQRow a r θ i * velTheta i l θ * sin θ :=
    ((hq i).mul (continuous_velTheta i l)).mul continuous_sin
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ (continuous_finsetSum _ fun (l : Fin 150) _ ↦
    (hc i l).const_mul _).intervalIntegrable _ _, mul_sum]
  unfold velCrossRadial
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun (l : Fin 150) _ ↦
      ((hc i l).const_mul _).intervalIntegrable _ _,
    ← Fin.sum_univ_eq_sum_range (fun l ↦ velRadialFactor K b i l r *
      ∫ θ in (0 : ℝ)..π, oddQRow a r θ i * velTheta i l θ * sin θ) 150, mul_sum, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, velRadialFactor_eq hK hb i l]
  ring

/-- The sine-weighted angular pairing of a compensated odd field with a velocity-family mode depends
smoothly on radius, by the finite separated radial/angular expansion. -/
theorem contDiff_velPairing (a : Fin 25) (i : Fin 3) (l : ℕ) :
    ContDiff ℝ ∞ fun r ↦ ∫ θ in (0 : ℝ)..π, oddQRow a r θ i * velTheta i l θ * sin θ :=
  contDiff_frameAngularPairing publishedCompensation (fun m ↦ (oddMode m).kind)
    (fun m ↦ (oddMode m).degree) oddRoot (oddW a) i (continuous_velTheta i l)

/-- The smooth radial representative of the compensated-field/velocity cross integral is smooth on
the whole real line, as a finite sum of smooth radial factors and angular pairings. -/
theorem contDiff_velCrossRadial (K : ResidualKernel) (a : Fin 25) (b : ℕ) :
    ContDiff ℝ ∞ (velCrossRadial K a b) :=
  contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun l _ ↦
    (contDiff_velRadialFactor K b i l).mul (contDiff_velPairing a i l))

/-! ### Derivative bounds -/

/-- The derivative bounds of an angular pairing of `Q ψ̄_a` with a mode bounded by `c`. -/
theorem iteratedDerivBoundOn_oddQPairing_scaled (a : Fin 25) (i : Fin 3) {Θ : ℝ → ℝ}
    (hΘ : Continuous Θ) {c : ℝ} (hc : 0 ≤ c) (hΘc : ∀ θ, |Θ θ| ≤ c) :
    IteratedDerivBoundOn (fun r ↦ ∫ θ in (0 : ℝ)..π, oddQRow a r θ i * Θ θ * sin θ) (Icc 0 32)
      fun e ↦ c * oddPairBound e := by
  rcases hc.eq_or_lt with rfl | hc'
  · have hz : ∀ θ, Θ θ = 0 := fun θ ↦ abs_nonpos_iff.mp (hΘc θ)
    have h := (iteratedDerivBoundOn_oddFrameAngularPairing a i (Θ := fun _ ↦ (0 : ℝ))
      continuous_const (fun _ ↦ by norm_num)).const_mul 0
    refine (h.congr (funext fun r ↦ ?_)).mono fun e ↦ by simp
    simp only [hz, mul_zero, zero_mul, intervalIntegral.integral_zero]
  · have h := (iteratedDerivBoundOn_oddFrameAngularPairing a i (Θ := fun θ ↦ Θ θ / c)
      (hΘ.div_const c) (fun θ ↦ by rw [abs_div, abs_of_pos hc', div_le_one hc']; exact hΘc θ)
      ).const_mul c
    refine (h.congr (funext fun r ↦ ?_)).mono fun e ↦ by rw [abs_of_pos hc']; rfl
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [oddQRow]
    field_simp

/-- The bounds of the derivatives of `∑_{i,l} R_{bil} F_{ail}`. -/
def velCrossBound (K : ResidualKernel) (b : ℕ) (n : ℕ) : ℝ :=
  ∑ i : Fin 3, ∑ l ∈ range 150, ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
    (∑ s ∈ range (j + 1), (j.choose s : ℝ) * (32 ^ 2 * (2 / 32) ^ s) *
      ((velInterNorm K b i l : ℝ) * ∏ t ∈ range (j - s), ((604 + 2 * t : ℕ) : ℝ) / 22)) *
    (famL1 (velFam i) l * oddPairBound (n - j))

/-- The exact Laurent-family ℓ¹ norm is nonnegative for every family and angular index. -/
theorem famL1_nonneg (F l : ℕ) : 0 ≤ famL1 F l := sum_nonneg fun _ _ ↦ abs_nonneg _

/-- On `[0,32]`, the velocity cross sum obeys the Leibniz convolution of radial-factor derivative
bounds and compensated angular-pairing bounds, weighted by the family ℓ¹ norms. -/
theorem iteratedDerivBoundOn_velCrossSum (hK : IsVelData K B) (a : Fin 25) (b : ℕ) :
    IteratedDerivBoundOn (fun r ↦ ∑ i : Fin 3, ∑ l ∈ range 150, velRadialFactor K b i l r *
      ∫ θ in (0 : ℝ)..π, oddQRow a r θ i * velTheta i l θ * sin θ) (Icc 0 32)
      (velCrossBound K b) :=
  Ball.IteratedDerivBoundOn.finsetSum (fun i _ ↦ ContDiff.sum fun l _ ↦
    (contDiff_velRadialFactor K b i l).mul (contDiff_velPairing a i l)) fun i _ ↦
    Ball.IteratedDerivBoundOn.finsetSum (fun l _ ↦
      (contDiff_velRadialFactor K b i l).mul (contDiff_velPairing a i l)) fun l _ ↦
      (iteratedDerivBoundOn_velRadialFactor hK b i l).mul (contDiff_velRadialFactor K b i l)
        (contDiff_velPairing a i l)
        (iteratedDerivBoundOn_oddQPairing_scaled a i (continuous_velTheta i l)
          (famL1_nonneg _ _) (abs_velTheta_le i l))

/-- **The derivative bounds of the radial function of `⟪q_a, F_b⟫`.** -/
theorem iteratedDerivBoundOn_velCrossRadial (hK : IsVelData K B) (a : Fin 25) (b : ℕ) :
    IteratedDerivBoundOn (velCrossRadial K a b) (Icc 0 32) fun n ↦
      eigenvectorNormalization * velCrossBound K b n := by
  have hσ := eigenvectorNormalization_pos
  refine ((iteratedDerivBoundOn_velCrossSum hK a b).const_mul (-eigenvectorNormalization)).mono
    fun n ↦ le_of_eq ?_
  rw [abs_neg, abs_of_pos hσ]

/-- The rate of the velocity radial factors up to the order `64`. -/
def velRadialRate : ℝ := 1 / 16 + 730 / 22

/-- The combined velocity radial growth rate is positive, as required for its exponential derivative
majorant. -/
theorem velRadialRate_pos : 0 < velRadialRate := by unfold velRadialRate; norm_num

/-- Through derivative order 64, the radial-factor Leibniz sum is bounded by
`32²*N*(1/16+730/22)^n`, replacing each rising frequency factor by its largest required value. -/
theorem velRadialBound_le {n : ℕ} (hn : n ≤ 64) {N : ℝ} (hN : 0 ≤ N) :
    ∑ s ∈ range (n + 1), (n.choose s : ℝ) * (32 ^ 2 * (2 / 32) ^ s) *
        (N * ∏ t ∈ range (n - s), ((604 + 2 * t : ℕ) : ℝ) / 22) ≤
      32 ^ 2 * N * velRadialRate ^ n := by
  have hprod : ∀ s ∈ range (n + 1), ∏ t ∈ range (n - s), ((604 + 2 * t : ℕ) : ℝ) / 22 ≤
      (730 / 22) ^ (n - s) := by
    intro s _
    calc ∏ t ∈ range (n - s), ((604 + 2 * t : ℕ) : ℝ) / 22
        ≤ ∏ _t ∈ range (n - s), (730 / 22 : ℝ) :=
          prod_le_prod₀ (fun t _ ↦ by positivity) fun t ht ↦ by
            have h1 := mem_range.mp ht
            have h' : ((604 + 2 * t : ℕ) : ℝ) ≤ 730 := by exact_mod_cast (by omega)
            exact div_le_div_of_nonneg_right h' (by norm_num)
      _ = (730 / 22) ^ (n - s) := by rw [prod_const, card_range]
  calc _ ≤ ∑ s ∈ range (n + 1), (n.choose s : ℝ) * (32 ^ 2 * (2 / 32) ^ s) *
        (N * (730 / 22) ^ (n - s)) :=
        sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hprod s hs) hN) (by positivity)
    _ = 32 ^ 2 * N * velRadialRate ^ n := by
        rw [velRadialRate, show (1 : ℝ) / 16 = 2 / 32 by norm_num, add_pow, mul_sum]
        refine sum_congr rfl fun s _ ↦ ?_
        ring

/-- `∑ₘ qₘ (x_m + 1329773)ᵉ` in natural numbers, `x_m = gramRateNat m`. -/
def velShiftWeightNat (e : ℕ) : ℕ :=
  tableSum (fun m t ↦ Nat.mul t (Nat.pow (Nat.add (gramRateNat m) 1329773) e)) gramQTable 0

/-- The exact natural weighted rate sum at order 64 is at most `88*10^111` after removing its
coefficient scale `2^40` and rate scale `40000^64`. -/
theorem velShiftWeightNat_64_le : velShiftWeightNat 64 ≤ 88 * 10 ^ 111 * 2 ^ 40 * 40000 ^ 64 := by
  decide +kernel

/-- The exact natural weighted rate sum at order one is at most 523 after removing coefficient scale
`2^40` and rate scale 40000. -/
theorem velShiftWeightNat_one_le : velShiftWeightNat 1 ≤ 523 * 2 ^ 40 * 40000 := by
  decide +kernel

/-- For every derivative order, the real compensated-mode rate sum is bounded by its natural
shifted-rate sum over `2^40*40000^e`, using a rational upper bound for π. -/
theorem velShiftWeight_le (e : ℕ) :
    ∑ m : Fin 300, gramQBudget m * (velRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ e ≤
      (velShiftWeightNat e : ℝ) / (2 ^ 40 * 40000 ^ e) := by
  have hpi := Real.pi_lt_d4
  have hterm (m : ℕ) : gramQBudget m *
      (velRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ e ≤
      (gramQTable.getD m 0 : ℝ) * ((gramRateNat m : ℝ) + 1329773) ^ e / (2 ^ 40 * 40000 ^ e) := by
    have h0 : 0 ≤ velRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) := by
      have := velRadialRate_pos; positivity
    have h1 : velRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) ≤
        ((gramRateNat m : ℝ) + 1329773) / 40000 := by
      have hm : (0 : ℝ) ≤ 2 * (m : ℝ) + 2 := by positivity
      have e1 := mul_le_mul_of_nonneg_left hpi.le hm
      simp only [velRadialRate, gramRateNat, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one]
      push_cast
      norm_num at e1 ⊢
      linarith
    have hp := pow_le_pow_left₀ h0 h1 e
    rw [div_pow] at hp
    unfold gramQBudget
    calc (gramQTable.getD m 0 : ℝ) / 2 ^ 40 *
          (velRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ e
        ≤ (gramQTable.getD m 0 : ℝ) / 2 ^ 40 * (((gramRateNat m : ℝ) + 1329773) ^ e / 40000 ^ e) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by field_simp
  calc _ ≤ ∑ m ∈ range 300,
        (gramQTable.getD m 0 : ℝ) * ((gramRateNat m : ℝ) + 1329773) ^ e / (2 ^ 40 * 40000 ^ e) := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ gramQBudget m *
          (velRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ e) 300]
        exact sum_le_sum fun m _ ↦ hterm m
    _ = (velShiftWeightNat e : ℝ) / (2 ^ 40 * 40000 ^ e) := by
        unfold velShiftWeightNat
        simp only [tableSum_eq, gramQTable_length, zero_add, Nat.mul_eq, Nat.pow_eq, Nat.add_eq]
        push_cast
        rw [sum_div]

/-- The checked size of the velocity series: `∑_l ‖d_{bil}‖₁ famL1 ≤ 1000`. -/
theorem sum_velInterNorm_mul_famL1_le (hK : IsVelData K B) {b : ℕ} (hb : b < 25) (i : Fin 3) :
    ∑ l ∈ range 150, (velInterNorm K b i l : ℝ) * famL1 (velFam i) l ≤ 1000 := by
  have hτ' : (velTauNum (velColSum K i b) i : ℝ) ≤ 1000 * 2 ^ 90 := by
    exact_mod_cast (hK.budget_le hb i.isLt).2
  calc ∑ l ∈ range 150, (velInterNorm K b i l : ℝ) * famL1 (velFam i) l
      ≤ ∑ l ∈ range 150, (velColSum K i b l : ℝ) / 2 ^ 37 *
          ((famL1Num (velFamN i) l : ℝ) / 2 ^ 53) := sum_le_sum fun l hl ↦ by
        have hl' := mem_range.mp hl
        rw [show (l : ℕ) = ((⟨l, hl'⟩ : Fin 150) : ℕ) from rfl, cast_velInterNorm hK hb i]
        have hA := famL1_le_num (velFam i) (velFam_lt i) l hl'
        rw [← velFamN_eq] at hA ⊢
        exact mul_le_mul_of_nonneg_left hA (by positivity)
    _ = (velTauNum (velColSum K i b) i : ℝ) / 2 ^ 90 := by
        rw [velTauNum, natSum_eq_sum, Nat.cast_sum, sum_div]
        refine sum_congr rfl fun l _ ↦ ?_
        push_cast
        field_simp
    _ ≤ 1000 := by rw [div_le_iff₀ (by positivity)]; exact hτ'

/-- The bound of the cross terms up to the order `64`. -/
theorem velCrossBound_le (hK : IsVelData K B) {b : ℕ} (hb : b < 25) {n : ℕ} (hn : n ≤ 64) :
    velCrossBound K b n ≤ 32 ^ 2 * (√2 * 2000) * 3000 *
      ∑ m : Fin 300, gramQBudget m *
        (velRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ n := by
  set W := ∑ m : Fin 300, gramQBudget m *
    (velRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ n
  have hW : 0 ≤ W := sum_nonneg fun m _ ↦ mul_nonneg (gramQBudget_nonneg _)
    (pow_nonneg (by have := velRadialRate_pos; positivity) _)
  have hterm (i : Fin 3) (l : ℕ) : ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
      (∑ s ∈ range (j + 1), (j.choose s : ℝ) * (32 ^ 2 * (2 / 32) ^ s) *
        ((velInterNorm K b i l : ℝ) * ∏ t ∈ range (j - s), ((604 + 2 * t : ℕ) : ℝ) / 22)) *
      (famL1 (velFam i) l * oddPairBound (n - j)) ≤
      32 ^ 2 * ((velInterNorm K b i l : ℝ) * famL1 (velFam i) l) * (√2 * 2000) * W := by
    have hN : (0 : ℝ) ≤ velInterNorm K b i l := by exact_mod_cast velInterNorm_nonneg K b i l
    have hF := famL1_nonneg (velFam i) l
    have h := radialConv_le (n := n) (cR := 32 ^ 2 * (velInterNorm K b i l : ℝ))
      (ρR := velRadialRate) (cF := famL1 (velFam i) l * (√2 * 2000)) (by positivity)
      (fun m : Fin 300 ↦ gramQBudget m) (fun m ↦ 25 / 4 + (2 * (m : ℝ) + 2) * π / 64)
      (fun m ↦ gramQBudget_nonneg _) (fun m ↦ by positivity)
      (BR := fun j ↦ ∑ s ∈ range (j + 1), (j.choose s : ℝ) * (32 ^ 2 * (2 / 32) ^ s) *
        ((velInterNorm K b i l : ℝ) * ∏ t ∈ range (j - s), ((604 + 2 * t : ℕ) : ℝ) / 22))
      fun j hj ↦ velRadialBound_le (hj.trans hn) hN
    calc _ = ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
          (∑ s ∈ range (j + 1), (j.choose s : ℝ) * (32 ^ 2 * (2 / 32) ^ s) *
            ((velInterNorm K b i l : ℝ) * ∏ t ∈ range (j - s), ((604 + 2 * t : ℕ) : ℝ) / 22)) *
          (famL1 (velFam i) l * (√2 * 2000) *
            ∑ m : Fin 300, gramQBudget m * (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) ^ (n - j)) := by
          refine sum_congr rfl fun j _ ↦ ?_
          unfold oddPairBound
          ring
      _ ≤ _ := h
      _ = _ := by simp only [W]; ring
  unfold velCrossBound
  calc _ ≤ ∑ i : Fin 3, ∑ l ∈ range 150,
        32 ^ 2 * ((velInterNorm K b i l : ℝ) * famL1 (velFam i) l) * (√2 * 2000) * W :=
        sum_le_sum fun i _ ↦ sum_le_sum fun l _ ↦ hterm i l
    _ = 32 ^ 2 * (√2 * 2000) * W *
        ∑ i : Fin 3, ∑ l ∈ range 150, (velInterNorm K b i l : ℝ) * famL1 (velFam i) l := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun l _ ↦ by ring
    _ ≤ 32 ^ 2 * (√2 * 2000) * W * ∑ _i : Fin 3, (1000 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ sum_velInterNorm_mul_famL1_le hK hb i)
          (by positivity)
    _ = _ := by simp; ring

/-- **The derivative bounds of the radial function at the orders `64` and `1`.** -/
theorem abs_iteratedDeriv_velCrossRadial_le (hK : IsVelData K B) (a : Fin 25) {b : ℕ}
    (hb : b < 25) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 32) :
    |iteratedDeriv 64 (velCrossRadial K a b) x| ≤ 3 * 10 ^ 122 ∧
      |deriv (velCrossRadial K a b) x| ≤ 2 * 10 ^ 12 := by
  have hbd := iteratedDerivBoundOn_velCrossRadial hK a b
  have hσ := eigenvectorNormalization_pos
  have hσ1 := eigenvectorNormalization_le
  have hs2 := sqrt_two_le_1415
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg _
  refine ⟨(hbd 64 x hx).trans ?_, ?_⟩
  · have hW : ∑ m : Fin 300, gramQBudget m *
        (velRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ 64 ≤ 88 * 10 ^ 111 := by
      refine (velShiftWeight_le 64).trans ?_
      have h : (velShiftWeightNat 64 : ℝ) ≤ 88 * 10 ^ 111 * 2 ^ 40 * 40000 ^ 64 := by
        exact_mod_cast velShiftWeightNat_64_le
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hcr := (velCrossBound_le hK hb (le_refl 64)).trans (mul_le_mul_of_nonneg_left hW
      (by positivity))
    have hcr' : velCrossBound K b 64 ≤ 32 ^ 2 * (1415 / 1000 * 2000) * 3000 * (88 * 10 ^ 111) :=
      hcr.trans (by gcongr)
    have hcr0 : 0 ≤ velCrossBound K b 64 :=
      le_trans (abs_nonneg _) ((iteratedDerivBoundOn_velCrossSum hK a b) 64 x hx)
    calc eigenvectorNormalization * velCrossBound K b 64
        ≤ 29 / 100 * (32 ^ 2 * (1415 / 1000 * 2000) * 3000 * (88 * 10 ^ 111)) :=
          mul_le_mul hσ1 hcr' hcr0 (by norm_num)
      _ ≤ 3 * 10 ^ 122 := by norm_num
  · rw [← iteratedDeriv_one]
    refine (hbd 1 x hx).trans ?_
    have hW : ∑ m : Fin 300, gramQBudget m *
        (velRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ 1 ≤ 523 := by
      refine (velShiftWeight_le 1).trans ?_
      have h : (velShiftWeightNat 1 : ℝ) ≤ 523 * 2 ^ 40 * 40000 := by
        exact_mod_cast velShiftWeightNat_one_le
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hcr := (velCrossBound_le hK hb (by norm_num : 1 ≤ 64)).trans (mul_le_mul_of_nonneg_left hW
      (by positivity))
    have hcr' : velCrossBound K b 1 ≤ 32 ^ 2 * (1415 / 1000 * 2000) * 3000 * 523 :=
      hcr.trans (by gcongr)
    have hcr0 : 0 ≤ velCrossBound K b 1 :=
      le_trans (abs_nonneg _) ((iteratedDerivBoundOn_velCrossSum hK a b) 1 x hx)
    calc eigenvectorNormalization * velCrossBound K b 1
        ≤ 29 / 100 * (32 ^ 2 * (1415 / 1000 * 2000) * 3000 * 523) :=
          mul_le_mul hσ1 hcr' hcr0 (by norm_num)
      _ ≤ 2 * 10 ^ 12 := by norm_num

/-- The remainder terms of the rule for `⟪q_a, F_b⟫`. -/
theorem velCross_remainder_le :
    40 * ((32 / 40 / 2 : ℝ) ^ 2 * (2 * 10 ^ 12) * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * ((3 * 10 ^ 122) / ((2 * 32).factorial : ℝ) *
        (17 / 10 ^ 20))) ≤ 3 / 10 ^ 10 := by
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  rw [hf]
  norm_num

/-- **The ball cross integral of `q_a` and `F_b` by the radial rule.** -/
theorem abs_integral_ball_velCross_sub_le (hK : IsVelData K B) (a : Fin 25) {b : ℕ} (hb : b < 25)
    (y e : ℕ → Fin 32 → ℝ)
    (hy : ∀ p < 40, ∀ i : Fin 32, |radialRule.panelNode 0 32 40 p i ^ 2 * (∫ θ in (0 : ℝ)..π,
      ⟪compensatedOddEigenfunction publishedCompensation a
          (point (radialRule.panelNode 0 32 40 p i) θ 0),
        ((-eigenvectorNormalization) • B b).cartesianVelocity
          (point (radialRule.panelNode 0 32 40 p i) θ 0)⟫ * sin θ) - y p i| ≤ e p i) :
    |(∫ x in ball (0 : ℝ^3) 32, ⟪compensatedOddEigenfunction publishedCompensation a x,
        ((-eigenvectorNormalization) • B b).cartesianVelocity x⟫) -
      2 * π * ballQuadratureValue radialRule 32 40 y| ≤
      2 * π * (∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i +
        3 / 10 ^ 10) := by
  have hy' : ∀ p < 40, ∀ i, |velCrossRadial K a b (radialRule.panelNode 0 32 40 p i) - y p i| ≤
      e p i := fun p hp i ↦ by
    rw [← sq_mul_integral_velCross_eq hK a hb (panelNode_mem_Ioo hp i)]
    exact hy p hp i
  have hmem := integral_ball_mem radialRule radialRule_valid (P := 40) (by norm_num)
    (by norm_num : (0 : ℝ) < 32) (isInvariantUnderAxisRotation_velCross a _)
    (integrableOn_velCross a (F := (-eigenvectorNormalization) • B b))
    (contDiff_velCrossRadial K a b) (fun r hr ↦ sq_mul_integral_velCross_eq hK a hb hr)
    (fun _ ↦ 3 * 10 ^ 122) (fun _ ↦ 2 * 10 ^ 12)
    (fun p hp x hx ↦ (abs_iteratedDeriv_velCrossRadial_le hK a hb (mem_Icc_of_mem_panel hp hx)).1)
    (fun p hp x hx ↦ (abs_iteratedDeriv_velCrossRadial_le hK a hb (mem_Icc_of_mem_panel hp hx)).2)
    y e hy'
  have hE : ballQuadratureError radialRule 32 40 (fun _ ↦ 3 * 10 ^ 122) (fun _ ↦ 2 * 10 ^ 12) e ≤
      ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i + 3 / 10 ^ 10 := by
    unfold ballQuadratureError
    simp only [Nat.cast_ofNat]
    rw [sum_add_distrib]
    refine add_le_add le_rfl ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have hs : (radialRule.slopeMass : ℝ) ≤ 1 / 10 ^ 29 := by
      have h := (Rat.cast_le (K := ℝ)).mpr radialRule_slopeMass_le
      push_cast at h
      exact h
    have hn : (radialRule.nodalSquareIntegral : ℝ) ≤ 17 / 10 ^ 20 := by
      have h := (Rat.cast_le (K := ℝ)).mpr radialRule_nodalSquareIntegral_le
      push_cast at h
      exact h
    refine le_trans ?_ velCross_remainder_le
    push_cast
    gcongr
  obtain ⟨h1, h2⟩ := hmem
  beta_reduce at h1 h2
  set V := ballQuadratureValue radialRule 32 40 y
  set E := ballQuadratureError radialRule 32 40 (fun _ ↦ 3 * 10 ^ 122) (fun _ ↦ 2 * 10 ^ 12) e
  set S := ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i + 3 / 10 ^ 10
  set I := ∫ x in ball (0 : ℝ^3) 32, ⟪compensatedOddEigenfunction publishedCompensation a x,
    ((-eigenvectorNormalization) • B b).cartesianVelocity x⟫
  have hpi : 0 ≤ 2 * π := by positivity
  have hE' := mul_le_mul_of_nonneg_left hE hpi
  rw [abs_le]
  constructor <;> nlinarith

end NavierStokes.Nonuniqueness.Determinant
