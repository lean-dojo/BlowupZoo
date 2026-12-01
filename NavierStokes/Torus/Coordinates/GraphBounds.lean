/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus -- shake: keep (SlotGeometry.cover and cover_apply)
import NavierStokes.Analysis.Parametric.Heat.KernelBounds -- shake: keep (linear jet bound)
import NavierStokes.Torus.Charts.ChartScales
import NavierStokes.Torus.Charts.GraphCalculus
import NavierStokes.Profiles.Axis.Regularity.Axisymmetric.Fields
import NavierStokes.Torus.Charts.PhaseCalculus
import NavierStokes.Profiles.Similarity.CoordinateAlgebra
import NavierStokes.Torus.Charts.Polar
import CAS.ExactTactic
import CAS.CEGA

/-!
# Physical derivatives of the native graph

The graph, the integer covering and the rounded carrier are those of the phase map (6.3) and the
graph operators (6.4) to (6.6). All bounds are stated for Fréchet jets `iteratedFDeriv` of the
physical maps, and they give the graph losses (9.19) in the proof of Lemma 9.8.

On a dyadic annulus, an order-`m` jet of a wave `amp · exp(i k j Φ)` pulled back by the physical
lift costs the fixed power `Q ^ (-waveLoss h m)`, uniformly in the stage, the polar chart and the
slot translation. The graph part of the loss comes from the jet bounds of the native graph on an
annulus and of its restriction to the physical lift.

## Main definitions

* `nativeGraph`: the universal-cover representative of the band coordinate of band `n`.
* `physicalLift`: the lift of a space-time point to chart and radial coordinates.
* `slotMap`, `liftedPhase`: the slot coordinates of a label and the phase read through them.
* `graphLoss`, `waveLoss`: the powers of `Q` lost by graph and wave jets of order `m`.

## Main results

* `physicalChart_jet_bound`: positive-order jets of the physical chart are bounded by `Q n ^ (-1)`.
* `stripped_class_physical_bound`: a stripped coefficient class has the fixed physical loss
  `graphLoss m + 1` on dyadic active supports.
* `native_carrier_physical_bound`: physical jets of a native carrier wave cost
  `Q ^ (-waveLoss h m)`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 9.8: the graph losses (9.19), for the phase map (6.3) and the operators
  (6.4) to (6.6).
-/

open NavierStokes.PhaseCalculus (Slot Slow)

noncomputable section

namespace NavierStokes.PhysicalGraphBounds

open Set Function
open ProblemStatement
open scoped ContDiff Topology BigOperators

/-- The eigenvector of the covering for the eigenvalue `Λ`. -/
noncomputable def radialDirection : Plane := (1, 1 - Real.sqrt 2)
/-- The eigenvector of the covering for the eigenvalue `Tg`. -/
noncomputable def timeDirection : Plane := (Real.sqrt 2 - 1, 1)

/-- An eigenvector of a linear map is an eigenvector of each power. -/
private theorem pow_apply_of_apply_eq_smul {f : Plane →L[ℝ] Plane} {v : Plane} {c : ℝ}
    (hf : f v = c • v) (i : ℕ) : (f ^ i) v = c ^ i • v := by
  induction i with
  | zero => simp
  | succ i hi => rw [pow_succ', _root_.mul_apply_eq_comp, hi, map_smul, hf, smul_smul, pow_succ]

/-- The `i`-th power of the covering scales `radialDirection` by `Λ ^ i`. -/
theorem cover_pow_radialDirection (i : ℕ) :
    (SlotGeometry.cover ^ i) radialDirection = ChartScales.Lambda ^ i • radialDirection :=
  pow_apply_of_apply_eq_smul (by
    ext <;> simp [SlotGeometry.cover_apply, radialDirection, ChartScales.Lambda] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) i

/-- The `i`-th power of the covering scales `timeDirection` by `Tg ^ i`. -/
theorem cover_pow_timeDirection (i : ℕ) :
    (SlotGeometry.cover ^ i) timeDirection = ChartScales.Tg ^ i • timeDirection :=
  pow_apply_of_apply_eq_smul (by
    ext <;> simp [SlotGeometry.cover_apply, timeDirection, ChartScales.Tg,
      SlotColoring.coverGrowth] <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) i

/-- Projection of a space-time point onto its first two spatial coordinates. -/
noncomputable def radialProjection : SpaceTime →L[ℝ] Plane :=
  ((AxisymmetricFields.projection 0).comp (ContinuousLinearMap.snd ℝ ℝ ℝ^3)).prod
    ((AxisymmetricFields.projection 1).comp (ContinuousLinearMap.snd ℝ ℝ ℝ^3))

/-- Evaluation of `radialProjection`. -/
@[simp] theorem radialProjection_apply (p : SpaceTime) :
    radialProjection p = (p.2 0, p.2 1) := rfl

/-- `radialProjection` has operator norm at most one. -/
private theorem norm_radialProjection_le : ‖radialProjection‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro p
  rw [one_mul]
  change max ‖p.2 0‖ ‖p.2 1‖ ≤ ‖p‖
  exact max_le ((PiLp.norm_apply_le p.2 0).trans (le_max_right _ _))
    ((PiLp.norm_apply_le p.2 1).trans (le_max_right _ _))

/-- The power `|y| ^ d` of the planar radius, written through `y.1 ^ 2 + y.2 ^ 2`. -/
noncomputable def radiusPower (d : ℝ) (y : Plane) : ℝ :=
  (y.1 ^ 2 + y.2 ^ 2) ^ (d / 2)

/-- The radial part `|y| ^ d • radialDirection` of the native graph. -/
noncomputable def radialProfile (d : ℝ) (y : Plane) : Plane :=
  radiusPower d y • radialDirection

/-- `radiusPower d y` is the `d`-th power of the Euclidean radius. -/
theorem radiusPower_eq (d : ℝ) (y : Plane) :
    radiusPower d y = (Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) ^ d := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ y.1 ^ 2 + y.2 ^ 2)]
  unfold radiusPower
  congr 1
  ring

/-- A nonzero planar point has positive squared radius. -/
theorem sum_sq_pos {y : Plane} (hy : y ≠ 0) : 0 < y.1 ^ 2 + y.2 ^ 2 := by
  by_contra hn
  have h1 : y.1 = 0 := by nlinarith [sq_nonneg y.2]
  have h2 : y.2 = 0 := by nlinarith [sq_nonneg y.1]
  exact hy (Prod.ext h1 h2)

/-- The radial profile is smooth away from the origin. -/
private theorem contDiffOn_radialProfile (d : ℝ) :
    ContDiffOn ℝ ∞ (radialProfile d) {y : Plane | y ≠ 0} := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  exact (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).rpow_const_of_ne
    (sum_sq_pos hy).ne').smul contDiffAt_const

/-- `radiusPower d` is homogeneous of degree `d` under positive dilations. -/
private theorem radiusPower_smul (d : ℝ) {a : ℝ} (ha : 0 < a) (y : Plane) :
    radiusPower d (a • y) = a ^ d * radiusPower d y := by
  unfold radiusPower
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (a * y.1) ^ 2 + (a * y.2) ^ 2 = a ^ 2 * (y.1 ^ 2 + y.2 ^ 2) by ring,
    Real.mul_rpow (sq_nonneg a) (by positivity), ← Real.rpow_natCast_mul ha.le]
  rw [show ((2 : ℕ) : ℝ) * (d / 2) = d by norm_num; ring]

/-- The universal-cover representative of `Y_i=J_g^i(v_r r^d+v_t t)`. -/
noncomputable def nativeGraph (h : ℝ) (n : ℕ) (p : SpaceTime) : Plane :=
  (SlotGeometry.cover ^ ChartScales.nativeIndex h n)
    (radialProfile (ChartScales.radialExponent h) (radialProjection p) + p.1 • timeDirection)

/-- The native graph splits into its radial profile and its linear time part. -/
private theorem nativeGraph_eq (h : ℝ) (n : ℕ) (p : SpaceTime) :
    nativeGraph h n p =
      ChartScales.Lambda ^ ChartScales.nativeIndex h n •
        radialProfile (ChartScales.radialExponent h) (radialProjection p) +
      ChartScales.Tg ^ ChartScales.nativeIndex h n • (p.1 • timeDirection) := by
  unfold nativeGraph radialProfile
  rw [map_add, map_smul, map_smul, cover_pow_radialDirection, cover_pow_timeDirection]
  simp only [smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- The planar projection rescaled by `Q n ^ (-1/2)`. -/
noncomputable def scaledRadial (n : ℕ) : SpaceTime →L[ℝ] Plane :=
  ChartScales.Q n ^ (-(1 / 2 : ℝ)) • radialProjection

/-- `scaledRadial n` has operator norm at most `Q n ^ (-1/2)`. -/
private theorem norm_scaledRadial_le (n : ℕ) :
    ‖scaledRadial n‖ ≤ ChartScales.Q n ^ (-(1 / 2 : ℝ)) := by
  have hp := Real.rpow_nonneg (ChartScales.Q_pos n).le (-(1 / 2 : ℝ))
  refine ContinuousLinearMap.opNorm_le_bound _ hp ?_
  intro p
  change ‖ChartScales.Q n ^ (-(1 / 2 : ℝ)) • radialProjection p‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hp]
  apply mul_le_mul_of_nonneg_left _ hp
  calc
    ‖radialProjection p‖ ≤ ‖radialProjection‖ * ‖p‖ := radialProjection.le_opNorm p
    _ ≤ ‖p‖ := mul_le_of_le_one_left (norm_nonneg p) norm_radialProjection_le

/-- Multiplying `scaledRadial n` by `Q n ^ (1/2)` recovers the planar projection. -/
theorem unscale_radial (n : ℕ) (p : SpaceTime) :
    ChartScales.Q n ^ (1 / 2 : ℝ) • scaledRadial n p = radialProjection p := by
  simp only [scaledRadial, _root_.smul_apply, smul_smul]
  rw [← Real.rpow_add (ChartScales.Q_pos n)]
  norm_num

/-- The native graph written in the rescaled radial variable. -/
theorem nativeGraph_normalized (h : ℝ) (n : ℕ) (p : SpaceTime) :
    nativeGraph h n p =
      ChartScales.radialCoefficient h n •
        radialProfile (ChartScales.radialExponent h) (scaledRadial n p) +
      ChartScales.Tg ^ ChartScales.nativeIndex h n • (p.1 • timeDirection) := by
  have hr : radiusPower (ChartScales.radialExponent h) (radialProjection p) =
      ChartScales.Q n ^ (ChartScales.radialExponent h / 2) *
        radiusPower (ChartScales.radialExponent h) (scaledRadial n p) := by
    rw [← unscale_radial n p, radiusPower_smul _
      (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _), ← Real.rpow_mul (ChartScales.Q_pos n).le]
    rw [show (1 / 2 : ℝ) * ChartScales.radialExponent h = ChartScales.radialExponent h / 2 by ring]
  simp only [nativeGraph_eq, radialProfile, hr, ChartScales.radialCoefficient, smul_smul, mul_assoc]

/-- Closed annuli are compact. -/
theorem isCompact_annulus (a b : ℝ) : IsCompact (annulus a b) :=
  (isCompact_closedBall 0 b).inter_right (isClosed_le continuous_const continuous_norm)

/-- An annulus with positive inner radius avoids the origin. -/
theorem annulus_axisFree {a b : ℝ} (ha : 0 < a) :
    annulus a b ⊆ {y : Plane | y ≠ 0} := by
  intro y hy hz
  have : a ≤ ‖y‖ := hy.2
  rw [hz, norm_zero] at this
  linarith

/-- The punctured plane is open. -/
theorem axisFree_open : IsOpen {y : Plane | y ≠ 0} := isClosed_singleton.isOpen_compl

/-- The scale `S n` is at least one for `n ≥ 1`. -/
theorem S_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ChartScales.S n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold ChartScales.S
  nlinarith

/-- The floor index has a fixed time-frequency power bound. -/
private theorem native_time_power_le {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1)
    {n : ℕ} (hn : 4 ≤ n) :
    ChartScales.Tg ^ ChartScales.nativeIndex h n ≤ ChartScales.Q n ^ (-2 : ℝ) := by
  calc
    ChartScales.Tg ^ ChartScales.nativeIndex h n ≤
        ChartScales.Q n ^ (-1 - h) / ChartScales.S n :=
      (ChartScales.native_power_bounds h hh hn).1
    _ ≤ ChartScales.Q n ^ (-1 - h) := div_le_self
      (Real.rpow_nonneg (ChartScales.Q_pos n).le _) (S_ge_one (by omega))
    _ ≤ ChartScales.Q n ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge
      (ChartScales.Q_pos n) (ChartScales.Q_le_one n) (by linarith)

/-- A coarse fixed power controls the normalized radial graph frequency. -/
private theorem native_radial_power_le {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1)
    {n : ℕ} (hn : 4 ≤ n) :
    ChartScales.radialCoefficient h n ≤ ChartScales.Q n ^ (-1 : ℝ) := by
  have hs : ChartScales.S n ^ (-ChartScales.rho) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (S_ge_one (by omega))
      (neg_nonpos.mpr ChartScales.rho_pos.le)
  calc
    ChartScales.radialCoefficient h n ≤
        ChartScales.epsilon h n ^ (-ChartScales.kappa) * ChartScales.S n ^ (-ChartScales.rho) :=
      (ChartScales.radialCoefficient_bounds h hh hn).2
    _ ≤ ChartScales.epsilon h n ^ (-ChartScales.kappa) :=
      mul_le_of_le_one_right (Real.rpow_nonneg (ChartScales.epsilon_pos h n).le _) hs
    _ = ChartScales.Q n ^ (-h * ChartScales.kappa) := by
      unfold ChartScales.epsilon
      rw [← Real.rpow_mul (ChartScales.Q_pos n).le]
      congr 1
      ring
    _ ≤ ChartScales.Q n ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (ChartScales.Q_pos n) (ChartScales.Q_le_one n) (by
        unfold ChartScales.kappa
        linarith)

/-- The coarser bound `‖scaledRadial n‖ ≤ Q n ^ (-1)`. -/
private theorem norm_scaledRadial_coarse_le (n : ℕ) :
    ‖scaledRadial n‖ ≤ ChartScales.Q n ^ (-1 : ℝ) :=
  (norm_scaledRadial_le n).trans (Real.rpow_le_rpow_of_exponent_ge
    (ChartScales.Q_pos n) (ChartScales.Q_le_one n) (by norm_num))

/-- The linear map `p ↦ p.1 • timeDirection`. -/
noncomputable def timeProfile : SpaceTime →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ^3).smulRight timeDirection

/-- Evaluation of `timeProfile`. -/
@[simp]
private theorem timeProfile_apply (p : SpaceTime) : timeProfile p = p.1 • timeDirection := rfl

/-- `timeProfile` has operator norm at most `‖timeDirection‖`. -/
private theorem norm_timeProfile_le : ‖timeProfile‖ ≤ ‖timeDirection‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro p
  rw [timeProfile_apply, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)

/-- On `|t| ≤ 1`, every jet of `timeProfile` is bounded by `‖timeDirection‖`. -/
private theorem timeProfile_jet_bound (p : SpaceTime) (ht : |p.1| ≤ 1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k timeProfile p‖ ≤ ‖timeDirection‖ := by
  cases k with
  | zero =>
      rw [norm_iteratedFDeriv_zero, timeProfile_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ht
  | succ k =>
    exact (ParametricKernelBounds.norm_iteratedFDeriv_linear_le timeProfile _ (by omega) p).trans
      norm_timeProfile_le

/-- The native graph is smooth at every point off the axis. -/
theorem contDiffAt_nativeGraph (h : ℝ) (n : ℕ) {p : SpaceTime}
    (hp : radialProjection p ≠ 0) : ContDiffAt ℝ ∞ (nativeGraph h n) p := by
  have hr := ((contDiffOn_radialProfile (ChartScales.radialExponent h)).contDiffAt
    (axisFree_open.mem_nhds hp)).comp p radialProjection.contDiff.contDiffAt
  exact (SlotGeometry.cover ^ ChartScales.nativeIndex h n).contDiff.contDiffAt.comp p
    (hr.add timeProfile.contDiff.contDiffAt)

/-- A point with nonzero rescaled radial part lies off the axis. -/
theorem scaledRadial_ne_zero {n : ℕ} {p : SpaceTime} (hp : scaledRadial n p ≠ 0) :
    radialProjection p ≠ 0 := by
  intro hz
  apply hp
  simp [scaledRadial, hz]

/-- On the dyadic annulus, the jets of `nativeGraph h n` of order at most `m` are bounded by
`C * Q n ^ (-(m + 2))`, uniformly in the band. The compact annulus supplies the constant; all
powers come from the covering index and the physical rescaling. -/
private theorem nativeGraph_jet_bound {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (ha : 0 < a)
    (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ p : SpaceTime,
      scaledRadial n p ∈ annulus a b → |p.1| ≤ 1 → ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (nativeGraph h n) p‖ ≤
        C * ChartScales.Q n ^ (-((m : ℝ) + 2)) := by
  obtain ⟨C, hC, hbound⟩ := JetBounds.compact_jet_bound axisFree_open
    (contDiffOn_radialProfile (ChartScales.radialExponent h)) (isCompact_annulus a b)
    (annulus_axisFree ha) m
  refine ⟨C + ‖timeDirection‖, by linarith [norm_nonneg timeDirection], ?_⟩
  intro n hn p hp ht k hk
  have hq := ChartScales.Q_pos n
  have hq1 := ChartScales.Q_le_one n
  have hC0 : 0 ≤ C := by linarith
  have haxis := annulus_axisFree ha hp
  have hr : ContDiffAt ℝ k
      (radialProfile (ChartScales.radialExponent h) ∘ scaledRadial n) p :=
    (((contDiffOn_radialProfile (ChartScales.radialExponent h)).contDiffAt
      (axisFree_open.mem_nhds haxis)).comp p (scaledRadial n).contDiff.contDiffAt).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
  have he : nativeGraph h n = fun z ↦
      ChartScales.radialCoefficient h n •
        (radialProfile (ChartScales.radialExponent h) ∘ scaledRadial n) z +
      ChartScales.Tg ^ ChartScales.nativeIndex h n • timeProfile z := by
    funext z
    exact nativeGraph_normalized h n z
  rw [he, fun_iteratedFDeriv_add_apply (hr.const_smul _)
    ((timeProfile.contDiff.contDiffAt (x := p)).const_smul _),
    iteratedFDeriv_const_smul_apply' hr,
    iteratedFDeriv_const_smul_apply' timeProfile.contDiff.contDiffAt]
  have hm : -((m : ℝ) + 2) ≤ -((k : ℝ) + 1) := by
    have : (k : ℝ) ≤ m := by exact_mod_cast hk
    linarith
  have hrad : ‖ChartScales.radialCoefficient h n •
      iteratedFDeriv ℝ k (radialProfile (ChartScales.radialExponent h) ∘ scaledRadial n) p‖ ≤
      C * ChartScales.Q n ^ (-((m : ℝ) + 2)) := by
    rw [norm_smul, Real.norm_of_nonneg (ChartScales.radialCoefficient_pos h n).le]
    calc
      _ ≤ ChartScales.Q n ^ (-1 : ℝ) * (C * (ChartScales.Q n ^ (-1 : ℝ)) ^ k) :=
        mul_le_mul (native_radial_power_le hh hh1 hn)
          ((JetBounds.norm_jet_comp_linear axisFree_open
            (contDiffOn_radialProfile (ChartScales.radialExponent h)) (scaledRadial n) haxis
              k).trans (mul_le_mul (hbound k hk _ hp)
                (pow_le_pow_left₀ (norm_nonneg _) (norm_scaledRadial_coarse_le n) k)
                (by positivity) hC0)) (norm_nonneg _) (by positivity)
      _ = C * ChartScales.Q n ^ (-((k : ℝ) + 1)) := by
        rw [← Real.rpow_mul_natCast hq.le, mul_left_comm, ← Real.rpow_add hq]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq hq1 hm) hC0
  have htime : ‖ChartScales.Tg ^ ChartScales.nativeIndex h n • iteratedFDeriv ℝ k timeProfile p‖ ≤
      ‖timeDirection‖ * ChartScales.Q n ^ (-((m : ℝ) + 2)) := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ChartScales.Tg_pos.le _), mul_comm]
    exact mul_le_mul (timeProfile_jet_bound p ht k) ((native_time_power_le hh hh1 hn).trans
      (Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])))
      (pow_nonneg ChartScales.Tg_pos.le _) (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add hrad htime).trans_eq (by ring))

/-- Chart coordinates `(T, (x, (y, Z)))`. -/
abbrev ChartPoint := ℝ × (ℝ × (ℝ × ℝ))
/-- A chart point paired with the value of the native graph. -/
abbrev LiftPoint := ChartPoint × Plane

/-- The `j`-th spatial coordinate of a space-time point, as a linear map. -/
noncomputable def coordinateProjection (j : Fin 3) : SpaceTime →L[ℝ] ℝ :=
  (AxisymmetricFields.projection j).comp (ContinuousLinearMap.snd ℝ ℝ ℝ^3)

/-- Evaluation of `coordinateProjection`. -/
@[simp] theorem coordinateProjection_apply (j : Fin 3) (p : SpaceTime) :
    coordinateProjection j p = p.2 j := rfl

/-- Cartesian form of the exact chart `(T, R cos θ, R sin θ, Z)`. -/
noncomputable def chartLinear (h : ℝ) (n : ℕ) : SpaceTime →L[ℝ] ChartPoint :=
  (-ChartScales.Q n ^ (-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ^3).prod
    ((ChartScales.Q n ^ (-(1 / 2 : ℝ)) • coordinateProjection 0).prod
      ((ChartScales.Q n ^ (-(1 / 2 : ℝ)) • coordinateProjection 1).prod
        (ChartScales.Q n ^ (-CoordinateAlgebra.D h) • coordinateProjection 2)))

/-- Evaluation of `chartLinear`. -/
@[simp] theorem chartLinear_apply (h : ℝ) (n : ℕ) (p : SpaceTime) :
    chartLinear h n p = (-ChartScales.Q n ^ (-1 : ℝ) * p.1,
      (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * p.2 0,
        (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * p.2 1,
          ChartScales.Q n ^ (-CoordinateAlgebra.D h) * p.2 2))) := by rfl

/-- The affine chart: `chartLinear` shifted so that the time coordinate is `(1 - t) / Q n`. -/
noncomputable def physicalChart (h : ℝ) (n : ℕ) (p : SpaceTime) : ChartPoint :=
  chartLinear h n p + (ChartScales.Q n ^ (-1 : ℝ), 0)

/-- The time coordinate of `physicalChart` is `(1 - t) / Q n`. -/
theorem physicalChart_time (h : ℝ) (n : ℕ) (p : SpaceTime) :
    (physicalChart h n p).1 = (1 - p.1) / ChartScales.Q n := by
  simp only [physicalChart, Prod.fst_add, chartLinear_apply]
  rw [Real.rpow_neg_one]
  ring

/-- For `h ≥ 0`, `chartLinear h n` has operator norm at most `Q n ^ (-1)`. -/
private theorem norm_chartLinear_le {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    ‖chartLinear h n‖ ≤ ChartScales.Q n ^ (-1 : ℝ) := by
  have hq := ChartScales.Q_pos n
  have hscale := Real.rpow_nonneg hq.le (-1 : ℝ)
  have hhalf : ChartScales.Q n ^ (-(1 / 2 : ℝ)) ≤ ChartScales.Q n ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hq (ChartScales.Q_le_one n) (by norm_num)
  have hax : ChartScales.Q n ^ (-CoordinateAlgebra.D h) ≤ ChartScales.Q n ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hq (ChartScales.Q_le_one n) (by
      unfold CoordinateAlgebra.D
      linarith)
  refine ContinuousLinearMap.opNorm_le_bound _ hscale ?_
  intro p
  have hcoord (j : Fin 3) : ‖p.2 j‖ ≤ ‖p‖ :=
    (PiLp.norm_apply_le p.2 j).trans (le_max_right _ _)
  have hs (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ ChartScales.Q n ^ (-1 : ℝ)) (j : Fin 3) :
      ‖c * p.2 j‖ ≤ ChartScales.Q n ^ (-1 : ℝ) * ‖p‖ := by
    rw [norm_mul, Real.norm_of_nonneg hc]
    exact mul_le_mul hc1 (hcoord j) (norm_nonneg _) hscale
  rw [chartLinear_apply]
  change max ‖-ChartScales.Q n ^ (-1 : ℝ) * p.1‖
    (max ‖ChartScales.Q n ^ (-(1 / 2 : ℝ)) * p.2 0‖
      (max ‖ChartScales.Q n ^ (-(1 / 2 : ℝ)) * p.2 1‖
        ‖ChartScales.Q n ^ (-CoordinateAlgebra.D h) * p.2 2‖)) ≤ _
  apply max_le
  · rw [norm_mul, norm_neg, Real.norm_of_nonneg hscale]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hscale
  · exact max_le (hs _ (Real.rpow_nonneg hq.le _) hhalf 0)
      (max_le (hs _ (Real.rpow_nonneg hq.le _) hhalf 1)
        (hs _ (Real.rpow_nonneg hq.le _) hax 2))

/-- The physical chart is smooth. -/
theorem physicalChart_smooth (h : ℝ) (n : ℕ) : ContDiff ℝ ∞ (physicalChart h n) :=
  (chartLinear h n).contDiff.add contDiff_const

/-- Positive-order jets of the physical chart are bounded by `Q n ^ (-1)`. -/
theorem physicalChart_jet_bound {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (p : SpaceTime)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedFDeriv ℝ k (physicalChart h n) p‖ ≤ ChartScales.Q n ^ (-1 : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  unfold physicalChart
  rw [fun_iteratedFDeriv_add_apply (chartLinear h n).contDiff.contDiffAt contDiffAt_const]
  simp only [iteratedFDeriv_succ_const, Pi.zero_apply, add_zero]
  exact (ParametricKernelBounds.norm_iteratedFDeriv_linear_le _ _ (by omega) _).trans
    (norm_chartLinear_le hh n)

/-- Graph restriction together with the exact physical chart scaling. -/
noncomputable def physicalLift (h : ℝ) (n : ℕ) (p : SpaceTime) : LiftPoint :=
  (physicalChart h n p, nativeGraph h n p)

/-- The physical lift is smooth off the axis. -/
private theorem physicalLift_smooth (h : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (physicalLift h n) {p | radialProjection p ≠ 0} := by
  intro p hp
  exact ((physicalChart_smooth h n).contDiffAt.prodMk
    (contDiffAt_nativeGraph h n hp)).contDiffWithinAt

/-- On the rescaled annulus and `|t| ≤ 1`, positive jets of the physical lift up to order
`m` are bounded by `C * Q n ^ (-(m + 2))` uniformly in `n ≥ 4`. -/
private theorem physicalLift_positive_jet_bound {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2)
    (ha : 0 < a) (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ p : SpaceTime,
      scaledRadial n p ∈ annulus a b → |p.1| ≤ 1 → ∀ k, 1 ≤ k → k ≤ m →
      ‖iteratedFDeriv ℝ k (physicalLift h n) p‖ ≤
        C * ChartScales.Q n ^ (-((m : ℝ) + 2)) := by
  obtain ⟨C, hC, hbound⟩ := nativeGraph_jet_bound hh (by linarith : h ≤ 1) ha m
  refine ⟨C, hC, ?_⟩
  intro n hn p hp ht k hk hkm
  have haxis := scaledRadial_ne_zero (annulus_axisFree ha hp)
  change ‖iteratedFDeriv ℝ k (fun z ↦ (physicalChart h n z, nativeGraph h n z)) p‖ ≤ _
  rw [iteratedFDeriv_prodMk (hi := le_rfl)
    ((physicalChart_smooth h n).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k))
    ((contDiffAt_nativeGraph h n haxis).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)),
    ContinuousMultilinearMap.opNorm_prod]
  apply max_le
  · calc
      _ ≤ ChartScales.Q n ^ (-1 : ℝ) := physicalChart_jet_bound hh n p hk
      _ ≤ ChartScales.Q n ^ (-((m : ℝ) + 2)) :=
        Real.rpow_le_rpow_of_exponent_ge (ChartScales.Q_pos n) (ChartScales.Q_le_one n) (by
          linarith)
      _ ≤ C * ChartScales.Q n ^ (-((m : ℝ) + 2)) :=
        le_mul_of_one_le_left (Real.rpow_nonneg (ChartScales.Q_pos n).le _) hC
  · exact hbound n hn p hp ht k hkm

/-- The fixed derivative loss for graph composition; it depends on jet order alone. -/
noncomputable def graphLoss (m : ℕ) : ℝ := (m : ℝ) * ((m : ℝ) + 2)

/-- An all-order chain estimate for the concrete native graph. The
stripped coefficient is a smooth function; its stage-dependent jet
bound enters only multiplicatively. -/
private theorem graphRestriction_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n → ∀ p : SpaceTime,
      scaledRadial n p ∈ annulus a b → |p.1| ≤ 1 →
      ∀ F : LiftPoint → E, ContDiff ℝ ∞ F → ∀ B : ℝ, 0 ≤ B →
      (∀ k ≤ m, ‖iteratedFDeriv ℝ k F (physicalLift h n p)‖ ≤ B) →
      ‖iteratedFDeriv ℝ m (F ∘ physicalLift h n) p‖ ≤
        C * B * ChartScales.Q n ^ (-graphLoss m) := by
  obtain ⟨C, hC, hbound⟩ := physicalLift_positive_jet_bound hh hh1 ha m
  refine ⟨(m.factorial : ℝ) * C ^ m, mul_pos (by positivity) (pow_pos (by linarith) _), ?_⟩
  intro n hn p hp ht F hF B _ hFB
  let U : Set SpaceTime := {p | radialProjection p ≠ 0}
  have hU : IsOpen U := axisFree_open.preimage radialProjection.continuous
  have hx : p ∈ U := scaledRadial_ne_zero (annulus_axisFree ha hp)
  let D := C * ChartScales.Q n ^ (-((m : ℝ) + 2))
  have hpower : 1 ≤ ChartScales.Q n ^ (-((m : ℝ) + 2)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (ChartScales.Q_pos n) (ChartScales.Q_le_one n)
      (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  have hD : 1 ≤ D := by dsimp [D]; nlinarith
  have hj := norm_iteratedFDerivWithin_comp_le hF.contDiffOn (physicalLift_smooth h n)
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m) uniqueDiffOn_univ
        hU.uniqueDiffOn (mapsTo_univ _ _) hx
    (C := B) (D := D)
    (fun k hk ↦ by simpa only [iteratedFDerivWithin_univ] using hFB k hk)
    (fun k hk hkm ↦ by
      rw [iteratedFDerivWithin_of_isOpen k hU hx]
      exact (hbound n hn p hp ht k hk hkm).trans (by
        simpa only [pow_one] using (pow_le_pow_right₀ hD hk)))
  rw [iteratedFDerivWithin_of_isOpen m hU hx] at hj
  apply hj.trans_eq
  dsimp [D]
  rw [mul_pow, ← Real.rpow_mul_natCast (ChartScales.Q_pos n).le]
  have he : -((m : ℝ) + 2) * (m : ℝ) = -graphLoss m := by unfold graphLoss; ring
  rw [he]
  ring

/-- The dual coordinate along `v_t` in the paper's slot rectangle. -/
noncomputable def etaCoordinate : Plane →L[ℝ] ℝ :=
  (1 + (Real.sqrt 2 - 1) ^ 2)⁻¹ •
    ((Real.sqrt 2 - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The time coordinate `η` vanishes on `radialDirection`. -/
theorem etaCoordinate_radial : etaCoordinate radialDirection = 0 := by
  simp [etaCoordinate, radialDirection, smul_eq_mul]
  ring

/-- The time coordinate `η` equals one on `timeDirection`. -/
theorem etaCoordinate_time : etaCoordinate timeDirection = 1 := by
  have hd : 1 + (Real.sqrt 2 - 1) ^ 2 ≠ 0 := by positivity
  change (1 + (Real.sqrt 2 - 1) ^ 2)⁻¹ * ((Real.sqrt 2 - 1) * (Real.sqrt 2 - 1) + 1) = 1
  field_simp
  ring

/-- The `η` coordinate of the native graph is `Tg ^ nativeIndex * t`. -/
theorem etaCoordinate_nativeGraph (h : ℝ) (n : ℕ) (p : SpaceTime) :
    etaCoordinate (nativeGraph h n p) = ChartScales.Tg ^ ChartScales.nativeIndex h n * p.1 := by
  rw [nativeGraph_eq, map_add, map_smul, map_smul]
  simp only [radialProfile, map_smul, etaCoordinate_radial, etaCoordinate_time, smul_eq_mul,
    mul_one, mul_zero, zero_add]

/-- `center` includes the periodically reindexed lattice-copy translation. -/
noncomputable def slotTime (h : ℝ) (n : ℕ) (center : Plane) (r0 : ℝ)
    (p : SpaceTime) : ℝ :=
  (etaCoordinate (nativeGraph h n p - center) + r0) / ChartScales.timeCoefficient h n

/-- Exact integer rounding gives a uniform upper carrier power. -/
private theorem carrier_upper {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    (ChartScales.carrier h n : ℝ) ≤ 2 * ChartScales.Q n ^ (-h / 2) := by
  have he := ChartScales.epsilon_pos h n
  have hs : Real.sqrt (ChartScales.epsilon h n) ≤ 1 :=
    Real.sqrt_le_one.mpr (ChartScales.epsilon_le_one h hh n)
  have hk := (Scaling.carrier_frequency_sqrt_bounds he).2
  have hk2 : (ChartScales.carrier h n : ℝ) * Real.sqrt (ChartScales.epsilon h n) ≤ 2 := by
    exact hk.trans (by linarith)
  calc
    _ ≤ 2 / Real.sqrt (ChartScales.epsilon h n) :=
      (le_div_iff₀ (Real.sqrt_pos.mpr he)).mpr hk2
    _ = _ := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg he.le]
      unfold ChartScales.epsilon
      rw [← Real.rpow_mul (ChartScales.Q_pos n).le]
      congr 2
      ring

/-- The imaginary frequency `c * i`. -/
noncomputable def phaseFactor (c : ℝ) : ℂ := (c : ℂ) * Complex.I

/-- The unit character `t ↦ exp (i c t)`. -/
noncomputable def character (c : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (phaseFactor c * (t : ℂ))

/-- The character has modulus one. -/
@[simp] private theorem norm_character (c t : ℝ) : ‖character c t‖ = 1 := by
  have he : phaseFactor c * (t : ℂ) = ((c * t : ℝ) : ℂ) * Complex.I := by
    simp only [phaseFactor, Complex.ofReal_mul]
    ring
  rw [character, he, Complex.norm_exp_ofReal_mul_I]

/-- The character is smooth. -/
theorem character_smooth (c : ℝ) : ContDiff ℝ ∞ (character c) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

/-- The derivative of the character is `i c` times the character. -/
private theorem hasDerivAt_character (c t : ℝ) :
    HasDerivAt (character c) (phaseFactor c * character c t) t := by
  have hd := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (phaseFactor c)
  convert! hd.cexp using 1
  simp [character, phaseFactor]
  ring

/-- The `m`-th derivative of the character is `(i c) ^ m` times the character. -/
private theorem iteratedDeriv_character (c : ℝ) (m : ℕ) :
    iteratedDeriv m (character c) = fun t ↦ phaseFactor c ^ m * character c t := by
  induction m with
  | zero => simp
  | succ m hm =>
      rw [iteratedDeriv_succ, hm]
      funext t
      rw [deriv_const_mul_field]
      rw [(hasDerivAt_character c t).deriv, pow_succ]
      ring

/-- Every carrier derivative is computed exactly, including derivative order zero. -/
theorem norm_character_jet (c : ℝ) (m : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ m (character c) t‖ = |c| ^ m := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_character]
  simp [norm_character, phaseFactor, norm_pow, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]

/-- The oscillatory exponential obeys a finite-jet bound in any
smooth real phase. No formal carrier derivative is substituted for a real derivative. -/
private theorem character_comp_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (x : E) (m : ℕ) {c B M : ℝ}
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hc : |c| ≤ M)
    (hΦb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i Φ x‖ ≤ B) :
    ∀ k ≤ m, ‖iteratedFDeriv ℝ k (character c ∘ Φ) x‖ ≤
      (m.factorial : ℝ) * M ^ m * B ^ m := by
  intro k hk
  have hbound := norm_iteratedFDeriv_comp_le (character_smooth c) hΦ
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl k) x
    (C := M ^ m) (D := B)
    (fun i hi ↦ by
      rw [norm_character_jet]
      exact (pow_le_pow_left₀ (abs_nonneg _) hc i).trans
        (pow_le_pow_right₀ hM (hi.trans hk)))
    (fun i hi him ↦ (hΦb i (him.trans hk)).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hB hi))
  apply hbound.trans
  have hfac : (k.factorial : ℝ) ≤ m.factorial := by
    exact_mod_cast Nat.factorial_le hk
  exact mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity))
    (pow_le_pow_right₀ hB hk) (by positivity) (by positivity)

/-- Combining amplitude, the rounded carrier, and the native
graph gives a physical loss independent of the harmonic cutoff `H`. -/
private theorem carrier_graph_jet_bound {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2)
    (ha : 0 < a) (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 4 ≤ n → ∀ p : SpaceTime,
      scaledRadial n p ∈ annulus a b → |p.1| ≤ 1 →
      ∀ (A : LiftPoint → ℂ) (Φ : LiftPoint → ℝ),
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ Φ → ∀ (P B H : ℝ) (j : ℤ),
      0 ≤ P → 1 ≤ B → |(j : ℝ)| ≤ H →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i A (physicalLift h n p)‖ ≤ P) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i Φ (physicalLift h n p)‖ ≤ B) →
      ‖iteratedFDeriv ℝ m
        ((fun y ↦ A y * character ((ChartScales.carrier h n : ℝ) * (j : ℝ)) (Φ y)) ∘
          physicalLift h n) p‖ ≤
        C * P * B ^ m * (1 + 2 * H) ^ m *
          ChartScales.Q n ^ (-(graphLoss m + h * (m : ℝ) / 2)) := by
  obtain ⟨C, hC, hbound⟩ := graphRestriction_jet_bound (E := ℂ) (b := b) hh hh1 ha m
  refine ⟨C * (2 : ℝ) ^ m * m.factorial, by positivity, ?_⟩
  intro n hn p hp ht A Φ hA hΦ P B H j hP hB hH hAb hΦb
  have hH0 : 0 ≤ H := (abs_nonneg _).trans hH
  have hq := ChartScales.Q_pos n
  let M := (1 + 2 * H) * ChartScales.Q n ^ (-h / 2)
  have hQpow : 1 ≤ ChartScales.Q n ^ (-h / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq (ChartScales.Q_le_one n) (by linarith)
  have hM : 1 ≤ M := by dsimp [M]; nlinarith
  have hc : |(ChartScales.carrier h n : ℝ) * (j : ℝ)| ≤ M := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have he := mul_le_mul (carrier_upper hh n) hH (abs_nonneg _)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hq.le _))
    exact he.trans (by dsimp [M]; nlinarith)
  have hw := character_comp_jet_bound hΦ (physicalLift h n p) m hB hM hc hΦb
  have hwsm := (character_smooth ((ChartScales.carrier h n : ℝ) * (j : ℝ))).comp hΦ
  have hb : 0 ≤ (2 : ℝ) ^ m * P * ((m.factorial : ℝ) * M ^ m * B ^ m) := by positivity
  have hphysical := hbound n hn p hp ht (fun y ↦ A y * character
    ((ChartScales.carrier h n : ℝ) * (j : ℝ)) (Φ y)) (hA.mul hwsm)
    _ hb (fun i hi ↦ Core.norm_iteratedFDeriv_mul_le_of_bounds hA.contDiffAt hwsm.contDiffAt
      (Core.natCast_le_infty i) hi hAb hw)
  apply hphysical.trans_eq
  rw [mul_pow, ← Real.rpow_mul_natCast hq.le,
    show -(graphLoss m + h * (m : ℝ) / 2) = -h / 2 * m + -graphLoss m by ring, Real.rpow_add hq]
  ring

/-- If `q > 0` and `q / 2 ≤ Q ≤ 2 q`, then `Q ^ e ≤ 2 ^ |e| * q ^ e` for every real exponent
`e`: every real power transfers across the factor-two dyadic overlap. The exponent can contain
the stage gain; only the constant changes. -/
theorem comparable_rpow {Q q : ℝ} (hq : 0 < q)
    (hlo : q / 2 ≤ Q) (hhi : Q ≤ 2 * q) (e : ℝ) :
    Q ^ e ≤ 2 ^ |e| * q ^ e := by
  have hQ : 0 < Q := by linarith
  by_cases he : 0 ≤ e
  · calc
      Q ^ e ≤ (2 * q) ^ e := Real.rpow_le_rpow hQ.le hhi he
      _ = 2 ^ |e| * q ^ e := by rw [Real.mul_rpow (by norm_num) hq.le, abs_of_nonneg he]
  · have he' : e ≤ 0 := le_of_not_ge he
    calc
      Q ^ e ≤ (q / 2) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) hlo he'
      _ = q ^ e / (2 : ℝ) ^ e := Real.div_rpow hq.le (by norm_num) e
      _ = 2 ^ |e| * q ^ e := by
        rw [abs_of_nonpos he', Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        ring

/-- Arbitrary fixed powers of the slow scale can be absorbed with one
fixed power loss; the constant may depend on the slow power. -/
private theorem slow_power_absorption (a : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ChartScales.S n ^ a ≤ C * ChartScales.Q n ^ (-1 : ℝ) := by
  have ht := ChartScales.slow_power_epsilon_tendsto_zero (h := 1) (by norm_num) a 1 (by norm_num)
  have ht' : Filter.Tendsto (fun n ↦ ChartScales.S n ^ a * ChartScales.Q n)
      Filter.atTop (nhds 0) := by simpa [ChartScales.epsilon] using ht
  obtain ⟨C, hC, hCb⟩ := (Metric.isBounded_range_of_tendsto _ ht').exists_pos_norm_le
  refine ⟨C, hC, ?_⟩
  intro n
  have hb := hCb (ChartScales.S n ^ a * ChartScales.Q n) (mem_range_self n)
  have hS : 0 ≤ ChartScales.S n := sq_nonneg (n : ℝ)
  have hn0 : 0 ≤ ChartScales.S n ^ a * ChartScales.Q n :=
    mul_nonneg (Real.rpow_nonneg hS a) (ChartScales.Q_pos n).le
  rw [Real.norm_of_nonneg hn0] at hb
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  exact (le_div_iff₀ (ChartScales.Q_pos n)).mpr hb

/-- A stripped coefficient class with arbitrary stage-dependent slow powers
has a fixed physical loss `graphLoss m + 1` on dyadic active supports. -/
theorem stripped_class_physical_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (m : ℕ) (g d A : ℝ) (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 4 ≤ n → ∀ p : SpaceTime,
      scaledRadial n p ∈ annulus a b → |p.1| ≤ 1 →
      ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ F : LiftPoint → E, ContDiff ℝ ∞ F →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i F (physicalLift h n p)‖ ≤
        A * ChartScales.Q n ^ g * ChartScales.S n ^ d) →
      ‖iteratedFDeriv ℝ m (F ∘ physicalLift h n) p‖ ≤
        C * q ^ (g - (graphLoss m + 1)) := by
  obtain ⟨C, hC, hbound⟩ := graphRestriction_jet_bound (E := E) (b := b) hh hh1 ha m
  obtain ⟨D, hD, hslow⟩ := slow_power_absorption d
  refine ⟨C * A * D * 2 ^ |g - (graphLoss m + 1)|, by positivity, ?_⟩
  intro n hn p hp ht q hq hlo hhi F hF hFb
  have hQ := ChartScales.Q_pos n
  have hS : 0 ≤ ChartScales.S n := sq_nonneg (n : ℝ)
  have hb := hbound n hn p hp ht F hF _ (by positivity) hFb
  calc
    _ ≤ C * (A * ChartScales.Q n ^ g * (D * ChartScales.Q n ^ (-1 : ℝ))) *
        ChartScales.Q n ^ (-graphLoss m) := by
      apply hb.trans
      gcongr
      exact hslow n
    _ = (C * A * D) * ChartScales.Q n ^ (g - (graphLoss m + 1)) := by
      rw [show g - (graphLoss m + 1) = g + -1 + -graphLoss m by ring, Real.rpow_add hQ,
        Real.rpow_add hQ]
      ring
    _ ≤ (C * A * D) * (2 ^ |g - (graphLoss m + 1)| * q ^ (g - (graphLoss m + 1))) :=
      mul_le_mul_of_nonneg_left (comparable_rpow hq hlo hhi _) (by positivity)
    _ = _ := by ring

/-- Jets of `c * f` are `|c|` times the jets of `f`. -/
theorem norm_jet_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) (c : ℝ) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y ↦ c * f y) x‖ = |c| * ‖iteratedFDeriv ℝ k f x‖ := by
  change ‖iteratedFDeriv ℝ k (fun y ↦ c • f y) x‖ = _
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)),
    norm_smul c (iteratedFDeriv ℝ k f x), Real.norm_eq_abs]

/-- Every jet of a linear map `L` at `x` is bounded by `N * M` when `‖L‖ ≤ N`,
`‖x‖ ≤ M` and `M ≥ 1`. -/
private theorem linear_jet_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E)
    {M N : ℝ} (hM : 1 ≤ M) (hx : ‖x‖ ≤ M) (hN : 0 ≤ N) (hL : ‖L‖ ≤ N) (k : ℕ) :
    ‖iteratedFDeriv ℝ k L x‖ ≤ N * M := by
  cases k with
  | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (L.le_opNorm x).trans (mul_le_mul hL hx (norm_nonneg _) hN)
  | succ k =>
      exact ((ParametricKernelBounds.norm_iteratedFDeriv_linear_le L _ (by omega) x).trans hL).trans
        (le_mul_of_one_le_right hN hM)

/-- Precomposition with a linear map of norm at most one preserves jet bounds. -/
theorem jet_comp_linear_bound {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (x : E) {B : ℝ} (hB : 0 ≤ B) (m : ℕ)
    (hb : ∀ k ≤ m, ‖iteratedFDeriv ℝ k f (L x)‖ ≤ B) :
    ∀ k ≤ m, ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ B := by
  intro k hk
  have hl := JetBounds.norm_jet_comp_linear isOpen_univ hf.contDiffOn L (mem_univ (L x)) k
  exact hl.trans ((mul_le_mul (hb k hk) (pow_le_one₀ (norm_nonneg _) hL)
    (by positivity) hB).trans_eq (mul_one B))

/-- The `R` coordinate of a slot point. -/
noncomputable def slotR : Slot →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ Slow (ℝ × ℝ))
/-- The `Z` coordinate of a slot point. -/
noncomputable def slotZ : Slot →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ Slow (ℝ × ℝ)))
/-- The angle coordinate `θ` of a slot point. -/
noncomputable def slotTheta : Slot →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Slow (ℝ × ℝ))
/-- The slot time coordinate `v`. -/
noncomputable def slotV : Slot →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Slow (ℝ × ℝ))

/-- `slotV` has norm at most one. -/
private theorem norm_slotV_le : ‖slotV‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (ContinuousLinearMap.norm_snd_le ..)
    (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- The linear part `p θ + (pz / ε) Z + x0 R` of the phase. -/
noncomputable def phaseLinear (ε p pz x0 : ℝ) : Slot →L[ℝ] ℝ :=
  p • slotTheta + (pz / ε) • slotZ + x0 • slotR

/-- Norm bound for the linear part of the phase. -/
private theorem norm_phaseLinear_le (ε p pz x0 : ℝ) :
    ‖phaseLinear ε p pz x0‖ ≤ |p| + |pz / ε| + |x0| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro q
  have hr : |q.1.1| ≤ ‖q‖ := (le_max_left ‖q.1.1‖ ‖q.1.2‖).trans (le_max_left _ _)
  have hz : |q.1.2.1| ≤ ‖q‖ :=
    (le_max_left ‖q.1.2.1‖ ‖q.1.2.2‖).trans ((le_max_right ‖q.1.1‖ ‖q.1.2‖).trans (le_max_left _ _))
  have hθ : |q.2.1| ≤ ‖q‖ := (le_max_left ‖q.2.1‖ ‖q.2.2‖).trans (le_max_right _ _)
  change |p * q.2.1 + (pz / ε) * q.1.2.1 + x0 * q.1.1| ≤ _
  calc
    _ ≤ |p| * |q.2.1| + |pz / ε| * |q.1.2.1| + |x0| * |q.1.1| := by
      simpa only [abs_mul] using (abs_add_le (p * q.2.1 + (pz / ε) * q.1.2.1) (x0 * q.1.1)).trans
        (add_le_add_left (abs_add_le _ _) _)
    _ ≤ |p| * ‖q‖ + |pz / ε| * ‖q‖ + |x0| * ‖q‖ := by gcongr
    _ = _ := by ring

/-- All jets of the exact phase (7.3) are bounded directly from base
profile jets. The only inverse fast scale is the displayed `pz/ε` term. -/
private theorem phase_slot_jet_bound (ε p pz x0 : ℝ) {F G : Slow → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (q : Slot) (m : ℕ)
    {M B : ℝ} (hM : 1 ≤ M) (hq : ‖q‖ ≤ M) (hB : 0 ≤ B)
    (hFb : ∀ k ≤ m, ‖iteratedFDeriv ℝ k F q.1‖ ≤ B)
    (hGb : ∀ k ≤ m, ‖iteratedFDeriv ℝ k G q.1‖ ≤ B) :
    ∀ k ≤ m, ‖iteratedFDeriv ℝ k (PhaseCalculus.phase ε p pz x0 F G) q‖ ≤
      (|p| + |pz / ε| + |x0|) * M + (2 : ℝ) ^ m * M * ((|p| + |pz|) * B) := by
  let L : Slot →L[ℝ] Slow := ContinuousLinearMap.fst ℝ Slow (ℝ × ℝ)
  let A : Slot → ℝ := fun y ↦ p * F y.1 + pz * G y.1
  have hFl : ContDiff ℝ ∞ (F ∘ L) := hF.comp L.contDiff
  have hGl : ContDiff ℝ ∞ (G ∘ L) := hG.comp L.contDiff
  have hA : ContDiff ℝ ∞ A := (contDiff_const.mul hFl).add (contDiff_const.mul hGl)
  have hFbl := jet_comp_linear_bound hF L (ContinuousLinearMap.norm_fst_le ..) q hB m hFb
  have hGbl := jet_comp_linear_bound hG L (ContinuousLinearMap.norm_fst_le ..) q hB m hGb
  have hAb : ∀ k ≤ m, ‖iteratedFDeriv ℝ k A q‖ ≤ (|p| + |pz|) * B := by
    intro k hk
    change ‖iteratedFDeriv ℝ k (fun y ↦ p * (F ∘ L) y + pz * (G ∘ L) y) q‖ ≤ _
    rw [fun_iteratedFDeriv_add_apply ((contDiff_const.mul hFl).contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl k))
      ((contDiff_const.mul hGl).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k))]
    apply (norm_add_le _ _).trans
    rw [norm_jet_const_mul hFl q p k, norm_jet_const_mul hGl q pz k]
    calc
      _ ≤ |p| * B + |pz| * B := add_le_add
        (mul_le_mul_of_nonneg_left (hFbl k hk) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hGbl k hk) (abs_nonneg _))
      _ = _ := by ring
  have hVb : ∀ k ≤ m, ‖iteratedFDeriv ℝ k slotV q‖ ≤ M := by
    intro k _
    simpa only [one_mul] using linear_jet_bound slotV q hM hq zero_le_one norm_slotV_le k
  have he : PhaseCalculus.phase ε p pz x0 F G = fun y ↦ phaseLinear ε p pz x0
    y - slotV y * A y := rfl
  intro k hk
  rw [he]
  simp only [sub_eq_add_neg]
  rw [fun_iteratedFDeriv_add_apply ((phaseLinear ε p pz x0).contDiff.contDiffAt.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl k))
    ((slotV.contDiff.mul hA).neg.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k))]
  have hneg : iteratedFDeriv ℝ k (fun y : Slot ↦ -(slotV y * A y)) q =
      -iteratedFDeriv ℝ k (fun y : Slot ↦ slotV y * A y) q :=
    iteratedFDeriv_neg_apply
  rw [hneg]
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  exact add_le_add
    (linear_jet_bound (phaseLinear ε p pz x0) q hM hq (by positivity)
      (norm_phaseLinear_le _ _ _ _) k)
    (Core.norm_iteratedFDeriv_mul_le_of_bounds slotV.contDiff.contDiffAt hA.contDiffAt
      (Core.natCast_le_infty k) hk hVb hAb)

/-- Faà di Bruno bound: jets of `g ∘ f` up to order `m` are at most `m! * B * D ^ m`
when jets of `g` are bounded by `B` and positive jets of `f` by `D ≥ 1`. -/
private theorem pointwise_composition_jet_bound {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E)
    (m : ℕ) {B D : ℝ} (hB : 0 ≤ B) (hD : 1 ≤ D)
    (hgb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ B)
    (hfb : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i f x‖ ≤ D) :
    ∀ k ≤ m, ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ (m.factorial : ℝ) * B * D ^ m := by
  intro k hk
  have he := norm_iteratedFDeriv_comp_le hg hf (ENat.natCast_le_of_coe_top_le_withTop le_rfl k) x
    (fun i hi ↦ hgb i (hi.trans hk))
    (fun i hi him ↦ (hfb i hi (him.trans hk)).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hD hi))
  have hfac : (k.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hk
  exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hB)
    (pow_le_pow_right₀ hD hk) (by positivity) (by positivity))

/-- The `(x, y)` chart coordinates of a lift point. -/
noncomputable def liftXY : LiftPoint →L[ℝ] Plane :=
  (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ)))).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ)))))).comp
    (ContinuousLinearMap.fst ℝ ChartPoint Plane)

/-- The `(Z, T)` chart coordinates of a lift point. -/
noncomputable def liftZT : LiftPoint →L[ℝ] Plane :=
  (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ))))).prod
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × (ℝ × ℝ)))).comp
    (ContinuousLinearMap.fst ℝ ChartPoint Plane)

/-- Evaluation of `liftXY`. -/
@[simp] theorem liftXY_apply (y : LiftPoint) : liftXY y = (y.1.2.1, y.1.2.2.1) := rfl
/-- Evaluation of `liftZT`. -/
@[simp] theorem liftZT_apply (y : LiftPoint) : liftZT y = (y.1.2.2.2, y.1.1) := rfl

/-- `liftXY` has norm at most one. -/
theorem norm_liftXY_le : ‖liftXY‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simp only [one_mul, liftXY_apply, Prod.norm_def]
    exact max_le (by simp) (by simp)

/-- `liftZT` has norm at most one. -/
theorem norm_liftZT_le : ‖liftZT‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simp only [one_mul, liftZT_apply, Prod.norm_def]
    exact max_le (by simp) (by simp)

/-- Embeds polar coordinates `(R, θ)` into a slot point with the other entries zero. -/
noncomputable def embedPolar : Plane →L[ℝ] Slot :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : Plane →L[ℝ] Plane)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Plane →L[ℝ] ℝ))

/-- `embedPolar` has norm at most one. -/
private theorem norm_embedPolar_le : ‖embedPolar‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro y
  simp [embedPolar, Prod.norm_def, Real.norm_eq_abs, abs_nonneg]

/-- The linear part of the slot map, with the polar chart removed. -/
noncomputable def slotLinear (ci : ℝ) : LiftPoint →L[ℝ] Slot :=
  ((0 : LiftPoint →L[ℝ] ℝ).prod liftZT).prod
    ((0 : LiftPoint →L[ℝ] ℝ).prod
      ((ci⁻¹ • etaCoordinate).comp (ContinuousLinearMap.snd ℝ ChartPoint Plane)))

/-- The constant part of the slot map. -/
noncomputable def slotConstant (ci : ℝ) (center : Plane) (r0 : ℝ) : Slot :=
  ((0, (0, 0)), (0, (r0 - etaCoordinate center) / ci))

/-- The native slot coordinates, using a chosen smooth polar chart. -/
noncomputable def slotMap (κ : Plane → Plane) (ci : ℝ) (center : Plane) (r0 : ℝ)
    (y : LiftPoint) : Slot := embedPolar (κ (liftXY y)) + slotLinear ci y +
      slotConstant ci center r0

/-- Componentwise formula for the slot map. -/
theorem slotMap_formula (κ : Plane → Plane) (ci : ℝ) (center : Plane) (r0 : ℝ) (y : LiftPoint) :
    slotMap κ ci center r0 y =
      (((κ (liftXY y)).1, (y.1.2.2.2, y.1.1)),
        ((κ (liftXY y)).2, (etaCoordinate (y.2 - center) + r0) / ci)) := by
  simp only [slotMap, embedPolar, slotLinear, slotConstant]
  ext <;> simp [liftZT, map_sub, div_eq_mul_inv]
  ring

/-- The slot map is smooth when the polar chart is. -/
theorem slotMap_smooth {κ : Plane → Plane} (hκ : ContDiff ℝ ∞ κ)
    (ci : ℝ) (center : Plane) (r0 : ℝ) : ContDiff ℝ ∞ (slotMap κ ci center r0) :=
  ((embedPolar.contDiff.comp (hκ.comp liftXY.contDiff)).add
    (slotLinear ci).contDiff).add contDiff_const

/-- Norm bound for the linear part of the slot map. -/
private theorem norm_slotLinear_le (ci : ℝ) : ‖slotLinear ci‖ ≤ 1 + |ci⁻¹| * ‖etaCoordinate‖ := by
  have hcoef : 0 ≤ |ci⁻¹| * ‖etaCoordinate‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro y
  have hzt : ‖liftZT y‖ ≤ ‖y‖ :=
    ((liftZT.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) norm_liftZT_le))
  have he : |ci⁻¹ * etaCoordinate y.2| ≤ (|ci⁻¹| * ‖etaCoordinate‖) * ‖y‖ := by
    rw [abs_mul]
    calc
      _ ≤ |ci⁻¹| * (‖etaCoordinate‖ * ‖y.2‖) :=
        mul_le_mul_of_nonneg_left (etaCoordinate.le_opNorm y.2) (abs_nonneg _)
      _ ≤ |ci⁻¹| * (‖etaCoordinate‖ * ‖y‖) := by gcongr; exact le_max_right _ _
      _ = _ := by ring
  change max (max ‖(0 : ℝ)‖ ‖liftZT y‖) (max ‖(0 : ℝ)‖ |ci⁻¹ * etaCoordinate y.2|) ≤ _
  simp only [norm_zero]
  rw [max_eq_right (norm_nonneg (liftZT y)), max_eq_right (abs_nonneg (ci⁻¹ * etaCoordinate y.2))]
  apply max_le
  · exact hzt.trans (by nlinarith [norm_nonneg y])
  · exact he.trans (by nlinarith [norm_nonneg y])

/-- Positive jets of an affine map are bounded by the norm of its linear part. -/
theorem positive_jet_affine_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (c : F)
    (x : E) {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedFDeriv ℝ k (fun y ↦ L y + c) x‖ ≤ ‖L‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [fun_iteratedFDeriv_add_apply L.contDiff.contDiffAt contDiffAt_const]
  simp only [iteratedFDeriv_succ_const, Pi.zero_apply, add_zero]
  exact ParametricKernelBounds.norm_iteratedFDeriv_linear_le L _ (by omega) x

/-- Positive jets of the slot map up to order `m`, given jet bounds for the polar chart. -/
private theorem slotMap_positive_jet_bound {κ : Plane → Plane} (hκ : ContDiff ℝ ∞ κ)
    (ci : ℝ) (center : Plane) (r0 : ℝ) (y : LiftPoint) (m : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hκb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i κ (liftXY y)‖ ≤ K) :
    ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i (slotMap κ ci center r0) y‖ ≤
      K + 1 + |ci⁻¹| * ‖etaCoordinate‖ := by
  have hbase : ContDiff ℝ ∞ (κ ∘ liftXY) := hκ.comp liftXY.contDiff
  have hbaseb := jet_comp_linear_bound hκ liftXY norm_liftXY_le y hK m hκb
  intro i hi him
  have he : slotMap κ ci center r0 = fun y ↦ embedPolar (κ (liftXY y)) +
      (slotLinear ci y + slotConstant ci center r0) := by funext z; simp only [slotMap, add_assoc]
  have hleftsmooth : ContDiff ℝ ∞ (fun z : LiftPoint ↦ embedPolar (κ (liftXY z))) :=
    embedPolar.contDiff.comp hbase
  have hrightsmooth : ContDiff ℝ ∞
    (fun z : LiftPoint ↦ slotLinear ci z + slotConstant ci center r0) :=
    (slotLinear ci).contDiff.add contDiff_const
  rw [he, fun_iteratedFDeriv_add_apply
    (hleftsmooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl i))
    (hrightsmooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl i))]
  apply (norm_add_le _ _).trans
  have hleft := embedPolar.norm_iteratedFDeriv_comp_left (x := y) hbase.contDiffAt
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)
  have hright := (positive_jet_affine_bound (slotLinear ci) (slotConstant ci center r0) y hi).trans
    (norm_slotLinear_le ci)
  have hleft' : ‖iteratedFDeriv ℝ i (embedPolar ∘ κ ∘ liftXY) y‖ ≤ K :=
    hleft.trans
      ((mul_le_mul norm_embedPolar_le (hbaseb i him) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul K))
  simpa only [add_assoc, Function.comp_def] using add_le_add hleft' hright

/-- Composition of the phase (7.3) with the native slot map. This is the phase
whose exponential is used in the physical carrier estimate. -/
noncomputable def liftedPhase (κ : Plane → Plane) (h : ℝ) (n : ℕ)
    (center : Plane) (r0 p pz x0 : ℝ) (F G : Slow → ℝ) : LiftPoint → ℝ :=
  PhaseCalculus.phase (ChartScales.epsilon h n) p pz x0 F G ∘
    slotMap κ (ChartScales.timeCoefficient h n) center r0

/-- Jet bound for the lifted phase up to order `m` from bounds on the chart, the slot
point and the profiles `F` and `G`. -/
private theorem liftedPhase_jet_bound {κ : Plane → Plane} (hκ : ContDiff ℝ ∞ κ)
    (h : ℝ) (n : ℕ) (center : Plane) (r0 p pz x0 : ℝ) {F G : Slow → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (y : LiftPoint) (m : ℕ)
    {K M B : ℝ} (hK : 0 ≤ K) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hκb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i κ (liftXY y)‖ ≤ K)
    (hpoint : ‖slotMap κ (ChartScales.timeCoefficient h n) center r0 y‖ ≤ M)
    (hFb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i F
      (slotMap κ (ChartScales.timeCoefficient h n) center r0 y).1‖ ≤ B)
    (hGb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i G
      (slotMap κ (ChartScales.timeCoefficient h n) center r0 y).1‖ ≤ B) :
    ∀ i ≤ m, ‖iteratedFDeriv ℝ i (liftedPhase κ h n center r0 p pz x0 F G) y‖ ≤
      (m.factorial : ℝ) *
        ((|p| + |pz / ChartScales.epsilon h n| + |x0|) * M +
          (2 : ℝ) ^ m * M * ((|p| + |pz|) * B)) *
        (K + 1 + |(ChartScales.timeCoefficient h n)⁻¹| * ‖etaCoordinate‖) ^ m := by
  apply pointwise_composition_jet_bound (slotMap_smooth hκ _ _ _)
    (PhaseCalculus.contDiff_phase _ _ _ _ _ _ hF hG) y m (by positivity)
    (by
      have := mul_nonneg (abs_nonneg ((ChartScales.timeCoefficient h n)⁻¹))
        (norm_nonneg etaCoordinate)
      linarith)
  · exact phase_slot_jet_bound _ _ _ _ hF hG _ m hM hpoint hB hFb hGb
  · exact slotMap_positive_jet_bound hκ _ _ _ y m hK hκb

/-- Pointwise norm bound for the slot map. -/
private theorem slotMap_norm_bound (κ : Plane → Plane) (ci : ℝ) (center : Plane) (r0 : ℝ)
    (y : LiftPoint) {K Z V : ℝ} (hK : 0 ≤ K) (hZ : 0 ≤ Z) (hV : 0 ≤ V)
    (hk : ‖κ (liftXY y)‖ ≤ K) (hz : ‖liftZT y‖ ≤ Z)
    (hv : |(etaCoordinate (y.2 - center) + r0) / ci| ≤ V) :
    ‖slotMap κ ci center r0 y‖ ≤ K + Z + V := by
  rw [slotMap_formula]
  have hk0 := (le_max_left ‖(κ (liftXY y)).1‖ ‖(κ (liftXY y)).2‖).trans hk
  have hk1 := (le_max_right ‖(κ (liftXY y)).1‖ ‖(κ (liftXY y)).2‖).trans hk
  change max (max ‖(κ (liftXY y)).1‖ ‖liftZT y‖)
    (max ‖(κ (liftXY y)).2‖ |(etaCoordinate (y.2 - center) + r0) / ci|) ≤ _
  exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

/-- `Q n ^ (-1)` is at least one. -/
private theorem Q_inv_ge_one (n : ℕ) : 1 ≤ ChartScales.Q n ^ (-1 : ℝ) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (ChartScales.Q_pos n) (ChartScales.Q_le_one n)
    (by norm_num)

/-- For `h ≤ 1`, the inverse of `epsilon h n` is at most `Q n ^ (-1)`. -/
private theorem epsilon_inv_le {h : ℝ} (hh : h ≤ 1) (n : ℕ) :
    (ChartScales.epsilon h n)⁻¹ ≤ ChartScales.Q n ^ (-1 : ℝ) := by
  have he : (ChartScales.epsilon h n)⁻¹ = ChartScales.Q n ^ (-h) := by
    simp [ChartScales.epsilon, Real.rpow_neg (ChartScales.Q_pos n).le]
  rw [he]
  exact Real.rpow_le_rpow_of_exponent_ge (ChartScales.Q_pos n)
    (ChartScales.Q_le_one n) (by linarith)

/-- The exact phase (7.3) has one fixed inverse-`Q` loss. The integer degree
of the slow factor may grow with the base profile class; it affects no power
of `Q`. Slot translations and the choice of polar chart are uniform. -/
private theorem liftedPhase_power_bound {h K Z r0 P B d : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 1 ≤ K)
    (hZ : 0 ≤ Z) (hr0 : 0 ≤ r0) (hP : 1 ≤ P) (hB : 1 ≤ B) (hd : 0 ≤ d) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ κ : Plane → Plane, ContDiff ℝ ∞ κ →
      ∀ n : ℕ, 4 ≤ n → ∀ (center : Plane) (p pz x0 : ℝ),
      |p| ≤ P → |pz| ≤ P → |x0| ≤ P → ∀ (F G : Slow → ℝ),
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → ∀ y : LiftPoint,
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i κ (liftXY y)‖ ≤ K) →
      ‖liftZT y‖ ≤ Z → |etaCoordinate (y.2 - center)| ≤ r0 →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i F
        (slotMap κ (ChartScales.timeCoefficient h n) center r0 y).1‖ ≤ B * ChartScales.S n ^ d) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i G
        (slotMap κ (ChartScales.timeCoefficient h n) center r0 y).1‖ ≤ B * ChartScales.S n ^ d) →
      ∀ i ≤ m, ‖iteratedFDeriv ℝ i (liftedPhase κ h n center r0 p pz x0 F G) y‖ ≤
        C * ChartScales.S n ^ (d + (m : ℝ) + 1) * ChartScales.Q n ^ (-1 : ℝ) := by
  let M0 := K + Z + 2 * r0 * ChartScales.Tg + 1
  let D0 := K + 1 + ChartScales.Tg * ‖etaCoordinate‖
  let C0 := (m.factorial : ℝ) * (3 + (2 : ℝ) ^ (m + 1)) * P * M0 * B * D0 ^ m
  have hM0 : 1 ≤ M0 := by dsimp [M0]; nlinarith [ChartScales.Tg_pos]
  refine ⟨max 1 C0, le_max_left _ _, ?_⟩
  intro κ hκ n hn center p pz x0 hp hpz hx0 F G hF hG y hκb hz hslot hFb hGb i hi
  have hS := S_ge_one (show 1 ≤ n by omega)
  have hS0 := ChartScales.S_pos (show 1 ≤ n by omega)
  have hQ := ChartScales.Q_pos n
  have hTg := ChartScales.Tg_pos
  have hQ1 := Q_inv_ge_one n
  have hSd : 1 ≤ ChartScales.S n ^ d := Real.one_le_rpow hS hd
  have hbase : 1 ≤ B * ChartScales.S n ^ d := by nlinarith
  have hM : 1 ≤ M0 * ChartScales.S n := by nlinarith
  have hci : |(ChartScales.timeCoefficient h n)⁻¹| ≤ ChartScales.Tg * ChartScales.S n := by
    rw [abs_of_pos (inv_pos.mpr (ChartScales.timeCoefficient_pos h n))]
    exact ChartScales.timeCoefficient_inv_upper h hh hn
  have hv : |(etaCoordinate (y.2 - center) + r0) / ChartScales.timeCoefficient h n| ≤
      2 * r0 * ChartScales.Tg * ChartScales.S n := by
    rw [abs_div, abs_of_pos (ChartScales.timeCoefficient_pos h n), div_eq_mul_inv]
    have he : |etaCoordinate (y.2 - center) + r0| ≤ 2 * r0 := by grind
    calc
      _ ≤ (2 * r0) * (ChartScales.Tg * ChartScales.S n) :=
        mul_le_mul he (ChartScales.timeCoefficient_inv_upper h hh hn)
          (inv_nonneg.mpr (ChartScales.timeCoefficient_pos h n).le) (by positivity)
      _ = _ := by ring
  have hpoint : ‖slotMap κ (ChartScales.timeCoefficient h n) center r0 y‖ ≤
    M0 * ChartScales.S n := by
    have hκ0 : ‖κ (liftXY y)‖ ≤ K := by
      simpa only [norm_iteratedFDeriv_zero] using hκb 0 (Nat.zero_le _)
    apply (slotMap_norm_bound κ _ center r0 y (by linarith) hZ (by positivity) hκ0 hz hv).trans
    dsimp [M0]
    nlinarith
  have hlin : |p| + |pz / ChartScales.epsilon h n| + |x0| ≤
      3 * P * ChartScales.Q n ^ (-1 : ℝ) := by
    have hP0 : 0 ≤ P := by linarith
    have hp' := hp.trans (le_mul_of_one_le_right hP0 hQ1)
    have hx' := hx0.trans (le_mul_of_one_le_right hP0 hQ1)
    have hz' : |pz / ChartScales.epsilon h n| ≤ P * ChartScales.Q n ^ (-1 : ℝ) := by
      rw [abs_div, abs_of_pos (ChartScales.epsilon_pos h n), div_eq_mul_inv]
      exact mul_le_mul hpz (epsilon_inv_le hh1 n)
        (inv_nonneg.mpr (ChartScales.epsilon_pos h n).le) hP0
    linarith
  have hsum : |p| + |pz| ≤ 2 * P := by linarith
  have hD : K + 1 + |(ChartScales.timeCoefficient h n)⁻¹| * ‖etaCoordinate‖ ≤
      D0 * ChartScales.S n := by
    have he := mul_le_mul_of_nonneg_right hci (norm_nonneg etaCoordinate)
    dsimp [D0]
    nlinarith
  have he := liftedPhase_jet_bound hκ h n center r0 p pz x0 hF hG y m
    (by linarith) hM (by linarith) hκb hpoint hFb hGb i hi
  have hinside :
      (|p| + |pz / ChartScales.epsilon h n| + |x0|) * (M0 * ChartScales.S n) +
        (2 : ℝ) ^ m * (M0 * ChartScales.S n) * ((|p| + |pz|) * (B * ChartScales.S n ^ d)) ≤
      (3 + (2 : ℝ) ^ (m + 1)) * P * (M0 * ChartScales.S n) *
        (B * ChartScales.S n ^ d) * ChartScales.Q n ^ (-1 : ℝ) := by
    calc
      _ ≤ (3 * P * ChartScales.Q n ^ (-1 : ℝ)) * (M0 * ChartScales.S n) +
          (2 : ℝ) ^ m * (M0 * ChartScales.S n) * ((2 * P) * (B * ChartScales.S n ^ d)) := by
        gcongr
      _ ≤ ((3 * P * ChartScales.Q n ^ (-1 : ℝ)) * (M0 * ChartScales.S n)) *
        (B * ChartScales.S n ^ d) +
          ((2 : ℝ) ^ m * (M0 * ChartScales.S n) * ((2 * P) * (B * ChartScales.S n ^ d))) *
            ChartScales.Q n ^ (-1 : ℝ) := by
        apply add_le_add
        · exact le_mul_of_one_le_right (by positivity) hbase
        · exact le_mul_of_one_le_right (by positivity) hQ1
      _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ (m.factorial : ℝ) *
        ((3 + (2 : ℝ) ^ (m + 1)) * P * (M0 * ChartScales.S n) * (B * ChartScales.S n ^ d) *
          ChartScales.Q n ^ (-1 : ℝ)) * (D0 * ChartScales.S n) ^ m := he.trans (by gcongr)
    _ = C0 * ChartScales.S n ^ (d + (m : ℝ) + 1) * ChartScales.Q n ^ (-1 : ℝ) := by
      rw [mul_pow, Real.rpow_add hS0, Real.rpow_add hS0, Real.rpow_natCast, Real.rpow_one]
      ring
    _ ≤ _ := by gcongr; exact le_max_right 1 C0

/-- The power of `Q n` lost by an order-`m` jet of a physical wave. -/
noncomputable def waveLoss (h : ℝ) (m : ℕ) : ℝ :=
  graphLoss m + (m : ℝ) + h * (m : ℝ) / 2 + 1

/-- Collects the powers of `q` and `S` in the carrier weight. -/
private theorem carrier_weight_identity {q S : ℝ} (hq : 0 < q) (hS : 0 < S)
    (C A B H g d e E : ℝ) (m : ℕ) :
    C * (A * q ^ g * S ^ d) * (B * S ^ e * q ^ (-1 : ℝ)) ^ m * (1 + 2 * H) ^ m * q ^ (-E) =
      (C * A * B ^ m * (1 + 2 * H) ^ m) * S ^ (d + e * (m : ℝ)) * q ^ (g - E - (m : ℝ)) := by
  -- Expand integer powers before combining the positive real powers of `q` and `S`.
  rw [mul_pow, mul_pow]
  cas

/-- The complete fixed loss for waves with the exact carrier frequency.
Amplitude gain `g`, harmonic cutoff `H`, and slow degrees `d,e` affect only
the final constant. The phase class is supplied by `liftedPhase_power_bound`. -/
private theorem carrier_class_physical_bound {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2)
    (ha : 0 < a) (m : ℕ) (g d e A B H : ℝ) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (he : 0 ≤ e) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ p : SpaceTime,
      scaledRadial n p ∈ annulus a b → |p.1| ≤ 1 →
      ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ (amp : LiftPoint → ℂ) (Φ : LiftPoint → ℝ) (j : ℤ),
      ContDiff ℝ ∞ amp → ContDiff ℝ ∞ Φ → |(j : ℝ)| ≤ H →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i amp (physicalLift h n p)‖ ≤
        A * ChartScales.Q n ^ g * ChartScales.S n ^ d) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i Φ (physicalLift h n p)‖ ≤
        B * ChartScales.S n ^ e * ChartScales.Q n ^ (-1 : ℝ)) →
      ‖iteratedFDeriv ℝ m
        ((fun y ↦ amp y * character ((ChartScales.carrier h n : ℝ) * (j : ℝ)) (Φ y)) ∘
          physicalLift h n) p‖ ≤ C * q ^ (g - waveLoss h m) := by
  obtain ⟨C, hC, hbound⟩ := carrier_graph_jet_bound (b := b) hh hh1 ha m
  obtain ⟨D, hD, hslow⟩ := slow_power_absorption (d + e * (m : ℝ))
  let W := C * A * B ^ m * (1 + 2 * H) ^ m
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨W * D * 2 ^ |g - waveLoss h m|, by positivity, ?_⟩
  intro n hn p hp ht q hq hlo hhi amp Φ j hamp hΦ hj hab hph
  have hQ := ChartScales.Q_pos n
  have hS := ChartScales.S_pos (show 1 ≤ n by omega)
  have hSb : 1 ≤ ChartScales.S n ^ e := Real.one_le_rpow (S_ge_one (by omega)) he
  have hQ1 := Q_inv_ge_one n
  have hphaseB : 1 ≤ B * ChartScales.S n ^ e * ChartScales.Q n ^ (-1 : ℝ) := by
    have : 1 ≤ B * ChartScales.S n ^ e := by nlinarith
    nlinarith
  have hAmp0 : 0 ≤ A * ChartScales.Q n ^ g * ChartScales.S n ^ d := by positivity
  have hb := hbound n hn p hp ht amp Φ hamp hΦ _ _ H j hAmp0 hphaseB hj hab hph
  rw [carrier_weight_identity hQ hS] at hb
  change _ ≤ W * ChartScales.S n ^ (d + e * (m : ℝ)) *
    ChartScales.Q n ^ (g - (graphLoss m + h * (m : ℝ) / 2) - (m : ℝ)) at hb
  have hpow : -1 + (g - (graphLoss m + h * (m : ℝ) / 2) - (m : ℝ)) = g - waveLoss h m := by cas
  calc
    _ ≤ W * (D * ChartScales.Q n ^ (-1 : ℝ)) *
        ChartScales.Q n ^ (g - (graphLoss m + h * (m : ℝ) / 2) - (m : ℝ)) := by
      apply hb.trans
      gcongr
      exact hslow n
    _ = (W * D) * ChartScales.Q n ^ (g - waveLoss h m) := by
      rw [← hpow, Real.rpow_add hQ]
      ring
    _ ≤ (W * D) * (2 ^ |g - waveLoss h m| * q ^ (g - waveLoss h m)) :=
      mul_le_mul_of_nonneg_left (comparable_rpow hq hlo hhi _) (mul_nonneg hW hD.le)
    _ = _ := by ring

/-- The `(x, y)` part of the physical lift is the rescaled radial projection. -/
theorem liftXY_physicalLift (h : ℝ) (n : ℕ) (p : SpaceTime) :
    liftXY (physicalLift h n p) = scaledRadial n p := by
  simp [liftXY_apply, physicalLift, physicalChart, chartLinear_apply, scaledRadial,
    radialProjection_apply, smul_eq_mul]

/-- The lifted phase is smooth. -/
theorem liftedPhase_smooth {κ : Plane → Plane} (hκ : ContDiff ℝ ∞ κ)
    (h : ℝ) (n : ℕ) (center : Plane) (r0 p pz x0 : ℝ) {F G : Slow → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (liftedPhase κ h n center r0 p pz x0 F G) :=
  (PhaseCalculus.contDiff_phase _ _ _ _ _ _ hF hG).comp (slotMap_smooth hκ _ _ _)

/-- The character of the phase is the phase harmonic. -/
theorem character_phase_eq_harmonic (k : ℝ) (j : ℤ) (ε p pz x0 : ℝ)
    (F G : Slow → ℝ) (s : Slot) :
    character (k * (j : ℝ)) (PhaseCalculus.phase ε p pz x0 F G s) =
      PhaseCalculus.harmonic k j ε p pz x0 F G s := by
  unfold character phaseFactor PhaseCalculus.harmonic
  congr 1
  push_cast
  ring

/-- All polar branches share the same physical bound for the phase
(7.3). No derivative hypothesis on the phase or on the native graph occurs:
only the stripped amplitude and base profiles have class hypotheses. -/
theorem native_carrier_physical_bound {h a b Z r0 P B dBase : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (hZ : 0 ≤ Z) (hr0 : 0 ≤ r0) (hP : 1 ≤ P) (hB : 1 ≤ B) (hdBase : 0 ≤ dBase)
    (m : ℕ) (g dAmp A H : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ w : SpaceTime,
      scaledRadial n w ∈ annulus a b → |w.1| ≤ 1 →
      ‖liftZT (physicalLift h n w)‖ ≤ Z →
      ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ (chart : PolarCharts.Index) (center : Plane) (p pz x0 : ℝ),
      |p| ≤ P → |pz| ≤ P → |x0| ≤ P →
      |etaCoordinate (nativeGraph h n w - center)| ≤ r0 →
      ∀ (amp : LiftPoint → ℂ) (F G : Slow → ℝ) (j : ℤ),
      ContDiff ℝ ∞ amp → ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → |(j : ℝ)| ≤ H →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i amp (physicalLift h n w)‖ ≤
        A * ChartScales.Q n ^ g * ChartScales.S n ^ dAmp) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i F
        (slotMap (PolarCharts.chart a chart) (ChartScales.timeCoefficient h n) center r0
          (physicalLift h n w)).1‖ ≤ B * ChartScales.S n ^ dBase) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i G
        (slotMap (PolarCharts.chart a chart) (ChartScales.timeCoefficient h n) center r0
          (physicalLift h n w)).1‖ ≤ B * ChartScales.S n ^ dBase) →
      ‖iteratedFDeriv ℝ m
        ((fun y ↦ amp y * character ((ChartScales.carrier h n : ℝ) * (j : ℝ))
          (liftedPhase (PolarCharts.chart a chart) h n center r0 p pz x0 F G y)) ∘
          physicalLift h n) w‖ ≤ C * q ^ (g - waveLoss h m) := by
  obtain ⟨K, hK, hpolar⟩ := PolarCharts.chart_finiteJets_uniform ha b m
  obtain ⟨BPhase, hBPhase, hphase⟩ :=
    liftedPhase_power_bound hh (show h ≤ 1 by linarith) hK hZ hr0 hP hB hdBase m
  obtain ⟨C, hC, hbound⟩ := carrier_class_physical_bound (b := b) hh hh1 ha m
    g dAmp (dBase + (m : ℝ) + 1) A BPhase H hA hBPhase (by positivity) hH
  refine ⟨C, hC, ?_⟩
  intro n hn w hw ht hz q hq hlo hhi chart center p pz x0 hp hpz hx0 hslot
    amp F G j hamp hF hG hj hab hFb hGb
  have hκ := PolarCharts.chart_contDiff ha chart
  have hκb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (PolarCharts.chart a chart)
      (liftXY (physicalLift h n w))‖ ≤ K := by
    intro i hi
    rw [liftXY_physicalLift]
    exact hpolar chart i hi _ hw.1
  apply hbound n hn w hw ht q hq hlo hhi amp
    (liftedPhase (PolarCharts.chart a chart) h n center r0 p pz x0 F G) j
    hamp (liftedPhase_smooth hκ _ _ _ _ _ _ _ hF hG) hj hab
  exact hphase (PolarCharts.chart a chart) hκ n hn center p pz x0 hp hpz hx0 F G hF hG
    (physicalLift h n w) hκb hz hslot hFb hGb

end NavierStokes.PhysicalGraphBounds
