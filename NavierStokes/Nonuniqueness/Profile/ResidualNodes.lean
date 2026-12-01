/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedTrig
public import NavierStokes.Nonuniqueness.Profile.ResidualTrigEnergy
public import PDE.Analysis.MeasureTheory.Lp.PairingConvergence
public import PDE.Spaces.Sobolev.Variational.Spaces.GelfandTriple.VectorZeroBoundary

/-!
# The residual energy of a candidate at the quadrature nodes

For every candidate with `M` radial and `L` angular modes and node counts with `4M + 10 < 2N` and
`4L + 10 ≤ P`, the exact quadrant rule turns the compactified residual energy into a finite weighted
sum of squared table values (`compactifiedResidualEnergy_eq_residualNodeSum`), and node
approximations bound it (`compactifiedResidualEnergy_le_of_approx`).

A bound `∫ ‖E‖² ≤ ε²` on a field `E` bounds its pairing with every zero-boundary field on any domain
by `ε` times the `L²` norm of the field (`abs_integral_inner_le_of_lintegral_sq_le`), which is the
form in which the profile correction uses the residual.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness

open PDE.Analysis SpectralProfile MeasureTheory SobolevSpace.GraphSpace
open CAS.Analysis
open scoped ENNReal Sobolev InnerProductSpace

/-- An `L²` bound on a field bounds its pairing with every zero-boundary field. -/
theorem abs_integral_inner_le_of_lintegral_sq_le {E : ℝ^3 → ℝ^3} (hE : MemLp E 2 volume)
    {ε : ℝ} (hε : 0 ≤ ε) (h : (∫⁻ x, ENNReal.ofReal (‖E x‖ ^ 2)) ≤ ENNReal.ofReal (ε ^ 2))
    {Ω : Set (ℝ^3)} (v : H¹₀(Ω; ℝ^3)) :
    |∫ x in Ω, ⟪E x, (ZeroBoundaryVectorSpace.toLp v : ℝ^3 → ℝ^3) x⟫_ℝ| ≤
      ε * ‖ZeroBoundaryVectorSpace.toLp v‖ := by
  set w := ZeroBoundaryVectorSpace.toLp v
  have hEΩ : MemLp E 2 (volume.restrict Ω) := hE.restrict Ω
  have hw : MemLp (w : ℝ^3 → ℝ^3) 2 (volume.restrict Ω) := Lp.memLp w
  have hpair := PDE.Analysis.abs_integral_inner_le_eLpNorm_mul hEΩ hw
  have hnorm : (eLpNorm (w : ℝ^3 → ℝ^3) 2 (volume.restrict Ω)).toReal = ‖w‖ := rfl
  have hint : ∫ x, ‖E x‖ ^ 2 ∂volume ≤ ε ^ 2 := by
    have hfin := hE.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hfin
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ by positivity)
      hfin.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hE2 : (eLpNorm E 2 volume).toReal ≤ ε := by
    rw [← sq_le_sq₀ ENNReal.toReal_nonneg hε,
      ← PDE.Analysis.integral_norm_sq_eq_eLpNorm_toReal_sq hE]
    exact hint
  have hEΩ2 : (eLpNorm E 2 (volume.restrict Ω)).toReal ≤ ε :=
    (ENNReal.toReal_mono hE.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans hE2
  calc _ ≤ (eLpNorm E 2 (volume.restrict Ω)).toReal *
        (eLpNorm (w : ℝ^3 → ℝ^3) 2 (volume.restrict Ω)).toReal := hpair
    _ ≤ ε * ‖w‖ := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right hEΩ2 (norm_nonneg _)

/-- Replacing the values of a weighted sum of squares by approximations within `δ` changes its
square root by at most `δ` times the square root of the total weight. -/
theorem sqrt_sum_mul_sq_le {ι : Type*} (s : Finset ι) (ω r r' : ι → ℝ)
    (hω : ∀ x ∈ s, 0 ≤ ω x) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ x ∈ s, |r x - r' x| ≤ δ) :
    √(∑ x ∈ s, ω x * r x ^ 2) ≤ √(∑ x ∈ s, ω x * r' x ^ 2) + δ * √(∑ x ∈ s, ω x) := by
  set A := ∑ x ∈ s, ω x * r' x ^ 2
  set W := ∑ x ∈ s, ω x
  have hA : 0 ≤ A := Finset.sum_nonneg fun x hx ↦ mul_nonneg (hω x hx) (sq_nonneg _)
  have hW : 0 ≤ W := Finset.sum_nonneg hω
  have hcs : ∑ x ∈ s, ω x * |r' x| ≤ √A * √W := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun x ↦ √(ω x) * |r' x|) (fun x ↦ √(ω x))
    have e1 : ∀ x ∈ s, (√(ω x) * |r' x|) * √(ω x) = ω x * |r' x| := fun x hx ↦ by
      rw [mul_right_comm, Real.mul_self_sqrt (hω x hx)]
    have e2 : ∀ x ∈ s, (√(ω x) * |r' x|) ^ 2 = ω x * r' x ^ 2 := fun x hx ↦ by
      rw [mul_pow, Real.sq_sqrt (hω x hx), sq_abs]
    have e3 : ∀ x ∈ s, √(ω x) ^ 2 = ω x := fun x hx ↦ Real.sq_sqrt (hω x hx)
    rwa [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
  have hle : ∑ x ∈ s, ω x * r x ^ 2 ≤ (√A + δ * √W) ^ 2 := by
    calc ∑ x ∈ s, ω x * r x ^ 2 ≤ ∑ x ∈ s, ω x * (|r' x| + δ) ^ 2 := by
          refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (hω x hx)
          have h1 : |r x| ≤ |r' x| + δ := by
            have := abs_sub_abs_le_abs_sub (r x) (r' x)
            linarith [hδ x hx]
          calc r x ^ 2 = |r x| ^ 2 := (sq_abs _).symm
            _ ≤ (|r' x| + δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = A + 2 * δ * ∑ x ∈ s, ω x * |r' x| + δ ^ 2 * W := by
          simp only [A, W, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [add_sq, sq_abs]
          ring
      _ ≤ A + 2 * δ * (√A * √W) + δ ^ 2 * W := by gcongr
      _ = (√A + δ * √W) ^ 2 := by
          rw [add_sq, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hW]
          ring
  calc √(∑ x ∈ s, ω x * r x ^ 2) ≤ √((√A + δ * √W) ^ 2) := Real.sqrt_le_sqrt hle
    _ = √A + δ * √W := Real.sqrt_sq (by positivity)

/-- The pairing of the frozen residual with zero-boundary fields, from the Euclidean bound. -/
theorem abs_integral_inner_frozenStationaryResidual_le_of_lintegral
    (h : (∫⁻ x, ENNReal.ofReal (‖frozenStationaryResidual x‖ ^ 2)) ≤
      ENNReal.ofReal ((Frozen.epsU : ℝ) ^ 2))
    {Ω : Set (ℝ^3)} (v : H¹₀(Ω; ℝ^3)) :
    |∫ x in Ω, ⟪frozenStationaryResidual x,
        (ZeroBoundaryVectorSpace.toLp v : ℝ^3 → ℝ^3) x⟫_ℝ| ≤
      (Frozen.epsU : ℝ) * ‖ZeroBoundaryVectorSpace.toLp v‖ :=
  abs_integral_inner_le_of_lintegral_sq_le memLp_two_frozenStationaryResidual
    (by norm_num [Frozen.epsU]) h v

end NavierStokes.Nonuniqueness

namespace NavierStokes.SpectralProfile.CandidateCoefficients

open PDE.Analysis MeasureTheory
open CAS.Analysis

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-- The weighted node sum of the squared residual tables on the `(N + 1) × (P + 1)` nodes
`(j π / (2N), n π / (2P))` of the quadrant rule. -/
def residualNodeSum (N P : ℕ) : ℝ :=
  ∑ j : Fin (N + 1), ∑ n : Fin (P + 1), quarterTrapezoidWeight N j * quarterSinWeight P n *
    ∑ c, (B.residualTrig c).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) ^ 2

/-- The compactified residual energy as the exact quadrant rule, for any candidate and any node
counts with `4M + 10 < 2N` and `4L + 10 ≤ P`. -/
theorem compactifiedResidualEnergy_eq_residualNodeSum (hs : 0 < B.scale) {N P : ℕ}
    (hN : 4 * M + 10 < 2 * N) (hP : 0 < P) (hLP : 4 * L + 10 ≤ P) :
    B.compactifiedResidualEnergy = ENNReal.ofReal (4 * Real.pi * B.residualNodeSum N P) := by
  rw [B.compactifiedResidualEnergy_eq_quadrant hs]
  have hp := B.residualTrig_parity
  rw [TrigPoly2.integral_integral_sum_sq_mul_sin_eq_rule Finset.univ B.residualTrig
    (N := N) (P := P) hN hP hLP
    (fun c _ ↦ (hp c).1) (fun c _ ↦ (hp c).2.1) (fun c _ ↦ (hp c).2.2.1)
    (fun c _ ↦ (hp c).2.2.2)]
  rfl

/-- Node values within `δ` of approximations: the square root of the node sum exceeds that of
the approximate sum by at most `δ √(3π/2)`, the total weight of the three components. -/
theorem sqrt_residualNodeSum_le {N P : ℕ} (hN : 0 < N) (hP : 0 < P)
    (r' : Fin 3 → Fin (N + 1) → Fin (P + 1) → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ c (j : Fin (N + 1)) (n : Fin (P + 1)),
      |(B.residualTrig c).eval (((j : ℕ) : ℝ) * Real.pi / (2 * N))
        (((n : ℕ) : ℝ) * Real.pi / (2 * P)) - r' c j n| ≤ δ) :
    √(B.residualNodeSum N P) ≤
      √(∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N j * quarterSinWeight P n * ∑ c, r' c j n ^ 2) +
        δ * √(3 * (Real.pi / 2)) := by
  set ω : Fin (N + 1) × Fin (P + 1) × Fin 3 → ℝ :=
    fun x ↦ quarterTrapezoidWeight N x.1 * quarterSinWeight P x.2.1
  have hω : ∀ x ∈ (Finset.univ : Finset (Fin (N + 1) × Fin (P + 1) × Fin 3)), 0 ≤ ω x :=
    fun x _ ↦ mul_nonneg (quarterTrapezoidWeight_pos hN _).le (quarterSinWeight_pos hP _).le
  have key := Nonuniqueness.sqrt_sum_mul_sq_le Finset.univ ω
    (fun x ↦ (B.residualTrig x.2.2).eval (x.1 * Real.pi / (2 * N))
      (x.2.1 * Real.pi / (2 * P))) (fun x ↦ r' x.2.2 x.1 x.2.1) hω hδ0
    (fun x _ ↦ hδ x.2.2 x.1 x.2.1)
  have hsum : ∀ g : Fin (N + 1) × Fin (P + 1) × Fin 3 → ℝ,
      ∑ x, ω x * g x = ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N j * quarterSinWeight P n * ∑ c, g (j, n, c) := by
    intro g
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
  have hW : ∑ x, ω x = 3 * (Real.pi / 2) := by
    have := hsum (fun _ ↦ 1)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at this
    rw [this]
    calc ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
          quarterTrapezoidWeight N j * quarterSinWeight P n * 3 =
        3 * ((∑ j : Fin (N + 1), quarterTrapezoidWeight N j) *
          ∑ n : Fin (P + 1), quarterSinWeight P n) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
      _ = 3 * (Real.pi / 2) := by
          rw [sum_quarterTrapezoidWeight hN, sum_quarterSinWeight hP]
          ring
  rw [hsum, hsum, hW] at key
  exact key

/-- The compactified residual energy from node approximations: values within `δ`, approximate
node sum at most `Q`, and `4π (√Q + δ √(3π/2))² ≤ E`. -/
theorem compactifiedResidualEnergy_le_of_approx (hs : 0 < B.scale) {N P : ℕ}
    (hN : 4 * M + 10 < 2 * N) (hP : 0 < P) (hLP : 4 * L + 10 ≤ P)
    (r' : Fin 3 → Fin (N + 1) → Fin (P + 1) → ℝ) {δ Q E : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ c (j : Fin (N + 1)) (n : Fin (P + 1)),
      |(B.residualTrig c).eval (((j : ℕ) : ℝ) * Real.pi / (2 * N))
        (((n : ℕ) : ℝ) * Real.pi / (2 * P)) - r' c j n| ≤ δ)
    (hQ : ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
      quarterTrapezoidWeight N j * quarterSinWeight P n * ∑ c, r' c j n ^ 2 ≤ Q)
    (hfinal : 4 * Real.pi * (√Q + δ * √(3 * (Real.pi / 2))) ^ 2 ≤ E) :
    B.compactifiedResidualEnergy ≤ ENNReal.ofReal E := by
  rw [B.compactifiedResidualEnergy_eq_residualNodeSum hs hN hP hLP]
  apply ENNReal.ofReal_le_ofReal
  have hN0 : 0 < N := by omega
  have hS0 : 0 ≤ B.residualNodeSum N P := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun n _ ↦
    mul_nonneg (mul_nonneg (quarterTrapezoidWeight_pos hN0 _).le (quarterSinWeight_pos hP _).le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1 := (B.sqrt_residualNodeSum_le hN0 hP r' hδ0 hδ).trans
    (add_le_add_left (Real.sqrt_le_sqrt hQ) _)
  have hS : B.residualNodeSum N P ≤ (√Q + δ * √(3 * (Real.pi / 2))) ^ 2 := by
    calc B.residualNodeSum N P = √(B.residualNodeSum N P) ^ 2 := (Real.sq_sqrt hS0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  nlinarith [Real.pi_pos]

end NavierStokes.SpectralProfile.CandidateCoefficients
