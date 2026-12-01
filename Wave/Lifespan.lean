/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Hyperbolic.NonlinearWave.SmallData.Classical.Lifespan
public import PDE.Solution.Singularity.FiniteTime.Comparison.Concavity.RightEndpoint
import PDE.Analysis.Normed.Group.CompactSupport
import PDE.Hyperbolic.NonlinearWave.GlobalEnergy.Conservation
import PDE.Hyperbolic.NonlinearWave.NegativeEnergy.CompactData.Domination
import PDE.Hyperbolic.NonlinearWave.NegativeEnergy.CompactData.GlobalObstruction
import PDE.Hyperbolic.NonlinearWave.NegativeEnergy.Concavity
import PDE.Hyperbolic.NonlinearWave.SmallData.Classical.FinitePropagation
import CAS.ExactTactic

/-!
# The lifespan of a negative-energy wave, with the energy in the bound

## Motivation

How long can a classical solution of `u_tt - Δu + V'(u) = 0` from compactly supported data of
negative energy live? PDEAtlas bounds the lifespan by `2 ∫ g² / ((Λ - 2) ∫ g h)` when
`∫ g h > 0`, a bound that does not see the energy. This module proves a smaller bound that uses
the energy and needs no condition on `∫ g h`.

## The idea

With `I = ½ ∫ u²` and `P = I'`, PDEAtlas proves the concavity inequality
`(1 + a) P² ≤ I (P' - b)` with `a = (Λ - 2)/4` and the forcing `b = -Λ E > 0`, and its scalar
theorem `right_endpoint_le_riccati_horizon` uses it with `b ≥ 0` only. The forcing pays for a
quadratic shift: for `0 ≤ γ ≤ b / (2 + 4a)` the pair `I + γ (t - t₀ + τ)²`,
`P + 2γ (t - t₀ + τ)` satisfies the same inequality with `b = 0` (`concavity_inequality_shift`,
by an identity with three nonnegative terms). The horizon of the shifted pair is
`t₀ + (I₀ + γ τ²) / (a (P₀ + 2γτ))`, for every `τ` with `P₀ + 2γτ > 0`. The best `γ` is the
largest one, and the best `τ` solves `γ τ² + P₀ τ = I₀`; there the horizon is
`t₀ + 2 I₀ / (a (√(P₀² + 4γ I₀) + P₀))`. For the wave, with `b = -Λ E`, this is the bound
`T < T_β₀` of part (A) of Levine's Theorem I, with `β₀ = -2E`.

## Main results

All the results hold for **all** functions, potentials and data that satisfy their hypotheses.

* `PDE.Solution.Singularity.FiniteTime.Concavity.right_endpoint_le_forced_horizon`: on
  `[t₀, T)`, `T ≤ t₀ + (I₀ + γ τ²) / (a (P₀ + 2γτ))` for every `γ ∈ [0, b / (2 + 4a)]` and every
  `τ` with `P₀ + 2γτ > 0`.
* `PDE.Solution.Singularity.FiniteTime.Concavity.right_endpoint_le_sqrt_horizon`: for `b > 0`,
  `T ≤ t₀ + 2 I₀ / (a (√(P₀² + 2 b I₀ / (1 + 2a)) + P₀))`, with no condition on the sign of `P₀`.
* `WaveEquation.NegativeEnergy.lifespan_le_sqrt_of_compact_negative_energy`: a classical
  solution before `T` from compactly supported data with energy at most `e < 0` has
  `T ≤ 4 ∫ g² / ((Λ - 2) (√((∫ g h)² - 2 e ∫ g²) + ∫ g h))`.

## Relations

The scalar step is `right_endpoint_le_riccati_horizon` of PDEAtlas
(`PDE.Solution.Singularity.FiniteTime.Comparison.Concavity.RightEndpoint`), applied to the
shifted pair. The wave theorem follows the proof of
`WaveEquation.NegativeEnergy.lifespan_le_of_compact_negative_energy` of PDEAtlas, whose bound is
the case `γ = 0` of `right_endpoint_le_forced_horizon` and is larger by
`√((∫ g h)² - 2 e ∫ g²) ≥ ∫ g h`: the compact representative
(`IsSolutionBefore.exists_compact_representative`), its domination data and the conservation of
its energy are those of that proof, and the analytic inputs of the concavity method are the
public lemmas of `PDE.Hyperbolic.NonlinearWave.NegativeEnergy.Concavity`. `Wave.lifespan_le_sqrt`
(`Wave/Blowup.lean`) applies it to the power `|u|^(p-1) u`, and `Wave.Constants` uses that for the
explicit data of level 2.5.

## What stays open

The three theorems belong in PDEAtlas, next to `right_endpoint_le_riccati_horizon` and
`lifespan_le_of_compact_negative_energy`, which they improve; there the proof of the second would
become a corollary, and the reduction to the compact representative, which this module repeats
from that proof, would be stated once. Until PDEAtlas has them they stay in the folder of the
level, the lowest module that their users import. Levine's lower bound
for `∫ u²` itself and its divergence at the end of the lifespan are not stated.

## References

* H. A. Levine, *Instability and nonexistence of global solutions to nonlinear wave equations
  of the form `Pu_tt = -Au + F(u)`*, Trans. Amer. Math. Soc. 192 (1974), 1-21, Theorem I(A).
  <https://doi.org/10.1090/S0002-9947-1974-0344697-2>
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Common
open scoped Topology

namespace PDE.Solution.Singularity.FiniteTime.Concavity

/-- **The concavity inequality survives a quadratic shift.** If `I > 0`, `1 + a ≥ 0`,
`0 ≤ γ`, `(2 + 4a) γ ≤ b` and `(1 + a) P² ≤ I (D - b)`, then for every `s`,
`(1 + a) (P + 2γ s)² ≤ (I + γ s²) (D + 2γ)`: the pair `I + γ s²`, `P + 2γ s`, whose derivative
is `D + 2γ`, satisfies the inequality without forcing. Proof: `I` times the difference of the
two sides is `Q (I + γ s²) + γ (1 + a) (s P - 2I)² + I (I + γ s²) (b - (2 + 4a) γ)`, with
`Q = I (D - b) - (1 + a) P² ≥ 0`. -/
theorem concavity_inequality_shift {I P D a b γ s : ℝ} (hI : 0 < I) (ha : 0 ≤ 1 + a)
    (hγ : 0 ≤ γ) (hγb : (2 + 4 * a) * γ ≤ b) (h : (1 + a) * P ^ 2 ≤ I * (D - b)) :
    (1 + a) * (P + 2 * γ * s) ^ 2 ≤ (I + γ * s ^ 2) * (D + 2 * γ) := by
  have key : I * ((I + γ * s ^ 2) * (D + 2 * γ) - (1 + a) * (P + 2 * γ * s) ^ 2) =
      (I * (D - b) - (1 + a) * P ^ 2) * (I + γ * s ^ 2) + γ * (1 + a) * (s * P - 2 * I) ^ 2 +
        I * (I + γ * s ^ 2) * (b - (2 + 4 * a) * γ) := by
    ring
  have hJ : 0 ≤ I + γ * s ^ 2 := by positivity
  have hnn : 0 ≤ I * ((I + γ * s ^ 2) * (D + 2 * γ) - (1 + a) * (P + 2 * γ * s) ^ 2) := by
    rw [key]
    refine add_nonneg (add_nonneg (mul_nonneg (by linarith) hJ) (by positivity))
      (mul_nonneg (mul_nonneg hI.le hJ) (by linarith))
  linarith [(mul_nonneg_iff_of_pos_left hI).mp hnn]

/-- **A forced horizon.** Let `I` have the derivative `P` and be positive on `[t₀, T)`, with `P`
differentiable there, and let `(1 + a) P² ≤ I (P' - b)` on `(t₀, T)` with `a > 0`. For every
`γ` with `0 ≤ γ` and `(2 + 4a) γ ≤ b`, and every `τ` with `P(t₀) + 2γτ > 0`,
`T ≤ t₀ + (I(t₀) + γ τ²) / (a (P(t₀) + 2γτ))`. At `γ = 0` this is
`right_endpoint_le_riccati_horizon`; a positive forcing `b` allows `γ > 0`, which gives a
smaller horizon and needs no positive `P(t₀)`. Proof: the shifted pair
`I + γ (t - t₀ + τ)²`, `P + 2γ (t - t₀ + τ)` satisfies the inequality without forcing
(`concavity_inequality_shift`), and `right_endpoint_le_riccati_horizon` applies to it. -/
theorem right_endpoint_le_forced_horizon {I P : ℝ → ℝ} {a b γ τ t₀ T : ℝ} (ha : 0 < a)
    (hγ : 0 ≤ γ) (hγb : (2 + 4 * a) * γ ≤ b)
    (hI : ∀ t ∈ Ico t₀ T, HasDerivAt I (P t) t)
    (hP : ∀ t ∈ Ico t₀ T, DifferentiableAt ℝ P t)
    (hI₀ : 0 < I t₀) (hτ : 0 < P t₀ + 2 * γ * τ)
    (hpos : ∀ t ∈ Ico t₀ T, 0 < I t)
    (hconcavity : ∀ t ∈ Ioo t₀ T, (1 + a) * P t ^ 2 ≤ I t * (deriv P t - b)) :
    T ≤ t₀ + (I t₀ + γ * τ ^ 2) / (a * (P t₀ + 2 * γ * τ)) := by
  have hshift (t : ℝ) : HasDerivAt (fun r ↦ 2 * γ * (r - t₀ + τ)) (2 * γ) t := by
    simpa using (((hasDerivAt_id t).sub_const t₀).add_const τ).const_mul (2 * γ)
  have hJ (t : ℝ) (ht : t ∈ Ico t₀ T) :
      HasDerivAt (fun r ↦ I r + γ * (r - t₀ + τ) ^ 2) (P t + 2 * γ * (t - t₀ + τ)) t := by
    have h2 : HasDerivAt (fun r ↦ γ * (r - t₀ + τ) ^ 2) (γ * (2 * (t - t₀ + τ))) t := by
      simpa using ((((hasDerivAt_id t).sub_const t₀).add_const τ).pow 2).const_mul γ
    convert (hI t ht).add h2 using 1
    ring
  have hderiv (t : ℝ) (ht : t ∈ Ico t₀ T) :
      deriv (fun r ↦ P r + 2 * γ * (r - t₀ + τ)) t = deriv P t + 2 * γ :=
    ((hP t ht).hasDerivAt.add (hshift t)).deriv
  have h := right_endpoint_le_riccati_horizon (b := 0) ha le_rfl hJ
    (fun t ht ↦ (hP t ht).add (hshift t).differentiableAt)
    (by simpa using add_pos_of_pos_of_nonneg hI₀ (by positivity : 0 ≤ γ * τ ^ 2))
    (by simpa using hτ)
    (fun t ht ↦ add_pos_of_pos_of_nonneg (hpos t ht) (by positivity))
    (fun t ht ↦ by
      rw [hderiv t (Ioo_subset_Ico_self ht), sub_zero]
      exact concavity_inequality_shift (hpos t (Ioo_subset_Ico_self ht)) (by linarith) hγ hγb
        (hconcavity t ht))
  simp only [sub_self, zero_add] at h
  rwa [mul_div_assoc', inv_div] at h

/-- **Levine's horizon.** Let `I` have the derivative `P` and be positive on `[t₀, T)`, with `P`
differentiable there, and let `(1 + a) P² ≤ I (P' - b)` on `(t₀, T)` with `a > 0` and a positive
forcing `b > 0`. Then `T ≤ t₀ + 2 I(t₀) / (a (√(P(t₀)² + 2 b I(t₀) / (1 + 2a)) + P(t₀)))`,
whatever the sign of `P(t₀)`. For `P(t₀) > 0` this is smaller than the horizon
`t₀ + I(t₀) / (a P(t₀))` of `right_endpoint_le_riccati_horizon`. Proof:
`right_endpoint_le_forced_horizon` with `γ = b / (2 + 4a)` and the root
`τ = (S - P(t₀)) / (2γ)` of `γ τ² + P(t₀) τ = I(t₀)`, where `S` is the square root; then
`P(t₀) + 2γτ = S` and the horizon is `t₀ + τ / a`. -/
theorem right_endpoint_le_sqrt_horizon {I P : ℝ → ℝ} {a b t₀ T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hI : ∀ t ∈ Ico t₀ T, HasDerivAt I (P t) t)
    (hP : ∀ t ∈ Ico t₀ T, DifferentiableAt ℝ P t)
    (hI₀ : 0 < I t₀) (hpos : ∀ t ∈ Ico t₀ T, 0 < I t)
    (hconcavity : ∀ t ∈ Ioo t₀ T, (1 + a) * P t ^ 2 ≤ I t * (deriv P t - b)) :
    T ≤ t₀ + 2 * I t₀ / (a * (√(P t₀ ^ 2 + 2 * b * I t₀ / (1 + 2 * a)) + P t₀)) := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = b / (2 + 4 * a) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = √(P t₀ ^ 2 + 2 * b * I t₀ / (1 + 2 * a)) := ⟨_, rfl⟩
  rw [← hS]
  have hγ0 : 0 < γ := hγ ▸ by positivity
  have hγb : (2 + 4 * a) * γ = b := by
    rw [hγ]
    field_simp
  have hSsq : S ^ 2 = P t₀ ^ 2 + 4 * γ * I t₀ := by
    rw [hS, Real.sq_sqrt (by positivity), ← hγb]
    field_simp
    ring
  have hlt : |P t₀| < S := by
    rw [← Real.sqrt_sq_eq_abs, hS]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
  have hS0 : 0 < S := (abs_nonneg _).trans_lt hlt
  have hSP : 0 < S + P t₀ := by linarith [neg_abs_le (P t₀)]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (S - P t₀) / (2 * γ) := ⟨_, rfl⟩
  have h2 : P t₀ + 2 * γ * τ = S := by
    rw [hτ]
    field_simp
    ring
  have h := right_endpoint_le_forced_horizon (τ := τ) ha hγ0.le hγb.le hI hP hI₀
    (h2 ▸ hS0) hpos hconcavity
  rw [h2] at h
  refine h.trans_eq (congrArg (t₀ + ·) ?_)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (a * (2 * I t₀ + P t₀ * τ + S * τ) / 2) * h2 + (a * τ / 2) * hSsq

end PDE.Solution.Singularity.FiniteTime.Concavity

namespace WaveEquation.NegativeEnergy

open WaveEquation.SmallData.Classical PDE.Solution.Singularity.FiniteTime.Concavity

variable {n : ℕ} [Fact (0 < n)] {g h : ℝ^n → ℝ} {V : ℝ → ℝ} {Λ : ℝ}

/-- **Levine's lifespan bound, with the energy.** Let `V` be `C²` with `V 0 = 0` and
`z V'(z) ≤ Λ V(z)` for some `Λ > 2`, and let `g`, `h` be compactly supported data on `ℝ^n` whose
energy `∫ ½ (h² + |∇g|²) + V(g)` is at most `e < 0`. A classical solution before `T` of
`u_tt - Δu + V'(u) = 0` from them has
`T ≤ 4 ∫ g² / ((Λ - 2) (√((∫ g h)² - 2 e ∫ g²) + ∫ g h))`. There is no condition on `∫ g h`;
for `∫ g h > 0` the bound is smaller than `2 ∫ g² / ((Λ - 2) ∫ g h)` of
`lifespan_le_of_compact_negative_energy`. With `α = (Λ - 2)/4` and `e` the energy, it is the
bound `α⁻¹ ∫ g² / (√(-2 e ∫ g² + (∫ g h)²) + ∫ g h)` of part (A) of Levine's Theorem I, with
`β₀ = -2e`. Proof: on
`[0, S)`, `S < T`, a compact representative of the solution satisfies the concavity inequality
with the forcing `-Λ E ≥ -Λ e > 0`, and `right_endpoint_le_sqrt_horizon` bounds `S`. -/
theorem lifespan_le_sqrt_of_compact_negative_energy {u : ℝ^(n + 1) → ℝ} {T e : ℝ}
    (hV : ContDiff ℝ 2 V) (hVzero : V 0 = 0) (hΛ : 2 < Λ) (hgrowth : ∀ z, z * deriv V z ≤ Λ * V z)
    (hgc : HasCompactSupport g) (hhc : HasCompactSupport h)
    (henergy :
      (∫ x : ℝ^n, (1 / 2 : ℝ) * ((h x) ^ 2 + ∑ i : Fin n, ((∂[i] g) x) ^ 2) + V (g x)) ≤ e)
    (he : e < 0) (hu : IsSolutionBefore (deriv V) g h T u) :
    T ≤ 4 * (∫ x : ℝ^n, g x ^ 2) / ((Λ - 2) * (√((∫ x : ℝ^n, g x * h x) ^ 2 -
      2 * e * ∫ x : ℝ^n, g x ^ 2) + ∫ x : ℝ^n, g x * h x)) := by
  set c := ∫ x : ℝ^n, g x ^ 2 with hc
  set m := ∫ x : ℝ^n, g x * h x with hm
  have hc0 : 0 ≤ c := integral_nonneg fun x ↦ sq_nonneg _
  refine le_of_forall_lt_imp_le_of_dense fun S hST ↦ ?_
  rcases le_or_gt S 0 with hS | hS
  · refine hS.trans (div_nonneg (by positivity) (mul_nonneg (by linarith) ?_))
    have habs : |m| ≤ √(m ^ 2 - 2 * e * c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith [neg_abs_le m]
  obtain ⟨R, hR, hgR, hhR⟩ := hgc.exists_common_radius hhc
  have hV₁ : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  have hV' : ContDiff ℝ 1 (deriv V) := hV.deriv'
  obtain ⟨U, hU, hUsupp, hgerm, hU0, hUt⟩ := hu.exists_compact_representative hV'.locallyLipschitz
    (deriv_potential_zero_of_growth hV hVzero hΛ hgrowth) hgR hhR hR hS hST
  have hUs (r : ℝ) (_ : -1 < r) (x : ℝ^n) (hx : R + S + 2 + r < ‖x‖) :
      U (timeSpaceCons r x) = 0 := hUsupp r x (by linarith)
  have hUx (i : Fin n) (x : ℝ^n) : (∂[i.succ] U) (timeSpaceCons 0 x) = (∂[i] g) x := by
    rw [← PDE.partialDeriv_timeSpaceCons_spatial i U 0 x (hU.differentiable (by norm_num) _)]
    exact congrArg (fun f ↦ (∂[i] f) x) (funext hU0)
  have hmass : waveSpatialQuadraticMass U 0 = 1 / 2 * c := by
    simp only [hc, waveSpatialQuadraticMass, hU0, integral_const_mul]
  have hmom : waveSpatialQuadraticMomentum U 0 = m := by
    simp only [hm, waveSpatialQuadraticMomentum, waveSpatialQuadraticMomentumDensity, hU0, hUt]
  have henergy0 : semilinearWaveSpatialEnergy V U 0 =
      ∫ x : ℝ^n, (1 / 2 : ℝ) * ((h x) ^ 2 + ∑ i : Fin n, ((∂[i] g) x) ^ 2) + V (g x) := by
    simp only [semilinearWaveSpatialEnergy, semilinearWaveSpatialEnergyDensity,
      semilinearWaveEnergyDensity, classicalWaveEnergyDensity, EuclideanSpace.real_norm_sq_eq,
      classicalWaveSpatialGradient_apply, hU0, hUt, hUx]
  -- The equation for `U` on `[0, S)`, at time zero by continuity.
  have hUwave (t : ℝ) (ht : t ∈ Ico 0 S) (x : ℝ^n) :
      semilinearWaveOperator V U (timeSpaceCons t x) = 0 :=
    waveOperator_add_eq_zero_of_mem_Icc hV'.continuous hU hS (fun r hr ↦ by
      rw [waveOperator_congr_nhds (hgerm r hr x), (hgerm r hr x).eq_of_nhds,
        hu.equation _ (by simpa using And.intro hr.1.le (hr.2.trans hST)), neg_add_cancel])
      ⟨ht.1, ht.2.le⟩
  -- Domination and conservation of the energy.
  have hsub : Ico 0 S ⊆ Ioi (-1 : ℝ) := fun t ht ↦ lt_of_lt_of_le (by norm_num) ht.1
  have hconserved (t : ℝ) (ht : t ∈ Ico 0 S) :
      semilinearWaveSpatialEnergy V U t = semilinearWaveSpatialEnergy V U 0 := by
    have hsubset : uIcc 0 t ⊆ Ico 0 S := by
      rw [uIcc_of_le ht.1]
      exact fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
    let E := (dominatedEnergyDataOfConeSupport hV₁ hVzero hU hUs).mono (hsubset.trans hsub)
    exact (semilinearWaveSpatialEnergy_eq_of_wave_on_uIcc hV₁
      (fun _ _ ↦ Eventually.of_forall fun _ _ ↦ hU.contDiffAt) (fun r hr ↦ hUwave r (hsubset hr))
      E.energy_integrable E.mem_nhds E.dominated E.bound_integrable E.flux_compact_support).symm
  -- The analytic inputs of the concavity method on `[0, S)`.
  have hU2 (t : ℝ) (_ : t ∈ Ico 0 S) : ∀ᶠ r in 𝓝 t, ∀ x : ℝ^n,
      ContDiffAt ℝ 2 U (timeSpaceCons (n := n) r x) := Eventually.of_forall fun _ _ ↦ hU.contDiffAt
  let D := (dominatedVirialDataOfConeSupport hU hUs).mono hsub
  have hE0 : semilinearWaveSpatialEnergy V U 0 ≤ e := henergy0 ▸ henergy
  have hmassPos := waveSpatialQuadraticMass_pos_on_of_negative_conserved_energy hVzero
    (fun t ht x ↦ ((hU2 t ht).self_of_nhds x).of_le (by norm_num)) D.compact_support hconserved
    (hE0.trans_lt he)
  have hconc := waveSpatialQuadraticMomentum_concavity_inequality_on_of_conserved_energy hVzero
    hV₁ hU2 hΛ.le hgrowth hUwave D.compact_support D.momentum_mem_nhds D.momentum_dominated
    D.momentum_bound_integrable hconserved
  have hfinal := right_endpoint_le_sqrt_horizon (a := (Λ - 2) / 4) (b := -Λ * e) (by linarith)
    (by nlinarith)
    (hasDerivAt_waveSpatialQuadraticMass_on
      (fun t ht ↦ (hU2 t ht).mono fun r hr x ↦ (hr x).of_le (by norm_num)) D.compact_support
      D.mass_mem_nhds D.mass_dominated D.mass_bound_integrable)
    (differentiableAt_waveSpatialQuadraticMomentum_on hU2 D.compact_support D.momentum_mem_nhds
      D.momentum_dominated D.momentum_bound_integrable)
    (hmassPos 0 ⟨le_rfl, hS⟩) hmassPos
    (fun t ht ↦ (hconc t (Ioo_subset_Ico_self ht)).trans (mul_le_mul_of_nonneg_left
      (by nlinarith) (hmassPos t (Ioo_subset_Ico_self ht)).le))
  rw [hmass, hmom, zero_add] at hfinal
  refine hfinal.trans (le_of_eq ?_)
  rw [show m ^ 2 + 2 * (-Λ * e) * (1 / 2 * c) / (1 + 2 * ((Λ - 2) / 4)) = m ^ 2 - 2 * e * c by
    field_simp
    ring]
  field_simp

end WaveEquation.NegativeEnergy
