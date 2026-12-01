/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.ForwardMild

/-!
# A dichotomy of the profile evolution with a named projection, and its Green operator

## Motivation

PDEAtlas lifts a splitting of the time-one map on `L²` to an exponential dichotomy between `H²`
and `H³` (`nonempty_profileDichotomy_of_splitting`), but the conclusion is `Nonempty`: it does
not say which projection and which weight the dichotomy has. Which dichotomy does a given
splitting `(P₀, W₀)` with a given weight `η` produce? Hou, Wang and Yang (arXiv:2509.25116v3,
pp. 17-19) need this: their unstable part is the sum of the Riesz projections of all
eigenvalues with positive real part, and their weight is
`δ = ½ min{(p-3)/(2p), min_j Re λ_j}`.

## The idea

The construction of PDEAtlas is explicit. With the lowering `ι : H³ → L²` and a lift `G` of
`S(1)` from `L²` to `H³`, the projection on `H³` is `P = G W₀ ι`, so `ι P = P₀ ι`, and `ι` maps
the range of `P` onto the range of `P₀`. The weight of the dichotomy is the given `η`. So the
same proof gives a dichotomy `d` with `d.η = η`, `ι ∘ d.P = P₀ ∘ ι` and `ι d.e = u`. The weight
may be equal to `1/16`: PDEAtlas asks `η < 1/16` and uses `η ≤ 1/16`.

The mixed Green operator and its bound depend on the dichotomy only, so they are stated for
every dichotomy.

## Main results

* `exists_profileDichotomy_of_kernels` (**all** coefficients, all splittings on `H³`): the
  dichotomy has the given weight, projection, eigenvector and eigenvalue.
* `exists_profileDichotomy_of_splitting` (**all** coefficients, all splittings on `L²`): the
  dichotomy has the given weight and eigenvalue, its projection lowers to `P₀`, its eigenvector
  lowers to `u`, and a bounded operator lifts the range of `P₀` to the range of its
  projection.
* `vectorLowerOrderCLM_profileGain` (**all** coefficients, all `r > 0`): the gain from `H²` to
  `H³` lowers to the evolution on `L²`.
* `ProfileDichotomy.semigroup_Ku_of_lt` (**all** dichotomies, all `r < t`): the evolution maps
  the unstable kernel `Ku(r)` to `P S(t - r) Π`.
* `ProfileDichotomy.green`, `greenConstant`, `norm_green_le` (**all** dichotomies): the mixed
  Green operator of (2.30) and its bound.
* `ProfileDichotomy.projection_terminal_of_fixedPoint` (**all**): a fixed point of
  `u = b + G(f + L u + B(u, u))` has `P u(0) = P b(0)`.
* `ProfileDichotomy.ancientLift_fixedPoint`, `projection_ancientLift_fixedPoint`,
  `stable_ancientLift_fixedPoint` (**all** dichotomies, all `τ ≤ 0`): a fixed point `u = b + G g`
  in decoded form, and its unstable and stable components: the two lines of (2.30).
* `ProfileDichotomy.leraySobolev_ancientLift_fixedPoint` (**all** dichotomies, all `τ ≤ 0`): a
  fixed point `u = b + G g` with a divergence-free free path is divergence free.
* `ProfileDichotomy.forwardMild_of_fixedPoint`, `forwardFreeMild_of_fixedPoint` (**all**
  dichotomies, all free paths that the evolution continues, all forcing paths, all
  `σ ≤ τ ≤ 0`): a fixed point `u = b + G g` solves the forward equation
  `U(τ) = S(τ - σ) U(σ) + ∫_σ^τ S(τ - r) Π g(r) dr`, and the same with the free evolution.
* `UnstableProfile.Dichotomy`, `cutoffPathForcing`, `ancientLift_cutoffPathForcing`: the
  dichotomies of an unstable profile, and the forcing of the localized problem with any weight,
  with its decoded form `F + L_far U - (U·∇)U`.

## Relations

`exists_profileDichotomy_of_kernels` and `exists_profileDichotomy_of_splitting` have the proofs
of PDEAtlas's `nonempty_profileDichotomy_of_kernels` and `nonempty_profileDichotomy_of_splitting`
and imply them (`η < 1/16` gives `η ≤ 1/16`, and `∃ d, …` gives `Nonempty`). PDEAtlas's
`UnstableProfile.ancientGreen`, `ancientGreenConstant`, `norm_ancientGreen_le` are `green`,
`greenConstant`, `norm_green_le` at `UnstableProfile.dichotomy`, by `rfl`
(`ancientGreen_eq_green`, `ancientGreenConstant_eq_greenConstant`), and `ancientForcing` is
`cutoffPathForcing` at its weight (`ancientForcing_eq`). PDEAtlas's `ancientLift_ancientForcing`
is `ancientLift_cutoffPathForcing` at that weight. PDEAtlas's `forwardMild_of_fixedPoint` and
`forwardFreeMild_of_fixedPoint` (its chosen dichotomy, a datum on the eigenvector, its cutoff)
are cases of the two theorems of the same names here.

## What stays open

Nothing in this file. When it moves to PDEAtlas, the two `nonempty_…` theorems become
corollaries, and `UnstableProfile.ancientGreen` becomes `d.green` at the chosen dichotomy.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace IncompressibleFlow
open NavierStokes NavierStokes.Selfsimilar HeatEquation.WholeSpace PDE.Analysis.Evolution
open PDE.Common
open scoped ENNReal NNReal Sobolev BoundedContinuousFunction

namespace NavierStokes.Selfsimilar

section Lift

variable {b : Fin 3 → DerivLp 3 ∞ Set.univ} {c : Fin 3 → Fin 3 → DerivLp 3 ∞ Set.univ}
  (hk0 : ProfileCoefficientBounds 0 b c) (hk2 : ProfileCoefficientBounds 2 b c)
  (hk3 : ProfileCoefficientBounds 3 b c)

/-- The profile evolution on vector `L²`. -/
local notation "𝐒₀" => profileSemigroup 0 b c hk0

/-- The profile evolution on vector `H³`. -/
local notation "𝐒₃" => profileSemigroup 3 b c hk3

/-- The lowering from vector `H³` to vector `L²`. -/
local notation "𝛊₃" => (vectorLowerOrderCLM (m := 3) (Ω := Set.univ) (Nat.zero_le 3) :
  VectorH 3 3 →L[ℝ] VectorH 3 0)

/-- The lowering from vector `H²` to vector `L²`. -/
local notation "𝛊₂" => (vectorLowerOrderCLM (m := 3) (Ω := Set.univ) (Nat.zero_le 2) :
  VectorH 3 2 →L[ℝ] VectorH 3 0)

/-- **The gain from `H²` to `H³`, read in `L²`.** At a positive time `r` the `L²` field of
`S(r) y`, for `y ∈ H²`, is the evolution on `L²` of the `L²` field of `y`. -/
theorem vectorLowerOrderCLM_profileGain {r : ℝ} (hr : 0 < r) (y : VectorH 3 2) :
    𝛊₃ (profileGain 2 b c hk2 r y) = 𝐒₀ r.toNNReal (𝛊₂ y) := by
  have h := congrArg (fun A ↦ A y)
    (vectorLower_comp_profileGain hk2 (t := r.toNNReal) (Real.toNNReal_pos.mpr hr))
  simp only [ContinuousLinearMap.comp_apply, Real.coe_toNNReal _ hr.le] at h
  rw [← vectorLowerOrderCLM_trans_apply (Nat.zero_le 2) (Nat.le_succ 2), ← vectorLower, h]
  exact vectorLowerOrderCLM_profileSemigroup 0 2 hk2 hk0 _ y

/-- **The dichotomy of a splitting on `H³`, with its data named.** A finite-rank projection `P`
commuting with the evolution on `H³`, an inverse `W` of `S(1)` on its range with discrete
bounds of rates `ω' < η < κ`, an operator `Q` from `H²` into the range of `P` with
`S(r) Q = P S(r) Π` at positive times, and an eigenvector `e` fixed by `P` with eigenvalue
`μ > η` give an exponential dichotomy `d` of the profile evolution from `H²` to `H³` with
weight `d.η = η`, projection `d.P = P`, eigenvector `d.e = e` and eigenvalue `d.μ = μ`. The
weight may be `1/16`. -/
theorem exists_profileDichotomy_of_kernels {η ω' κ μ M₃ M₃' : ℝ}
    {P W : VectorH 3 3 →L[ℝ] VectorH 3 3} {Q : VectorH 3 2 →L[ℝ] VectorH 3 3} {e : VectorH 3 3}
    (hη16 : η ≤ 1 / 16) (hημ : η < μ) (hω'0 : 0 ≤ ω') (hω'η : ω' < η)
    (hηκ : η < κ) (hP : IsIdempotentElem P) (hTW : 𝐒₃ 1 * W = P) (hPW : P * W = W)
    (hcP : ∀ t, Commute (𝐒₃ t) P) (hcW : ∀ t, Commute (𝐒₃ t) W)
    (hfin : FiniteDimensional ℝ (LinearMap.range P.toLinearMap))
    (hst₃ : ∀ n : ℕ, ‖𝐒₃ 1 ^ n * (1 - P)‖ ≤ M₃ * Real.exp (ω' * n))
    (hun₃ : ∀ n : ℕ, ‖W ^ n * P‖ ≤ M₃' * Real.exp (-(κ * n)))
    (hLP : ∀ x, leraySobolev 3 3 (P x) = P x) (hPQ : ∀ x, P (Q x) = Q x)
    (hQ : ∀ r, 0 < r → ∀ x,
      𝐒₃ r.toNNReal (Q x) = P (profileGain 2 b c hk2 r (leraySobolev 3 2 x)))
    (he0 : e ≠ 0) (hPe : P e = e) (hSe : ∀ t : ℝ≥0, 𝐒₃ t e = Real.exp (μ * t) • e) :
    ∃ d : ProfileDichotomy b c hk2 hk3, d.η = η ∧ d.P = P ∧ d.e = e ∧ d.μ = μ := by
  have hη : 0 < η := by linarith
  have hM₃'0 : 0 ≤ M₃' := by
    have h := (ContinuousLinearMap.opNorm_nonneg _).trans (hun₃ 0)
    rw [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact h
  -- the bound of the semigroup on `[0, 1]`
  obtain ⟨B, hB0, hB1⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ≥0, s ≤ 1 → ‖𝐒₃ s‖ ≤ B := by
    obtain ⟨B₀, ωB, hB₀, hB⟩ := profileSemigroup_exists_norm_le hk3
    refine ⟨B₀ * Real.exp |ωB|, by positivity, fun s hs ↦ (hB s).trans ?_⟩
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB₀
    calc ωB * s ≤ |ωB| * s := mul_le_mul_of_nonneg_right (le_abs_self _) s.2
      _ ≤ |ωB| * 1 := mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (abs_nonneg _)
      _ = |ωB| := mul_one _
  have hstc := StronglyContinuousSemigroup.norm_mul_le_of_norm_pow_mul_le _ hω'0 hB1 hst₃
  -- the gain from `H²` to `H³`
  have hTg : ∀ (t : ℝ≥0) (s : ℝ), 0 < s → ∀ y,
      𝐒₃ t (profileGain 2 b c hk2 s y) = profileGain 2 b c hk2 (t + s) y :=
    fun t s hs y ↦ profileSemigroup_profileGain hk3 hk2 t hs y
  obtain ⟨Ms, hMs, hKs⟩ := exists_norm_stableKernel_le (L := leraySobolev 3 2) hcP hTg hstc
    (fun r hr ↦ norm_profileGain_le hk2 hr) hω'0 hω'η
  have hKu : ∀ r, 0 < r → ∀ x, unstableKernel 𝐒₃ W P Q (-r) x =
      P (profileGain 2 b c hk2 r (leraySobolev 3 2 x)) := fun r hr x ↦ by
    rw [unstableKernel_neg hr.le, hPQ, hQ r hr]
  exact ⟨{
    η := η, ω := η, κ := κ, Ms := Ms, Mu := B * M₃' * ‖Q‖,
    Ks := stableKernel P (profileGain 2 b c hk2) (leraySobolev 3 2),
    Ku := unstableKernel 𝐒₃ W P Q, P := P, e := e, μ := μ,
    b := fun s ↦ exponentialPath hημ.le (s • e),
    η_pos := hη, η_le := hη16, ω_lt := by linarith, η_le_κ := hηκ.le, Ms_nonneg := hMs,
    Mu_nonneg := by positivity,
    continuousOn_Ks := continuousOn_stableKernel (continuousOn_profileGain_apply_prod hk2),
    continuous_Ku := continuous_unstableKernel hP hTW hPW,
    norm_Ks_le := hKs,
    norm_Ku_le := fun r hr ↦ norm_unstableKernel_le (hη.trans hηκ).le hB1 hun₃ hr,
    P_Ks := fun r _ x ↦ map_stableKernel hP r x,
    e_ne_zero := he0, P_e := hPe, isIdempotentElem_P := hP, finiteDimensional_range_P := hfin,
    leraySobolev_P := hLP,
    P_semigroup := fun t x ↦ (congrArg (fun A ↦ A x) (hcP t).eq).symm,
    Ks_apply := fun r x ↦ stableKernel_apply _ _ _ r x,
    semigroup_Ks := fun t r hr x ↦ semigroup_stableKernel hcP hTg t hr x,
    Ku_neg := hKu,
    semigroup_Ku := semigroup_unstableKernel hP hTW hPW hcW hcP,
    P_Ku := map_unstableKernel hP hPW hcP,
    η_lt_μ := hημ, semigroup_e := hSe,
    ancientLift_b := fun s τ hτ ↦ ancientLift_exponentialPath hημ.le (s • e) hτ,
    b_zero := fun s ↦ exponentialPath_zero hημ.le (s • e),
    norm_b_le := fun s ↦ (norm_exponentialPath_le hημ.le (s • e)).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs]) }, rfl, rfl, rfl, rfl⟩

/-- **The dichotomy of a splitting on `L²`, with its data named.** Let `(P₀, W₀)` be an unstable
splitting of the profile evolution on `L²`: `P₀` a finite-rank projection with divergence-free
range that commutes with the evolution, `W₀` an inverse of `S(1)` on its range, with the
discrete bounds `‖S(1)ⁿ (1 - P₀)‖ ≤ M e^{ω' n}` and `‖W₀ⁿ P₀‖ ≤ M' e^{-κ n}`, and let `u` be an
eigenvector fixed by `P₀` with eigenvalue `μ`. For every weight `η` with `ω' < η < κ`, `η < μ`
and `η ≤ 1/16` there is an exponential dichotomy `d` of the evolution from `H²` to `H³` with
weight `η` and eigenvalue `μ` such that

* the eigenvector of `d` is an `H³` field with `L²` field `u`,
* the projection of `d` lowers to `P₀`: `ι (d.P x) = P₀ (ι x)` for every `x ∈ H³`,
* a bounded operator `J` from `L²` to `H³` lifts the range of `P₀`: for `P₀ y = y`, the field
  `J y ∈ H³` is fixed by `d.P` and has the `L²` field `y`.

So the unstable subspace of `d` is the range of `P₀`, read in `H³`. -/
theorem exists_profileDichotomy_of_splitting {μ η ω' κ M M' : ℝ} {u : VectorH 3 0}
    {P₀ W₀ : VectorH 3 0 →L[ℝ] VectorH 3 0}
    (hη16 : η ≤ 1 / 16) (hημ : η < μ) (hu0 : u ≠ 0)
    (hSu : ∀ t : ℝ≥0, 𝐒₀ t u = Real.exp (μ * t) • u) (hPu : P₀ u = u)
    (hP₀ : IsIdempotentElem P₀) (hfin₀ : FiniteDimensional ℝ (LinearMap.range P₀.toLinearMap))
    (hcP₀ : ∀ t, Commute (𝐒₀ t) P₀) (hcW₀ : ∀ t, Commute (𝐒₀ t) W₀)
    (hTW₀ : 𝐒₀ 1 * W₀ = P₀) (hPW₀ : P₀ * W₀ = W₀) (hL₀ : ∀ y, leraySobolev 3 0 (P₀ y) = P₀ y)
    (hM : 0 ≤ M) (hω'0 : 0 ≤ ω') (hω'η : ω' < η)
    (hst : ∀ n : ℕ, ‖𝐒₀ 1 ^ n * (1 - P₀)‖ ≤ M * Real.exp (ω' * n))
    (hηκ : η < κ) (hun : ∀ n : ℕ, ‖W₀ ^ n * P₀‖ ≤ M' * Real.exp (-(κ * n))) :
    ∃ d : ProfileDichotomy b c hk2 hk3, d.η = η ∧ d.μ = μ ∧ 𝛊₃ d.e = u ∧
      (∀ x, 𝛊₃ (d.P x) = P₀ (𝛊₃ x)) ∧
      ∃ J : VectorH 3 0 →L[ℝ] VectorH 3 3, ∀ y, P₀ y = y → d.P (J y) = J y ∧ 𝛊₃ (J y) = y := by
  have hι : Function.Injective 𝛊₃ := vectorLowerOrderCLM_injective _ isOpen_univ
  have hιS : ∀ t x, 𝛊₃ (𝐒₃ t x) = 𝐒₀ t (𝛊₃ x) := vectorLowerOrderCLM_profileSemigroup 0 3 hk3 hk0
  obtain ⟨G, hιG⟩ : ∃ G : VectorH 3 0 →L[ℝ] VectorH 3 3, ∀ y, 𝛊₃ (G y) = 𝐒₀ 1 y := by
    obtain ⟨Cg, ωg, -, hsm⟩ := profileSemigroup_exists_smoothing 0 3 hk3 hk0
    obtain ⟨G, hG, -⟩ := hsm 1 one_pos
    exact ⟨G, fun y ↦ congrArg (fun A ↦ A y) hG⟩
  have hιgain : ∀ r, 0 < r → ∀ y, 𝛊₃ (profileGain 2 b c hk2 r y) = 𝐒₀ r.toNNReal (𝛊₂ y) :=
    fun r hr y ↦ vectorLowerOrderCLM_profileGain hk0 hk2 hr y
  obtain ⟨hP, hTW, hPW, hcP, hcW, hfin, ⟨M₃, -, hst₃⟩, M₃', hun₃⟩ :=
    StronglyContinuousSemigroup.lift_splitting (T := 𝐒₃) hι hιS hιG hP₀ hfin₀ hcP₀ hcW₀
      hTW₀ hPW₀ hM hω'0 hst hun
  have hιP : ∀ y, 𝛊₃ (G (W₀ y)) = P₀ y :=
    StronglyContinuousSemigroup.lower_liftProjection_apply hιG hTW₀
  have hιe : 𝛊₃ (Real.exp (-μ) • G u) = u := by
    rw [map_smul, hιG, hSu 1, NNReal.coe_one, mul_one, smul_smul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_smul]
  -- the five facts about the lifted splitting, each checked after lowering to `L²`
  have hLP : ∀ x, leraySobolev 3 3 ((G.comp (W₀.comp 𝛊₃)) x) = (G.comp (W₀.comp 𝛊₃)) x :=
    fun x ↦ hι <| by
      change 𝛊₃ (leraySobolev 3 3 (G (W₀ (𝛊₃ x)))) = 𝛊₃ (G (W₀ (𝛊₃ x)))
      rw [vectorLowerOrderCLM_leraySobolev, hιP, hL₀]
  have hPQ : ∀ x, (G.comp (W₀.comp 𝛊₃)) ((G.comp (W₀.comp (𝛊₂.comp (leraySobolev 3 2)))) x) =
      (G.comp (W₀.comp (𝛊₂.comp (leraySobolev 3 2)))) x := fun x ↦ hι <| by
    change 𝛊₃ (G (W₀ (𝛊₃ (G (W₀ (𝛊₂ (leraySobolev 3 2 x))))))) =
      𝛊₃ (G (W₀ (𝛊₂ (leraySobolev 3 2 x))))
    simp only [hιP]
    exact congrArg (fun A ↦ A (𝛊₂ (leraySobolev 3 2 x))) hP₀.eq
  have hQ : ∀ r, 0 < r → ∀ x,
      𝐒₃ r.toNNReal ((G.comp (W₀.comp (𝛊₂.comp (leraySobolev 3 2)))) x) =
        (G.comp (W₀.comp 𝛊₃)) (profileGain 2 b c hk2 r (leraySobolev 3 2 x)) :=
    fun r hr x ↦ hι <| by
      change 𝛊₃ (𝐒₃ r.toNNReal (G (W₀ (𝛊₂ (leraySobolev 3 2 x))))) =
        𝛊₃ (G (W₀ (𝛊₃ (profileGain 2 b c hk2 r (leraySobolev 3 2 x)))))
      rw [hιS, hιP, hιP, hιgain r hr]
      exact congrArg (fun A ↦ A (𝛊₂ (leraySobolev 3 2 x))) (hcP₀ _).eq
  have hPe : (G.comp (W₀.comp 𝛊₃)) (Real.exp (-μ) • G u) = Real.exp (-μ) • G u := hι <| by
    change 𝛊₃ (G (W₀ (𝛊₃ (Real.exp (-μ) • G u)))) = _
    rw [hιP, hιe, hPu]
  have hSe : ∀ t : ℝ≥0, 𝐒₃ t (Real.exp (-μ) • G u) =
      Real.exp (μ * t) • (Real.exp (-μ) • G u) := fun t ↦ hι <| by
    rw [hιS, hιe, hSu, map_smul, hιe]
  obtain ⟨d, hdη, hdP, hde, hdμ⟩ := exists_profileDichotomy_of_kernels hk2 hk3 hη16 hημ hω'0
    hω'η hηκ hP hTW hPW hcP hcW hfin hst₃ hun₃ hLP hPQ hQ
    (fun h ↦ hu0 (by rw [← hιe, h, map_zero])) hPe hSe
  refine ⟨d, hdη, hdμ, by rw [hde, hιe], fun x ↦ by rw [hdP]; exact hιP _, G.comp W₀,
    fun y hy ↦ ⟨?_, (hιP y).trans hy⟩⟩
  rw [hdP]
  change G (W₀ (𝛊₃ (G (W₀ y)))) = G (W₀ y)
  rw [hιP, hy]

end Lift

namespace ProfileDichotomy

variable {b : Fin 3 → DerivLp 3 ∞ Set.univ} {c : Fin 3 → Fin 3 → DerivLp 3 ∞ Set.univ}
  {hk2 : ProfileCoefficientBounds 2 b c} {hk3 : ProfileCoefficientBounds 3 b c}
  (d : ProfileDichotomy b c hk2 hk3)

/-- **The unstable kernel under the evolution.** For `r < t` the evolution on `H³` maps
`Ku(r) x` to `P S(t - r) Π x`, with `S(t - r)` the gain from `H²` to `H³`. So `Ku(r)` is
`e^{-rA} P Π`: on the range of `P` the kernel inverts the evolution. -/
theorem semigroup_Ku_of_lt {r : ℝ} {t : ℝ≥0} (hrt : r < t) (x : VectorH 3 2) :
    profileSemigroup 3 b c hk3 t (d.Ku r x) =
      d.P (profileGain 2 b c hk2 (t - r) (leraySobolev 3 2 x)) := by
  rw [d.semigroup_Ku, ← d.Ku_neg (t - r) (sub_pos.mpr hrt), neg_sub]

/-- **The mixed Green operator of a dichotomy**, at terminal time `0`: the past integral of the
stable kernel minus the future integral of the unstable kernel, from paths in vector `H²` of
weight `2η` to paths in vector `H³` of weight `η`. These are the two integrals of (2.30) of
Hou, Wang and Yang. -/
def green : (Iic (0 : ℝ) →ᵇ VectorH 3 2) →L[ℝ] (Iic (0 : ℝ) →ᵇ VectorH 3 3) :=
  mixedDuhamelOperatorOfJoint (a := 0) (α := 1 / 2) (β := 2 * d.η) (by norm_num)
    d.ω_lt (by linarith [d.η_pos]) (by linarith [d.η_pos]) d.η_le_κ d.Ms_nonneg d.Mu_nonneg
    d.continuousOn_Ks d.continuous_Ku d.norm_Ks_le d.norm_Ku_le

/-- The bound `Ms Γ(1/2) (2η - ω)^{-1/2} + Mu / η` of the Green operator of a dichotomy. -/
def greenConstant : ℝ :=
  d.Ms * smoothingMass (1 / 2) (2 * d.η - d.ω) + d.Mu / d.η

/-- The bound of the Green operator is nonnegative. -/
theorem greenConstant_nonneg : 0 ≤ d.greenConstant :=
  add_nonneg (mul_nonneg d.Ms_nonneg (smoothingMass_nonneg (by norm_num) (sub_pos.mpr d.ω_lt)))
    (div_nonneg d.Mu_nonneg d.η_pos.le)

/-- **The Green operator of a dichotomy has norm at most `greenConstant`**: the bound behind
(2.32) of Hou, Wang and Yang, from the kernel bounds `Ms r^{-1/2} e^{ω r}` and `Mu e^{-κ r}`. -/
theorem norm_green_le : ‖d.green‖ ≤ d.greenConstant := by
  refine (norm_mixedDuhamelOperatorOfJoint_le _ _ _ _ _ _ _ _ _ _ _).trans_eq ?_
  rw [show 2 * d.η - d.η = d.η by ring, mul_zero, Real.exp_zero, mul_one, greenConstant]

/-- **The unstable coordinate at the terminal time.** A fixed point of
`u = b + G(f + L u + B(u, u))`, with the Green operator `G` of the dichotomy, has
`P u(0) = P b(0)`: the projection annihilates the stable kernel, and the unstable integral
vanishes at the terminal time. -/
theorem projection_terminal_of_fixedPoint
    {L : Iic (0 : ℝ) →ᵇ (VectorH 3 3 →L[ℝ] VectorH 3 2)}
    {B : VectorH 3 3 →L[ℝ] VectorH 3 3 →L[ℝ] VectorH 3 2} {f : Iic (0 : ℝ) →ᵇ VectorH 3 2}
    {b₀ u : Iic (0 : ℝ) →ᵇ VectorH 3 3} (hu : u = b₀ + d.green (fullPathForcing L B f u)) :
    d.P (u ⟨0, self_mem_Iic⟩) = d.P (b₀ ⟨0, self_mem_Iic⟩) :=
  mixed_fullFixedPoint_terminal_projection_ofJoint (by norm_num) d.ω_lt d.η_pos d.η_le_κ
    d.Ms_nonneg d.Mu_nonneg d.continuousOn_Ks d.continuous_Ku d.norm_Ks_le d.norm_Ku_le L B f
    d.P d.P_Ks hu

/-- **A fixed point in decoded form.** A path `u = b + G g`, with the Green operator `G` of the
dichotomy, is at every time `τ ≤ 0`

`U(τ) = b(τ) + ∫₀^∞ Ks(r) g(τ - r) dr - ∫_τ^0 Ku(s - τ) g(s) ds`,

the past integral of the stable kernel minus the future integral of the unstable kernel. Here
`U`, `b`, `g` are the decoded paths (the weights `e^{ητ}` and `e^{2ητ}` are put back). These
are the two integrals of (2.30) of Hou, Wang and Yang. -/
theorem ancientLift_fixedPoint {g : Iic (0 : ℝ) →ᵇ VectorH 3 2}
    {b₀ u : Iic (0 : ℝ) →ᵇ VectorH 3 3} (hu : u = b₀ + d.green g) {τ : ℝ} (hτ : τ ≤ 0) :
    ancientLift d.η u τ = ancientLift d.η b₀ τ +
      (ancientDuhamel d.Ks (ancientLift (2 * d.η) g) τ -
        backwardDuhamel d.Ku (ancientLift (2 * d.η) g) 0 τ) :=
  ancientLift_mixed_fixedPoint_of_joint (by norm_num) d.ω_lt (by linarith [d.η_pos])
    (by linarith [d.η_pos]) d.η_le_κ d.Ms_nonneg d.Mu_nonneg d.continuousOn_Ks d.continuous_Ku
    d.norm_Ks_le d.norm_Ku_le hu hτ

/-- **The unstable component of a fixed point**: `P U(τ) = P b(τ) - ∫_τ^0 Ku(s - τ) g(s) ds` for
`τ ≤ 0`. The projection annihilates the stable kernel and fixes the unstable kernel. This is
the second line of (2.30) of Hou, Wang and Yang, for all unstable modes together. -/
theorem projection_ancientLift_fixedPoint {g : Iic (0 : ℝ) →ᵇ VectorH 3 2}
    {b₀ u : Iic (0 : ℝ) →ᵇ VectorH 3 3} (hu : u = b₀ + d.green g) {τ : ℝ} (hτ : τ ≤ 0) :
    d.P (ancientLift d.η u τ) = d.P (ancientLift d.η b₀ τ) -
      backwardDuhamel d.Ku (ancientLift (2 * d.η) g) 0 τ := by
  have hs : d.P (ancientDuhamel d.Ks (ancientLift (2 * d.η) g) τ) = 0 :=
    map_ancientDuhamel_eq_zero d.P
      (integrableOn_ancientLift_of_joint (β := 2 * d.η) (by norm_num : (1 / 2 : ℝ) < 1) d.ω_lt
        d.Ms_nonneg d.continuousOn_Ks d.norm_Ks_le g τ) d.P_Ks
  have hb : d.P (backwardDuhamel d.Ku (ancientLift (2 * d.η) g) 0 τ) =
      backwardDuhamel d.Ku (ancientLift (2 * d.η) g) 0 τ := by
    rw [backwardDuhamel, ← d.P.intervalIntegral_comp_comm
      ((continuous_backwardIntegrand d.continuous_Ku
        (ancientLift (2 * d.η) g).continuous τ).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s _ ↦ d.P_Ku _ _
  rw [d.ancientLift_fixedPoint hu hτ, map_add, map_sub, hs, hb, zero_sub, sub_eq_add_neg]

/-- **The stable component of a fixed point**:
`(1 - P) U(τ) = (1 - P) b(τ) + ∫₀^∞ Ks(r) g(τ - r) dr` for `τ ≤ 0`. This is the first line of
(2.30) of Hou, Wang and Yang. -/
theorem stable_ancientLift_fixedPoint {g : Iic (0 : ℝ) →ᵇ VectorH 3 2}
    {b₀ u : Iic (0 : ℝ) →ᵇ VectorH 3 3} (hu : u = b₀ + d.green g) {τ : ℝ} (hτ : τ ≤ 0) :
    ancientLift d.η u τ - d.P (ancientLift d.η u τ) =
      ancientLift d.η b₀ τ - d.P (ancientLift d.η b₀ τ) +
        ancientDuhamel d.Ks (ancientLift (2 * d.η) g) τ := by
  rw [d.projection_ancientLift_fixedPoint hu hτ, d.ancientLift_fixedPoint hu hτ]
  abel

/-- **A fixed point is divergence free**, for every dichotomy: if the decoded free path is
fixed by the Leray projection at a time `τ ≤ 0`, so is the decoded path of `u = b + G g`. Both
kernels of the dichotomy map into the divergence-free fields. -/
theorem leraySobolev_ancientLift_fixedPoint {g : Iic (0 : ℝ) →ᵇ VectorH 3 2}
    {b₀ u : Iic (0 : ℝ) →ᵇ VectorH 3 3} (hu : u = b₀ + d.green g) {τ : ℝ} (hτ : τ ≤ 0)
    (hb : leraySobolev 3 3 (ancientLift d.η b₀ τ) = ancientLift d.η b₀ τ) :
    leraySobolev 3 3 (ancientLift d.η u τ) = ancientLift d.η u τ := by
  -- a bounded operator that fixes the integrand on a measurable set fixes the integral
  have key : ∀ {S : Set ℝ}, MeasurableSet S → ∀ {f : ℝ → VectorH 3 3},
      (∀ r ∈ S, leraySobolev 3 3 (f r) = f r) →
      leraySobolev 3 3 (∫ r in S, f r) = ∫ r in S, f r := fun {S} hS {f} hf ↦ by
    by_cases hint : IntegrableOn f S
    · rw [← (leraySobolev 3 3).integral_comp_comm hint]
      exact setIntegral_congr_fun hS hf
    · rw [integral_undef hint, map_zero]
  rw [d.ancientLift_fixedPoint hu hτ, map_add, map_sub, hb]
  congr 2
  · exact key measurableSet_Ioi fun r hr ↦ d.leraySobolev_Ks hr _
  · unfold backwardDuhamel
    rw [intervalIntegral.integral_of_le hτ]
    exact key measurableSet_Ioc fun σ _ ↦ d.leraySobolev_Ku _ _

/-- **A fixed point in forward mild form**, for every dichotomy. Let `u = b + G g` with the
Green operator `G` of the dichotomy, and let the decoded free path be `h(t)` for `t ≤ 0`, with
`S(t) h(s) = h(s + t)` for the evolution `S` on `H³`. Then for `σ ≤ τ ≤ 0` the decoded path `U`
solves the forward equation of the evolution with the gain `S(r)` from `H²`,

`U(τ) = S(τ - σ) U(σ) + ∫_σ^τ S(τ - r) Π g(r) dr`.

The evolution continues the stable kernel, the unstable kernel and the free path, and
`Ks(r) + Ku(-r) = S(r) Π` at positive lag. This is the equation `∂_τ U = L U + Π g` in mild
form, started at any time `σ`. -/
theorem forwardMild_of_fixedPoint {g : Iic (0 : ℝ) →ᵇ VectorH 3 2}
    {b₀ u : Iic (0 : ℝ) →ᵇ VectorH 3 3} (hu : u = b₀ + d.green g) {h : ℝ → VectorH 3 3}
    (hb : ∀ t ≤ 0, ancientLift d.η b₀ t = h t)
    (hh : ∀ (t : ℝ≥0) (s : ℝ), profileSemigroup 3 b c hk3 t (h s) = h (s + t))
    {σ τ : ℝ} (hστ : σ ≤ τ) (hτ : τ ≤ 0) :
    ancientLift d.η u τ =
      profileSemigroup 3 b c hk3 (τ - σ).toNNReal (ancientLift d.η u σ) +
        ∫ r in σ..τ, profileGain 2 b c hk2 (τ - r)
          (leraySobolev 3 2 (ancientLift (2 * d.η) g r)) := by
  refine (eq_add_intervalIntegral_of_mixed (T := profileSemigroup 3 b c hk3)
    (G := fun r ↦ (profileGain 2 b c hk2 r).comp (leraySobolev 3 2)) (h := h)
    d.semigroup_Ks d.semigroup_Ku
    (fun r hr x ↦ (d.Ks_add_Ku_neg hr x).trans (ContinuousLinearMap.comp_apply _ _ _).symm) hh
    (fun t _ ↦ integrableOn_ancientLift_of_joint (β := 2 * d.η)
      (by norm_num : (1 / 2 : ℝ) < 1) d.ω_lt d.Ms_nonneg d.continuousOn_Ks d.norm_Ks_le g t)
    d.continuous_Ku (ancientLift (2 * d.η) g).continuous.continuousOn
    (fun t ht ↦ by rw [d.ancientLift_fixedPoint hu ht, hb t ht]) hστ hτ).trans ?_
  simp only [ContinuousLinearMap.comp_apply]

/-- **A fixed point in free forward mild form**, for every dichotomy: under the hypotheses of
`forwardMild_of_fixedPoint`, for `σ ≤ τ ≤ 0`,

`U(τ) = S₀(τ - σ) U(σ) + ∫_σ^τ Π S₀(τ - r) (g(r) - B U(r)) dr`,

with the free self-similar evolution `S₀` on `H³`, its projected gain `Π S₀(r)` from `H²` and
the transport `B` of the coefficients. This is the form to which parabolic smoothing applies. -/
theorem forwardFreeMild_of_fixedPoint {g : Iic (0 : ℝ) →ᵇ VectorH 3 2}
    {b₀ u : Iic (0 : ℝ) →ᵇ VectorH 3 3} (hu : u = b₀ + d.green g) {h : ℝ → VectorH 3 3}
    (hb : ∀ t ≤ 0, ancientLift d.η b₀ t = h t)
    (hh : ∀ (t : ℝ≥0) (s : ℝ), profileSemigroup 3 b c hk3 t (h s) = h (s + t))
    {σ τ : ℝ} (hστ : σ ≤ τ) (hτ : τ ≤ 0) :
    ancientLift d.η u τ =
      vectorSelfsimilarHeat 3 3 (τ - σ).toNNReal (ancientLift d.η u σ) +
        ∫ r in σ..τ, projectedSelfsimilarHeatGainKernel 3 2 (τ - r)
          (ancientLift (2 * d.η) g r - hk2.transport (ancientLift d.η u r)) :=
  eq_freeMild_of_profileMild hk2 hk3 hστ (ancientLift d.η u).continuous.continuousOn
    (ancientLift (2 * d.η) g).continuous.continuousOn
    fun _ ht ↦ d.forwardMild_of_fixedPoint hu hb hh ht.1 (ht.2.trans hτ)

end ProfileDichotomy

end NavierStokes.Selfsimilar

namespace NavierStokes.Nonuniqueness

open NavierStokes.Selfsimilar NavierStokes.SobolevConvection

/-- **The exponential dichotomies of the linearized evolution of an unstable profile**, from
vector `H²` to vector `H³`. PDEAtlas chooses one, `UnstableProfile.dichotomy`. -/
abbrev UnstableProfile.Dichotomy (D : UnstableProfile) :=
  ProfileDichotomy D.transportCoefficients D.stretchingCoefficients
    (D.profileCoefficientBounds 2) (D.profileCoefficientBounds 3)

/-- **The forcing of the localized ancient problem with the weight `η`**, on a path `u` of
weight `η`: `f + L u - (u·∇)u` with the paths of `F` and `L_far` of the cutoff at radius `R`.
PDEAtlas's `ancientForcing` is the case of the weight of its chosen dichotomy
(`ancientForcing_eq`). -/
def cutoffPathForcing (D : UnstableProfile) (R η : ℝ) (u : Iic (0 : ℝ) →ᵇ VectorH 3 3) :
    Iic (0 : ℝ) →ᵇ VectorH 3 2 :=
  fullPathForcing (cutoffCoefficientPath D R η) (-convection) (cutoffForcingPath D R η) u

/-- PDEAtlas's forcing is the forcing with the weight of its chosen dichotomy. -/
theorem ancientForcing_eq (D : UnstableProfile) (R : ℝ) (u : Iic (0 : ℝ) →ᵇ VectorH 3 3) :
    ancientForcing D R u = cutoffPathForcing D R D.dichotomy.η u :=
  rfl

/-- **The decoded forcing of the localized problem**, for every weight `η ≤ 1/16`: at a time
`σ ≤ 0` it is `F(σ) + L_far(σ) U(σ) - (U(σ)·∇)U(σ)` along the decoded path `U`. PDEAtlas's
`ancientLift_ancientForcing` is the case of the weight of its chosen dichotomy. -/
theorem ancientLift_cutoffPathForcing (D : UnstableProfile) (R : ℝ) {η : ℝ} (hη : η ≤ 1 / 16)
    (u : Iic (0 : ℝ) →ᵇ VectorH 3 3) {σ : ℝ} (hσ : σ ≤ 0) :
    ancientLift (2 * η) (cutoffPathForcing D R η u) σ =
      correctionForcing D R (ancientLift η u) σ := by
  rw [cutoffPathForcing, ancientLift_fullPathForcing, ancientLift_cutoffForcingPath D hη hσ,
    ancientLift_cutoffCoefficientPath D hη hσ, correctionForcing, neg_apply, neg_apply,
    sub_eq_add_neg]

/-- PDEAtlas's Green operator of an unstable profile is the Green operator of its chosen
dichotomy. -/
theorem UnstableProfile.ancientGreen_eq_green (D : UnstableProfile) :
    D.ancientGreen = D.dichotomy.green :=
  rfl

/-- PDEAtlas's bound of the Green operator is the bound for its chosen dichotomy. -/
theorem UnstableProfile.ancientGreenConstant_eq_greenConstant (D : UnstableProfile) :
    D.ancientGreenConstant = D.dichotomy.greenConstant :=
  rfl

end NavierStokes.Nonuniqueness
