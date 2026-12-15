/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Statements
public import BoussinesqBlowup.Boundary.FiniteRank.KernelJets
public import BoussinesqBlowup.Boundary.Analysis.InitialData
public import BoussinesqBlowup.Boundary.Analysis.StrainBound
public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds
public import BoussinesqBlowup.Boundary.Stability.GrowingWeights
public import BoussinesqBlowup.Boundary.Stability.StrainPairingBounds
public import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity

/-!
# The initial energy against the weighted `C^{1/2}` norm

## Motivation

Theorem 1 of Part I asks for data close to the profile "in some weighted `C^{1/2}` norm", and
Theorem 3 says that the initial energy `E_in` of (5.125) "controls weighted `C^{1/2}` norms of
`ω₀` and `∇θ₀`". Is the converse true, so that data close to the profile in a weighted `C^{1/2}`
norm have `E_in < E_*`? (step 6 of the outline, blowup; question `bb-steps`)

## The idea

`E_in(f) = E₄(f, f) = max(E₃(f), E_{4,0}(f, f))`. The energy `E₃` of (5.59) is a weighted
`C^{1/2}` norm of `f = (ω₀ - ω̄, θ₀ₓ - θ̄ₓ, θ₀ᵧ - θ̄ᵧ)`: the maximum of the weighted sup norms
with the weights `φᵢ`, `φ₄`, `φ_{g,i}` and of the weighted Hölder seminorms `C^{1/2}_{gᵢ}` of
`fᵢ ψᵢ`, with the scales of (5.25), (5.32) and (5.59). The six scalar terms of `E_{4,0}` are at
most a multiple of `E₃` on smooth data with finite `E₃`. The two point terms
`θ_xxy(0) = η_xy(0)` and `ω_xy(0)` vanish: the weights `φ_j ≥ p_{j1} |x|^{-29/10}` on the
quadrant inside the unit ball (`le_decayWeight`) make `ω` and `η` `O(|x|^{29/10})`, hence
`o(|x|²)`, there, and they are `C²` up to the boundary. The four strain terms are at most a
multiple of `E₃`, because the decaying and the growing weights put the component below a
multiple of the envelope `min(|x|², |x|^{-1/16})`, against which the strain kernel is
integrable. So `E₃ ≤ E_in ≤ C E₃`, and `E₃ < E_* / C` gives `E_in < E_*`.

## Main results

* `mixedDerivAtOrigin_eq_zero_of_isLittleO`: `∂ₓ∂ᵧ f(0) = 0` for `f` that is `C²` on the closed
  upper half-plane and `o(|x|²)` on the quadrant (**all** such `f`).
* `exists_abs_strainAtOrigin_mul_le`: `|c_ω(f g)| ≤ K E` for `|g| ≤ 1` and `f` with the decaying
  and growing weighted bounds `E` of `ω` or `η`.
* `exists_energy₄_le_mul_energy₃`: `E_in(f) ≤ C E₃(f)` on the initial perturbations of smooth
  data with finite `E₃` (all profiles with `FrozenProfile.Spec`, one `C ≥ 1`).
* `exists_energy₄_lt_of_energy₃_lt`: one `δ > 0` such that `E₃ < δ` gives `E_in < E_*`.

## Relations

The point terms use `Boussinesq.IsSmoothToBoundary.tendsto_jets_of_isLittleO_quadrant` of
PDEAtlas and `isLittleO_sq_of_weightedNorm_lt_top` (`FiniteRank/KernelJets.lean`); the strain
terms use `abs_strainPairing_le_of_abs_le` (`Stability/StrainPairingBounds.lean`) and the weight
comparisons `exists_weight_comparisons`. The split of the envelope at `|x| = 1` repeats that of
`ComponentEnvelope.lean` of the Euler library, which this library cannot import.
`Blowup/FiniteTime.lean` uses `exists_energy₄_lt_of_energy₃_lt` for `StableBlowup`, Theorem 1
with the closeness in `E₃`.

## What stays open

Nothing: the bounds hold for every profile with `FrozenProfile.Spec`. The constant `C` is not
computed.
-/

public section

namespace Boussinesq.BoundaryBlowup

open Set Filter Asymptotics
open scoped Topology ContDiff

set_option linter.missingDocs true

/-- **The mixed derivative at the origin of a function that is `o(|x|²)` on the quadrant.** If
`f` is `C²` on the closed upper half-plane and `f = o(|x|²)` at the origin on the quadrant, then
`∂ₓ∂ᵧ f(0) = 0`. Proof: the second derivatives tend to zero at the origin from the upper
half-plane (`Boussinesq.IsSmoothToBoundary.tendsto_jets_of_isLittleO_quadrant` of PDEAtlas). -/
theorem mixedDerivAtOrigin_eq_zero_of_isLittleO {f : ℝ^2 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | 0 ≤ x 1}) (ho : f =o[𝓝[quadrant] 0] fun x ↦ ‖x‖ ^ 2) :
    mixedDerivAtOrigin f = 0 :=
  originLimit_eq_of_tendsto
    (((Boussinesq.IsSmoothToBoundary.of_contDiffOn hf).tendsto_jets_of_isLittleO_quadrant
      ho).2.2 1 0)

/-- **The weights of `ω` and `η` against powers on the quadrant**: there is `K ≥ 0` with
`|x|⁻² ≤ K φᵢ(x)` inside the unit disc and `|x|^{1/16} ≤ K φ_{g,i}(x)` for `i = 1, 2` (indices
`0, 1`). Proof: `φ₁ ≥ |x|⁻²` there (`inv_sq_le_decayWeight_zero`), `φ_{g,1} ≥ |x|^{1/16}`, and
the comparisons `φ₁ ≤ K φ₂`, `φ_{g,1} ≤ K φ_{g,2}` (`exists_weight_comparisons`). -/
theorem exists_rpow_le_weights : ∃ K : ℝ, 0 ≤ K ∧ ∀ i : Fin 3, i ≠ 2 → ∀ y ∈ quadrant,
    (‖y‖ ≤ 1 → (‖y‖ ^ 2)⁻¹ ≤ K * decayWeight i y) ∧ ‖y‖ ^ (1 / 16 : ℝ) ≤ K * growWeight i y := by
  obtain ⟨K, hK0, hK⟩ := exists_weight_comparisons
  refine ⟨1 + K, by linarith, fun i hi y hy ↦ ?_⟩
  obtain ⟨c₁, c₂, -, -⟩ := hK y hy
  have hd₀ := decayWeight_nonneg 0 y
  have hgw : ‖y‖ ^ (1 / 16 : ℝ) ≤ growWeight 0 y := by
    rw [growWeight_zero_eq]; linarith
  have hg₀ := (growWeight_pos 0 hy).le
  fin_cases i
  · refine ⟨fun h1 ↦ ?_, ?_⟩
    · have := inv_sq_le_decayWeight_zero hy h1
      change (‖y‖ ^ 2)⁻¹ ≤ (1 + K) * decayWeight 0 y
      nlinarith [mul_nonneg hK0 hd₀]
    · change ‖y‖ ^ (1 / 16 : ℝ) ≤ (1 + K) * growWeight 0 y
      nlinarith [mul_nonneg hK0 hg₀]
  · have hd₁ := decayWeight_nonneg 1 y
    have hg₁ := (growWeight_pos 1 hy).le
    refine ⟨fun h1 ↦ ?_, ?_⟩
    · have := inv_sq_le_decayWeight_zero hy h1
      change (‖y‖ ^ 2)⁻¹ ≤ (1 + K) * decayWeight 1 y
      nlinarith
    · change ‖y‖ ^ (1 / 16 : ℝ) ≤ (1 + K) * growWeight 1 y
      nlinarith
  · exact absurd rfl hi

/-- The coupling `μ_{g,1}` is the smallest of the couplings `μ_{g,i}`. -/
theorem growScale_zero_le (i : Fin 3) : (growScale 0 : ℝ) ≤ growScale i := by
  fin_cases i <;> norm_num [growScale]

/-- **The strain functionals of `ω` and `η` against the energy**: there is `K ≥ 0` such that for
`i = 1, 2` (indices `0, 1`), every `f` with `|f| φᵢ ≤ E` and `μ_{g,i} |f| φ_{g,i} ≤ E` on the
quadrant and every `g` with `|g| ≤ 1`, `|c_ω(f g)| ≤ K E`. With `g = χ_ode` and `g = 1` these are
the four strain terms of `E_{4,0}`. Proof: the two weighted bounds put `f` below a multiple of
the envelope `min(|y|², |y|^{-1/16})` (`exists_rpow_le_weights`), and the strain pairing of a
function below the envelope is bounded (`abs_strainPairing_le_of_abs_le`). -/
theorem exists_abs_strainAtOrigin_mul_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ i : Fin 3, i ≠ 2 →
    ∀ (f g : ℝ^2 → ℝ) (E : ℝ), 0 ≤ E → (∀ y, |g y| ≤ 1) →
    (∀ y ∈ quadrant, |f y| * decayWeight i y ≤ E) →
    (∀ y ∈ quadrant, growScale i * (|f y| * growWeight i y) ≤ E) →
    |strainAtOrigin (fun x ↦ f x * g x)| ≤ K * E := by
  obtain ⟨K, hK0, hK⟩ := exists_rpow_le_weights
  have hs₀ : (0 : ℝ) < growScale 0 := growScale_pos 0
  have hs₁ : (growScale 0 : ℝ) ≤ 1 := growScale_le_one 0
  set M := K / (growScale 0 : ℝ)
  have hM0 : 0 ≤ M := div_nonneg hK0 hs₀.le
  have hKM : K ≤ M := le_div_self hK0 hs₀ hs₁
  refine ⟨4 / Real.pi * strainEnvelopeIntegral * M,
    mul_nonneg (mul_nonneg (by positivity) strainEnvelopeIntegral_nonneg) hM0, ?_⟩
  intro i hi f g E hE hg hd hgr
  have henv : ∀ y ∈ quadrant, |f y| ≤ M * E * strainEnvelope y := by
    intro y hy
    have hr : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
    obtain ⟨hnear, hfar⟩ := hK i hi y hy
    have hdy := hd y hy
    have hgy := hgr y hy
    have hf0 := abs_nonneg (f y)
    rcases le_total ‖y‖ 1 with h1 | h1
    · have he : strainEnvelope y = ‖y‖ ^ 2 := by
        rw [strainEnvelope, min_eq_left, Real.rpow_two]
        exact (Real.rpow_le_one hr.le h1 (by norm_num)).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h1 (by norm_num))
      rw [he]
      have hp : 0 < ‖y‖ ^ 2 := by positivity
      have h2 := hnear h1
      have h3 : |f y| * (‖y‖ ^ 2)⁻¹ ≤ K * E := by
        calc |f y| * (‖y‖ ^ 2)⁻¹ ≤ |f y| * (K * decayWeight i y) := by gcongr
          _ = K * (|f y| * decayWeight i y) := by ring
          _ ≤ K * E := by gcongr
      calc |f y| = |f y| * (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2 := by field_simp
        _ ≤ K * E * ‖y‖ ^ 2 := by gcongr
        _ ≤ M * E * ‖y‖ ^ 2 := by gcongr
    · have he : strainEnvelope y = ‖y‖ ^ (-(1 / 16) : ℝ) := by
        rw [strainEnvelope, min_eq_right]
        exact (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)).trans
          (Real.one_le_rpow h1 (by norm_num))
      rw [he]
      have hp : 0 < ‖y‖ ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hr _
      have hinv : ‖y‖ ^ (-(1 / 16) : ℝ) = (‖y‖ ^ (1 / 16 : ℝ))⁻¹ := Real.rpow_neg hr.le _
      have hsi := growScale_zero_le i
      have hsi0 : (0 : ℝ) ≤ growScale i := (growScale_pos i).le
      have h3 : growScale 0 * (|f y| * ‖y‖ ^ (1 / 16 : ℝ)) ≤ K * E := by
        calc (growScale 0 : ℝ) * (|f y| * ‖y‖ ^ (1 / 16 : ℝ))
            ≤ growScale i * (|f y| * (K * growWeight i y)) := by gcongr
          _ = K * (growScale i * (|f y| * growWeight i y)) := by ring
          _ ≤ K * E := by gcongr
      rw [hinv]
      have h4 : |f y| * ‖y‖ ^ (1 / 16 : ℝ) ≤ M * E := by
        rw [show M * E = K * E / growScale 0 by rw [div_mul_eq_mul_div]]
        rw [le_div_iff₀ hs₀]; linarith
      calc |f y| = |f y| * ‖y‖ ^ (1 / 16 : ℝ) * (‖y‖ ^ (1 / 16 : ℝ))⁻¹ := by field_simp
        _ ≤ M * E * (‖y‖ ^ (1 / 16 : ℝ))⁻¹ := by gcongr
  have h := abs_strainPairing_le_of_abs_le hg henv
  rw [strainAtOrigin_mul_eq, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi)]
  calc 4 / Real.pi * |strainPairing g f| ≤ 4 / Real.pi * (strainEnvelopeIntegral * (M * E)) := by
        gcongr
    _ = 4 / Real.pi * strainEnvelopeIntegral * M * E := by ring

/-- **The scalar part of the initial energy against `E₃`.** There is `K ≥ 0` such that every
initial perturbation `f` of smooth data with `E₃(f) < ∞` has `E_{4,0}(f, f) ≤ K E₃(f)`. Proof: the
point terms `θ_xxy(0) = η_xy(0)` and `ω_xy(0)` vanish, because `ω` and `η` are `C²` up to the
boundary and `o(|x|²)` on the quadrant by their finite `φᵢ` norms
(`isLittleO_sq_of_weightedNorm_lt_top`, `mixedDerivAtOrigin_eq_zero_of_isLittleO`), and the four
strain terms are at most `K E₃` (`exists_abs_strainAtOrigin_mul_le`); the scales `μ₅₁, …, μ₈`
are at least `1`. -/
theorem exists_scalarEnergy_initialPerturbation_le {P : FrozenProfile} (hP : P.Spec) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ω₀ θ₀ : ℝ^2 → ℝ, ContDiff ℝ ∞ ω₀ → ContDiff ℝ ∞ θ₀ →
      energy₃ (initialPerturbation P ω₀ θ₀) < ⊤ →
      scalarEnergy (initialPerturbation P ω₀ θ₀) (initialPerturbation P ω₀ θ₀) ≤
        ENNReal.ofReal K * energy₃ (initialPerturbation P ω₀ θ₀) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_strainAtOrigin_mul_le
  refine ⟨K, hK0, fun ω₀ θ₀ hω hθ hfin ↦ ?_⟩
  set W := initialPerturbation P ω₀ θ₀
  set E := (energy₃ W).toReal
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hEW : energy₃ W = ENNReal.ofReal E := (ENNReal.ofReal_toReal hfin.ne).symm
  have hEle : energy₃ W ≤ ENNReal.ofReal E := hEW.le
  have hstr : ∀ i : Fin 3, i ≠ 2 → ∀ g : ℝ^2 → ℝ, (∀ y, |g y| ≤ 1) →
      |strainAtOrigin (fun x ↦ W.component i x * g x)| ≤ K * E := fun i hi g hg ↦
    hK i hi _ g E hE0 hg (fun y hy ↦ abs_mul_decayWeight_le hEle hE0 hy i)
      (fun y hy ↦ growScale_mul_abs_mul_growWeight_le hEle hE0 hy i)
  have h1 : ∀ y : ℝ^2, |(1 : ℝ^2 → ℝ) y| ≤ 1 := fun y ↦ by simp
  -- the point terms
  set H : Set (ℝ^2) := {x | 0 ≤ x 1}
  have hU : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hω₀ : ContDiffOn ℝ 4 ω₀ H := hω.contDiffOn.of_le (by norm_cast)
  have hθ₀ : ContDiffOn ℝ 4 θ₀ H := hθ.contDiffOn.of_le (by norm_cast)
  have hω4 : ContDiffOn ℝ 4 (fun x ↦ ω₀ x - P.vorticity x) H :=
    hω₀.sub hP.vorticity_regular.contDiffOn
  have hθ4 : ContDiffOn ℝ 4 (fun x ↦ θ₀ x - P.temperature x) H :=
    hθ₀.sub hP.temperature_regular.contDiffOn
  have hω2 : ContDiffOn ℝ 2 W.omega H := hω4.of_le (by norm_num)
  have hη2 : ContDiffOn ℝ 2 W.eta H := hθ4.partialDerivWithin (m := 2) 0 hU (by norm_num)
  have hw : ∀ i, weightedNorm (W.component i) (decayWeight i) < ⊤ := fun i ↦
    ((weightedNorm_decayWeight_le_energy₁ W i).trans
      ((le_max_left _ _).trans (le_max_left _ _))).trans_lt hfin
  have hmω : mixedDerivAtOrigin W.omega = 0 :=
    mixedDerivAtOrigin_eq_zero_of_isLittleO hω2 (isLittleO_sq_of_weightedNorm_lt_top 0 (hw 0))
  have hmη : mixedDerivAtOrigin W.eta = 0 :=
    mixedDerivAtOrigin_eq_zero_of_isLittleO hη2 (isLittleO_sq_of_weightedNorm_lt_top 1 (hw 1))
  -- the six terms
  have hF : ∀ k, |scalarFunctional W W k| ≤ K * E := by
    intro k
    fin_cases k
    · exact hstr 0 (by decide) odeCutoff abs_odeCutoff_le_one
    · exact hstr 1 (by decide) odeCutoff abs_odeCutoff_le_one
    · change |strainAtOrigin W.omega| ≤ K * E
      simpa using hstr 0 (by decide) 1 h1
    · change |strainAtOrigin W.eta| ≤ K * E
      simpa using hstr 1 (by decide) 1 h1
    · change |mixedDerivAtOrigin W.eta| ≤ K * E
      rw [hmη, abs_zero]; positivity
    · change |mixedDerivAtOrigin W.omega| ≤ K * E
      rw [hmω, abs_zero]; positivity
  have hS : scalarEnergy W W ≤ ENNReal.ofReal (K * E) := by
    refine iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_
    have hsc : (1 : ℝ) ≤ scalarScale k := by fin_cases k <;> norm_num [scalarScale]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hF k, abs_nonneg (scalarFunctional W W k), mul_nonneg hK0 hE0]
  calc scalarEnergy W W ≤ ENNReal.ofReal (K * E) := hS
    _ = ENNReal.ofReal K * energy₃ W := by rw [ENNReal.ofReal_mul hK0, ← hEW]

/-- **`E_in ≤ C E₃` on initial perturbations, Part I (5.125).** There is `C ≥ 1` such that every
initial perturbation `f` of smooth data with `E₃(f) < ∞` has `E_in(f) = E₄(f, f) ≤ C E₃(f)`.
Proof: `E₄ = max(E₃, E_{4,0})` and `E_{4,0} ≤ K E₃`
(`exists_scalarEnergy_initialPerturbation_le`); take `C = max(1, K)`. -/
theorem exists_energy₄_le_mul_energy₃ {P : FrozenProfile} (hP : P.Spec) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ω₀ θ₀ : ℝ^2 → ℝ, ContDiff ℝ ∞ ω₀ → ContDiff ℝ ∞ θ₀ →
      energy₃ (initialPerturbation P ω₀ θ₀) < ⊤ →
      energy₄ (initialPerturbation P ω₀ θ₀) (initialPerturbation P ω₀ θ₀) ≤
        ENNReal.ofReal C * energy₃ (initialPerturbation P ω₀ θ₀) := by
  obtain ⟨K, hK0, hK⟩ := exists_scalarEnergy_initialPerturbation_le hP
  refine ⟨max 1 K, le_max_left _ _, fun ω₀ θ₀ hω hθ hfin ↦ ?_⟩
  set W := initialPerturbation P ω₀ θ₀
  rw [energy₄]
  refine max_le ?_ ((hK ω₀ θ₀ hω hθ hfin).trans ?_)
  · calc energy₃ W = 1 * energy₃ W := (one_mul _).symm
      _ ≤ ENNReal.ofReal (max 1 K) * energy₃ W := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · gcongr
    exact le_max_right _ _

/-- **Small `E₃` gives `E_in < E_*`.** There is `δ > 0` such that every initial perturbation `f`
of smooth data with `E₃(f) < δ` has `E_in(f) = E₄(f, f) < E_*`. Proof: `E_in ≤ C E₃`
(`exists_energy₄_le_mul_energy₃`) with `δ = E_* / C`. -/
theorem exists_energy₄_lt_of_energy₃_lt {P : FrozenProfile} (hP : P.Spec) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω₀ θ₀ : ℝ^2 → ℝ, ContDiff ℝ ∞ ω₀ → ContDiff ℝ ∞ θ₀ →
      energy₃ (initialPerturbation P ω₀ θ₀) < ENNReal.ofReal δ →
      energy₄ (initialPerturbation P ω₀ θ₀) (initialPerturbation P ω₀ θ₀) <
        ENNReal.ofReal energyThreshold := by
  obtain ⟨C, hC1, hC⟩ := exists_energy₄_le_mul_energy₃ hP
  have hC0 : 0 < C := by linarith
  have hT : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  refine ⟨energyThreshold / C, div_pos hT hC0, fun ω₀ θ₀ hω hθ hlt ↦ ?_⟩
  refine (hC ω₀ θ₀ hω hθ (hlt.trans ENNReal.ofReal_lt_top)).trans_lt ?_
  calc ENNReal.ofReal C * energy₃ (initialPerturbation P ω₀ θ₀)
      < ENNReal.ofReal C * ENNReal.ofReal (energyThreshold / C) :=
        ENNReal.mul_lt_mul_right (by simpa using hC0) ENNReal.ofReal_ne_top hlt
    _ = ENNReal.ofReal energyThreshold := by
        rw [← ENNReal.ofReal_mul hC0.le, mul_div_cancel₀ _ hC0.ne']

/-- `E₃ ≤ E_in`: the initial energy is at least the weighted `C^{1/2}` norm `E₃`. -/
theorem energy₃_le_energy₄ (f : PerturbationState) : energy₃ f ≤ energy₄ f f := by
  rw [energy₄]
  exact le_max_left _ _

end Boussinesq.BoundaryBlowup
