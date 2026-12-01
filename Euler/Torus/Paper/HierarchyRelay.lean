/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperHierarchyRelay.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.SelectedLinearEstimates

/-!
# Lemma 5.5: the divergence correction and the linear term that it leaves

## Motivation

How much smaller than an oscillation are its divergence correction and what that leaves?
Each oscillation `V` of the expansion is made divergence free by its divergence correction
`C[V]`, the curl of a potential. The correction is not a solution of the transverse equation, so
it leaves the linear term `(∂ₜ + M)C[V] + d𝗽` at the next level; this is the first term of `H_p`
in (5.25) and (5.26). Lemma 5.5 of the paper (Subsection 5.5.2) bounds both: each is smaller than
`V`, and than its source, by the factor `λ⁻¹`, at the cost of one derivative. These are (5.31)
and (5.32), and they give the gain of one level in the linear part of Theorem 5.6.

## The idea

The potential `Q[V] = -∂ₛ⁻¹(κ × V)/|κ|²` is a phase primitive of `V` divided by one power of the
wave vector, which has length about `λ`; the correction `C[V] = d × Q[V]` takes one label
derivative of it. So `C[V]` costs one derivative, a power of `D` for the coefficients and for
the radius of the envelope, and gains `λ⁻¹`: this is (5.31). For (5.32) one must not differentiate
`V` in time, since that would bring back a factor `λ`. The time derivative of the potential is
computed from the transverse equation `Vₜ + MV + κ ∂ₛ𝗽 = f`: the pressure term drops out because
`κ × κ = 0`, and `κₜ = -Mᵀκ` turns the other terms into products of coefficients with `V` and `f`,
which is (5.33). The pressure `𝗽` is itself a phase primitive, by (5.16). So every term of
`(∂ₜ + M)C[V] + d𝗽` carries the factor `λ⁻¹` and at most one label derivative of `V` or `f`.

## Main results

* **family** `TorusEuler.HierarchyTwistedProfile.ParentGeometry.paper_hierarchy_relay`: given a
  table `R` that bounds the derivatives of the parent, there are constants `C n` such that for
  every smooth periodic parent on `[0, T]`, `T ≤ 1`, with `|D_aX|`, `|(D_aX)⁻¹| ≤ D`, `D ≥ 1`, and
  `|DʲU| ≤ R n · Dʲ`, every `a ≥ 16` with `ℓ = D⁻ᵃ`, every `λ = |κ(t₀, 0)| > 0`, every continuous
  positive weight `γ` on `[t₀, T]`, every order `n` and every profile `V` with `⟨V⟩ = 0` and
  `κ·V = 0` on `[t₀, T]`: `‖C[V]‖_[n],γ ≤ K ‖V‖_[n+1],γ` with `K = C n · D^(2(15 + a)) · λ⁻¹`; and
  if moreover `(∂ₜ + M)V + κ ∂ₛ𝗽 = F` on `[t₀, T]` with `⟨F⟩ = 0` and `⟨𝗽⟩ = 0`, then
  `‖(∂ₜ + M)C[V] + d𝗽‖_[n],γ ≤ K (‖V‖_[n+1],γ + ‖F‖_[n+1],γ)`.

## Relations

The bounds for the coefficients of the potential and of its time derivative are
`TorusEuler.HierarchyTwistedProfile.exists_transportedWaveRelayCoefficientBudget`
(`Euler.Torus.Hierarchy.TwistedRelayCoefficientBudget`). The two estimates are
`TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_complete_le` and
`TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_waveRelay_le_of_eval`, and the
formula for the linear term under the transverse equation is
`TorusEuler.HierarchyTwistedProfile.material_complete_add_labelGrad_apply_relay_of_momentum_on`
(all in `Euler.Torus.Hierarchy.TwistedRelayBounds`). The correction is
`TorusEuler.HierarchyTwistedProfile.complete` (`Euler.Torus.Hierarchy.TwistedCompletion`) and
the norm `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm`
(`Euler.Torus.Hierarchy.ActualNorms`). `Euler.Torus.Paper.HierarchyUnswitchedRelay` applies
the theorem to the leading oscillation with `F = 0`. Neither main theorem uses it: for the
expansion that the induction selects the same two estimates are
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedLinearEstimates`
(`Euler.Torus.Hierarchy.SelectedLinearEstimates`).

## What stays open

The transverse equation, the two averages and the transversality of `V` are hypotheses; they
hold for the profiles of the expansion by construction. The bounds `|DʲU| ≤ R n · Dʲ` replace the
paper's hypothesis on the Fourier support of the parent. The weight `γ` is any continuous
positive function on `[t₀, T]`, not only the size of the seed, and no condition (5.5) is needed.
The power of `D` is `2(15 + a)`: it is fixed once the exponent `a` of the radius is fixed, and it
does not depend on the order `n`. The constants `C n` are not computed.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile.ParentGeometry

open PhysicalApproximationData

variable {U : Velocity} {X : ℝ → Velocity} {T : ℝ} {k : Vec3} {hT : 0 < T}

local notation "I" => Icc 0 T
local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ

/-- Lemma 5.5 (cc:uf:hier:lem:relay) with the true weight and transported
coefficients. The parent exponent is fixed once the envelope exponent
is chosen, independently of the order or the field. The homogeneous
case is obtained by taking the force to be zero.

Statement. Given a table `R ≥ 0`, there are constants `C n ≥ 0` with the following property. Let
`U` be a smooth periodic velocity on `[0, T]`, `T ≤ 1`, with label flow `X` and coefficient record
`d`, with `|D_aX|`, `|(D_aX)⁻¹| ≤ D`, `D ≥ 1`, and `|DʲU| ≤ R n · Dʲ` for `1 ≤ j ≤ n`. Let `a ≥ 16`,
`ℓ = D⁻ᵃ`, `0 ≤ t₀ < T`, `freq = |κ(t₀, 0)| > 0`, and let `γ` be continuous and positive on
`[t₀, T]`. Put `K = C n · D^(2(15 + a)) · freq⁻¹`. Then for every profile `V` with phase average
zero that is perpendicular to `κ` on `[t₀, T]`:
* `‖C[V]‖_[n],γ ≤ K ‖V‖_[n+1],γ`, which is (5.31);
* for all profiles `F` and `q` with phase average zero such that `(∂ₜ + M)V + κ ∂ₛq = F` on
  `[t₀, T]`: `‖(∂ₜ + M)C[V] + dq‖_[n],γ ≤ K (‖V‖_[n+1],γ + ‖F‖_[n+1],γ)`, which is (5.32).

Use. These are the two estimates for the linear terms of the expansion; the case `F = 0` for the
leading oscillation is in `Euler.Torus.Paper.HierarchyUnswitchedRelay`.

Proof. The potential and, through the transverse equation, its time derivative are phase
primitives of products of `V` and `F` with coefficients whose weighted norms are bounded by a
power of `D` times `freq⁻¹`. The curl costs one label derivative, which is the order `n + 1` on
the right. -/
theorem paper_hierarchy_relay (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {T D t₀ freq h : ℝ} {k : Vec3} {hT : 0 < T}
        (d : ParentGeometry hT U X k) (a : ℕ),
        16 ≤ a → T ≤ 1 → 1 ≤ D →
        IsLabelFlowOn U X (Icc 0 T) →
        ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X 0 t) x‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X t 0) (X 0 t x)‖ ≤ D) →
        (∀ n j, 1 ≤ j → j ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
          ‖iteratedFDeriv ℝ j (U t) x‖ ≤ R n * D ^ j) →
        (hf : 0 < freq) → (ht₀ : 0 ≤ t₀) → (htT : t₀ < T) →
        ‖labelWaveVector X 0 0 k t₀‖ = freq →
        ∀ (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t) (n : ℕ),
        let ℓ := (D ^ a)⁻¹
        let W := fun j => amplitudeSeminorm (E := Vec3) (k := k) False ℓ h j hT ht₀ htT.le γ hγ hpos
        let K := C n * D ^ (2 * (15 + a)) * freq⁻¹
        let A := twistedHierarchyOperators hT d.inverse d.strain d.covector
        let curl := complete hT d.inverse d.covector d.oscillation.covector_independent
          d.oscillation.covector_ne_zero
        ∀ (V : HierarchyTwistedProfile T k Vec3), A.average V = 0 →
        (∀ t ∈ Icc t₀ T, ∀ x s,
          ⟪d.covector.val.val.val (t, x, 0), V.val.val.val (t, x, s)⟫_ℝ = 0) →
        W n (curl V) ≤ K * W (n + 1) V ∧
          ∀ (F : HierarchyTwistedProfile T k Vec3) (q : HierarchyTwistedProfile T k ℝ),
            A.average F = 0 →
            (∀ t ∈ Icc t₀ T, ∀ x, phaseMean (fun s => q.val.val.val (t, x, s)) = 0) →
            (∀ t ∈ Icc t₀ T, ∀ x s,
              (A.material V + A.phaseGrad q).val.val.val (t,x,s) = F.val.val.val (t,x,s)) →
            W n (A.material (curl V) + A.labelGrad q) ≤ K * (W (n + 1) V + W (n + 1) F) := by
  -- the bounds for the coefficients of the potential and of its time derivative
  obtain ⟨L, hL, hCoeffs⟩ := exists_transportedWaveRelayCoefficientBudget R hR
  let C (n : ℕ) := max (completionOrderConstant n) (waveRelayOrderConstant n) * (2 * L n) ^ 2
  have hCompletion (n : ℕ) : 0 ≤ completionOrderConstant n := by
    unfold completionOrderConstant
    positivity
  have hRelay (n : ℕ) : 0 ≤ waveRelayOrderConstant n := by
    unfold waveRelayOrderConstant
    positivity
  refine ⟨C, fun n => mul_nonneg ((hCompletion n).trans (le_max_left _ _)) (sq_nonneg _), ?_⟩
  intro U X T D t₀ freq h k hT d a ha hT₁ hD hX hU hper hF hG hjets hf ht₀ htT hFreq γ hγ hpos n
    ℓ W K A curl V hV htrans
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hℓ : 0 < ℓ := inv_pos.mpr (pow_pos hD₀ _)
  have h₁ : ℓ * D ^ (16 : ℕ) ≤ 1 :=
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD ha) hℓ.le)).trans
      (inv_mul_cancel₀ (pow_ne_zero _ hD₀.ne')).le
  have hI : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left ht₀
  -- the coefficient bounds for this parent, in the weighted derivatives of order at most `n`
  have hCoeff₀ := hCoeffs hT hT₁ hD hX hU hper hF hG hjets hf ⟨ht₀,htT.le⟩ hFreq
    d.inverse d.strain d.covector
    (fun t ht x => d.inverse_value (t,x,0) ⟨ht,mem_univ _⟩)
    (fun t ht x => d.strain_value (t,x,0) ⟨ht,mem_univ _⟩)
    (fun t ht x => d.covector_value (t,x,0) ⟨ht,mem_univ _⟩) hI (h := h) hℓ.le h₁ n
  -- absorb the factor `1 + ℓ⁻¹` of the label derivative into a power of `D`
  let B := 2 * L n * D ^ (15 + a)
  have hwidth : 1 + ‖ℓ⁻¹‖ ≤ 2 * D ^ a := by
    have hEq : ℓ⁻¹ = D ^ a := inv_inv _
    rw [hEq, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hD₀.le _)]
    linarith [one_le_pow₀ hD (n := a)]
  have hCoeff := hCoeff₀.mono (show L n * (1 + ‖ℓ⁻¹‖) * D ^ (15 : ℕ) ≤ B by
    calc
      _ ≤ L n * (2 * D ^ a) * D ^ (15 : ℕ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth (hL n)) (by positivity)
      _ = _ := by unfold B; rw [pow_add]; ring)
  obtain ⟨Bγ,hBγ⟩ := inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT.le) hγ hpos
  have hCap (Z : ℝ) (hZ : Z ≤ max (completionOrderConstant n) (waveRelayOrderConstant n)) :
      Z * B ^ 2 * freq⁻¹ ≤ K := by
    calc
      _ ≤ max (completionOrderConstant n) (waveRelayOrderConstant n) * B ^ 2 * freq⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ (sq_nonneg _))
          (inv_nonneg.mpr hf.le)
      _ = _ := by dsimp only [B, K, C]; rw [mul_pow, ← pow_mul, Nat.mul_comm (15 + a) 2]; ring
  constructor
  -- (5.31): the divergence correction
  · have h := boundedWeightSeminorm_complete_le hT d.inverse d.covector V d.mean.inverse_independent
      d.oscillation.covector_independent d.oscillation.covector_ne_zero hV hI (fun t => (γ t)⁻¹)
      hBγ ℓ h hℓ.ne' n hf hCoeff.curl hCoeff.potential
    change W n (curl V) ≤ completionOrderConstant n * B ^ 2 * freq⁻¹ * W (n + 1) V at h
    exact h.trans (mul_le_mul_of_nonneg_right (hCap _ (le_max_left _ _)) (apply_nonneg _ _))
  -- (5.32): the linear term, written with the transverse equation in place of `∂ₜV`
  · intro F q hFav hq hMom
    have hGeom := transportedWaveRelay_coefficient_timeEquations hT hX (hU.of_le (by simp)) hper
      d.inverse d.strain d.covector
      (fun t ht x => d.inverse_value (t,x,0) ⟨ht,mem_univ _⟩)
      (fun t ht x => d.strain_value (t,x,0) ⟨ht,mem_univ _⟩)
      (fun t ht x => d.covector_value (t,x,0) ⟨ht,mem_univ _⟩)
    have hEval (t : ℝ) (ht : t ∈ Icc t₀ T) (x : Vec3 × ℝ) :
        (A.material (curl V) + A.labelGrad q).val.val.val (t,x) =
          waveRelayAt d.inverse d.strain d.covector V F t x :=
      material_complete_add_labelGrad_apply_relay_of_momentum_on hT d.inverse d.strain d.covector V F q
        ht₀ htT d.mean.inverse_independent (parentStrain_phaseIndependent (d := d))
        d.oscillation.covector_independent d.oscillation.covector_ne_zero hV hGeom.1 hGeom.2
        htrans hq hMom ht x
    have h := boundedWeightSeminorm_waveRelay_le_of_eval hT d.inverse d.strain d.covector V F
      (A.material (curl V) + A.labelGrad q) ℓ h hℓ.ne' n hf hI (fun t => (γ t)⁻¹) hBγ
      hV hFav hEval hCoeff
    change W n (A.material (curl V) + A.labelGrad q) ≤
      waveRelayOrderConstant n * B ^ 2 * freq⁻¹ * (W (n + 1) V + W (n + 1) F) at h
    exact h.trans (mul_le_mul_of_nonneg_right (hCap _ (le_max_right _ _))
      (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))

end TorusEuler.HierarchyTwistedProfile.ParentGeometry
