module

public import EulerBlowup.Boundary.Stability.SignedGap.Formal.Far
public import EulerBlowup.Boundary.Stability.InnerInputs

/-!
# One cap and one margin on the cylinder

## Motivation
Can the signed estimates for individual pairs be used in one cylinder bootstrap?

## The idea
The far errors vanish as the radius increases, independently of the relaxation tending to
one. Use the uniform damping bound before choosing a common threshold for all components.

## Main results
* `SplitHistory.exists_uniform_signedHolderRow` (family): a uniform signed row on active pairs.

## Relations
Uses `exists_signedHolderRow_of_active_margin` and `exists_abs_holderDampingCoefficient_le`.

## What stays open
The planar input is a joint numerical inequality, not a checked table here.
-/

@[expose] public noncomputable section

open Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow Filter Set
open scoped Topology
namespace Euler.BoundaryBlowup.SplitHistory

/-- One radius and one smallness threshold work simultaneously for the three signed rows.
The scale and radius can vary independently beyond those thresholds. -/
theorem exists_signedPairThreshold {K₁ K KL KN γ U ε M η : ℝ} (hγ : 0 < γ)
    (hM : U * energyThreshold < M) (hη : η < ε) :
    ∃ n : ℝ, 1 ≤ n ∧ ∀ {δ ν : ℝ}, 0 < δ → δ ≤ n⁻¹ → n ≤ ν →
      let r := 1 + K₁ * δ
      let Δ := K * (δ + ν ^ (-γ))
      let J := fun j ↦ KL * energyThreshold * ν ^ (-(1 / 6) : ℝ) +
        KN * (ν / 2) ^ (-farPairExponent) + (Δ + 5 / 2 * Δ * energyThreshold) +
        (Δ + holderGapBound j * (Δ + Δ))
      r ≤ 2 ∧ ∀ j, r ^ 2 * (U * energyThreshold) + J j < M ∧
        η < r ^ 2 * ε - (r ^ 2 - 1) * (U * energyThreshold) - J j - Δ * energyThreshold := by
  let l : Filter (ℝ × ℝ) := atTop ×ˢ atTop
  let r (p : ℝ × ℝ) := 1 + K₁ * p.1⁻¹
  let Δ (p : ℝ × ℝ) := K * (p.1⁻¹ + p.2 ^ (-γ))
  let J (j : Fin 3) (p : ℝ × ℝ) := KL * energyThreshold * p.2 ^ (-(1 / 6) : ℝ) +
    KN * (p.2 / 2) ^ (-farPairExponent) + (Δ p + 5 / 2 * Δ p * energyThreshold) +
    (Δ p + holderGapBound j * (Δ p + Δ p))
  have hν : Tendsto Prod.snd l (atTop : Filter ℝ) := tendsto_snd
  have hδ : Tendsto (fun p : ℝ × ℝ ↦ p.1⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_fst
  have hr : Tendsto r l (𝓝 1) := by simpa [r] using (hδ.const_mul K₁).const_add 1
  have hΔ : Tendsto Δ l (𝓝 0) := by
    simpa [Δ] using (hδ.add ((tendsto_rpow_neg_atTop hγ).comp hν)).const_mul K
  have hlin := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hν).const_mul
    (KL * energyThreshold)
  have hnon := ((tendsto_rpow_neg_atTop farPairExponent_pos).comp
    (hν.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul KN
  have hJ (j) : Tendsto (J j) l (𝓝 0) := by
    simpa [J] using (((hlin.add hnon).add (hΔ.add ((hΔ.const_mul (5 / 2 : ℝ)).mul_const
      (energyThreshold : ℝ)))).add (hΔ.add ((hΔ.add hΔ).const_mul (holderGapBound j))))
  have he := (hr.eventually_le_const (by norm_num : (1 : ℝ) < 2)).and
    (eventually_signedRow_cap_margin hr hΔ hJ hM hη)
  change ∀ᶠ p in ((atTop : Filter ℝ) ×ˢ atTop), _ at he
  rw [prod_atTop_atTop_eq] at he
  obtain ⟨n, hn⟩ := eventually_atTop_prod_self.mp he
  refine ⟨max 1 n, le_max_left .., fun {δ ν} hd hd' hv ↦ ?_⟩
  have hm : 0 < max 1 n := one_pos.trans_le (le_max_left ..)
  have h := hn δ⁻¹ ν ((le_max_right ..).trans ((le_inv_comm₀ hm hd).mpr hd'))
    ((le_max_right ..).trans hv)
  simpa only [r, Δ, J, inv_inv] using h

/-- Uniform signed rows for the actual cylinder dynamics on every pair meeting the support,
under one common unrelaxed table margin. Neither radius nor scale depends on the pair. -/
theorem exists_uniform_signedHolderRow {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ} {ν₂ : ℝ} {ζ : ℝ^2 → ℝ}
    {w : ℝ^2 → ℝ^2} {γ ρ ε : ℝ} (hγ : 0 < γ) (hγl : γ ≤ 1 / 32)
    (hζ : PDE.Analysis.IsBallCutoff ζ (1 / 1024) ρ) (hρ : ρ ≤ 1 / 512)
    (hw : ∀ y ∈ quadrant, w y = P.spatialRate • y) (hε : 0 < ε)
    (hrow : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
      (B.nonlinearHolder P).correctedCost j x z (B.stability.linearHolder j x z) ≤
        (-P.holderDampingCoefficient j (if B.stability.basePoint j x z then x else z) x z -
          P.signedGapLoss j x z ((B.nonlinearHolder P).velocityIncrement x z)) * energyThreshold
            - ε) :
    ∃ N M : ℝ, 1 ≤ N ∧ 0 ≤ M ∧ ∀ {ν δ : ℝ}, N ≤ ν → δ ≤ N⁻¹ → ∀ {S : SplitHistory} {t : ℝ},
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ j, ∀ q ∈ (EnergyComponent.holder j).domain,
      (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) → ∀ ψ₀ : ℝ → ℝ^2 → ℝ,
      P.SignedHolderRow D.approx j (B.stability.holderBase j q.1 q.2) (S.holderVelocity P ζ w t)
        (S.remainder t) (ψ₀ t) (fun y ↦ S.holderTendency P D χ ν j y t)
        q.1 q.2 energyThreshold M (ε / 2) := by
  obtain ⟨K, n, hK, hn₀, hL, hT⟩ := exists_twoPointDiscrepancies (χ := χ) (ν₂ := ν₂) hP C hγl
    ζ w (Klo := 0) (nlo := 1) le_rfl le_rfl
  have hn := one_pos.trans_le hn₀
  obtain ⟨U, hU, hD⟩ := hP.exists_abs_holderDampingCoefficient_le
  obtain ⟨K₁, n₁, hK₁, hn₁, hcoef⟩ := exists_abs_coefficient_le_mul (χ := χ) (ν₂ := ν₂) hP C
  obtain ⟨V, n₂, hV, hn₂, hvel⟩ := exists_holderWeight_mul_abs_modifiedVelocity_sub_le
    (χ := χ) (ν₂ := ν₂) hP C
  obtain ⟨A, hA⟩ := C.exists_strainFreeGradient_le hP
  obtain ⟨KL, -, hpair⟩ := exists_signedHolderRow_of_active_margin hP C
  let M := U * energyThreshold + 1
  have hM : U * energyThreshold < M := by dsimp [M]; linarith
  obtain ⟨n₃, hn₃, hsmall⟩ := exists_signedPairThreshold (K₁ := K₁) (K := K) (KL := KL)
    (KN := farForcingConstant P A V) hγ hM (half_lt_self hε)
  let N := n + n₁ + n₂ + n₃ + 8
  refine ⟨N, M, by dsimp [N]; linarith, (mul_nonneg hU energyThreshold_nonneg).trans hM.le, ?_⟩
  intro ν δ hν hδ S t ht j q hq hsup ψ₀
  have h8 : 8 ≤ ν := by dsimp [N] at hν; linarith
  have hd := ht.history.toIsSupportedHistory.delta_pos
  have restrict {a : ℝ} (ha : 0 < a) (haN : a ≤ N) := le_and_le_inv_of_le ha haN hν hδ
  obtain ⟨hνn, hδn⟩ := restrict hn (by dsimp [N]; linarith)
  obtain ⟨hν₁, hδ₁⟩ := restrict (one_pos.trans_le hn₁) (by dsimp [N]; linarith)
  obtain ⟨hν₂, hδ₂⟩ := restrict (one_pos.trans_le hn₂) (by dsimp [N]; linarith)
  obtain ⟨hν₃, hδ₃⟩ := restrict (one_pos.trans_le hn₃) (by dsimp [N]; linarith)
  obtain ⟨hr₂, hm⟩ := hsmall hd hδ₃ hν₃
  have hr : 1 ≤ 1 + K₁ * δ := le_add_of_nonneg_right (mul_nonneg hK₁ hd.le)
  have hE := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  obtain ⟨-, ⟨ψ₁, hψ₁⟩, ⟨ψ, hψ⟩⟩ := ht.history.toIsSupportedHistory.exists_isHalfPlaneStream
    hP C (hn.trans_le hνn) ht.mem hE
  have hh {a b : ℝ^2} (ha : a ∈ quadrant) (hb : b ∈ quadrant) (hne : a ≠ b)
      (hab : a 0 ≤ b 0) (hs : ‖a‖ ≤ 2 * S.support t ∨ ‖b‖ ≤ 2 * S.support t) := by
    have hbase : B.stability.holderBase j a b = B.stability.basePoint j a b := ite_eq_left hab
    have hdamp := hD j (if B.stability.basePoint j a b then a else b)
      (by split <;> assumption) a ha b hb hne
    have hu := (neg_le_abs _).trans hdamp
    rw [← hbase] at hu
    have hg := hrow j a ha b hb hab hne
    rw [← hbase] at hg
    have hp := hpair ht h8 hr hr₂ (hcoef ν hν₁ δ hδ₁ S t ht) hψ₁ hψ hA hV
      (hvel ν hν₂ δ hδ₂ S t ht ψ hψ) (q := (a, b)) ⟨ha, hb, hne⟩ hab hT hK hn hL hνn hδn
      hζ hρ hw hs hε.le hu hg
    exact show P.SignedHolderRow D.approx j (B.stability.basePoint j a b) (S.holderVelocity P ζ w t)
      (S.remainder t) ψ₁ (fun y ↦ S.holderTendency P D χ ν j y t) a b energyThreshold M (ε / 2)
      from hbase ▸ And.intro (hp.1.trans (hm j).1.le)
        (hp.2.trans (sub_le_sub_left (hm j).2.le _))
  have hs := P.signedHolderRow_of_ordered D.approx B.stability j (S.holderVelocity P ζ w t)
    (S.remainder t) ψ₁ (fun y ↦ S.holderTendency P D χ ν j y t) q.1 q.2 energyThreshold M (ε / 2)
    (by
      rintro p (rfl | rfl) hord
      · exact hh hq.1 hq.2.1 hq.2.2 hord hsup
      · exact hh hq.2.1 hq.1 hq.2.2.symm hord hsup.symm)
  unfold FrozenProfile.SignedHolderRow FrozenProfile.signedHolderForcing at hs ⊢
  have he := S.twoPointForcing_congr_stream (P := P) (D := D) (B := B) (χ := χ) (ν := ν)
    ζ w ψ₀ (fun _ ↦ ψ₁) j q t
  change P.holderForcing _ _ _ _ _ _ _ _ _ = _ at he
  rw [he]
  exact hs

end Euler.BoundaryBlowup.SplitHistory
