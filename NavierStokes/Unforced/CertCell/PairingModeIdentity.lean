/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.Cert.CoerciveSquareSum
public import NavierStokes.Unforced.Cert.CoerciveTorus
public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.Cert.CoerciveModeL2
public import NavierStokes.Unforced.Cert.CoerciveDensityPassageModes
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof
public import NavierStokes.Unforced.Cert.CoerciveBordered

/-!
# The pairing of two periodic matrix fields is the sum of the pairings of their modes

The integral over a period and space of the inner product of two matrix fields is the sum over `ξ`
of the pairings of their modes. `Breakdown.CertCell.Bridge.pairingModeIdentity` proves this Parseval
identity, `PairingModeIdentityHolds`, for measurable `A`, `B` of period one in time with
`∫₀¹ ∫ |A|²` and `∫₀¹ ∫ |B|²` finite, with convergence of the series. The proof applies the identity
for one field to `A`, `B` and `A - B` and polarizes.
`NavierStokes.Unforced.CertCell.InstancePairHalfPlane` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpand` use it.

## Motivation

The pin values of a certificate and the pairings of the instance are integrals over a period
and over space of the inner product of two gradient fields. The cell layer needs them as
sums over modes. This module proves the Parseval identity for the pairing of two fields. It
serves the passage from space-time integrals to forms on the half plane in the cell layer
(question `unforced`).

## The idea

For one field the identity is known: the integral of `|A|²` over a period and space is the
sum over the indices `ξ` of the integrals of the squared norms of the modes of `A`. Apply it
to `A`, `B` and `A - B`. The modes are linear at almost every point, so the mode of `A - B`
is the difference of the modes. The polarization identity
`2 ⟨a, b⟩ = |a|² + |b|² - |a - b|²` holds for the matrices and for their modes, and the three
series converge, which gives the series for the pairing and its sum.

## Main results

* **all** `Breakdown.CertCell.Bridge.pairingModeIdentity`: the proposition
  `PairingModeIdentityHolds`. For measurable fields of matrices `A`, `B` on space-time, of
  period one in time, with `∫₀¹ ∫ |A|²` and `∫₀¹ ∫ |B|²` finite, the series over `ξ` of
  `∫₀¹ ∫ Re (modeGrad ξ A · conj (modeGrad ξ B))` converges and its sum is
  `∫₀¹ ∫ matInner A B`.

The ten other declarations are private: the polarization identity for matrices and for
their modes, measurability and integrability of the squared norms, the Parseval sum for one
field as a convergent real series, local integrability, and linearity of the modes.

## Relations

The statement is defined in `NavierStokes.Unforced.CertCell.BridgeStatements`. The identity
for one field is `Breakdown.Coercive.modeSquareSumHolds_of` of
`NavierStokes.Unforced.Cert.CoerciveSquareSum`, with
`Breakdown.Coercive.torusSquareSumHolds_proof` and
`Breakdown.Coercive.axialRotationHolds_proof`. The result is used in
`NavierStokes.Unforced.CertCell.InstancePairHalfPlane` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpand`.

## What stays open

Nothing: the identity is proved for all measurable periodic matrix fields that are square
integrable over a period.
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

open Coercive.ModeL2Internal

private theorem cnormSq_mat_sub (a b : Fin 3 × Fin 3 → ℂ) :
    cnormSq (a - b) = cnormSq a + cnormSq b - 2 * (cdotMat a b).re := by
  unfold cnormSq cdotMat
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Complex.sq_norm, Complex.normSq_sub]

private theorem matSq_sub (A B : Space →L[ℝ] Space) :
    matSq (A - B) = matSq A + matSq B - 2 * matInner A B := by
  unfold matSq matInner
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_apply, norm_sub_sq_real]
  ring

private theorem aestronglyMeasurable_cnormSq_mat {μ : Measure (ℝ × Space)} {a : ℝ × Space → Fin 3 × Fin 3 → ℂ}
    (ha : ∀ ij, AEStronglyMeasurable (fun z => a z ij) μ) :
    AEStronglyMeasurable (fun z => cnormSq (a z)) μ := by
  unfold cnormSq
  exact Finset.aestronglyMeasurable_fun_sum _ (fun ij _ => (ha ij).norm.pow 2)

private theorem aestronglyMeasurable_matSq {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hG : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) :
    AEStronglyMeasurable (fun z : ℝ × Space => matSq (G z.1 z.2)) volume := by
  unfold matSq
  exact Finset.aestronglyMeasurable_fun_sum _ (fun i _ =>
    ((ContinuousLinearMap.apply ℝ Space (unitVector i)).continuous.comp_aestronglyMeasurable hG).norm.pow 2)

private theorem integrable_cnormSq_modeGrad (hPars : Coercive.ModeSquareSumHolds)
    {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (hp : IsTimePeriodic G)
    (hf : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤) (ι : ℤ × ℤ) :
    Integrable (fun z : ℝ × Space => cnormSq (modeGrad ι G z.1 z.2)) slab := by
  have hP := hPars.2.1 G hm hp hf
  have hms : AEStronglyMeasurable (fun z : ℝ × Space => cnormSq (modeGrad ι G z.1 z.2)) slab :=
    (aestronglyMeasurable_cnormSq_mat (fun ij => aestronglyMeasurable_modeGrad hm ι ij)).mono_ac slab_ac
  have hle : periodLIntegral (fun σ y => cnormSq (modeGrad ι G σ y)) ≤
      periodLIntegral (fun σ y => matSq (G σ y)) := by
    rw [hP]
    exact le_tsum (fun ι : ℤ × ℤ => periodLIntegral (fun σ y => cnormSq (modeGrad ι G σ y))) ι
  exact integrable_of_periodLIntegral (fun σ y => cnormSq (modeGrad ι G σ y)) hms
    (fun σ y => cnorm_nonneg _) (lt_of_le_of_lt hle hf)

private theorem hasSum_cnormSq_modeGrad (hPars : Coercive.ModeSquareSumHolds)
    {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (hp : IsTimePeriodic G)
    (hf : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤) :
    HasSum (fun ι : ℤ × ℤ => ∫ z, cnormSq (modeGrad ι G z.1 z.2) ∂slab)
      (periodLIntegral (fun σ y => matSq (G σ y))).toReal := by
  have hP : periodLIntegral (fun σ y => matSq (G σ y)) =
      ∑' ι : ℤ × ℤ, periodLIntegral (fun σ y => cnormSq (modeGrad ι G σ y)) := hPars.2.1 G hm hp hf
  have hms : ∀ ι : ℤ × ℤ, AEStronglyMeasurable (fun z : ℝ × Space => cnormSq (modeGrad ι G z.1 z.2)) slab :=
    fun ι => (aestronglyMeasurable_cnormSq_mat (fun ij => aestronglyMeasurable_modeGrad hm ι ij)).mono_ac slab_ac
  have hA : ∀ ι : ℤ × ℤ, periodLIntegral (fun σ y => cnormSq (modeGrad ι G σ y)) ≠ ⊤ := fun ι =>
    ne_top_of_le_ne_top hf.ne
      (hP ▸ le_tsum (fun ι : ℤ × ℤ => periodLIntegral (fun σ y => cnormSq (modeGrad ι G σ y))) ι)
  have hfun : (fun ι : ℤ × ℤ => ∫ z, cnormSq (modeGrad ι G z.1 z.2) ∂slab) =
      fun ι => (periodLIntegral (fun σ y => cnormSq (modeGrad ι G σ y))).toReal :=
    funext fun ι => (toReal_periodLIntegral (fun σ y => cnormSq (modeGrad ι G σ y)) (hms ι)
      (fun σ y => cnorm_nonneg _)).symm
  rw [hfun, hP, ENNReal.tsum_toReal_eq hA]
  exact (ENNReal.summable_toReal (hP ▸ hf.ne)).hasSum

private theorem ae_modeGrad_sub {A B : ℝ → Space → (Space →L[ℝ] Space)}
    (hA : LocallyIntegrable (fun z : ℝ × Space => A z.1 z.2) volume)
    (hB : LocallyIntegrable (fun z : ℝ × Space => B z.1 z.2) volume) :
    ∀ᵐ z ∂slab, ∀ ι : ℤ × ℤ,
      modeGrad ι (fun σ y => A σ y - B σ y) z.1 z.2 = modeGrad ι A z.1 z.2 - modeGrad ι B z.1 z.2 := by
  have h := (Coercive.Internal.ModeRotation.ae_integrable_orbit Coercive.axialRotationHolds_proof hA).and
    (Coercive.Internal.ModeRotation.ae_integrable_orbit Coercive.axialRotationHolds_proof hB)
  refine slab_ac.ae_le (h.mono fun z hz ι => ?_)
  exact Coercive.Internal.ModeRotation.modeGrad_sub hz.1 hz.2 ι

/-- The proposition `PairingModeIdentityHolds`. For measurable fields of matrices `A`, `B` on
space-time, of period one in time, with `∫₀¹ ∫ |A|²` and `∫₀¹ ∫ |B|²` finite, the series over `ξ` of
`∫₀¹ ∫ Re (modeGrad ξ A · conj (modeGrad ξ B))` converges and its sum is `∫₀¹ ∫ matInner A B`. -/
theorem pairingModeIdentity : PairingModeIdentityHolds := by
  intro A B hA hB hAp hBp hAf hBf
  have hPars := Coercive.modeSquareSumHolds_of Coercive.torusSquareSumHolds_proof Coercive.axialRotationHolds_proof
  set D : ℝ → Space → (Space →L[ℝ] Space) := fun σ y => A σ y - B σ y with hDdef
  have hD : AEStronglyMeasurable (fun z : ℝ × Space => D z.1 z.2) volume := hA.sub hB
  have hDp : IsTimePeriodic D := fun σ y => by
    show A (σ + 1) y - B (σ + 1) y = A σ y - B σ y
    rw [hAp σ y, hBp σ y]
  have hmA : AEStronglyMeasurable (fun z : ℝ × Space => matSq (A z.1 z.2)) slab :=
    (aestronglyMeasurable_matSq hA).mono_ac slab_ac
  have hmB : AEStronglyMeasurable (fun z : ℝ × Space => matSq (B z.1 z.2)) slab :=
    (aestronglyMeasurable_matSq hB).mono_ac slab_ac
  have hmD : AEStronglyMeasurable (fun z : ℝ × Space => matSq (D z.1 z.2)) slab :=
    (aestronglyMeasurable_matSq hD).mono_ac slab_ac
  have hiA := integrable_of_periodLIntegral (fun σ y => matSq (A σ y)) hmA (fun σ y => matSq_nonneg _) hAf
  have hiB := integrable_of_periodLIntegral (fun σ y => matSq (B σ y)) hmB (fun σ y => matSq_nonneg _) hBf
  have hiD : Integrable (fun z : ℝ × Space => matSq (D z.1 z.2)) slab := by
    refine ((hiA.const_mul 2).add (hiB.const_mul 2)).mono' hmD (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (matSq_nonneg _)]
    exact matSq_sub_le _ _
  have hDf : periodLIntegral (fun σ y => matSq (D σ y)) < ⊤ := by
    rw [periodLIntegral_eq_slab _ hmD]
    exact lt_top_iff_ne_top.2 ((lintegral_ofReal_ne_top_iff_integrable hmD
      (Filter.Eventually.of_forall fun z => matSq_nonneg _)).2 hiD)
  have hsA := hasSum_cnormSq_modeGrad hPars hA hAp hAf
  have hsB := hasSum_cnormSq_modeGrad hPars hB hBp hBf
  have hsD := hasSum_cnormSq_modeGrad hPars hD hDp hDf
  have hae := ae_modeGrad_sub (locallyIntegrable_of_matSq hA hAp hAf) (locallyIntegrable_of_matSq hB hBp hBf)
  have hpt : ∀ᵐ z ∂slab, ∀ ι : ℤ × ℤ,
      (cdotMat (modeGrad ι A z.1 z.2) (modeGrad ι B z.1 z.2)).re =
        (cnormSq (modeGrad ι A z.1 z.2) + cnormSq (modeGrad ι B z.1 z.2) -
          cnormSq (modeGrad ι D z.1 z.2)) / 2 := by
    filter_upwards [hae] with z hz ι
    rw [show modeGrad ι D z.1 z.2 = modeGrad ι A z.1 z.2 - modeGrad ι B z.1 z.2 from hz ι, cnormSq_mat_sub]
    ring
  have hterm : ∀ ι : ℤ × ℤ,
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (cdotMat (modeGrad ι A σ y) (modeGrad ι B σ y)).re =
        ((∫ z, cnormSq (modeGrad ι A z.1 z.2) ∂slab) + (∫ z, cnormSq (modeGrad ι B z.1 z.2) ∂slab) -
          ∫ z, cnormSq (modeGrad ι D z.1 z.2) ∂slab) / 2 := by
    intro ι
    have hiA' := integrable_cnormSq_modeGrad hPars hA hAp hAf ι
    have hiB' := integrable_cnormSq_modeGrad hPars hB hBp hBf ι
    have hiD' := integrable_cnormSq_modeGrad hPars hD hDp hDf ι
    have hq : Integrable (fun z : ℝ × Space => (cnormSq (modeGrad ι A z.1 z.2) + cnormSq (modeGrad ι B z.1 z.2) -
        cnormSq (modeGrad ι D z.1 z.2)) / 2) slab := ((hiA'.add hiB').sub hiD').div_const 2
    have hre : Integrable (fun z : ℝ × Space => (cdotMat (modeGrad ι A z.1 z.2) (modeGrad ι B z.1 z.2)).re) slab :=
      hq.congr (hpt.mono fun z h => (h ι).symm)
    calc ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (cdotMat (modeGrad ι A σ y) (modeGrad ι B σ y)).re
        = ∫ z, (cdotMat (modeGrad ι A z.1 z.2) (modeGrad ι B z.1 z.2)).re ∂slab := (integral_prod _ hre).symm
      _ = ∫ z, (cnormSq (modeGrad ι A z.1 z.2) + cnormSq (modeGrad ι B z.1 z.2) -
          cnormSq (modeGrad ι D z.1 z.2)) / 2 ∂slab := integral_congr_ae (hpt.mono fun z h => h ι)
      _ = _ := by
          have hAB : Integrable (fun z : ℝ × Space =>
              cnormSq (modeGrad ι A z.1 z.2) + cnormSq (modeGrad ι B z.1 z.2)) slab := hiA'.add hiB'
          rw [integral_div, integral_sub hAB hiD', integral_add hiA' hiB']
  have hval : ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, matInner (A σ y) (B σ y) =
      ((periodLIntegral (fun σ y => matSq (A σ y))).toReal + (periodLIntegral (fun σ y => matSq (B σ y))).toReal -
        (periodLIntegral (fun σ y => matSq (D σ y))).toReal) / 2 := by
    have hfi : ∀ σ y, matInner (A σ y) (B σ y) = (matSq (A σ y) + matSq (B σ y) - matSq (D σ y)) / 2 := by
      intro σ y
      rw [show D σ y = A σ y - B σ y from rfl, matSq_sub]
      ring
    have hq : Integrable (fun z : ℝ × Space => (matSq (A z.1 z.2) + matSq (B z.1 z.2) - matSq (D z.1 z.2)) / 2)
        slab := ((hiA.add hiB).sub hiD).div_const 2
    calc ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, matInner (A σ y) (B σ y)
        = ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (matSq (A σ y) + matSq (B σ y) - matSq (D σ y)) / 2 := by
          simp_rw [hfi]
      _ = ∫ z, (matSq (A z.1 z.2) + matSq (B z.1 z.2) - matSq (D z.1 z.2)) / 2 ∂slab :=
          (integral_prod _ hq).symm
      _ = ((∫ z, matSq (A z.1 z.2) ∂slab) + (∫ z, matSq (B z.1 z.2) ∂slab) -
          ∫ z, matSq (D z.1 z.2) ∂slab) / 2 := by
          have hAB : Integrable (fun z : ℝ × Space => matSq (A z.1 z.2) + matSq (B z.1 z.2)) slab :=
            hiA.add hiB
          rw [integral_div, integral_sub hAB hiD, integral_add hiA hiB]
      _ = _ := by
          rw [toReal_periodLIntegral _ hmA (fun σ y => matSq_nonneg _),
            toReal_periodLIntegral _ hmB (fun σ y => matSq_nonneg _),
            toReal_periodLIntegral _ hmD (fun σ y => matSq_nonneg _)]
  have hsum : HasSum (fun ι : ℤ × ℤ =>
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (cdotMat (modeGrad ι A σ y) (modeGrad ι B σ y)).re)
      (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, matInner (A σ y) (B σ y)) := by
    rw [funext hterm, hval]
    exact ((hsA.add hsB).sub hsD).div_const 2
  exact ⟨hsum.summable, hsum.tsum_eq.symm⟩

end Bridge

end CertCell

end Breakdown
