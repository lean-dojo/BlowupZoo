/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveDensityPassagePairing
public import NavierStokes.Unforced.Cert.CoercivePassageCommon
public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormBound
public import NavierStokes.Unforced.Cert.CoercivePieceField
public import NavierStokes.Unforced.Cert.CoerciveDensityPassageLinear

/-!
# The multiplier fields of a smooth approximation converge

Along a smooth approximation `u_n` of a perturbation `v`, the multiplier fields `M_n` of the
approximants converge in `L²` over one period to a multiplier field `M` of `v`.
`Breakdown.Coercive.Internal.PieceDensityPassageMultiplier.multiplier_tendsto_of` proves
`∫₀¹∫ |M_n - M|² → 0` for admissible piece weights, under six propositions on modes, fields and
smooth perturbations. The proof uses that `M_n - M` is a multiplier field of `u_n - v` and that two
multiplier fields of the same perturbation have the same norm.
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassage` uses the convergence.

## Motivation

The gap of a perturbation contains the pairing of the right side with the multiplier field
`M`. In the passage to the limit each approximant `u_n` has its own multiplier field `M_n`,
and the pairings converge only if `M_n → M` in `L²` over one period. This module proves that
convergence for piece weights. It serves the coercive estimate of a certificate
(question `unforced`); the coercive and cell chains reach it.

## The idea

The definition of a multiplier field is linear in the perturbation: if `M₁` is a multiplier
field of the smooth perturbation `u'` and `M₂` one of `v`, then `M₁ - M₂` is a multiplier field
of `u' - v`, which is again a perturbation. A multiplier field is determined up to a field of
norm zero: the difference of two multiplier fields of the same perturbation is orthogonal to
the gradients and to the divergence-free test fields, and such a square integrable field has
norm zero by the properties of the solenoidal part. So `‖M_n - M‖` equals the norm of the
multiplier field of `u_n - v` that the existence theorem provides, and that norm is at most
`C √(c E + cμ S)` with the weighted energy `E` and the squared seminorm `S` of `u_n - v`. The
energy of the difference tends to zero by the definition of a smooth approximation, since
`|tr A|² ≤ 3 |A|²` and the weight is bounded. The seminorm of the difference tends to zero by
the theorem on the frequency seminorm along an approximation.

## Main results

* **all** `Breakdown.Coercive.Internal.PieceDensityPassageMultiplier.multiplier_tendsto_of`:
  let the piece weights be admissible, `v` a perturbation with a smooth approximation `u`, `M` a
  multiplier field of `v` and `M_n` multiplier fields of `u_n`. Under the six propositions on
  modes, fields and smooth perturbations, and with the hypotheses on the profile, the weight,
  the actuators and the right side of the passage theorem, `∫₀¹∫ |M_n - M|² → 0`.
* **all** `Breakdown.Coercive.Internal.PieceDensityPassageMultiplier.multiplier_sub`: under
  `ModeSquareSumHolds`, `ModeDerivativeHolds`, `ModeRotationHolds` and
  `SmoothPerturbationIsPerturbationHolds`, for admissible piece weights, a perturbation `v`
  and a smooth perturbation `u'`, the difference of their multiplier fields is a multiplier
  field of `u' - v` with the differences of the gradients and of the second derivatives.
* **all** `Breakdown.Coercive.Internal.PieceDensityPassageMultiplier.multiplier_norm_eq`: under
  `SolenoidalModeHolds`, two multiplier fields of the same fields `v`, `G`, `H` have the same
  norm in `L²` over one period.
* **general lemma** `Breakdown.Coercive.Internal.PieceDensityPassageMultiplier.iterated_sub`,
  `Breakdown.Coercive.Internal.PieceDensityPassageMultiplier.pairing_sub`: the iterated integral
  over one period of a difference of integrable functions, and of a difference of pairings.

## Relations

The module uses `Breakdown.Coercive.Internal.PassageCommon.difference_isPerturbation`,
`Breakdown.Coercive.PieceFieldExistsHolds`,
`Breakdown.Coercive.Internal.DensityPassage.pairing_eq_zero_of_orthogonal` and
`Breakdown.Coercive.FrequencyBound.pieceSeminormSq_tendsto_of_approximation`. The convergence
is used in `NavierStokes.Unforced.Cert.CoercivePieceDensityPassage`; the two other theorems are
used in `NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage`.

## What stays open

The convergence is for given piece weights and a given smooth approximation. Admissible
weights are a hypothesis, which a certificate supplies.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.PieceDensityPassageMultiplier

open PairingSplitInternal ModeL2Internal

/-- If `SolenoidalModeHolds` holds, two multiplier fields `M₁`, `M₂` of the same fields `v`, `G`,
`H` have the same norm in `L²` over one period. That is, `m.IsMultiplierField v G H M₁` and
`m.IsMultiplierField v G H M₂` give `periodNorm M₁ = periodNorm M₂`. `SolenoidalModeHolds` says that
every square integrable field of period one has a solenoidal part, unique almost everywhere. -/
theorem multiplier_norm_eq (hSolenoidal : SolenoidalModeHolds) {C : Type} {nE nM : ℕ} {m : PieceWeights C nE nM}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {M₁ M₂ : ℝ → Space → Space}
    (h₁ : m.IsMultiplierField v G H M₁) (h₂ : m.IsMultiplierField v G H M₂) :
    periodNorm M₁ = periodNorm M₂ := by
  have s1 : IsSquareField M₁ := ⟨h₁.1, h₁.2.1, h₁.2.2.1⟩
  have s2 : IsSquareField M₂ := ⟨h₂.1, h₂.2.1, h₂.2.2.1⟩
  have eD : (fun σ y => (1 : ℝ) • M₁ σ y + (-1 : ℝ) • M₂ σ y) = fun σ y => M₁ σ y - M₂ σ y := by
    funext σ y
    simp [sub_eq_add_neg]
  have hD : IsSquareField (fun σ y => M₁ σ y - M₂ σ y) := by
    have := square_lin s1 s2 1 (-1)
    rwa [eD] at this
  have hlin : ∀ Z, IsSquareField Z →
      periodPairing (fun σ y => M₁ σ y - M₂ σ y) Z = periodPairing M₁ Z - periodPairing M₂ Z := fun Z hZ => by
    rw [← eD, pairing_lin_left s1 s2 hZ 1 (-1)]
    ring
  have hDψ : ∀ ψ, IsPeriodicTestField ψ →
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M₁ σ y - M₂ σ y) (ψ σ y) = 0 := fun ψ hψ => by
    have := hlin ψ (testField_square hψ)
    unfold periodPairing at this
    rw [this, h₁.2.2.2.2 ψ hψ, h₂.2.2.2.2 ψ hψ, sub_self]
  have hDg : ∀ q, IsPeriodicTestPotential q →
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M₁ σ y - M₂ σ y) (gradientAt (q σ) y) = 0 := fun q hq => by
    have := hlin _ (gradient_square hq)
    unfold periodPairing at this
    rw [this, h₁.2.2.2.1 q hq, h₂.2.2.2.1 q hq, sub_self]
  have hDD := DensityPassage.pairing_eq_zero_of_orthogonal hSolenoidal hD hDψ hD hDg
  have hDM := DensityPassage.pairing_eq_zero_of_orthogonal hSolenoidal hD hDψ s2 h₂.2.2.2.1
  have hnD : periodNorm (fun σ y => M₁ σ y - M₂ σ y) ^ 2 = 0 := by
    rw [normSq_eq hD]
    rw [pairing_eq hD hD] at hDD
    simpa only [real_inner_self_eq_norm_sq] using hDD
  have hnD' : periodNorm (fun σ y => M₁ σ y - M₂ σ y) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hnD
  have hsum := normSq_add hD s2
  rw [hnD', hDM] at hsum
  have e5 : (fun σ y => (M₁ σ y - M₂ σ y) + M₂ σ y) = M₁ := by
    funext σ y
    abel
  rw [e5] at hsum
  have hsq : periodNorm M₁ ^ 2 = periodNorm M₂ ^ 2 := by linarith
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1 hsq

theorem iterated_sub {A B : ℝ → Space → ℝ}
    (hA : Integrable (fun z : ℝ × Space => A z.1 z.2) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume))
    (hB : Integrable (fun z : ℝ × Space => B z.1 z.2) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)) :
    (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (A σ y - B σ y)) =
      (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, A σ y) - ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, B σ y := by
  have hAB : Integrable (fun z : ℝ × Space => A z.1 z.2 - B z.1 z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := hA.sub hB
  rw [← integral_prod _ hA, ← integral_prod _ hB, ← integral_prod _ hAB, integral_sub hA hB]

theorem pairing_sub {A B Z : ℝ → Space → Space}
    (hA : Integrable (fun z : ℝ × Space => inner ℝ (A z.1 z.2) (Z z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume))
    (hB : Integrable (fun z : ℝ × Space => inner ℝ (B z.1 z.2) (Z z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)) :
    (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (A σ y - B σ y) (Z σ y)) =
      (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (A σ y) (Z σ y))
        - ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (B σ y) (Z σ y) := by
  simp only [inner_sub_left]
  exact iterated_sub (A := fun σ y => inner ℝ (A σ y) (Z σ y)) (B := fun σ y => inner ℝ (B σ y) (Z σ y)) hA hB

/-- If four propositions on modes and smooth perturbations hold, the difference of two multiplier
fields is a multiplier field of the difference. The propositions are `ModeSquareSumHolds`,
`ModeDerivativeHolds`, `ModeRotationHolds` and `SmoothPerturbationIsPerturbationHolds`. For
admissible piece weights `m`, a perturbation `v` with `G`, `H` and multiplier field `M₂`, and a
smooth perturbation `u'` with multiplier field `M₁`, `M₁ - M₂` is a multiplier field of `u' - v`
with `gradField u' - G` and `secondDerivField u' - H`. -/
theorem multiplier_sub (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
    (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    (W : ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio) {Γ : Set Symmetry}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hv : IsPerturbation Γ P v G H g) {u' : ℝ → Space → Space} (hu' : IsSmoothPerturbation P u')
    {M₁ M₂ : ℝ → Space → Space}
    (h₁ : m.IsMultiplierField u' (gradField u') (secondDerivField u') M₁) (h₂ : m.IsMultiplierField v G H M₂) :
    m.IsMultiplierField (fun σ y => u' σ y - v σ y) (fun σ y => gradField u' σ y - G σ y)
      (fun σ y => secondDerivField u' σ y - H σ y) (fun σ y => M₁ σ y - M₂ σ y) := by
  have hu := hSP P u' hu'
  have hD := PassageCommon.isPerturbation_sub hu hv
  have s1 : IsSquareField M₁ := ⟨h₁.1, h₁.2.1, h₁.2.2.1⟩
  have s2 : IsSquareField M₂ := ⟨h₂.1, h₂.2.1, h₂.2.2.1⟩
  have eD : (fun σ y => (1 : ℝ) • M₁ σ y + (-1 : ℝ) • M₂ σ y) = fun σ y => M₁ σ y - M₂ σ y := by
    funext σ y
    simp [sub_eq_add_neg]
  have hDs : IsSquareField (fun σ y => M₁ σ y - M₂ σ y) := by
    have := square_lin s1 s2 1 (-1)
    rwa [eD] at this
  refine ⟨h₁.1.sub h₂.1, fun σ y => ?_, hDs.2.2, fun q hq => ?_, fun ψ hψ => ?_⟩
  · show M₁ (σ + 1) y - M₂ (σ + 1) y = M₁ σ y - M₂ σ y
    rw [h₁.2.1 σ y, h₂.2.1 σ y]
  · have hg := gradient_square hq
    have i1 := integrable_inner_prod h₁.1 hg.1 h₁.2.2.1 hg.2.2
    have i2 := integrable_inner_prod h₂.1 hg.1 h₂.2.2.1 hg.2.2
    have e := pairing_sub (A := M₁) (B := M₂) (Z := fun σ y => gradientAt (q σ) y) i1 i2
    beta_reduce at e ⊢
    rw [e, h₁.2.2.2.1 q hq, h₂.2.2.2.1 q hq, sub_self]
  · have hT := Internal.Field.testField_aestronglyMeasurable hψ
    have hT2 := Internal.Field.testField_sq_lt_top hψ
    have i1 := integrable_inner_prod h₁.1 hT h₁.2.2.1 hT2
    have i2 := integrable_inner_prod h₂.1 hT h₂.2.2.1 hT2
    have hae := DensityPassageLinear.ae_period (DensityPassageLinear.ae_mode_sub hu hv)
    have key : ∀ ι : ℤ × ℤ,
        (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, PieceField.Internal.pieceIntegrand m (fun σ y => u' σ y - v σ y)
          (fun σ y => gradField u' σ y - G σ y) ψ ι σ y) =
        (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, PieceField.Internal.pieceIntegrand m u' (gradField u') ψ ι σ y)
          - ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, PieceField.Internal.pieceIntegrand m v G ψ ι σ y := by
      intro ι
      have j1 := PieceField.Internal.pieceIntegrand_integrable hPars hDer hRot m P h w ∅ W hm hu hψ ι
      have j2 := PieceField.Internal.pieceIntegrand_integrable hPars hDer hRot m P h w Γ W hm hv hψ ι
      have j3 := PieceField.Internal.pieceIntegrand_integrable hPars hDer hRot m P h w ∅ W hm hD hψ ι
      rw [← integral_prod _ j1, ← integral_prod _ j2, ← integral_prod _ j3, ← integral_sub j1 j2]
      refine integral_congr_ae ?_
      filter_upwards [hae] with z hz
      obtain ⟨e1, e2⟩ := hz ι
      unfold PieceField.Internal.pieceIntegrand
      rw [e1, e2, curlOfGrad_sub]
      simp only [cdot_sub_left, mul_sub, Complex.sub_re, Finset.sum_sub_distrib]
      ring
    have hsum := (PieceField.Internal.pieceIntegral_summable hPars hDer hRot m P h w ∅ W hm hu hψ).tsum_sub
      (PieceField.Internal.pieceIntegral_summable hPars hDer hRot m P h w Γ W hm hv hψ)
    have hE1 := h₁.2.2.2.2 ψ hψ
    have hE2 := h₂.2.2.2.2 ψ hψ
    have hH := DensityPassageLinear.secondDerivPart_sub hu hv hψ
    change _ = _ + ∑' ι : ℤ × ℤ, ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
      PieceField.Internal.pieceIntegrand m (fun σ y => u' σ y - v σ y)
        (fun σ y => gradField u' σ y - G σ y) ψ ι σ y
    change _ = _ + ∑' ι : ℤ × ℤ, ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
      PieceField.Internal.pieceIntegrand m u' (gradField u') ψ ι σ y at hE1
    change _ = _ + ∑' ι : ℤ × ℤ, ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
      PieceField.Internal.pieceIntegrand m v G ψ ι σ y at hE2
    have e := pairing_sub (A := M₁) (B := M₂) (Z := ψ) i1 i2
    beta_reduce
    rw [e, tsum_congr key, hsum, hE1, hE2, hH]
    ring

theorem multiplier_tendsto_of (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
    (hField : PieceFieldExistsHolds) (hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (_hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (_hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (_hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (_hactp : ∀ i, IsTimePeriodic (act i))
    (_hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u)
    (κ : Fin k → ℝ) (F M : ℝ → Space → Space)
    (_hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (_hFp : IsTimePeriodic F)
    (_hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (_hR : IsRightSide W act κ v G g F)
    (hMF : m.IsMultiplierField v G H M)
    (Mn : ℕ → ℝ → Space → Space)
    (hMn : ∀ n, m.IsMultiplierField (u n) (gradField (u n)) (secondDerivField (u n)) (Mn n)) :
    Tendsto (fun n => periodLIntegral (fun σ y => ‖Mn n σ y - M σ y‖ ^ 2)) atTop (𝓝 0) := by
  have hpd := fun n => PassageCommon.difference_isPerturbation hSP hv hu n
  have hex := fun n => (hField m P h w ∅ W hm hwb _ _ _ _ (hpd n)).2
  choose M' hM' hMb using hex
  have hsub := fun n => multiplier_sub hPars hDer hRot hSP m P h w W hm hv (hu.1 n) (hMn n) hMF
  have heq : ∀ n, periodNorm (fun σ y => Mn n σ y - M σ y) = periodNorm (M' n) := fun n =>
    multiplier_norm_eq hSolenoidal (hsub n) (hM' n)
  set K : ℝ := Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt w₀) ^ 2 / m.c + ratio / m.cμ) with hK
  set e : ℕ → ℝ := fun n => m.c * weightedEnergy w (fun σ y => gradField (u n) σ y - G σ y)
      (fun σ y => secondDerivField (u n) σ y - H σ y) + m.cμ * (m.seminormSq P (fun σ y => u n σ y - v σ y)).toReal with he
  have he0 : ∀ n, 0 ≤ e n := fun n =>
    add_nonneg (mul_nonneg hm.c_pos.le ENNReal.toReal_nonneg) (mul_nonneg hm.cμ_pos.le ENNReal.toReal_nonneg)
  have hb : ∀ n, periodNorm (fun σ y => Mn n σ y - M σ y) ^ 2 ≤ K ^ 2 * e n := fun n => by
    rw [heq n]
    have h1 := hMb n
    have h0 : 0 ≤ periodNorm (M' n) := Real.sqrt_nonneg _
    calc periodNorm (M' n) ^ 2 ≤ (K * Real.sqrt (e n)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = K ^ 2 * e n := by rw [mul_pow, Real.sq_sqrt (he0 n)]
  obtain ⟨Bw, hBw⟩ := hwb
  have hw0 : ∀ y, 0 ≤ w y := fun y => hm.weight_pos.le.trans (hm.weight_lower y)
  have hBw0 : 0 ≤ Bw := (hw0 0).trans (hBw 0)
  have hpn := fun n => hSP P (u n) (hu.1 n)
  have hE : Tendsto (fun n => periodLIntegral (fun σ y => ‖secondDerivTrace (secondDerivField (u n) σ y - H σ y)‖ ^ 2
      + w y * matSq (gradField (u n) σ y - G σ y))) atTop (𝓝 0) := by
    have hup : Tendsto (fun n => ENNReal.ofReal 3 * periodLIntegral (fun σ y => secondDerivSq (secondDerivField (u n) σ y - H σ y))
        + ENNReal.ofReal Bw * periodLIntegral (fun σ y => matSq (gradField (u n) σ y - G σ y))) atTop (𝓝 0) := by
      have := (ENNReal.Tendsto.const_mul hu.2.2.1 (Or.inr (ENNReal.ofReal_ne_top (r := 3)))).add
        (ENNReal.Tendsto.const_mul hu.2.1 (Or.inr (ENNReal.ofReal_ne_top (r := Bw))))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le) fun n => ?_
    have m1 : AEMeasurable (fun z : ℝ × Space => 3 * secondDerivSq (secondDerivField (u n) z.1 z.2 - H z.1 z.2)) volume :=
      ((PassageLimit.continuous_secondDerivSq.comp_aestronglyMeasurable
        ((hpn n).measurable_secondDeriv.sub hv.measurable_secondDeriv)).aemeasurable).const_mul 3
    have m2 : AEMeasurable (fun z : ℝ × Space => Bw * matSq (gradField (u n) z.1 z.2 - G z.1 z.2)) volume :=
      ((continuous_entrySq.comp_aestronglyMeasurable
        ((hpn n).measurable_gradient.sub hv.measurable_gradient)).aemeasurable).const_mul Bw
    calc periodLIntegral (fun σ y => ‖secondDerivTrace (secondDerivField (u n) σ y - H σ y)‖ ^ 2
          + w y * matSq (gradField (u n) σ y - G σ y))
        ≤ periodLIntegral (fun σ y => 3 * secondDerivSq (secondDerivField (u n) σ y - H σ y)
          + Bw * matSq (gradField (u n) σ y - G σ y)) := periodLIntegral_mono fun σ y =>
            add_le_add (secondTrace_sq_le _)
              (mul_le_mul_of_nonneg_right (hBw y) (matSq_nonneg _))
      _ = periodLIntegral (fun σ y => 3 * secondDerivSq (secondDerivField (u n) σ y - H σ y))
          + periodLIntegral (fun σ y => Bw * matSq (gradField (u n) σ y - G σ y)) :=
          PassageLimit.periodLIntegral_add (f := fun σ y => 3 * secondDerivSq (secondDerivField (u n) σ y - H σ y))
            (g := fun σ y => Bw * matSq (gradField (u n) σ y - G σ y)) m1 m2
            (fun σ y => mul_nonneg (by norm_num) (PassageLimit.secondDerivSq_nonneg _))
            (fun σ y => mul_nonneg hBw0 (matSq_nonneg _))
      _ ≤ _ := add_le_add (periodLIntegral_le_mul (by norm_num) fun σ y => le_refl _)
          (periodLIntegral_le_mul hBw0 fun σ y => le_refl _)
  have hEr : Tendsto (fun n => weightedEnergy w (fun σ y => gradField (u n) σ y - G σ y)
      (fun σ y => secondDerivField (u n) σ y - H σ y)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
    simpa [Function.comp_def, weightedEnergy] using this
  obtain ⟨Bm, hBm⟩ := hm.mu_decay
  have hS := (FrequencyBound.pieceSeminormSq_tendsto_of_approximation m hPars hDer hRot hSP hv
    hm.period_pos hm.mu_wt_nonneg (fun β y => ⟨(hBm β y).1, (hBm β y).2.1⟩)
    (fun β => let ⟨_, hK⟩ := hm.mu_increment β; hK.continuous.measurable) hu).1
  have hSr : Tendsto (fun n => (m.seminormSq P (fun σ y => u n σ y - v σ y)).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hS
    simpa [Function.comp_def] using this
  have hEt : Tendsto e atTop (𝓝 0) := by
    have := (hEr.const_mul m.c).add (hSr.const_mul m.cμ)
    simpa [he] using this
  have hKt : Tendsto (fun n => ENNReal.ofReal (K ^ 2 * e n)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hEt.const_mul (K ^ 2))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hKt (fun _ => zero_le) fun n => ?_
  have hfin := (hsub n).2.2.1
  have hL : periodLIntegral (fun σ y => ‖Mn n σ y - M σ y‖ ^ 2) =
      ENNReal.ofReal (periodNorm (fun σ y => Mn n σ y - M σ y) ^ 2) := by
    unfold periodNorm
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]
  rw [hL]
  exact ENNReal.ofReal_le_ofReal (hb n)

end Internal.PieceDensityPassageMultiplier

end Coercive

end Breakdown
