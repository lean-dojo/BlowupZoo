/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperHierarchyActiveInverse.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.HierarchyActiveNormBounds
public import Euler.Torus.Paper.HierarchyInverse

/-!
# Lemma 5.3(i): the transverse estimate for fields given only on the active interval

## Motivation

How large is a solution of the transverse equation after the activation time `t₀`, when it starts
from a nonzero value at `t₀`? Lemma 5.3(i) of the paper (Subsection 5.4, estimate (5.20)) bounds
it by that value and by the source, in the norms weighted by the size of the seed. The paper
uses this to bound the leading oscillation (Lemma 5.3(iii)) and then every oscillatory correction
of the expansion (Theorem 5.6). This module restates the estimate for launch fields that are
given only on the active slab `[t₀, T]`, as in the paper.

## The idea

At a fixed label and phase the transverse equation `Vₜ = -(Id - 2P_κ)MV + (Id - P_κ)F` is a
linear ordinary differential equation in the plane perpendicular to the wave vector `κ`. At the
origin, hypothesis (5.5) says that no solution grows faster than the seed, up to the factor `D`.
The envelope has the small radius `ℓ ≤ D⁻ᴬ`, so on it the coefficients are close to those at the
origin, and Gronwall's inequality gives the same comparison with the factor `e·D³`; the source
enters by variation of constants, as in (5.23). The comparison is a ratio of two values of the
weight `γ`, so the division by `γ` costs nothing. Derivatives in the label and in the phase are
taken through the equation: a derivative that falls on a coefficient is paid for by the small
radius, so the power of `D` is the same at every order (Lemma D.3).

## Main results

* **definition** `TorusEuler.paperHierarchyActiveVelocityNorm`: the norm `‖f‖_[n],γ` of (D.1) on
  `[t₀, T]`: the sum, over the derivatives of total order at most `n` in the three label
  directions (each with the factor `ℓ`) and in the phase (each with the factor `h`), of the
  supremum over time, label and phase of that derivative of `f/γ`.
* **definition** `TorusEuler.paperHierarchyLaunchValueNorm`: the norm `‖f(t₀)‖_[n]` of the value
  at the activation time, without the weight.
* **family** `TorusEuler.exists_paper_hierarchy_inverse_of_active_profiles`: for every parent
  and wave with the hypotheses of a step (`T ≤ 1`, the bounds (5.1) and the two conditions (5.5)
  at the origin with one number `D ≥ 2`, radius `ℓ ≤ D⁻ᴬ`, frequency `λ ≥ 1`), every order `n`
  and all smooth `V`, `F` on `[t₀, T]` with `V ⟂ κ` and
  `Vₜ = -(Id - 2P_κ)MV + (Id - P_κ)F`, such that `V(t₀)` and `F` vanish outside the envelope:
  `‖V‖_[n],γ ≤ C n · D²⁰ · (γ(t₀)⁻¹ ‖V(t₀)‖_[n] + ‖F‖_[n],γ)`, with `γ = λ^(3/4) |a(·, 0)|`
  and `h = λ^(-1/2)`. The exponent `A ≥ 30` and the constants `C n` depend only on the table `R`
  that bounds the derivatives of the parent.

## Relations

The proof combines three working results: the forward comparison on the envelope,
`TorusEuler.HierarchyTwistedProfile.exists_parentTransverseForward`, and the bounds for the
coefficients in the weighted norms,
`TorusEuler.HierarchyTwistedProfile.exists_parentTransverseCoefficientBudgets_with_unit_duration`
(both in `Euler.Torus.Hierarchy.TransverseBudgets`), with the differentiated estimate
`TorusEuler.oscillatoryVelocity_weightedWordBound_of_initial`
(`Euler.Torus.Hierarchy.OscillatoryDerivativeEstimates`). The norms are finite by
`TorusEuler.paperHierarchyActiveWord_bddAbove` (`Euler.Torus.Paper.HierarchyActiveNormBounds`).
The first part of `TorusEuler.HierarchyTwistedProfile.exists_paper_hierarchy_inverse`
(`Euler.Torus.Paper.HierarchyInverse`) is the same estimate for profiles on the whole slab
`[0, T]`, in the seminorms of the library; the two proofs run in parallel and neither statement
is derived from the other. `Euler.Torus.Paper.HierarchyUnswitchedRelay` uses the weighted norm
of this module. No other module uses the theorem: the authors' ledger lists it under Lemma 5.3,
and neither main theorem depends on it.

## What stays open

The theorem takes as inputs the record of the coefficients of the parent
(`TorusEuler.HierarchyTwistedProfile.ParentGeometry`, built by
`TorusEuler.HierarchyTwistedProfile.exists_parentGeometry_withBounds`), the two conditions (5.5)
at the origin (`TorusEuler.LocalizedAmplitude.CenterWaveOn`, proved for the first wave in
`TorusEuler.LocalizedAmplitude.firstWave_centerWaveOn` and for a later wave in
`TorusEuler.LocalizedAmplitude.exists_laterWave_centerWaveOn_threshold`), and the bounds
`|DʲU| ≤ R n · Dʲ` for the derivatives of the parent, which replace the paper's hypothesis on its
Fourier support (`TorusEuler.exists_parentVelocityJetBounds` derives them from it). The power of
`D`, which the paper leaves as an absolute exponent, is `20`. The estimate is an upper bound
only, and its constants `C n` are not computed.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace TorusEuler

open HierarchyTwistedProfile

noncomputable section

/-- The paper's spatial and phase norm weighted by the active amplitude: the norm `‖f‖_[n],γ`
of (D.1) on the active slab `[t₀, T]`. It is the sum, over the derivatives of total order at most
`n` in the three label directions, each with the factor `ℓ`, and in the phase, each with the
factor `h`, of the supremum over `[t₀, T]`, the labels and the phase of that derivative of
`f(t)/γ(t)`. The statements of Lemma 5.3(i) and of Lemma 5.5 for fields given only on `[t₀, T]`
are written in this norm. -/
def paperHierarchyActiveVelocityNorm (t₀ T ℓ h : ℝ) (n : ℕ) (γ : ℝ → ℝ)
    (f : ℝ → Vec3 × ℝ → Vec3) : ℝ :=
  hierarchyFiniteWordNorm False (hierarchyMixedDirection ℓ h) n
    (fun (t : Icc t₀ T) q => (γ t)⁻¹ • f t q)

/-- The paper's unweighted spatial and phase norm of the launch data: the norm `‖f(t₀)‖_[n]`
of (D.1) for the single time `t₀`, with the factors `ℓ` and `h` on the label and phase
derivatives and no division by `γ`. It measures the initial value in Lemma 5.3(i). -/
def paperHierarchyLaunchValueNorm (t₀ ℓ h : ℝ) (n : ℕ)
    (f : ℝ → Vec3 × ℝ → Vec3) : ℝ :=
  hierarchyFiniteWordNorm False (hierarchyMixedDirection ℓ h) n
    (fun (t : ({t₀} : Set ℝ)) q => f t q)

set_option maxHeartbeats 4400000 in
/-- Lemma 5.3(i) for smooth twisted-periodic profiles only on `[t₀, T]`.
The initial slice may be nonzero, and the solution and source need only
solve the prescribed ODE on that slab.

Statement. Given a table `R` of nonnegative numbers, there are an exponent `A ≥ 30` and constants
`C n ≥ 0` with the following property. Let `U` be a smooth periodic velocity on `[0, T]`, `T ≤ 1`,
with label flow `X` and coefficient record `d`, such that `|D_aX|`, `|(D_aX)⁻¹|` and `|∇U|` are
at most `D`, `D ≥ 2`, and `|DʲU| ≤ R n · Dʲ` for `1 ≤ j ≤ n`. Let `0 ≤ t₀ < T`, `0 < ℓ ≤ D⁻ᴬ`, let
`freq = |κ(t₀, 0)| ≥ 1`, and let `center` be a seed at the origin that satisfies the two
conditions (5.5) on `[t₀, T]` with the constant `D`. Put `h = freq^(-1/2)` and
`γ(t) = freq^(3/4) |center t|`. Let `S` be a closed set of labels within `2ℓ` of the lattice. Let
`V` and `F` be smooth on `[t₀, T]`, with `V(t₀)` and `F` of period one in the phase, invariant
under `(a, s) ↦ (a + j, s + k·j)` for `j ∈ ℤ³` and zero at the labels outside `S`, with `V`
perpendicular to `κ`, and with `Vₜ = -(Id - 2P_κ)MV + (Id - P_κ)F`. Then
`‖V‖_[n],γ ≤ C n · D²⁰ · (γ(t₀)⁻¹ ‖V(t₀)‖_[n] + ‖F‖_[n],γ)`, which is (5.20).

Use. This is the form of (5.20) for the launch data of the paper; no module of the library uses
it.

Proof. On the labels of `S` the equation is compared with the equation at the origin in a fixed
plane, where (5.5) bounds every solution against the seed; this gives the forward bound with the
factor `e·D³`. The estimate for the derivatives then follows from the bounds of the coefficients
in the weighted norms, with a single power `D²⁰`. -/
theorem exists_paper_hierarchy_inverse_of_active_profiles (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) :
    ∃ A : ℕ, 30 ≤ A ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {T t₀ D ℓ freq : ℝ} {k : Vec3} {center : ℝ → Vec3}
        {hT : 0 < T} (d : ParentGeometry hT U X k),
        T ≤ 1 → 0 ≤ t₀ → t₀ < T → 2 ≤ D → 0 < ℓ → ℓ ≤ (D ^ A)⁻¹ →
        1 ≤ freq → ‖labelWaveVector X 0 0 k t₀‖ = freq →
        IsLabelFlowOn U X (Icc 0 T) →
        ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (U t) a‖ ≤ D) →
        (∀ n j, 1 ≤ j → j ≤ n → ∀ t ∈ Icc 0 T, ∀ a,
          ‖iteratedFDeriv ℝ j (U t) a‖ ≤ R n * D ^ j) →
        LocalizedAmplitude.CenterWaveOn (fun t => fderiv ℝ (U t) (X 0 t 0))
          (fun t => labelWaveVector X 0 0 k t) center t₀ T D →
        let h := freq ^ (-1 / 2 : ℝ);
        let γ (t : ℝ) := freq ^ (3 / 4 : ℝ) * ‖center t‖;
        ∀ (n : ℕ) {S : Set Vec3}, IsClosed S →
          (∀ x ∈ S, ∃ z : Fin 3 → ℤ, ‖x - latticeVector z‖ ≤ 2 * ℓ) →
          ∀ V F : ℝ → Vec3 × ℝ → Vec3,
            ContDiffOn ℝ ∞ (Function.uncurry V) (Icc t₀ T ×ˢ univ) →
            ContDiffOn ℝ ∞ (Function.uncurry F) (Icc t₀ T ×ˢ univ) →
            (∀ a s, V t₀ (a, s + 1) = V t₀ (a, s)) →
            (∀ t ∈ Icc t₀ T, ∀ a s, F t (a, s + 1) = F t (a, s)) →
            (∀ a s (j : Fin 3 → ℤ),
              V t₀ (a + latticeVector j, s + ⟪k, latticeVector j⟫_ℝ) = V t₀ (a,s)) →
            (∀ t ∈ Icc t₀ T, ∀ a s (j : Fin 3 → ℤ),
              F t (a + latticeVector j, s + ⟪k, latticeVector j⟫_ℝ) = F t (a,s)) →
            (∀ x ∉ S, ∀ s, V t₀ (x,s) = 0) →
            (∀ t ∈ Icc t₀ T, ∀ x ∉ S, ∀ s, F t (x,s) = 0) →
            (∀ t ∈ Icc t₀ T, ∀ x s, ⟪d.oscillation.covector t x, V t (x,s)⟫_ℝ = 0) →
            (∀ t ∈ Icc t₀ T, ∀ x s,
              HasDerivWithinAt (fun u => V u (x,s))
                (affineWaveAmplitudeOperator (d.oscillation.strain t x) (d.oscillation.covector t x)
                    (V t (x,s)) +
                  oscillatoryTransverseProjection (d.oscillation.covector t x) (F t (x,s)))
                (Icc t₀ T) t) →
            paperHierarchyActiveVelocityNorm t₀ T ℓ h n γ V ≤
              C n * D ^ (20 : ℕ) * ((γ t₀)⁻¹ * paperHierarchyLaunchValueNorm t₀ ℓ h n V +
                paperHierarchyActiveVelocityNorm t₀ T ℓ h n γ F) := by
  -- the radius exponent comes from the forward comparison, the constants from the coefficients
  obtain ⟨A, hA, hForward⟩ := exists_parentTransverseForward R hR
  obtain ⟨C, hC, hBudget⟩ := exists_parentTransverseCoefficientBudgets_with_unit_duration R hR
  refine ⟨A, hA, C, hC, ?_⟩
  intro U X T t₀ D ℓ freq k center hT d hT₁ ht₀ htT hD hℓ hRadius hf hCarrier
    hX hU hper hF hG hM hjets hc h γ n S hS hRadiusS
  let I := Icc t₀ T
  let σ := freq ^ (3 / 4 : ℝ)
  let K := Real.exp 1 * D ^ (3 : ℕ)
  have hI : I ⊆ Icc 0 T := Icc_subset_Icc_left ht₀
  have ht : t₀ ∈ Icc 0 T := ⟨ht₀,htT.le⟩
  have hstart : t₀ ∈ I := ⟨le_rfl,htT.le⟩
  have hf₀ := zero_lt_one.trans_le hf
  have hγ : ContinuousOn γ I :=
    (HasDerivWithinAt.continuousOn hc.amplitude).norm.const_mul σ
  have hpos (t : ℝ) (ht' : t ∈ I) : 0 < γ t :=
    mul_pos (Real.rpow_pos_of_pos hf₀ _) (norm_pos_iff.mpr (hc.nonzero t ht').2.1)
  have hσ : 0 ≤ σ := Real.rpow_nonneg hf₀.le _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD₁ : 1 ≤ D := one_le_two.trans hD
  have hEll30 : ℓ ≤ (D ^ (30 : ℕ))⁻¹ :=
    hRadius.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hD₁ hA))
  -- on the envelope every solution in the fixed plane grows at most `e·D³` times as fast as
  -- the seed at the origin; the weight `γ` is differentiable in time
  obtain ⟨dg,hdg,_,hg,hStable⟩ :=
    hForward hT₁ ht hD hℓ.le hRadius d hX hU hper hF hG hM hjets hc
  -- bounds, in the weighted derivatives of order at most `n`, for the two maps between the
  -- fixed plane and the plane perpendicular to `κ` and for the generator of the equation
  obtain ⟨Cgen,Ccomm,CJ,CR,CA,CB,hGen,hComm,_,hNumUnit,hJ,hR',hPA,hPB,hGenWords⟩ :=
    hBudget (h := h) hT₁ ht hD₁ hℓ hEll30 hf₀ hCarrier d hX hU hper hF hG hjets n
  obtain ⟨hJs,hRs,hJt,hRJ,hJR,_⟩ :=
    d.mean.transverseCoframe_data d.oscillation ht₀
      (fun x _ ht' => d.transverseCovector_eq (hI ht') x)
  have hDeriv (t : ℝ) (ht' : t ∈ I) : HasDerivWithinAt γ (σ * dg t) I t :=
    (hg t ht').const_mul σ
  have hCdg : ContinuousOn (fun t => σ * dg t) I := continuousOn_const.mul hdg
  -- the forward comparison, with the weight `γ` in the place of the norm of the seed
  have hForwardW (a : Vec3) (ha : a ∈ S) (y : ℝ → transversePlane k)
      (hy : ∀ t ∈ I, HasDerivWithinAt y
        (fixedTransverseGenerator (d.oscillation.strain t a) (d.mean.transverseLift t a)
          (d.mean.transversePullback t a) (y t)) I t)
      (t : ℝ) (ht' : t ∈ I) (u : ℝ) (hu : u ∈ Icc t T) :
      ‖y u‖ / γ u ≤ K * (‖y t‖ / γ t) :=
    HierarchyTwistedProfile.ratio_stability_const_mul (γ := fun t => ‖center t‖) hσ (hStable a (hRadiusS a ha) y hy t ht' u hu)
  have hCJ : 0 ≤ CJ := hJ.1
  have hCR : 0 ≤ CR := hR'.1
  have hCA : 0 ≤ CA := hPA.1
  have hCB : 0 ≤ CB := hPB.1
  have hComm₀ : 0 ≤ Ccomm := (by positivity : 0 ≤ K * (T - t₀) * Cgen).trans hComm
  have hVC : 0 ≤ transverseVelocityWordConstant n 1 K Ccomm CJ CR := by
    have hword := linearODEWordFactor_nonneg hComm₀ n
    unfold transverseVelocityWordConstant
    positivity
  let count : ℝ := (hierarchyAdmissibleWords (Fin 4) n).card
  have hCountV : count * transverseVelocityWordConstant n 1 K Ccomm CJ CR ≤ C n * D ^ 20 := by
    unfold transverseSolveNormConstant at hNumUnit
    dsimp only at hNumUnit
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)).trans hNumUnit
  intro V F hVreg hFreg hVphase hFphase hVtwist hFtwist hInit hForce hTrans hODE
  -- the two terms on the right: the initial value and the source
  let I₀ := (γ t₀)⁻¹ * paperHierarchyLaunchValueNorm t₀ ℓ h n V
  let F₀ := paperHierarchyActiveVelocityNorm t₀ T ℓ h n γ F
  let S₀ : Set ℝ := {t₀}
  have hS₀ : S₀ ⊆ I := singleton_subset_iff.mpr hstart
  have hV₀ : ContDiff ℝ ∞ (V t₀) :=
    contDiffOn_univ.mp (hVreg.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun q _ => ⟨hstart, mem_univ q⟩))
  have hVconst : ContDiffOn ℝ ∞ (Function.uncurry (fun (_ : ℝ) => V t₀)) (I ×ˢ univ) :=
    hV₀.comp_contDiffOn contDiffOn_snd
  -- every weighted derivative of the initial value is bounded, so its norm bounds each of them
  have hInitFin (w : List (Fin 4)) (_ : w ∈ hierarchyAdmissibleWords (Fin 4) n) :
      BddAbove (hierarchyJetValues False (hierarchyMixedDirection ℓ h) w
        (fun (t : S₀) p => V t p)) := by
    have hb := paperHierarchyActiveWord_bddAbove (ℓ := ℓ) (h := h) (k := k)
      htT hVconst (fun _ _ => hVphase) (fun _ _ => hVtwist) hS₀ (fun _ => 1)
      (fun _ _ => (norm_one : ‖(1 : ℝ)‖ = 1).le) w
    have hSlice : (fun (t : S₀) p => V t p) = fun (_ : S₀) p => V t₀ p := by
      funext t
      have ht' : (t : ℝ) = t₀ := mem_singleton_iff.mp t.property
      change V (t : ℝ) = V t₀
      rw [ht']
    rw [hSlice]
    simpa only [one_smul] using hb
  have hInitRaw : HierarchyRelayWordBound ℓ h n (paperHierarchyLaunchValueNorm t₀ ℓ h n V)
      (fun (t : S₀) p => V t p) :=
    hierarchyRelayWordBound_of_finiteNorm hInitFin
  have hInitB : HierarchyRelayWordBound ℓ h n I₀
      (fun (_ : I) p => (γ t₀)⁻¹ • V t₀ p) := by
    have hg₀ : 0 ≤ (γ t₀)⁻¹ := inv_nonneg.mpr (hpos t₀ hstart).le
    refine ⟨mul_nonneg hg₀ hInitRaw.1, fun w hw _ q => ?_⟩
    rw [phaseOperatorWord_const_smul (D := hierarchyMixedDirection ℓ h) (fun _ => contDiff_const)
      hV₀, norm_smul_of_nonneg hg₀]
    exact mul_le_mul_of_nonneg_left (hInitRaw.2 w hw ⟨t₀, mem_singleton _⟩ q) hg₀
  -- the same for the source divided by `γ`, since `1/γ` is bounded on `[t₀, T]`
  obtain ⟨B, hB⟩ := inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT.le) hγ hpos
  have hForceB : HierarchyRelayWordBound ℓ h n F₀ (fun (t : I) p => (γ t)⁻¹ • F t p) :=
    hierarchyRelayWordBound_of_finiteNorm fun w _ =>
      paperHierarchyActiveWord_bddAbove (ℓ := ℓ) (h := h) (k := k)
        htT hFreg hFphase hFtwist (Subset.rfl : I ⊆ I) (fun t => (γ t)⁻¹) hB w
  have hMreg := d.oscillation.strain_smooth.mono (prod_mono hI (Subset.rfl : (univ : Set Vec3) ⊆ univ))
  let q (t : ℝ) (y : Vec3 × ℝ) := oscillatoryPressureSlope (d.oscillation.strain t y.1)
    (d.oscillation.covector t y.1) (F t y) (V t y)
  -- the equation in the form `Vₜ + MV + (∂ₛp) κ = F` of (5.15), with `∂ₛp` given by (5.16)
  have hEq (y : Vec3 × ℝ) (t : ℝ) (ht' : t ∈ I) :
      HasDerivWithinAt (fun u => V u y)
        (F t y - d.oscillation.strain t y.1 (V t y) - q t y • d.oscillation.covector t y.1) I t := by
    simpa only [q, ← affineWaveAmplitudeOperator_add_transverseProjection] using hODE t ht' y.1 y.2
  -- the estimate for every weighted derivative of `V/γ` of order at most `n`
  have hv := oscillatoryVelocity_weightedWordBound_of_initial (S := S ×ˢ (univ : Set ℝ))
    n htT hK hGen hComm (hS.prod isClosed_univ) hJs hRs hMreg hFreg hVreg
    (fun y hy => hInit y.1 (fun ha => hy ⟨ha,mem_univ _⟩) y.2)
    hJt hRJ hJR hEq (fun y t ht' => hTrans t ht' y.1 y.2)
    (fun y hy t ht' => hForce t ht' y.1 (fun ha => hy ⟨ha,mem_univ _⟩) y.2)
    hpos hDeriv hCdg hJ hR' hInitB hForceB
    (fun y hy => hForwardW y.1 hy.1) (fun w hw hn y _ t ht' => hGenWords w hw hn t ht' y)
  -- sum over the derivatives and collect the constants into `C n * D ^ 20`
  have hNorm := hierarchyFiniteWordNorm_sup_le hv.1 hv.2
  have hRate := HierarchyTwistedProfile.transverseVelocityWordConstant_le_unit
    (n := n) (B := I₀) (H := F₀) (r := T - t₀) (K := K)
    (by linarith) hK hComm₀ hCJ hCR hForceB.1
  calc
    _ ≤ count * _ := hNorm
    _ ≤ count * (transverseVelocityWordConstant n 1 K Ccomm CJ CR * (I₀ + F₀)) :=
      mul_le_mul_of_nonneg_left hRate (Nat.cast_nonneg _)
    _ = (count * transverseVelocityWordConstant n 1 K Ccomm CJ CR) * (I₀ + F₀) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCountV (add_nonneg hInitB.1 hForceB.1)

end

end TorusEuler
