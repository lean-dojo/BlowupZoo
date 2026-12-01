/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperHierarchyInverse.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ParentSeedJetBudgets
public import Euler.Torus.Hierarchy.TransverseBudgets

/-!
# Lemma 5.3: the seed on the envelope, the transverse inverse, and the size of the wave

## Motivation

How large are the seed on the envelope, a solution of the transverse equation and the wave?
Lemma 5.3 of the paper (Subsection 5.4) collects what the expansion needs to know about the
transverse equation `Vₜ + MV + κ ∂ₛ𝗽 = f`, `κ·V = 0`, over a parent. On the envelope the seed stays
within a factor two of its value at the origin and `κ·Ma > 0`, which is (5.19). A solution on
`[t₀, T]` is bounded by its value at `t₀` and by its source, (5.20). The solution from zero data
and its pressure are bounded by the source, (5.21). The leading oscillation has size
`λ^(-5/4)`, (5.22). The second and third bounds are the inverse that every level of the
expansion uses, and the last starts the induction of Theorem 5.6.

## The idea

At a fixed label and phase the transverse equation is the linear ordinary differential equation
`Vₜ = -(Id - 2P_κ)MV + (Id - P_κ)f` in the plane perpendicular to `κ`. Hypothesis (5.5) says that
at the origin no solution grows faster than the seed, up to the factor `D`. On the envelope of
radius `ℓ ≤ D⁻ᴬ` the coefficients are close to those at the origin, and Gronwall's inequality in
coordinates of a fixed plane gives the same comparison with the factor `e·D³`. The comparison is
a ratio of values of `γ`, so the weight costs nothing. Derivatives are taken through the
equation, and a derivative on a coefficient is paid for by the radius; so one power of `D`
serves all orders. The pressure is the phase primitive of `(κ·f - 2κ·MV)/|κ|²`, which gains
the factor `λ⁻¹`. The leading oscillation is the envelope times the seed times the profile
`F_h`: the seed has size `λ^(-3/4) γ` and the profile `h = λ^(-1/2)`.

## Main results

* **family** `TorusEuler.HierarchyTwistedProfile.exists_paper_hierarchy_inverse`: Lemma 5.3(i)
  and (ii). For every parent and wave with the hypotheses of a step (`T ≤ 1`, (5.1) and (5.5)
  with one `D ≥ 2`, `ℓ ≤ D⁻ᴬ`, `λ ≥ 1`), every order `n` and every closed set `S` of labels within
  `2ℓ` of the lattice: (i) profiles `V`, `F` with `V ⟂ κ` and
  `Vₜ = -(Id - 2P_κ)MV + (Id - P_κ)F` on `[t₀, T]`, `V(t₀)` and `F` zero outside `S`, satisfy
  `‖V‖_[n],γ ≤ C n · D²⁰ · (γ(t₀)⁻¹ ‖V(t₀)‖_[n] + ‖F‖_[n],γ)`; (ii) for a source `F` of phase
  average zero that vanishes before `t₀` and outside `S`, the solution from zero data and its
  pressure satisfy `‖V‖_[n],γ + λ ‖𝗽‖_[n],γ ≤ C n · D²⁰ · ‖F‖_[n],γ`.
* **all** `TorusEuler.LocalizedAmplitude.paper_hierarchy_near_seed`: for every seed on an
  envelope (`TorusEuler.LocalizedAmplitude.SeedOn`), every `t ∈ [t₀, T]` and every label with
  `|a| ≤ 2ℓ`: `|a(t, a)| ≤ 2 |a(t, 0)|` and `κ·Ma > 0` at `(t, a)`. This is (5.19).
* **family** `TorusEuler.LocalizedAmplitude.exists_paper_hierarchy_leading`: Lemma 5.3(iii). For
  every parent and wave as above and every smooth seed on the envelope, at each order `n` the
  leading oscillation `A_1 = g a F_h` and its pressure, without the switch, satisfy
  `‖A_1‖_[n],γ + λ ‖𝗽[A_1]‖_[n],γ ≤ C · D²⁰ λ^(-5/4)` on `[t₀, T]`.
* **definition** `TorusEuler.HierarchyTwistedProfile.hierarchyLaunchSeminorm`: the norm
  `‖V(t₀)‖_[n]` of the value of a profile at the activation time.

## Relations

Parts (i) and (ii) combine `TorusEuler.HierarchyTwistedProfile.exists_parentTransverseForward`
and
`TorusEuler.HierarchyTwistedProfile.exists_parentTransverseCoefficientBudgets_with_unit_duration`
(`Euler.Torus.Hierarchy.TransverseBudgets`) with
`TorusEuler.oscillatoryVelocity_weightedWordBound_of_initial`
(`Euler.Torus.Hierarchy.OscillatoryDerivativeEstimates`) for (i) and with the bound of the
selected solve `TorusEuler.HierarchyTwistedProfile.solveTransverse`
(`Euler.Torus.Hierarchy.TwistedSolves`, `Euler.Torus.Hierarchy.TransverseNorms`) for (ii).
`paper_hierarchy_near_seed` reads two clauses of the record `SeedOn`
(`Euler.Torus.Amplification.LocalizedSeed`). Part (iii) is
`TorusEuler.LocalizedAmplitude.exists_parent_seed_leadingScaledJetBounds`
(`Euler.Torus.Hierarchy.ParentSeedJetBudgets`) rewritten in the norms of (D.1).
`Euler.Torus.Paper.HierarchyActiveInverse` proves (i) again for fields that are given only on
`[t₀, T]` and uses the two auxiliary lemmas of this module,
`TorusEuler.HierarchyTwistedProfile.ratio_stability_const_mul` and
`TorusEuler.HierarchyTwistedProfile.transverseVelocityWordConstant_le_unit`. No other module
uses the three theorems: the authors' ledger lists them under Lemma 5.3, and the main theorems
use the working results directly.

## What stays open

The two conditions (5.5) at the origin (`TorusEuler.LocalizedAmplitude.CenterWaveOn`), the seed
(`SeedOn`, built by `TorusEuler.LocalizedAmplitude.exists_seedOn_of_parent_bounds`) and the
bounds `|DʲU| ≤ R n · Dʲ` for the derivatives of the parent are hypotheses; the last replace the
paper's hypothesis on the Fourier support of the parent, from which
`TorusEuler.exists_parentVelocityJetBounds` derives them. The power of `D`, an absolute exponent
in the paper, is `20` in all three bounds, and the radius exponent is some `A ≥ 30`. In (ii) the
solution is the one that the library selects, from zero data at time zero. The constants
`C n` are not computed.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

/-- The Appendix D norm of the launch slice, with no amplitude weight: the seminorm
`‖V(t₀)‖_[n]` of (D.1) on profiles, taken at the single time `t₀ ∈ [0, T]`, with the factor `ℓ` on
each label derivative and `h` on each phase derivative. It measures the initial value in
Lemma 5.3(i). -/
def hierarchyLaunchSeminorm {T t₀ : ℝ} {k : Vec3} (hT : 0 < T) (ht₀ : t₀ ∈ Icc 0 T)
    (ℓ h : ℝ) (n : ℕ) : Seminorm ℝ (HierarchyTwistedProfile T k Vec3) :=
  boundedWeightSeminorm False ℓ h n hT (singleton_subset_iff.mpr ht₀)
    (fun _ => 1) (show ∀ t ∈ ({t₀} : Set ℝ), ‖(1 : ℝ)‖ ≤ 1 by simp)

set_option maxHeartbeats 2000000 in
private theorem launch_wordBound {T t₀ : ℝ} {k : Vec3} (hT : 0 < T) (ht₀ : t₀ ∈ Icc 0 T)
    {γ : ℝ → ℝ} (hγ : 0 < γ t₀) (ℓ h : ℝ) (n : ℕ) (V : HierarchyTwistedProfile T k Vec3) :
    HierarchyRelayWordBound ℓ h n ((γ t₀)⁻¹ * hierarchyLaunchSeminorm hT ht₀ ℓ h n V)
      (fun (_ : Icc t₀ T) p => (γ t₀)⁻¹ • V.val.val.val (t₀,p)) := by
  have hS : ({t₀} : Set ℝ) ⊆ Icc 0 T := singleton_subset_iff.mpr ht₀
  have h₁ : ∀ t ∈ ({t₀} : Set ℝ), ‖(1 : ℝ)‖ ≤ 1 := by simp
  have hNorm : HierarchyRelayWordBound ℓ h n (hierarchyLaunchSeminorm hT ht₀ ℓ h n V)
      (weightedSlices ({t₀} : Set ℝ) (fun _ => 1) V) := by
    unfold hierarchyLaunchSeminorm
    rw [boundedWeightSeminorm_apply]
    refine hierarchyRelayWordBound_of_finiteNorm
      (f := weightedSlices ({t₀} : Set ℝ) (fun _ => 1) V) (ℓ := ℓ) (h := h) (n := n) ?_
    intro w _
    change BddAbove (hierarchyJetValues False (hierarchyMixedDirection ℓ h) w
      (fun (t : ({t₀} : Set ℝ)) x => (1 : ℝ) • V.val.val.val ((t : ℝ), x)))
    exact hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h False w V hS (fun _ => 1) h₁
  have hV : ContDiff ℝ ∞ (fun p : Vec3 × ℝ => V.val.val.val (t₀,p)) :=
    HierarchySmoothProfile.contDiff_labelPhase_slice V.val.val ht₀
  refine ⟨mul_nonneg (inv_nonneg.mpr hγ.le) (apply_nonneg _ _), fun w hw _ p => ?_⟩
  have hb := hNorm.2 w hw ⟨t₀, mem_singleton _⟩ p
  change ‖phaseOperatorWord (hierarchyMixedDirection ℓ h) w
    (fun q => (1 : ℝ) • V.val.val.val (t₀,q)) p‖ ≤ _ at hb
  simp only [one_smul] at hb
  rw [phaseOperatorWord_const_smul (D := hierarchyMixedDirection ℓ h) (fun _ => contDiff_const) hV, norm_smul_of_nonneg (inv_nonneg.mpr hγ.le)]
  exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hγ.le)

/-- A constant rescaling of the amplitude weight preserves forward stability: if
`x / γ(t) ≤ K · y / γ(u)`, then the same holds with `c γ` in the place of `γ`, for `c ≥ 0`. It
passes the forward comparison from the weight `|a(·, 0)|` to `γ = λ^(3/4) |a(·, 0)|`. -/
theorem ratio_stability_const_mul {γ : ℝ → ℝ} {x y c K : ℝ} {t u : ℝ}
    (hc : 0 ≤ c) (h : x / γ t ≤ K * (y / γ u)) :
    x / (c * γ t) ≤ K * (y / (c * γ u)) := by
  calc
    _ = (x / γ t) * c⁻¹ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ (K * (y / γ u)) * c⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hc)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- A solve on an interval of length at most one has a common coefficient
for its initial-data and source bounds: for a length `r ≤ 1`, the constant of the weighted
estimate with the initial bound `B` and the source bound `H` is at most
`transverseVelocityWordConstant n 1 K Ccomm CJ CR · (B + H)`. -/
theorem transverseVelocityWordConstant_le_unit {n : ℕ} {r K Ccomm CJ CR B H : ℝ}
    (hr : r ≤ 1) (hK : 0 ≤ K) (hComm : 0 ≤ Ccomm) (hCJ : 0 ≤ CJ) (hCR : 0 ≤ CR)
    (hH : 0 ≤ H) :
    ((2 : ℝ) ^ n * CJ * (linearODEWordFactor Ccomm n *
      (K * ((2 : ℝ) ^ n * CR * B + r * ((2 : ℝ) ^ n * CR * H))))) ≤
      transverseVelocityWordConstant n 1 K Ccomm CJ CR * (B + H) := by
  have hWord := linearODEWordFactor_nonneg hComm n
  have hForce : 0 ≤ (2 : ℝ) ^ n * CR * H := by positivity
  calc
    _ ≤ (2 : ℝ) ^ n * CJ * (linearODEWordFactor Ccomm n *
        (K * ((2 : ℝ) ^ n * CR * B + 1 * ((2 : ℝ) ^ n * CR * H)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr hForce)) hK)
        hWord) (by positivity)
    _ = _ := by unfold transverseVelocityWordConstant; ring

set_option maxHeartbeats 4000000 in
/-- Lemma 5.3(i)–(ii) (cc:uf:tower:lem:inverse) for arbitrary smooth
supported launch data and for the selected zero-start transverse solve.
The frequency-weighted active seminorms are the actual Appendix D norms.

Statement. Given a table `R ≥ 0`, there are an exponent `A ≥ 30` and constants `C n ≥ 0` with the
following property. Let `U` be a smooth periodic velocity on `[0, T]`, `T ≤ 1`, with label flow `X`
and coefficient record `d`, such that `|D_aX|`, `|(D_aX)⁻¹|`, `|∇U| ≤ D`, `D ≥ 2`, and
`|DʲU| ≤ R n · Dʲ` for `1 ≤ j ≤ n`. Let `0 ≤ t₀ < T`, `0 < ℓ ≤ D⁻ᴬ`, `freq = |κ(t₀, 0)| ≥ 1`, and
let `center` satisfy the two conditions (5.5) on `[t₀, T]` with the constant `D`. Put
`h = freq^(-1/2)` and `γ(t) = freq^(3/4) |center t|`, and let `S` be a closed set of labels within
`2ℓ` of the lattice. Then, in the norms of (D.1) of order `n`:
(i) if the profiles `V`, `F` satisfy `Vₜ = -(Id - 2P_κ)MV + (Id - P_κ)F` and `V ⟂ κ` on `[t₀, T]`,
and `V(t₀)` and `F` vanish at the labels outside `S`, then
`‖V‖_[n],γ ≤ C n · D²⁰ · (γ(t₀)⁻¹ ‖V(t₀)‖_[n] + ‖F‖_[n],γ)`, which is (5.20);
(ii) if `F` has phase average zero and vanishes at the times before `t₀` and at the labels
outside `S`, then the selected solution `V` of the transverse equation with `V(0) = 0` and its
pressure `𝗽` satisfy `‖V‖_[n],γ + freq ‖𝗽‖_[n],γ ≤ C n · D²⁰ · ‖F‖_[n],γ`, which is (5.21).

Use. These are the two forms of the transverse inverse in Lemma 5.3; the expansion applies (ii)
at every level.

Proof. The forward comparison on the labels of `S`, with the factor `e·D³`, and the bounds for
the coefficients in the weighted norms give (i) through the estimate for the differentiated
equation. Part (ii) is the bound of the selected solve, with the same two inputs. -/
theorem exists_paper_hierarchy_inverse (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) :
    ∃ A : ℕ, 30 ≤ A ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {T t₀ D ℓ freq : ℝ} {k : Vec3} {center : ℝ → Vec3}
        {hT : 0 < T} (d : ParentGeometry hT U X k),
        T ≤ 1 → (ht₀ : 0 ≤ t₀) → (htT : t₀ < T) → 2 ≤ D → 0 < ℓ → ℓ ≤ (D ^ A)⁻¹ →
        (hf : 1 ≤ freq) → ‖labelWaveVector X 0 0 k t₀‖ = freq →
        IsLabelFlowOn U X (Icc 0 T) →
        ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (U t) a‖ ≤ D) →
        (∀ n j, 1 ≤ j → j ≤ n → ∀ t ∈ Icc 0 T, ∀ a,
          ‖iteratedFDeriv ℝ j (U t) a‖ ≤ R n * D ^ j) →
        (hc : LocalizedAmplitude.CenterWaveOn (fun t => fderiv ℝ (U t) (X 0 t 0))
          (fun t => labelWaveVector X 0 0 k t) center t₀ T D) →
        let h := freq ^ (-1 / 2 : ℝ);
        let γ (t : ℝ) := freq ^ (3 / 4 : ℝ) * ‖center t‖;
        let hγ := (HasDerivWithinAt.continuousOn hc.amplitude).norm.const_mul (freq ^ (3 / 4 : ℝ));
        let hpos := fun t ht => mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hf) _)
          (norm_pos_iff.mpr (hc.nonzero t ht).2.1);
        ∀ (n : ℕ) {S : Set Vec3}, IsClosed S →
          (∀ x ∈ S, ∃ z : Fin 3 → ℤ, ‖x - latticeVector z‖ ≤ 2 * ℓ) →
          let W := amplitudeSeminorm (E := Vec3) (k := k) False ℓ h n hT ht₀ htT.le γ hγ hpos;
          let P := amplitudeSeminorm (E := ℝ) (k := k) False ℓ h n hT ht₀ htT.le γ hγ hpos;
          let N := hierarchyLaunchSeminorm (k := k) hT ⟨ht₀,htT.le⟩ ℓ h n;
          (∀ V F : HierarchyTwistedProfile T k Vec3,
            (∀ x ∉ S, ∀ s, V.val.val.val (t₀,x,s) = 0) →
            (∀ t ∈ Icc t₀ T, ∀ x ∉ S, ∀ s, F.val.val.val (t,x,s) = 0) →
            (∀ t ∈ Icc t₀ T, ∀ x s,
              ⟪d.oscillation.covector t x, V.val.val.val (t,x,s)⟫_ℝ = 0) →
            (∀ t ∈ Icc t₀ T, ∀ x s,
              HasDerivWithinAt (fun u => V.val.val.val (u,x,s))
                (affineWaveAmplitudeOperator (d.oscillation.strain t x) (d.oscillation.covector t x)
                  (V.val.val.val (t,x,s)) +
                  oscillatoryTransverseProjection (d.oscillation.covector t x) (F.val.val.val (t,x,s)))
                (Icc t₀ T) t) →
            W V ≤ C n * D ^ (20 : ℕ) * ((γ t₀)⁻¹ * N V + W F)) ∧
          (∀ F : HierarchyTwistedProfile T k Vec3,
            (hMean : (twistedHierarchyOperators hT d.inverse d.strain d.covector).average F = 0) →
            (∀ t ∈ Icc 0 T, ∀ x s, t < t₀ ∨ x ∉ S → F.val.val.val (t,x,s) = 0) →
            let sol := solveTransverse hT d.inverse d.strain d.covector d.oscillation F hMean
            W sol.output.V + freq * P sol.output.p ≤ C n * D ^ (20 : ℕ) * W F) := by
  -- the radius exponent comes from the forward comparison, the constants from the coefficients
  obtain ⟨A, hA, hForward⟩ := exists_parentTransverseForward R hR
  obtain ⟨C, hC, hBudget⟩ := exists_parentTransverseCoefficientBudgets_with_unit_duration R hR
  refine ⟨A, hA, C, hC, ?_⟩
  intro U X T t₀ D ℓ freq k center hT d hT₁ ht₀ htT hD hℓ hRadius hf hCarrier
    hX hU hper hF hG hM hjets hc h γ hγ hpos n S hS hRadiusS W P N
  let I := Icc t₀ T
  let σ := freq ^ (3 / 4 : ℝ)
  let K := Real.exp 1 * D ^ (3 : ℕ)
  have hI : I ⊆ Icc 0 T := Icc_subset_Icc_left ht₀
  have ht : t₀ ∈ Icc 0 T := ⟨ht₀,htT.le⟩
  have hstart : t₀ ∈ I := ⟨le_rfl,htT.le⟩
  have hf₀ := zero_lt_one.trans_le hf
  have hσ : 0 ≤ σ := Real.rpow_nonneg hf₀.le _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD₁ : 1 ≤ D := one_le_two.trans hD
  have hEll30 : ℓ ≤ (D ^ (30 : ℕ))⁻¹ :=
    hRadius.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hD₁ hA))
  -- on the envelope every solution in the fixed plane grows at most `e·D³` times as fast as
  -- the seed at the origin
  obtain ⟨dg,hdg,_,hg,hStable⟩ :=
    hForward hT₁ ht hD hℓ.le hRadius d hX hU hper hF hG hM hjets hc
  -- bounds, in the weighted derivatives of order at most `n`, for the two maps between the
  -- fixed plane and the plane perpendicular to `κ`, for the generator and for the pressure
  obtain ⟨Cgen,Ccomm,CJ,CR,CA,CB,hGen,hComm,hNum,hNumUnit,hJ,hR',hPA,hPB,hGenWords⟩ :=
    hBudget (h := h) hT₁ ht hD₁ hℓ hEll30 hf₀ hCarrier d hX hU hper hF hG hjets n
  obtain ⟨hJs,hRs,hJt,hRJ,hJR,hκ⟩ :=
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
    ratio_stability_const_mul (γ := fun t => ‖center t‖) hσ (hStable a (hRadiusS a ha) y hy t ht' u hu)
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
  constructor
  -- part (i): a solution on `[t₀, T]` with a nonzero value at `t₀`
  · intro V F hInit hForce hTrans hODE
    let I₀ := (γ t₀)⁻¹ * N V
    let F₀ := W F
    have hinitB := launch_wordBound (γ := γ) hT ht (hpos t₀ hstart) ℓ h n V
    have hforceB := wordBound_of_amplitudeSeminorm hT ht₀ htT.le hγ hpos ℓ h n F
    have hMreg := d.oscillation.strain_smooth.mono (prod_mono hI (Subset.rfl : (univ : Set Vec3) ⊆ univ))
    let vel (t : ℝ) (q : Vec3 × ℝ) := V.val.val.val (t,q)
    let frc (t : ℝ) (q : Vec3 × ℝ) := F.val.val.val (t,q)
    let q (t : ℝ) (y : Vec3 × ℝ) := oscillatoryPressureSlope (d.oscillation.strain t y.1)
      (d.oscillation.covector t y.1) (frc t y) (vel t y)
    have hVreg : ContDiffOn ℝ ∞ (Function.uncurry vel) (I ×ˢ univ) :=
      (HierarchySmoothProfile.smooth V.val.val).mono (prod_mono hI le_rfl)
    have hFreg : ContDiffOn ℝ ∞ (Function.uncurry frc) (I ×ˢ univ) :=
      (HierarchySmoothProfile.smooth F.val.val).mono (prod_mono hI le_rfl)
    have hEq (y : Vec3 × ℝ) (t : ℝ) (ht' : t ∈ I) :
        HasDerivWithinAt (fun u => vel u y)
          (frc t y - d.oscillation.strain t y.1 (vel t y) - q t y • d.oscillation.covector t y.1) I t := by
      simpa only [q, frc, vel, ← affineWaveAmplitudeOperator_add_transverseProjection] using hODE t ht' y.1 y.2
    -- the estimate for every weighted derivative of `V/γ` of order at most `n`
    have hb := oscillatoryVelocity_weightedWordBound_of_initial (S := S ×ˢ (univ : Set ℝ))
      n htT hK hGen hComm (hS.prod isClosed_univ) hJs hRs hMreg hFreg hVreg
      (fun y hy => hInit y.1 (fun ha => hy ⟨ha,mem_univ _⟩) y.2)
      hJt hRJ hJR hEq (fun y t ht' => hTrans t ht' y.1 y.2)
      (fun y hy t ht' => hForce t ht' y.1 (fun ha => hy ⟨ha,mem_univ _⟩) y.2)
      hpos hDeriv hCdg hJ hR' hinitB hforceB
      (fun y hy => hForwardW y.1 hy.1) (fun w hw hn y hy t ht' => hGenWords w hw hn t ht' y)
    have hW := amplitudeSeminorm_le_of_wordBound hT ht₀ htT.le hγ hpos (f := V) hb
    refine hW.trans ?_
    have hRate := transverseVelocityWordConstant_le_unit (n := n) (B := I₀) (H := F₀)
      (r := T - t₀) (K := K) (by linarith) hK hComm₀ hCJ hCR (apply_nonneg W F)
    calc
      _ ≤ count * (transverseVelocityWordConstant n 1 K Ccomm CJ CR * (I₀ + F₀)) :=
        mul_le_mul_of_nonneg_left hRate (Nat.cast_nonneg _)
      _ = (count * transverseVelocityWordConstant n 1 K Ccomm CJ CR) * (I₀ + F₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCountV
        (add_nonneg (mul_nonneg (inv_nonneg.mpr (hpos _ hstart).le) (apply_nonneg N _)) (apply_nonneg W F))
  -- part (ii): the selected solution from zero data, with its pressure
  · intro F hMean hForce sol
    have hEst := sol.norm_bound d.oscillation hMean ht₀ htT hS hForce hγ hpos hDeriv hCdg
      hJs hRs hJt hRJ hJR hf₀ hK hGen hComm hκ hJ hR' hPA hPB
      (fun y hy => hForwardW y.1 hy) (fun w hw hn y _ t ht' => hGenWords w hw hn t ht' y)
    exact hEst.trans (mul_le_mul_of_nonneg_right hNum (apply_nonneg W _))

end

end TorusEuler.HierarchyTwistedProfile

namespace TorusEuler.LocalizedAmplitude

noncomputable section

/-- The size and sign on the envelope in (5.19), with the center evaluated
from the same selected seed.

Statement: for a seed `w` on the envelope of radius `ℓ`, every `t ∈ [t₀, T]` and every label `x`
with `|x| ≤ 2ℓ`, the amplitude satisfies `|a(t, x)| ≤ 2 |a(t, 0)|` and `κ·Ma > 0` at `(t, x)`. This
is the first assertion of Lemma 5.3; the sign makes the leading pressure Hessian bounded above
(Lemma 5.9). Both inequalities are clauses of the record `SeedOn`, read at the central value
`a(t, 0) = center t`. -/
theorem paper_hierarchy_near_seed
    {M : ℝ → Vec3 → Vec3 →L[ℝ] Vec3} {κ : ℝ → Vec3 → Vec3} {center : ℝ → Vec3}
    {t₀ T ℓ D C : ℝ} (w : SeedOn M κ center t₀ T ℓ D C)
    {t : ℝ} (ht : t ∈ Icc t₀ T) {x : Vec3} (hx : ‖x‖ ≤ 2 * ℓ) :
    ‖w.amplitude t x‖ ≤ 2 * ‖w.amplitude t 0‖ ∧
      0 < ⟪κ t x, M t x (w.amplitude t x)⟫_ℝ := by
  rw [show w.amplitude t 0 = center t from w.at_center ht]
  have h := w.near x hx t ht
  exact ⟨h.2.1.2, h.2.2.2.1⟩

private theorem weighted_rawNorm_le_of_scaledJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ T ℓ h c B : ℝ} {γ : ℝ → ℝ} {n : ℕ} {f : ℝ → Vec3 → ℝ → E}
    (hℓ : ℓ ≠ 0) (hh : h ≠ 0) (hc : 0 < c) (hB : 0 ≤ B)
    (hγ : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hf : ∀ t ∈ Icc t₀ T, ContDiff ℝ ∞ (Function.uncurry (f t)))
    (hJet : ∀ t ∈ Icc t₀ T, PhaseJetBound n (γ t * B)
      (scaledPhaseProfile ℓ h (fun x s => c • f t x s))) :
    c * hierarchyFiniteWordNorm False (hierarchyMixedDirection ℓ h) n
      (fun (t : Icc t₀ T) (p : Vec3 × ℝ) => (γ t)⁻¹ • f t p.1 p.2) ≤
      ((hierarchyAdmissibleWords (Fin 4) n).card : ℝ) * B := by
  let count : ℝ := (hierarchyAdmissibleWords (Fin 4) n).card
  have hNorm (w : List (Fin 4)) (hw : w ∈ hierarchyAdmissibleWords (Fin 4) n)
      (t : Icc t₀ T) (x : Vec3 × ℝ) :
      ‖phaseOperatorWord (hierarchyMixedDirection ℓ h) w
        (fun p => (γ t)⁻¹ • f t p.1 p.2) x‖ ≤ B / c := by
    have ht := hγ t t.property
    have hs := norm_hierarchyMixedWord_le_of_scaledJetBound
      ((hf t t.property).const_smul c) hℓ hh (hJet t t.property)
      w (mem_hierarchyAdmissibleWords.mp hw).1 x
    change ‖phaseOperatorWord (hierarchyMixedDirection ℓ h) w
      (fun p => c • f t p.1 p.2) x‖ ≤ _ at hs
    have hf' : ContDiff ℝ ∞ (fun p : Vec3 × ℝ => f t p.1 p.2) := hf t t.property
    rw [phaseOperatorWord_const_smul (D := hierarchyMixedDirection ℓ h)
      (fun _ => contDiff_const) hf' c w x, norm_smul_of_nonneg hc.le] at hs
    rw [phaseOperatorWord_const_smul (D := hierarchyMixedDirection ℓ h)
      (fun _ => contDiff_const) hf' (γ t)⁻¹ w x, norm_smul_of_nonneg (inv_nonneg.mpr ht.le)]
    apply (le_div_iff₀ hc).2
    calc
      _ = (γ t)⁻¹ * (c * ‖phaseOperatorWord (hierarchyMixedDirection ℓ h) w
          (fun p => f t p.1 p.2) x‖) := by ring
      _ ≤ (γ t)⁻¹ * (γ t * B) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr ht.le)
      _ = B := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  have h := hierarchyFiniteWordNorm_sup_le (div_nonneg hB hc.le) hNorm
  calc
    _ ≤ c * (count * (B / c)) := mul_le_mul_of_nonneg_left h hc.le
    _ = count * B * (c * c⁻¹) := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [mul_inv_cancel₀ hc.ne', mul_one]

set_option maxHeartbeats 2300000 in
/-- Lemma 5.3(iii) for the unswitched leading velocity and its normalized
primitive pressure on the active slab. The norm is taken in the independent
label and phase, before taking the physical graph.

Statement. Given a table `R ≥ 0`, there is an exponent `A ≥ 30` and, for each order `n`, a constant
`C ≥ 0` with the following property. Let `U` be a smooth periodic velocity on `[0, T]`, `T ≤ 1`,
with label flow `X`, such that `|D_aX|`, `|(D_aX)⁻¹| ≤ D`, `D ≥ 2`, and `|DʲU| ≤ R n · Dʲ` for
`1 ≤ j ≤ n`. Let `0 ≤ t₀ < T`, `0 < ℓ ≤ D⁻ᴬ`, `freq = |κ(t₀, 0)| ≥ 1`, let `center` satisfy (5.5)
with `D`, and let `w` be a seed on the envelope of radius `ℓ` with central value `center` that is
smooth on `[t₀, T]`. With `h = freq^(-1/2)` and `γ(t) = freq^(3/4) |center t|`, the leading
oscillation `A_1 = g a F_h` and its pressure `𝗽[A_1]` satisfy
`‖A_1‖_[n],γ + freq ‖𝗽[A_1]‖_[n],γ ≤ C · D²⁰ freq^(-5/4)` on `[t₀, T]`, which is (5.22).

Use. This is the size of level one, from which Theorem 5.6 starts.

Proof. The working estimate bounds all derivatives of the scaled profiles at each time by
`γ(t)` times the right side. Dividing by `γ(t)` and summing over the derivatives gives the two
norms; the number of derivatives of order at most `n` enters the constant. -/
theorem exists_paper_hierarchy_leading (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) :
    ∃ A : ℕ, 30 ≤ A ∧ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {T t₀ D ℓ Cseed freq : ℝ} {k : Vec3} {center : ℝ → Vec3},
        0 ≤ t₀ → t₀ < T → T ≤ 1 → 2 ≤ D → 0 < ℓ → ℓ ≤ (D ^ A)⁻¹ →
        1 ≤ freq → ‖labelWaveVector X 0 0 k t₀‖ = freq →
        IsLabelFlowOn U X (Icc 0 T) →
        ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
        (∀ n j : ℕ, 1 ≤ j → j ≤ n → ∀ t ∈ Icc 0 T, ∀ a,
          ‖iteratedFDeriv ℝ j (U t) a‖ ≤ R n * D ^ j) →
        let M (t : ℝ) (a : Vec3) := fderiv ℝ (U t) (X 0 t a);
        let κ (t : ℝ) (a : Vec3) := labelWaveVector X 0 a k t;
        CenterWaveOn (fun t => M t 0) (fun t => κ t 0) center t₀ T D →
        ∀ (w : SeedOn M κ center t₀ T ℓ D Cseed),
        let h := freq ^ (-1 / 2 : ℝ);
        w.HierarchyRegularity 0 h →
        let γ (t : ℝ) := freq ^ (3 / 4 : ℝ) * ‖center t‖;
        hierarchyFiniteWordNorm False (hierarchyMixedDirection ℓ h) n
            (fun (t : Icc t₀ T) (p : Vec3 × ℝ) => (γ t)⁻¹ • w.leading h t p.1 p.2) +
          freq * hierarchyFiniteWordNorm False (hierarchyMixedDirection ℓ h) n
            (fun (t : Icc t₀ T) (p : Vec3 × ℝ) => (γ t)⁻¹ • w.leadingPressure h t p.1 p.2) ≤
          C * D ^ (20 : ℕ) * freq ^ (-5 / 4 : ℝ) := by
  -- the bounds for all derivatives of the scaled leading profiles at each time
  obtain ⟨A,hA,hRaw⟩ := exists_parent_seed_leadingScaledJetBounds R hR
  refine ⟨A,hA,fun n => ?_⟩
  obtain ⟨C,hC,hBound⟩ := hRaw n
  let count : ℝ := (hierarchyAdmissibleWords (Fin 4) n).card
  refine ⟨2 * count * C, by positivity, ?_⟩
  intro U X T t₀ D ℓ Cseed freq k center ht₀ htT hT₁ hD hℓ hRadius hf hCarrier hX hU hper hF hG hjets
    M κ hCenter w h reg γ
  let B := C * D ^ (20 : ℕ) * freq ^ (-5 / 4 : ℝ)
  have hf₀ := zero_lt_one.trans_le hf
  have hγ (t : ℝ) (ht : t ∈ Icc t₀ T) : 0 < γ t :=
    mul_pos (Real.rpow_pos_of_pos hf₀ _) (norm_pos_iff.mpr (hCenter.nonzero t ht).2.1)
  have hB : 0 ≤ B := by unfold B; positivity
  have hslice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Vec3 → ℝ → E}
      (hs : ContDiffOn ℝ ∞ (fun x : ℝ × Vec3 × ℝ => f x.1 x.2.1 x.2.2) (Icc t₀ T ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc t₀ T) : ContDiff ℝ ∞ (Function.uncurry (f t)) :=
    contDiffOn_univ.mp (hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hV := hslice (w.contDiffOn_leading hℓ reg.phase_pos reg.phase_le_one reg.amplitude_smooth)
  have hP := hslice (w.contDiffOn_leadingPressure hℓ reg.phase_pos reg.phase_le_one reg.strain_smooth
    reg.covector_smooth reg.covector_nonzero reg.amplitude_smooth)
  have hj (t : ℝ) (ht : t ∈ Icc t₀ T) :=
    hBound ht₀ htT hT₁ hD hℓ hRadius hf hCarrier hX hU hper hF hG hjets hCenter w
      (χ := 1) (by norm_num) t ht
  -- divide by `γ(t)` and sum over the derivatives: the velocity, then `freq` times the pressure
  have hVel := weighted_rawNorm_le_of_scaledJets hℓ.ne' reg.phase_pos.ne' (c := 1) zero_lt_one hB hγ hV
    (fun t ht => (hj t ht).1)
  have hPressure := weighted_rawNorm_le_of_scaledJets hℓ.ne' reg.phase_pos.ne' hf₀ hB hγ hP
    (fun t ht => by simpa only [smul_eq_mul, one_mul] using (hj t ht).2)
  simp only [one_mul] at hVel
  exact (add_le_add hVel hPressure).trans_eq (by unfold B; ring)

end
end TorusEuler.LocalizedAmplitude
