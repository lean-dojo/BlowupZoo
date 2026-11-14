/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Modulated.Parametric
import NavierStokes.Profiles.Matching.ShapeTransition
public import NavierStokes.Profiles.Moments.ProfileMoments
public import NavierStokes.Profiles.Activation.Stocks
import PDE.Analysis.Calculus.Deriv.LinearMap
import CAS.CEGA

/-!
# Histories and moment repair for radial modulation

In the restoration step of Appendix C.2 the radial modulation changes the five radial moment
functions, and a compact five-row edit restores them. The normalized angular field is
modulated multiplicatively, so the axis germ is unchanged, and the modulation is localized to a
patch by `splice`. The history changes are `O(1/N)` in every fixed parameter derivative.
`repair_family` solves the resulting debt with a smooth coefficient curve whose jets are `O(1/N)`,
and `histories_restored` shows that beyond the repair patch the axis histories are those of the
base profile. The last section bounds the histories quantitatively throughout the repair.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition C.2: the moment errors (C.15) and their repair on the first patch
  after (A.9), which gives (C.17).
-/

public section

open NavierStokes.FiveProfileMoments (Coeff Debt)

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.ModulatedHistories

/-- Points `(X, eta)` of the radial strip. -/
abbrev Point := ℝ × ℝ
/-- Scalar fields on the strip. -/
abbrev Field := Point → ℝ

open Core (PositiveInterval)

/-- The five moment densities `(U, 2 X f, 2 X f U, U ^ 2 - X f ^ 2, f ^ 2)` at one point. -/
noncomputable def densityAt (X f U : ℝ) : Debt :=
  ![U, 2 * X * f, U * (2 * X * f), U ^ 2 - X * f ^ 2, f ^ 2]

/-- The five moment densities of the fields `f` and `U`. -/
noncomputable def density (f U : Field) (p : Point) : Debt := densityAt p.1 (f p) (U p)

/-- Each moment density of smooth fields is smooth. -/
private theorem density_contDiff (f U : Field) (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U)
    (i : Fin 5) : ContDiff ℝ ∞ (fun p ↦ density f U p i) := by
  fin_cases i
  · exact hU
  · exact (contDiff_const.mul contDiff_fst).mul hf
  · exact hU.mul ((contDiff_const.mul contDiff_fst).mul hf)
  · exact (hU.pow 2).sub (contDiff_fst.mul (hf.pow 2))
  · exact hf.pow 2

/-- The moment densities in terms of the physical angular field `sqrt (2 X) f`. -/
private theorem density_eq_physical (X f U : ℝ) (hX : 0 < X) :
    densityAt X f U =
      ![U, Real.sqrt (2 * X) * (Real.sqrt (2 * X) * f),
        U * Real.sqrt (2 * X) * (Real.sqrt (2 * X) * f),
        U ^ 2 - (Real.sqrt (2 * X) * f) ^ 2 / 2,
        (Real.sqrt (2 * X) * f) ^ 2 / (2 * X)] := by
  have hs := Real.mul_self_sqrt (show 0 ≤ 2 * X by positivity)
  ext i
  fin_cases i <;> dsimp [densityAt]
  · linear_combination (-f) * hs
  · linear_combination (-(U * f)) * hs
  · linear_combination (f ^ 2 / 2) * hs
  · rw [eq_div_iff (by positivity)]
    linear_combination (-f ^ 2) * hs

variable {a m p₁ p₂ : Point → ℝ} {K B : Set Point} (W : PositiveInterval)
  (r : ParametricModulation.TrueConeRealization a m p₁ p₂ K B) (f E U : Field)

/-- The modulated normalized angular field at frequency `N`. -/
@[expose] noncomputable def rawF (N : ℝ) (p : Point) : ℝ :=
  ParametricModulation.realizedE r f N p.1 p.2

/-- The modulated axial field at frequency `N`. -/
@[expose] noncomputable def rawU (N : ℝ) (p : Point) : ℝ :=
  ParametricModulation.realizedU r E U N p.1 p.2

/-- The modulated normalized angular field in terms of the physical field. -/
theorem rawF_physical (N X eta : ℝ) (hE : E (X, eta) = Real.sqrt (2 * X) * f (X, eta)) :
    Real.sqrt (2 * X) * rawF r f N (X, eta) = ParametricModulation.realizedE r E N X eta := by
  dsimp [rawF, ParametricModulation.realizedE, RadialModulation.modulatedE]
  rw [hE]
  ring

/-- The moment densities of the modulated family, as a function of the frequency variable. -/
noncomputable def densityFamily (z : RadialModulation.FamilyPoint) : Debt :=
  densityAt z.2.1
    (RadialModulation.angularFamily (fun X eta ↦ f (X, eta))
      (ParametricModulation.asRadialPrimitive r.angularPrimitive) z)
    (RadialModulation.axialFamily (fun X eta ↦ U (X, eta))
      (ParametricModulation.asRadialPrimitive (r.axialPrimitive E)) z)

/-- At frequency `N` the density family is the density of the modulated fields. -/
private theorem densityFamily_frequency (N X eta : ℝ) :
    densityFamily r f E U (1 / N, X, eta, N * Real.log X) =
      density (rawF r f N) (rawU r E U N) (X, eta) := by
  simp only [densityFamily, density, rawF, rawU, ParametricModulation.realizedE,
    ParametricModulation.realizedU, RadialModulation.angularFamily, RadialModulation.axialFamily,
    RadialModulation.modulatedE, RadialModulation.modulatedU, RadialModulation.phasePoint,
    div_eq_mul_inv, one_mul, mul_comm (N⁻¹)]

section Jets

variable (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
  (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
include ha hm hp₂ hf hE hU

/-- The modulated density family is smooth. -/
private theorem densityFamily_contDiff (i : Fin 5) :
    ContDiff ℝ ∞ (fun z ↦ densityFamily r f E U z i) := by
  obtain ⟨hA, hB⟩ := r.primitives_smooth E ha hm hp₂ hE
  have hAp := ParametricModulation.asRadialPrimitive_contDiff _ hA
  have hBp := ParametricModulation.asRadialPrimitive_contDiff _ hB
  have hbase : ContDiff ℝ ∞ (fun z : RadialModulation.FamilyPoint ↦ (z.2.1, z.2.2.1)) :=
    contDiff_snd.fst.prodMk contDiff_snd.snd.fst
  have hfamF : ContDiff ℝ ∞ (RadialModulation.angularFamily (fun X eta ↦ f (X, eta))
      (ParametricModulation.asRadialPrimitive r.angularPrimitive)) :=
    (hf.comp hbase).mul ((contDiff_fst.mul (hAp.comp contDiff_snd)).exp)
  have hfamU : ContDiff ℝ ∞ (RadialModulation.axialFamily (fun X eta ↦ U (X, eta))
      (ParametricModulation.asRadialPrimitive (r.axialPrimitive E))) :=
    (hU.comp hbase).add (contDiff_fst.mul (hBp.comp contDiff_snd))
  fin_cases i
  · exact hfamU
  · exact (contDiff_const.mul contDiff_snd.fst).mul hfamF
  · exact hfamU.mul ((contDiff_const.mul contDiff_snd.fst).mul hfamF)
  · exact (hfamU.pow 2).sub (contDiff_snd.fst.mul (hfamF.pow 2))
  · exact hfamF.pow 2

/-- Uniform bounds on every fixed parameter derivative of the modulated densities. -/
private theorem density_uniform_eta_jets (KX S : Set ℝ) (hKX : IsCompact KX) (hS : IsCompact S)
    (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ X ∈ KX, ∀ eta ∈ S, ∀ j ≤ q, ∀ i : Fin 5,
      |iteratedDeriv j (fun e ↦ density (rawF r f N) (rawU r E U N) (X, e) i) eta -
        iteratedDeriv j (fun e ↦ density f U (X, e) i) eta| ≤ C / N := by
  have densityFamily_periodic (eps X eta : ℝ) (i : Fin 5) :
      Function.Periodic (fun theta ↦ densityFamily r f E U (eps, X, eta, theta) i) 1 := by
    intro theta
    have h := r.primitives_periodic E ha hm hp₂ (X, eta)
    simp only [densityFamily, RadialModulation.angularFamily, RadialModulation.axialFamily,
      ParametricModulation.asRadialPrimitive, h.1 theta, h.2 theta]
  have densityFamily_zero (X eta theta : ℝ) :
      densityFamily r f E U (0, X, eta, theta) = density f U (X, eta) := by
    simp [densityFamily, RadialModulation.angularFamily, RadialModulation.axialFamily, density]
  have hone (j : Fin (q + 1)) (i : Fin 5) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
      ∀ X ∈ KX, ∀ eta ∈ S,
      |iteratedDeriv j (fun e ↦ density (rawF r f N) (rawU r E U N) (X, e) i) eta -
        iteratedDeriv j (fun e ↦ density f U (X, e) i) eta| ≤ C / N := by
    obtain ⟨C, hC, hb⟩ := RadialModulation.uniform_periodic_family_eta_jets
      (fun z ↦ densityFamily r f E U z i) (densityFamily_contDiff r f E U ha hm hp₂ hf hE hU i)
      (fun eps X eta ↦ densityFamily_periodic eps X eta i) KX S hKX hS j
    refine ⟨C, hC, ?_⟩
    intro N hN X hX eta heta
    have h := hb N hN X hX eta heta (N * Real.log X)
    simpa only [densityFamily_frequency, densityFamily_zero] using h
  choose c _ hbound using hone
  obtain ⟨C, hC⟩ := Finite.exists_le fun ji : Fin (q + 1) × Fin 5 ↦ c ji.1 ji.2
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun N hN X hX eta heta j hj i ↦ ?_⟩
  exact (hbound ⟨j, Nat.lt_succ_of_le hj⟩ i N hN X hX eta heta).trans
    (div_le_div_of_nonneg_right ((hC (_, i)).trans (le_max_left _ _)) (zero_le_one.trans hN))

/-- The change in the moment densities caused by the modulation. -/
noncomputable def densityDifference (N : ℝ) (p : Point) : Debt :=
  density (rawF r f N) (rawU r E U N) p - density f U p

/-- The density change is smooth wherever both fields are. -/
private theorem densityDifference_contDiffAt (N X eta : ℝ) (hX : X ≠ 0) (i : Fin 5) :
    ContDiffAt ℝ ∞ (fun p ↦ densityDifference r f E U N p i) (X, eta) := by
  have hgraph : ContDiffAt ℝ ∞
      (fun p : Point ↦ ((1 / N : ℝ), p.1, p.2, N * Real.log p.1)) (X, eta) :=
    contDiffAt_const.prodMk (contDiffAt_fst.prodMk
      (contDiffAt_snd.prodMk (contDiffAt_const.mul (contDiffAt_fst.log hX))))
  have hcomp :=
      (densityFamily_contDiff r f E U ha hm hp₂ hf hE hU i).contDiffAt.comp (X, eta) hgraph
  have hd : ContDiffAt ℝ ∞ (fun p : Point ↦ density (rawF r f N) (rawU r E U N) p i) (X, eta) := by
    simpa only [Function.comp_def, densityFamily_frequency, Prod.eta] using hcomp
  exact hd.sub (density_contDiff f U hf hU i).contDiffAt

/-- The change in the five histories, integrated over the patch `W` up to `X`. -/
noncomputable def historyDifference (N X eta : ℝ) : Debt :=
  fun i ↦ ∫ s in W.left..W.clamp X, densityDifference r f E U N (s, eta) i

/-- The history change is smooth in the parameter. -/
private theorem historyDifference_smooth (N X : ℝ) :
    ContDiff ℝ ∞ (historyDifference W r f E U N X) := by
  apply contDiff_pi.mpr
  intro i
  exact (ShapeTransition.smooth_parameter_interval (W.clamp_mem X).1
    (fun s hs eta ↦ densityDifference_contDiffAt r f E U ha hm hp₂ hf hE hU N s eta
      (ne_of_gt (W.left_pos.trans_le hs.1)) i)).1

/-- Each parameter derivative of each history change is `O(1/N)`. -/
private theorem historyDifference_scalar_jets (S : Set ℝ) (hS : IsCompact S) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ X : ℝ, ∀ eta ∈ S, ∀ j ≤ q, ∀ i : Fin 5,
      |iteratedDeriv j (fun e ↦ historyDifference W r f E U N X e i) eta| ≤ C / N := by
  have density_raw_slice_smooth (N X : ℝ) (i : Fin 5) :
      ContDiff ℝ ∞ (fun eta ↦ density (rawF r f N) (rawU r E U N) (X, eta) i) := by
    have hg : ContDiff ℝ ∞ (fun eta : ℝ ↦ ((1 / N : ℝ), X, eta, N * Real.log X)) :=
      contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    have h' : ContDiff ℝ ∞ (fun eta ↦ densityFamily r f E U (1 / N, X, eta, N * Real.log X) i) :=
      (densityFamily_contDiff r f E U ha hm hp₂ hf hE hU i).comp hg
    simpa only [densityFamily_frequency] using h'
  obtain ⟨C, hC, hbound⟩ := density_uniform_eta_jets r f E U ha hm hp₂ hf hE hU
    (Icc W.left W.right) S isCompact_Icc hS q
  refine ⟨C * (W.right - W.left), mul_pos hC (sub_pos.mpr W.ordered), ?_⟩
  intro N hN X eta heta j hj i
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hh := ShapeTransition.integral_jet_bound_on (W.clamp_mem X).1
    (F := fun p ↦ densityDifference r f E U N p i)
    (fun s hs e ↦ densityDifference_contDiffAt r f E U ha hm hp₂ hf hE hU N s e
      (ne_of_gt (W.left_pos.trans_le hs.1)) i) j eta (B := C / N) ?_
  · apply hh.trans
    calc
      _ ≤ (C / N) * (W.right - W.left) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (W.clamp_mem X).2 _)
          (div_nonneg hC.le hNpos.le)
      _ = _ := by ring
  · intro s hs
    have hraw := density_raw_slice_smooth N s i
    have hnom : ContDiff ℝ ∞ (fun e ↦ density f U (s, e) i) :=
      (density_contDiff f U hf hU i).comp (contDiff_const.prodMk contDiff_id)
    change |iteratedDeriv j ((fun e ↦ density (rawF r f N) (rawU r E U N) (s, e) i) -
      (fun e ↦ density f U (s, e) i)) eta| ≤ C / N
    rw [iteratedDeriv_sub (hraw.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).contDiffAt
      (hnom.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).contDiffAt]
    exact hbound N hN s ⟨hs.1.le, hs.2.trans (W.clamp_mem X).2⟩ eta heta j hj i

/-- Vector form of the `O(1/N)` bounds on the history change jets. -/
private theorem historyDifference_jets (S : Set ℝ) (hS : IsCompact S) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ X : ℝ,
      JetBounds.FiniteJetBound q (historyDifference W r f E U N X) S (C / N) := by
  obtain ⟨C, hC, hb⟩ := historyDifference_scalar_jets W r f E U ha hm hp₂ hf hE hU S hS q
  refine ⟨C, hC, ?_⟩
  intro N hN X j hj eta heta
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply (pi_norm_le_iff_of_nonneg (div_nonneg hC.le (le_trans zero_le_one hN))).mpr
  intro i
  have he := (ContinuousLinearMap.proj i).iteratedDeriv_comp_left (x := eta)
    ((historyDifference_smooth W r f E U ha hm hp₂ hf hE hU N X).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).contDiffAt
  simp only [Function.comp_def, ContinuousLinearMap.proj_apply] at he
  rw [← he]
  exact hb N hN X eta heta j hj i

end Jets

/-! ## Localization and axis histories -/

/-- The field equal to `patch` on the patch `(W.left, W.right]` and to `base` elsewhere. -/
@[expose] noncomputable def splice (W : PositiveInterval) (base patch : Field) (p : Point) : ℝ :=
  if p.1 ∈ Ioc W.left W.right then patch p else base p

/-- The splice equals the base before the patch. -/
theorem splice_eq_before (W : PositiveInterval) (base patch : Field) {p : Point}
    (hp : p.1 ≤ W.left) : splice W base patch p = base p := by cas

/-- The splice equals the base after the patch. -/
theorem splice_eq_after (W : PositiveInterval) (base patch : Field) {p : Point}
    (hp : W.right < p.1) : splice W base patch p = base p := by cas

/-- The splice equals the base wherever the two fields agree. -/
theorem splice_eq_of_eq (W : PositiveInterval) {base patch : Field} {p : Point}
    (hp : patch p = base p) : splice W base patch p = base p := by cas

/-- The splice is smooth on any open set where the two fields agree near the patch edges. -/
private theorem splice_contDiffOn (W : PositiveInterval) {base patch : Field} {Ω : Set ℝ}
    (hbase : ContDiff ℝ ∞ base)
    (hpatch : ∀ p : Point, p.1 ∈ Icc W.left W.right → ContDiffAt ℝ ∞ patch p)
    (hcollar : ∀ eta ∈ Ω, (patch =ᶠ[𝓝 (W.left, eta)] base) ∧
      (patch =ᶠ[𝓝 (W.right, eta)] base)) :
    ContDiffOn ℝ ∞ (splice W base patch) (univ ×ˢ Ω) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  by_cases hl : p.1 = W.left
  · apply hbase.contDiffAt.congr_of_eventuallyEq
    have hc := (hcollar p.2 hp.2).1
    rw [← hl] at hc
    filter_upwards [hc] with q hq
    exact splice_eq_of_eq W hq
  by_cases hr : p.1 = W.right
  · apply hbase.contDiffAt.congr_of_eventuallyEq
    have hc := (hcollar p.2 hp.2).2
    rw [← hr] at hc
    filter_upwards [hc] with q hq
    exact splice_eq_of_eq W hq
  by_cases hin : p.1 ∈ Ioo W.left W.right
  · apply (hpatch p ⟨hin.1.le, hin.2.le⟩).congr_of_eventuallyEq
    have hn : {q : Point | q.1 ∈ Ioo W.left W.right} ∈ 𝓝 p :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds hin
    filter_upwards [hn] with q hq
    exact ite_eq_left ⟨hq.1, hq.2.le⟩
  · have hout : p.1 < W.left ∨ W.right < p.1 := by grind
    apply hbase.contDiffAt.congr_of_eventuallyEq
    rcases hout with h | h
    · have hn : {q : Point | q.1 < W.left} ∈ 𝓝 p :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds h
      filter_upwards [hn] with q hq
      exact splice_eq_before W base patch hq.le
    · have hn : {q : Point | W.right < q.1} ∈ 𝓝 p :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds h
      filter_upwards [hn] with q hq
      exact splice_eq_after W base patch hq

/-- The normalized angular field modulated only on the patch `W`. -/
@[expose] noncomputable def localizedF (N : ℝ) : Field := splice W f (rawF r f N)

/-- The axial field modulated only on the patch `W`. -/
@[expose] noncomputable def localizedU (N : ℝ) : Field := splice W U (rawU r E U N)

/-- The density change of the localized fields is the density change on the patch and zero
elsewhere. -/
private theorem localized_density_difference (N X eta : ℝ) (i : Fin 5) :
    density (localizedF W r f N) (localizedU W r E U N) (X, eta) i -
      density f U (X, eta) i =
      (Ioc W.left W.right).indicator (fun s ↦ densityDifference r f E U N (s, eta) i) X := by
  by_cases hX : X ∈ Ioc W.left W.right
  · simp only [localizedF, localizedU, density, splice, hX, ite_eq_left, indicator_of_mem,
      densityDifference, Pi.sub_apply]
  · simp only [localizedF, localizedU, density, splice, hX, ite_false,
      sub_self]
    exact (indicator_of_notMem hX _).symm

/-- Integrating an indicator of the patch from `0` to `X` gives the integral over the clamped patch.
-/
private theorem integral_indicator_window (W : PositiveInterval) (F : ℝ → ℝ) {X : ℝ} (hX : 0 ≤ X) :
    (∫ s in (0 : ℝ)..X, (Ioc W.left W.right).indicator F s) =
      ∫ s in W.left..W.clamp X, F s := by
  have hset : Ioc W.left W.right ∩ Ioc 0 X = Ioc W.left (W.clamp X) := by
    by_cases hXa : X ≤ W.left
    · have hc : W.clamp X = W.left :=
        congrArg Subtype.val (projIcc_of_le_left W.ordered.le hXa)
      rw [hc, Ioc_self]
      apply eq_empty_iff_forall_notMem.mpr
      rintro s ⟨hs, hs'⟩
      exact (not_lt_of_ge (hs'.2.trans hXa)) hs.1
    · have haX : W.left ≤ X := (lt_of_not_ge hXa).le
      have hc : W.clamp X = min W.right X :=
        max_eq_right (le_min W.ordered.le haX)
      rw [hc]
      ext s
      simp only [mem_inter_iff, mem_Ioc, le_min_iff]
      constructor
      · rintro ⟨⟨ha, hb⟩, ⟨_, hX⟩⟩
        exact ⟨ha, hb, hX⟩
      · rintro ⟨ha, hb, hX⟩
        exact ⟨⟨ha, hb⟩, ⟨W.left_pos.trans ha, hX⟩⟩
  rw [intervalIntegral.integral_of_le hX, MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, hset,
    ← intervalIntegral.integral_of_le (W.clamp_mem X).1]

/-- The densities of the localized fields are interval integrable. -/
private theorem localized_density_integrable
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U) (N X eta : ℝ) (i : Fin 5) :
    IntervalIntegrable (fun s ↦ density (localizedF W r f N) (localizedU W r E U N) (s, eta) i)
      volume 0 X := by
  have hd : IntegrableOn (fun s ↦ densityDifference r f E U N (s, eta) i)
      (Icc W.left W.right) volume := ContinuousOn.integrableOn_Icc fun s hs ↦
    ((densityDifference_contDiffAt r f E U ha hm hp₂ hf hE hU N s eta
      (W.left_pos.trans_le hs.1).ne' i).continuousAt.comp (f := fun x : ℝ ↦ (x, eta))
        (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  have hi := (hd.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hnom : IntervalIntegrable (fun s ↦ density f U (s, eta) i) volume 0 X :=
    ((density_contDiff f U hf hU i).continuous.comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 X
  apply (hnom.add hi.intervalIntegrable).congr_ae
  filter_upwards with s
  linarith [localized_density_difference W r f E U N s eta i]

/-- The five axis histories `∫_0^X density`. -/
noncomputable def axisHistory (f U : Field) (p : Point) : Debt :=
  fun i ↦ ∫ s in (0 : ℝ)..p.1, density f U (s, p.2) i

/-- The axis histories of the localized fields differ from the base by the patch history change. -/
private theorem axisHistory_localized_sub
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U) (N X eta : ℝ) (hX : 0 ≤ X) :
    axisHistory (localizedF W r f N) (localizedU W r E U N) (X, eta) -
      axisHistory f U (X, eta) = historyDifference W r f E U N X eta := by
  ext i
  have hnom : IntervalIntegrable (fun s ↦ density f U (s, eta) i) volume 0 X :=
    ((density_contDiff f U hf hU i).continuous.comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 X
  have hnew := localized_density_integrable W r f E U ha hm hp₂ hf hE hU N X eta i
  change (∫ s in (0 : ℝ)..X, density (localizedF W r f N) (localizedU W r E U N) (s, eta) i) -
    (∫ s in (0 : ℝ)..X, density f U (s, eta) i) = _
  rw [← intervalIntegral.integral_sub hnew hnom]
  simp_rw [localized_density_difference]
  exact integral_indicator_window W _ hX

/-! ## A linear finite-jet bound for the nonlinear inverse -/

/-- Iterated derivatives of a composition with a continuous linear map, on a set. -/
private theorem iteratedFDeriv_comp_clm_on {F G H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : G → H} {V : Set G} (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V)
    (L : F →L[ℝ] G) {x : F} (hx : L x ∈ V) (j : ℕ) :
    iteratedFDeriv ℝ j (g ∘ L) x =
      (iteratedFDeriv ℝ j g (L x)).compContinuousLinearMap (fun _ ↦ L) := by
  have hpre := hV.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn hpre.uniqueDiffOn hx
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
  rw [iteratedFDerivWithin_of_isOpen j hpre hx,
    iteratedFDerivWithin_of_isOpen j hV hx] at he
  exact he

/-- All finite jets retain the linear smallness of the input. The proof
rescales the input and the inverse branch in opposite directions before
applying the higher chain-rule estimate. -/
private theorem smooth_solver_linear_jets {g : Coeff → Coeff} {r C : ℝ}
    (hr : 0 < r) (hC : 0 < C) (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 r))
    (hvalue : ∀ z ∈ Metric.ball (0 : Coeff) r, ‖g z‖ ≤ C * ‖z‖) (q : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℝ → Coeff), ContDiff ℝ ∞ f →
      ∀ (delta eta : ℝ), 0 < delta → delta ≤ min 1 (r / 2) →
        (∀ j ≤ q, ‖iteratedFDeriv ℝ j f eta‖ ≤ delta) →
        ∀ j ≤ q, ‖iteratedFDeriv ℝ j (g ∘ f) eta‖ ≤ K * delta := by
  obtain ⟨D, hD, hgb⟩ := FiveProfileMoments.smooth_solver_jet_bound hr hg q
  refine ⟨(q.factorial : ℝ) * (C + D), by positivity, ?_⟩
  intro f hf delta eta hd hdmax hfj j hj
  have hd1 : delta ≤ 1 := hdmax.trans (min_le_left _ _)
  have hdr : delta ≤ r / 2 := hdmax.trans (min_le_right _ _)
  have hfx : ‖f eta‖ ≤ delta := by
    simpa only [norm_iteratedFDeriv_zero] using hfj 0 (Nat.zero_le q)
  have hxclosed : f eta ∈ Metric.closedBall (0 : Coeff) (r / 2) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hfx.trans hdr
  have hxball : f eta ∈ Metric.ball (0 : Coeff) r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hfx.trans_lt (by linarith : delta < r)
  let L : Coeff →L[ℝ] Coeff := delta • ContinuousLinearMap.id ℝ Coeff
  let v : ℝ → Coeff := fun x ↦ delta⁻¹ • f x
  let G : Coeff → Coeff := g ∘ L
  let V : Set Coeff := L ⁻¹' Metric.ball 0 r
  let T : Set ℝ := v ⁻¹' V
  have hLv (x : ℝ) : L (v x) = f x := by
    simp [L, v, smul_smul, hd.ne']
  have hLnorm : ‖L‖ ≤ delta := by
    dsimp [L]
    rw [norm_smul delta (ContinuousLinearMap.id ℝ Coeff), Real.norm_of_nonneg hd.le]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Coeff)) hd.le
  have hv : ContDiff ℝ ∞ v := hf.const_smul _
  have hV : IsOpen V := Metric.isOpen_ball.preimage L.continuous
  have hT : IsOpen T := hV.preimage hv.continuous
  have hG : ContDiffOn ℝ ∞ G V := hg.comp_continuousLinearMap L
  have heta : eta ∈ T := by
    change L (v eta) ∈ Metric.ball 0 r
    rwa [hLv]
  have hinner (k : ℕ) (hk : k ≤ q) : ‖iteratedFDeriv ℝ k v eta‖ ≤ 1 := by
    dsimp [v]
    rw [iteratedFDeriv_const_smul_apply' (hf.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).contDiffAt,
      norm_smul (delta⁻¹) (iteratedFDeriv ℝ k f eta), Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    calc
      _ ≤ delta⁻¹ * delta := mul_le_mul_of_nonneg_left (hfj k hk) (inv_nonneg.mpr hd.le)
      _ = 1 := inv_mul_cancel₀ hd.ne'
  have houter (k : ℕ) (hk : k ≤ q) :
      ‖iteratedFDeriv ℝ k G (v eta)‖ ≤ (C + D) * delta := by
    by_cases hk0 : k = 0
    · subst k
      rw [norm_iteratedFDeriv_zero]
      change ‖g (L (v eta))‖ ≤ _
      rw [hLv]
      exact ((hvalue _ hxball).trans (mul_le_mul_of_nonneg_left hfx hC.le)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) hd.le)
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hp : delta ^ k ≤ delta := by
        simpa only [pow_one] using pow_le_pow_of_le_one hd.le hd1 hk1
      have he := iteratedFDeriv_comp_clm_on Metric.isOpen_ball hg L
        (x := v eta) (by rwa [hLv]) k
      change ‖iteratedFDeriv ℝ k (g ∘ L) (v eta)‖ ≤ _
      rw [he]
      calc
        _ ≤ ‖iteratedFDeriv ℝ k g (L (v eta))‖ * ∏ _ : Fin k, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ = ‖iteratedFDeriv ℝ k g (f eta)‖ * ‖L‖ ^ k := by cas
        _ ≤ D * delta ^ k := mul_le_mul (hgb k hk _ hxclosed)
          (pow_le_pow_left₀ (norm_nonneg _) hLnorm k) (pow_nonneg (norm_nonneg _) k) hD.le
        _ ≤ D * delta := mul_le_mul_of_nonneg_left hp hD.le
        _ ≤ (C + D) * delta := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hd.le
  have hchain := norm_iteratedFDerivWithin_comp_le hG hv.contDiffOn
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
    hV.uniqueDiffOn hT.uniqueDiffOn (show MapsTo v T V from fun _ hx ↦ hx) heta
    (C := (C + D) * delta) (D := 1)
    (fun k hk ↦ ?_) (fun k _ hk ↦ ?_)
  · rw [iteratedFDerivWithin_of_isOpen j hT heta] at hchain
    have heq : G ∘ v = g ∘ f := funext (fun x ↦ congrArg g (hLv x))
    rw [heq, one_pow, mul_one] at hchain
    refine hchain.trans ?_
    calc
      _ = (j.factorial : ℝ) * (C + D) * delta := by ring
      _ ≤ (q.factorial : ℝ) * (C + D) * delta :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.factorial_le hj) (add_nonneg hC.le hD.le)) hd.le
  · rw [iteratedFDerivWithin_of_isOpen k hV heta]
    exact houter k (hk.trans hj)
  · rw [iteratedFDerivWithin_of_isOpen k hT heta, one_pow]
    exact hinner k (hk.trans hj)

/-! ## Smooth localized profiles and the canonical pressure -/

/-- The localized fields are smooth on a strip around `S` and agree with the base on a neighbourhood
of the patch endpoints. -/
theorem exists_smooth_localization
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U) (S : Set ℝ) (hBK : B ⊆ K)
    (hends : ∀ eta ∈ S, (W.left, eta) ∈ B ∧ (W.right, eta) ∈ B) :
    ∃ (Ω : Set ℝ) (V : Set Point), IsOpen Ω ∧ S ⊆ Ω ∧ IsOpen V ∧ B ⊆ V ∧
      (∀ N : ℝ, ContDiffOn ℝ ∞ (localizedF W r f N) (univ ×ˢ Ω) ∧
        ContDiffOn ℝ ∞ (localizedU W r E U N) (univ ×ˢ Ω)) ∧
      (∀ N : ℝ, ∀ p ∈ V, localizedF W r f N p = f p ∧ localizedU W r E U N p = U p) := by
  obtain ⟨V, hV, hBV, hz⟩ := r.boundary_vanishing E ha hm hBK
  let Ω : Set ℝ := (fun eta ↦ (W.left, eta)) ⁻¹' V ∩ (fun eta ↦ (W.right, eta)) ⁻¹' V
  have hΩ : IsOpen Ω :=
    (hV.preimage (continuous_const.prodMk continuous_id)).inter
      (hV.preimage (continuous_const.prodMk continuous_id))
  have hSΩ : S ⊆ Ω := fun eta heta ↦ ⟨hBV (hends eta heta).1, hBV (hends eta heta).2⟩
  have heq (N : ℝ) (p : Point) (hp : p ∈ V) : rawF r f N p = f p ∧ rawU r E U N p = U p := by
    have h := hz p hp (N * Real.log p.1)
    simp only [rawF, rawU, ParametricModulation.realizedE, ParametricModulation.realizedU,
      RadialModulation.modulatedE, RadialModulation.modulatedU, RadialModulation.phasePoint,
      ParametricModulation.asRadialPrimitive, Prod.eta, h.1, h.2, zero_div, Real.exp_zero,
      mul_one, add_zero, and_self]
  refine ⟨Ω, V, hΩ, hSΩ, hV, hBV, ?_, ?_⟩
  · intro N
    have hcollar {p : Point} (hp : p ∈ V) :
        (rawF r f N =ᶠ[𝓝 p] f) ∧ (rawU r E U N =ᶠ[𝓝 p] U) :=
      ⟨eventually_of_mem (hV.mem_nhds hp) fun q hq ↦ (heq N q hq).1,
        eventually_of_mem (hV.mem_nhds hp) fun q hq ↦ (heq N q hq).2⟩
    constructor
    · refine splice_contDiffOn W hf (fun ⟨X, eta⟩ hX ↦ ?_)
        fun eta heta ↦ ⟨(hcollar heta.1).1, (hcollar heta.2).1⟩
      exact (ParametricModulation.realized_profiles_contDiffAt r f U ha hm hp₂ hf hU
        N X eta (W.left_pos.trans_le hX.1).ne').1
    · refine splice_contDiffOn W hU (fun ⟨X, eta⟩ hX ↦ ?_)
        fun eta heta ↦ ⟨(hcollar heta.1).2, (hcollar heta.2).2⟩
      exact (ParametricModulation.realized_profiles_contDiffAt r E U ha hm hp₂ hE hU
        N X eta (W.left_pos.trans_le hX.1).ne').2
  · intro N p hp
    exact ⟨splice_eq_of_eq W (heq N p hp).1, splice_eq_of_eq W (heq N p hp).2⟩

/-- The strip `univ ×ˢ Ω` as a radial domain. -/
@[expose]
noncomputable def stripDomain (Ω : Set ℝ) (hΩ : IsOpen Ω) : ProfileHistories.RadialDomain where
  carrier := univ ×ˢ Ω
  isOpen := isOpen_univ.prod hΩ
  scale_mem := fun _ hp _ _ ↦ ⟨mem_univ _, hp.2⟩

/-- The profile data on a strip built from `f`, `U` and an axis pressure `P0`. -/
@[expose] noncomputable def profiles (Ω : Set ℝ) (hΩ : IsOpen Ω) (f U : Field) (P0 : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Ω)) (hU : ContDiffOn ℝ ∞ U (univ ×ˢ Ω))
    (hP0 : ContDiffOn ℝ ∞ P0 Ω) : ProfileHistories.Profiles (stripDomain Ω hΩ) where
  f := f
  U := U
  f_smooth := hf
  U_smooth := hU
  pressure0 := P0
  pressure0_smooth := fun _ hp ↦ hP0.contDiffAt (hΩ.mem_nhds hp.2)

/-- The five history rows `(M, I, J, S, pressure)` of a profile. -/
@[expose] noncomputable def profileRows {D : ProfileHistories.RadialDomain}
    (P : ProfileHistories.Profiles D) (p : Point) : Debt :=
  ![P.M p, P.I p, P.J p, P.S p, P.pressure p]

/-- The history rows of a strip profile are its axis histories. -/
theorem profileRows_eq_axisHistory {D : ProfileHistories.RadialDomain}
    (P : ProfileHistories.Profiles D) (p : Point) :
    profileRows P p = axisHistory P.f P.U p + Pi.single 4 (P.pressure0 p.2) := by
  ext i
  fin_cases i <;>
    simp [profileRows, axisHistory, density, densityAt, ProfileHistories.Profiles.M,
      ProfileHistories.Profiles.I, ProfileHistories.Profiles.J, ProfileHistories.Profiles.S,
      ProfileHistories.Profiles.pressure, ProfileHistories.Profiles.H,
      ProfileHistories.Profiles.transportDensity, ProfileHistories.Profiles.energyDensity,
      ProfileHistories.primitive, add_comm]

/-- For two profiles with the same axis pressure, the history rows differ by the difference of their
axis histories. -/
theorem profileRows_sub {D D' : ProfileHistories.RadialDomain}
    (P : ProfileHistories.Profiles D) (Q : ProfileHistories.Profiles D')
    (hp : P.pressure0 = Q.pressure0) (p : Point) :
    profileRows P p - profileRows Q p = axisHistory P.f P.U p - axisHistory Q.f Q.U p := by
  rw [profileRows_eq_axisHistory, profileRows_eq_axisHistory, hp]
  abel

/-! ## A small five-row correction -/

/-- A map smooth on a ball agrees on the half ball with a globally smooth map. -/
private theorem smooth_extension_ball {g : Coeff → Coeff} {r : ℝ} (hr : 0 < r)
    (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 r)) :
    ∃ G : Coeff → Coeff, ContDiff ℝ ∞ G ∧ EqOn G g (Metric.ball 0 (r / 2)) := by
  obtain ⟨χ⟩ := ParametricModulation.exists_compactCutoff
    (Metric.closedBall (0 : Coeff) (r / 2)) (Metric.ball 0 r)
    (isCompact_closedBall _ _) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by linarith))
  let G : Coeff → Coeff := fun z ↦ χ.value z • g z
  refine ⟨G, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ Metric.ball (0 : Coeff) r
    · exact χ.smooth.contDiffAt.smul (hg.contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Coeff ↦ (0 : Coeff))
        z).congr_of_eventuallyEq
      filter_upwards [χ.zero_near z hz] with y hy
      change χ.value y • g y = 0
      rw [hy, zero_smul]
  · intro z hz
    change χ.value z • g z = g z
    rw [χ.one_on z (χ.contains (Metric.ball_subset_closedBall hz)), one_smul]

/-- The inverse branch is constructed once, then applied to the debt
family. The extension outside its small ball only supplies a globally smooth
coefficient curve; every asserted moment identity is inside the original branch. -/
private theorem repair_family_rate (P : PositiveInterval) (b : ℝ)
    (hb : FiveProfileMoments.GoodExponent b) (S : Set ℝ) (hS : IsCompact S)
    (A G : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G)
    (hApos : ∀ eta, 0 < A eta) (q : ℕ)
    (d : ℝ → ℝ → Debt) (hd : ∀ N, ContDiff ℝ ∞ (d N))
    (D : ℝ) (hD : 0 < D)
    (hdb : ∀ N : ℝ, 1 ≤ N → JetBounds.FiniteJetBound q (d N) S (D / N)) :
    ∃ N0 C : ℝ, 1 ≤ N0 ∧ 0 < C ∧ ∀ N : ℝ, N0 ≤ N →
      ∃ (c : ℝ → Coeff) (V : Set ℝ), ContDiff ℝ ∞ c ∧ IsOpen V ∧ S ⊆ V ∧
        (∀ eta ∈ V, FiveProfileMoments.physicalMoments P b (A eta) (G eta) (c eta) = d N eta ∧
          ∀ X : ℝ, 0 < X → 0 < FiveProfileMoments.physicalE P b (A eta) (c eta) X) ∧
        JetBounds.FiniteJetBound q c S (C / N) := by
  obtain ⟨g, r, C0, hr, hC0, hg, _, hbranch⟩ := FiveProfileMoments.exists_normalized_repair P b hb
  obtain ⟨gext, hgext, hext⟩ := smooth_extension_ball hr hg
  have hr2 : 0 < r / 2 := by positivity
  have hvalue : ∀ z ∈ Metric.ball (0 : Coeff) (r / 2), ‖gext z‖ ≤ C0 * ‖z‖ := by
    intro z hz
    rw [hext hz]
    exact (hbranch z ((Metric.ball_subset_ball (by linarith : r / 2 ≤ r)) hz)).2.1
  obtain ⟨J, hJ, hjet⟩ := smooth_solver_linear_jets hr2 hC0 hgext.contDiffOn hvalue q
  obtain ⟨B0, hB0, hnormal⟩ := FiveProfileMoments.compact_normalizedDebt_jets
    S hS hA hG (fun eta ↦ (hApos eta).ne') q
  let delta : ℝ := min 1 (r / 2 / 2)
  have hdelta : 0 < delta := lt_min zero_lt_one (by positivity)
  let N0 : ℝ := max 1 (B0 * D / delta)
  refine ⟨N0, J * (B0 * D), le_max_left _ _, by positivity, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNpos : 0 < N := zero_lt_one.trans_le hN1
  have hsmall : B0 * D / N ≤ delta := by
    apply (div_le_iff₀ hNpos).mpr
    have ht := (div_le_iff₀ hdelta).mp ((le_max_right _ _).trans hN)
    nlinarith
  let v : ℝ → Coeff := fun eta ↦ FiveProfileMoments.normalizedDebt (A eta) (G eta) (d N eta)
  have hv : ContDiff ℝ ∞ v := FiveProfileMoments.normalizedDebt_contDiff hA hG (hd N)
    (fun eta ↦ (hApos eta).ne')
  have hvb : JetBounds.FiniteJetBound q v S (B0 * D / N) := by
    convert! hnormal (d N) (hd N) (D / N) (div_nonneg hD.le hNpos.le) (hdb N hN1) using 1; ring
  let c : ℝ → Coeff := gext ∘ v
  let V : Set ℝ := v ⁻¹' Metric.ball 0 (r / 2)
  have hV : IsOpen V := Metric.isOpen_ball.preimage hv.continuous
  have hSV : S ⊆ V := by
    intro eta heta
    change ‖v eta - 0‖ < r / 2
    rw [sub_zero]
    exact (hvb.norm_le heta).trans_lt (hsmall.trans_lt (by
      dsimp [delta]
      exact (min_le_right _ _).trans_lt (by linarith)))
  refine ⟨c, V, hgext.comp hv, hV, hSV, ?_, ?_⟩
  · intro eta heta
    have hb0 := hbranch (v eta) ((Metric.ball_subset_ball (by linarith : r / 2 ≤ r)) heta)
    have hc : c eta = g (v eta) := hext heta
    constructor
    · rw [hc, FiveProfileMoments.physicalMoments_eq P b (A eta) (G eta)]
      rw [hb0.1]
      exact FiveProfileMoments.physical_normalized_debt (A eta) (G eta) (hApos eta).ne' (d N eta)
    · intro X hX
      rw [hc]
      exact mul_pos (hApos eta) (hb0.2.2.2 X hX)
  · intro j hj eta heta
    have hjb := hjet v hv (B0 * D / N) eta (div_pos (mul_pos hB0 hD) hNpos)
      hsmall (fun k hk ↦ hvb k hk eta heta) j hj
    convert! hjb using 1; ring

/-- The debt to repair: minus the history change at the right edge of the patch. -/
noncomputable def repairDebt (N eta : ℝ) : Debt := -historyDifference W r f E U N W.right eta

/-- For every large frequency `N`, a smooth family of repair coefficients solves the repair debt
near `S`, keeps the angular profile positive, and has jets of size `C / N`. -/
theorem repair_family
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    (P : PositiveInterval) (b : ℝ) (hb : FiveProfileMoments.GoodExponent b)
    (S : Set ℝ) (hS : IsCompact S) (A G : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G) (hApos : ∀ eta, 0 < A eta) (q : ℕ) :
    ∃ N0 C : ℝ, 1 ≤ N0 ∧ 0 < C ∧ ∀ N : ℝ, N0 ≤ N →
      ∃ (c : ℝ → Coeff) (V : Set ℝ), ContDiff ℝ ∞ c ∧ IsOpen V ∧ S ⊆ V ∧
        (∀ eta ∈ V, FiveProfileMoments.physicalMoments P b (A eta) (G eta) (c eta) =
            repairDebt W r f E U N eta ∧
          ∀ X : ℝ, 0 < X → 0 < FiveProfileMoments.physicalE P b (A eta) (c eta) X) ∧
        JetBounds.FiniteJetBound q c S (C / N) := by
  obtain ⟨D, hD, hdb⟩ := historyDifference_jets W r f E U ha hm hp₂ hf hE hU S hS q
  apply repair_family_rate P b hb S hS A G hA hG hApos q (repairDebt W r f E U)
    (fun N ↦ (historyDifference_smooth W r f E U ha hm hp₂ hf hE hU N W.right).neg) D hD
  intro N hN j hj eta heta
  change ‖iteratedFDeriv ℝ j (-(historyDifference W r f E U N W.right)) eta‖ ≤ _
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact hdb N hN W.right j hj eta heta

/-- Finite-jet bounds for a scalar times a vector function. -/
private theorem finiteJet_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℕ} {A : ℝ → ℝ} {c : ℝ → F} {S : Set ℝ} {B C : ℝ}
    (hA : ContDiff ℝ ∞ A) (hc : ContDiff ℝ ∞ c)
    (hAb : JetBounds.FiniteJetBound q A S B) (hcb : JetBounds.FiniteJetBound q c S C) :
    JetBounds.FiniteJetBound q (fun eta ↦ A eta • c eta) S ((2 : ℝ) ^ q * B * C) :=
  fun n hn eta heta ↦ Core.norm_iteratedFDeriv_smul_le_of_bounds hA.contDiffAt hc.contDiffAt
    (Core.natCast_le_infty n) hn (fun i hi ↦ hAb i hi eta heta) (fun i hi ↦ hcb i hi eta heta)

/-- The axial moment edit `A * u (c)` on the patch `P`. -/
@[expose] noncomputable def editU (P : PositiveInterval) (A : ℝ → ℝ)
    (c : ℝ → Coeff) (p : Point) : ℝ := A p.2 * FiveProfileMoments.u P (c p.2) p.1

/-- The angular moment edit `A * e (c)` on the patch `P`. -/
@[expose] noncomputable def editE (P : PositiveInterval) (A : ℝ → ℝ)
    (c : ℝ → Coeff) (p : Point) : ℝ := A p.2 * FiveProfileMoments.e P (c p.2) p.1

/-- The normalized angular edit `editE / sqrt (2 X)`. -/
@[expose] noncomputable def editF (P : PositiveInterval) (A : ℝ → ℝ)
    (c : ℝ → Coeff) (p : Point) : ℝ := editE P A c p / Real.sqrt (2 * p.1)

/-- The normalized angular field after the moment edit. -/
@[expose] noncomputable def applyRepairF (P : PositiveInterval) (A : ℝ → ℝ)
    (c : ℝ → Coeff) (f : Field) (p : Point) : ℝ := f p + editF P A c p

/-- The axial field after the moment edit. -/
@[expose] noncomputable def applyRepairU (P : PositiveInterval) (A : ℝ → ℝ)
    (c : ℝ → Coeff) (U : Field) (p : Point) : ℝ := U p + editU P A c p

/-- The axial edit is smooth. -/
theorem editU_contDiff (P : PositiveInterval) (A : ℝ → ℝ) (c : ℝ → Coeff)
    (hA : ContDiff ℝ ∞ A) (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (editU P A c) :=
  (hA.comp contDiff_snd).mul ((SeparatedBumps.correction_joint_contDiff P.leftHalf).comp
    ((hc.fst.comp contDiff_snd).prodMk contDiff_fst))

/-- The angular edit is smooth. -/
theorem editE_contDiff (P : PositiveInterval) (A : ℝ → ℝ) (c : ℝ → Coeff)
    (hA : ContDiff ℝ ∞ A) (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (editE P A c) :=
  (hA.comp contDiff_snd).mul ((SeparatedBumps.correction_joint_contDiff P.rightHalf).comp
    ((hc.snd.comp contDiff_snd).prodMk contDiff_fst))

/-- Both edits vanish outside the patch. -/
private theorem edits_zero_outside (P : PositiveInterval) (A : ℝ → ℝ) (c : ℝ → Coeff)
    {p : Point} (hp : p.1 ∉ Ioo P.left P.right) :
    editU P A c p = 0 ∧ editE P A c p = 0 ∧ editF P A c p = 0 := by
  simp [editU, editE, editF, FiveProfileMoments.u_zero_outside P (c p.2) hp,
    FiveProfileMoments.e_zero_outside P (c p.2) hp]

/-- The normalized angular edit is smooth. -/
theorem editF_contDiff (P : PositiveInterval) (A : ℝ → ℝ) (c : ℝ → Coeff)
    (hA : ContDiff ℝ ∞ A) (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (editF P A c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.1 < P.left
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Point ↦ (0 : ℝ)) p).congr_of_eventuallyEq
    have hn : {q : Point | q.1 < P.left} ∈ 𝓝 p :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hp
    filter_upwards [hn] with q hq
    exact (edits_zero_outside P A c (fun h ↦ (not_lt_of_ge hq.le) h.1)).2.2
  · have hp0 : 0 < p.1 := P.left_pos.trans_le (le_of_not_gt hp)
    have hs : ContDiffAt ℝ ∞ (fun q : Point ↦ Real.sqrt (2 * q.1)) p :=
      (contDiffAt_const.mul contDiffAt_fst).sqrt (by positivity)
    exact (editE_contDiff P A c hA hc).contDiffAt.div hs (by positivity)

/-- The repair leaves both fields unchanged outside the patch. -/
theorem repair_preserves_outside (P : PositiveInterval) (A : ℝ → ℝ) (c : ℝ → Coeff)
    (f U : Field) {p : Point} (hp : p.1 ∉ Ioo P.left P.right) :
    applyRepairF P A c f p = f p ∧ applyRepairU P A c U p = U p := by
  have hz := edits_zero_outside P A c hp
  simp [applyRepairF, applyRepairU, hz.1, hz.2.2]

/-- Outside the patch the repair keeps the fields and their radial derivatives. -/
theorem repair_preserves_radial_germ (P : PositiveInterval) (A : ℝ → ℝ)
    (c : ℝ → Coeff) (f U : Field) (X eta : ℝ) (hX : X ∉ Ioo P.left P.right) :
    ((fun x ↦ applyRepairF P A c f (x, eta)) =ᶠ[𝓝 X] (fun x ↦ f (x, eta))) ∧
    ((fun x ↦ applyRepairU P A c U (x, eta)) =ᶠ[𝓝 X] (fun x ↦ U (x, eta))) := by
  have hu : X ∉ tsupport (fun x ↦ A eta * FiveProfileMoments.u P (c eta) x) :=
    fun h ↦ hX ((FiveProfileMoments.physical_edits_tsupport P (A eta) (c eta)).1 h)
  have he : X ∉ tsupport (fun x ↦ A eta * FiveProfileMoments.e P (c eta) x) :=
    fun h ↦ hX ((FiveProfileMoments.physical_edits_tsupport P (A eta) (c eta)).2 h)
  rw [notMem_tsupport_iff_eventuallyEq] at hu he
  constructor
  · filter_upwards [he] with x hx
    simp [applyRepairF, editF, editE, hx]
  · filter_upwards [hu] with x hx
    simp [applyRepairU, editU, hx]

/-- Uniform bounds on the mixed derivatives of the physical edits over a compact parameter set. -/
theorem physical_mixed_edits_bound (P : PositiveInterval) (S : Set ℝ)
    (hS : IsCompact S) (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (q : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ c : ℝ → Coeff, ContDiff ℝ ∞ c → ∀ eps : ℝ, 0 ≤ eps →
      JetBounds.FiniteJetBound q c S eps → ∀ eta ∈ S, ∀ k ≤ q, ∀ j ≤ q, ∀ X : ℝ,
        ‖iteratedFDeriv ℝ j (fun e ↦ iteratedDeriv k (fun x ↦ editU P A c (x, e)) X) eta‖ ≤
            K * eps ∧
        ‖iteratedFDeriv ℝ j (fun e ↦ iteratedDeriv k (fun x ↦ editE P A c (x, e)) X) eta‖ ≤
            K * eps := by
  obtain ⟨B0, hB0, hAb⟩ := JetBounds.exists_finiteJetBound (m := q) hS
    (fun _ _ ↦ hA.contDiffAt.of_le (by simp))
  obtain ⟨J, hJ, hjets⟩ := FiveProfileMoments.mixed_jet_bound P q
  refine ⟨J * (2 : ℝ) ^ q * B0, by positivity, ?_⟩
  intro c hc eps _ hcb eta heta k hk j hj X
  let v : ℝ → Coeff := fun e ↦ A e • c e
  have hv : ContDiff ℝ ∞ v := hA.smul hc
  have hvb := finiteJet_smul hA hc hAb hcb
  have hUfun : (fun e ↦ iteratedDeriv k (fun x ↦ editU P A c (x, e)) X) =
      fun e ↦ iteratedDeriv k (FiveProfileMoments.u P (v e)) X := by
    funext e
    congr 1
    funext x
    simp [editU, v, FiveProfileMoments.u, SeparatedBumps.correction,
      Pi.smul_apply, smul_eq_mul, mul_assoc]
    ring
  have hEfun : (fun e ↦ iteratedDeriv k (fun x ↦ editE P A c (x, e)) X) =
      fun e ↦ iteratedDeriv k (FiveProfileMoments.e P (v e)) X := by
    funext e
    congr 1
    funext x
    simp [editE, v, FiveProfileMoments.e, SeparatedBumps.correction,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hUfun, hEfun]
  have hb := hjets k hk j v eta hv.contDiffAt X
  have hcost : J * ‖iteratedFDeriv ℝ j v eta‖ ≤ (J * (2 : ℝ) ^ q * B0) * eps := by
    calc
      _ ≤ J * ((2 : ℝ) ^ q * B0 * eps) := mul_le_mul_of_nonneg_left (hvb j hj eta heta) hJ.le
      _ = _ := by ring
  exact ⟨hb.1.trans hcost, hb.2.trans hcost⟩

/-! ## Exact restoration beyond the reserved patch -/

/-- The density change of the repair on the patch. -/
private theorem density_repair_change (P : PositiveInterval) (b : ℝ) (A G : ℝ → ℝ)
    (c : ℝ → Coeff) (f U : Field) (eta : ℝ)
    (hU : ∀ X ∈ Ioo P.left P.right, U (X, eta) = G eta)
    (hE : ∀ X ∈ Ioo P.left P.right, Real.sqrt (2 * X) * f (X, eta) = A eta * X ^ b)
    (X : ℝ) :
    density (applyRepairF P A c f) (applyRepairU P A c U) (X, eta) - density f U (X, eta) =
      FiveProfileMoments.physicalDensity P b (A eta) (G eta) (c eta) X := by
  have normalized_density_change (X f U dE dU : ℝ) (hX : 0 < X) :
      densityAt X (f + dE / Real.sqrt (2 * X)) (U + dU) - densityAt X f U =
        FiveProfileMoments.profileChangeDensity (fun _ ↦ U)
          (fun _ ↦ Real.sqrt (2 * X) * f) (fun _ ↦ dU) (fun _ ↦ dE) X := by
    have hs : Real.sqrt (2 * X) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    have he : Real.sqrt (2 * X) * (f + dE / Real.sqrt (2 * X)) = Real.sqrt (2 * X) * f + dE := by
      grind
    rw [density_eq_physical X (f + dE / Real.sqrt (2 * X)) (U + dU) hX,
      density_eq_physical X f U hX]
    simp only [he]
    ext i
    fin_cases i <;> dsimp [FiveProfileMoments.profileChangeDensity] <;> ring
  by_cases hX : X ∈ Ioo P.left P.right
  · have hXpos : 0 < X := P.left_pos.trans hX.1
    change densityAt X (f (X, eta) + editE P A c (X, eta) / Real.sqrt (2 * X))
      (U (X, eta) + editU P A c (X, eta)) - densityAt X (f (X, eta)) (U (X, eta)) = _
    rw [normalized_density_change _ _ _ _ _ hXpos]
    have heq := FiveProfileMoments.local_profile_change P b (A eta) (G eta) (c eta)
      (fun x ↦ U (x, eta)) (fun x ↦ Real.sqrt (2 * x) * f (x, eta)) hU hE X
    exact heq
  · have hz := repair_preserves_outside P A c f U (p := (X, eta)) hX
    rw [FiveProfileMoments.physicalDensity_zero_outside P b (A eta) (G eta) (c eta) hX]
    change densityAt X (applyRepairF P A c f (X, eta)) (applyRepairU P A c U (X, eta)) -
      densityAt X (f (X, eta)) (U (X, eta)) = 0
    rw [hz.1, hz.2, sub_self]

/-- Beyond the patch the repair changes the axis histories by the five-row edit. -/
private theorem axisHistory_repair_sub (P : PositiveInterval) (b : ℝ) (A G : ℝ → ℝ)
    (c : ℝ → Coeff) (f U : Field) (eta X : ℝ) (hX : P.right ≤ X) (hA : A eta ≠ 0)
    (hU : ∀ x ∈ Ioo P.left P.right, U (x, eta) = G eta)
    (hE : ∀ x ∈ Ioo P.left P.right, Real.sqrt (2 * x) * f (x, eta) = A eta * x ^ b)
    (hi : ∀ i : Fin 5, IntervalIntegrable (fun x ↦ density f U (x, eta) i) volume 0 X) :
    axisHistory (applyRepairF P A c f) (applyRepairU P A c U) (X, eta) -
      axisHistory f U (X, eta) =
          FiveProfileMoments.physicalMoments P b (A eta) (G eta) (c eta) := by
  ext i
  have hc := FiveProfileMoments.physicalDensity_integrable P b (A eta) (G eta) hA (c eta) i
  have hnew : IntervalIntegrable
      (fun x ↦ density (applyRepairF P A c f) (applyRepairU P A c U) (x, eta) i) volume 0 X := by
    apply ((hi i).add hc.intervalIntegrable).congr_ae
    filter_upwards with x
    have he := congrFun (density_repair_change P b A G c f U eta hU hE x) i
    simp only [Pi.sub_apply] at he
    linarith
  change (∫ x in (0 : ℝ)..X, density (applyRepairF P A c f) (applyRepairU P A c U) (x, eta) i) -
    (∫ x in (0 : ℝ)..X, density f U (x, eta) i) = _
  rw [← intervalIntegral.integral_sub hnew (hi i)]
  have he (x : ℝ) := congrFun (density_repair_change P b A G c f U eta hU hE x) i
  simp only [Pi.sub_apply] at he
  simp_rw [he]
  have hs : support (fun x ↦ FiveProfileMoments.physicalDensity P b (A eta) (G eta) (c eta) x i) ⊆
      Ioc 0 X := by
    intro x hx
    have hp : x ∈ Ioo P.left P.right := by
      by_contra hp
      exact hx
          (by simp [FiveProfileMoments.physicalDensity_zero_outside P b (A eta) (G eta) (c eta) hp])
    exact ⟨P.left_pos.trans hp.1, hp.2.le.trans hX⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset hs]
  rfl

/-- Beyond the repair patch, the repaired localized fields have the axis histories of the base. -/
theorem histories_restored
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    (P : PositiveInterval) (hWP : W.right < P.left) (b : ℝ) (A G : ℝ → ℝ)
    (c : ℝ → Coeff) (N eta X : ℝ) (hX : P.right ≤ X) (hA : A eta ≠ 0)
    (hpatchU : ∀ x ∈ Ioo P.left P.right, U (x, eta) = G eta)
    (hpatchE : ∀ x ∈ Ioo P.left P.right, Real.sqrt (2 * x) * f (x, eta) = A eta * x ^ b)
    (hrepair : FiveProfileMoments.physicalMoments P b (A eta) (G eta) (c eta) =
      repairDebt W r f E U N eta) :
    axisHistory (applyRepairF P A c (localizedF W r f N))
      (applyRepairU P A c (localizedU W r E U N)) (X, eta) = axisHistory f U (X, eta) := by
  have heq (x : ℝ) (hx : x ∈ Ioo P.left P.right) :
      localizedF W r f N (x, eta) = f (x, eta) ∧ localizedU W r E U N (x, eta) = U (x, eta) :=
    ⟨splice_eq_after W _ _ (hWP.trans hx.1), splice_eq_after W _ _ (hWP.trans hx.1)⟩
  have hrep := axisHistory_repair_sub P b A G c (localizedF W r f N) (localizedU W r E U N)
    eta X hX hA (fun x hx ↦ (heq x hx).2.trans (hpatchU x hx))
    (fun x hx ↦ by rw [(heq x hx).1]; exact hpatchE x hx)
    (localized_density_integrable W r f E U ha hm hp₂ hf hE hU N X eta)
  have hmod := axisHistory_localized_sub W r f E U ha hm hp₂ hf hE hU N X eta
    (P.left_pos.le.trans (P.ordered.le.trans hX))
  have hWX : W.right ≤ X := hWP.le.trans (P.ordered.le.trans hX)
  have hcx : W.clamp X = W.right :=
    congrArg Subtype.val (projIcc_of_right_le W.ordered.le hWX)
  have hcr : W.clamp W.right = W.right :=
    congrArg Subtype.val (projIcc_of_right_le W.ordered.le le_rfl)
  have hhist : historyDifference W r f E U N X eta = historyDifference W r f E U N W.right eta := by
    cas
  rw [hrepair, repairDebt, ← hhist, ← hmod] at hrep
  exact (sub_eq_iff_eq_add.mp hrep).trans (by abel)

/-! ## Quantitative histories throughout the repair -/

/-- Iterated derivative bound for a sum. -/
private theorem deriv_add_bound {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (eta B C : ℝ) (hB : |iteratedDeriv n f eta| ≤ B)
    (hC : |iteratedDeriv n g eta| ≤ C) :
    |iteratedDeriv n (fun e ↦ f e + g e) eta| ≤ B + C := by
  rw [show (fun e ↦ f e + g e) = f + g from rfl,
    iteratedDeriv_add (hf.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt (hg.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt]
  exact (abs_add_le _ _).trans (add_le_add hB hC)

/-- Iterated derivative bound for a constant multiple. -/
private theorem deriv_const_mul_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (eta t B : ℝ) (hB : |iteratedDeriv n f eta| ≤ B) :
    |iteratedDeriv n (fun e ↦ t * f e) eta| ≤ |t| * B := by
  rw [iteratedDeriv_const_mul _ (hf.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt, abs_mul]
  exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)

/-- Jet bounds for the density change under a small perturbation of the fields. -/
private theorem density_perturbation_jet_bound (f U df dU : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U)
    (hdf : ContDiff ℝ ∞ df) (hdU : ContDiff ℝ ∞ dU)
    (n : ℕ) (eta X R B eps : ℝ) (hR : 0 ≤ R) (hX : |X| ≤ R)
    (hB : 0 ≤ B) (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hfb : ∀ j ≤ n, |iteratedDeriv j f eta| ≤ B)
    (hUb : ∀ j ≤ n, |iteratedDeriv j U eta| ≤ B)
    (hdfb : ∀ j ≤ n, |iteratedDeriv j df eta| ≤ eps)
    (hdUb : ∀ j ≤ n, |iteratedDeriv j dU eta| ≤ eps) (i : Fin 5) :
    |iteratedDeriv n (fun e ↦ (densityAt X (f e + df e) (U e + dU e) - densityAt X (f e) (U e)) i)
        eta|
      ≤ ((1 + 2 * R) * (1 + (2 : ℝ) ^ n * (2 * B + 1))) * eps := by
  have deriv_sub_bound {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (n : ℕ) (eta B C : ℝ) (hB : |iteratedDeriv n f eta| ≤ B)
      (hC : |iteratedDeriv n g eta| ≤ C) :
      |iteratedDeriv n (fun e ↦ f e - g e) eta| ≤ B + C := by
    rw [show (fun e ↦ f e - g e) = f - g from rfl,
      iteratedDeriv_sub (hf.of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt (hg.of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt]
    exact (abs_sub _ _).trans (add_le_add hB hC)
  let H : ℝ := (2 : ℝ) ^ n * (2 * B + 1)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hcross : |iteratedDeriv n (fun e ↦ U e * df e) eta| ≤ (2 : ℝ) ^ n * B * eps :=
    ShapeTransition.product_jet_bound hU hdf n eta hUb hdfb
  have hcross' : |iteratedDeriv n (fun e ↦ f e * dU e) eta| ≤ (2 : ℝ) ^ n * B * eps :=
    ShapeTransition.product_jet_bound hf hdU n eta hfb hdUb
  have hsmall : |iteratedDeriv n (fun e ↦ dU e * df e) eta| ≤ (2 : ℝ) ^ n * eps := by
    have h := ShapeTransition.product_jet_bound hdU hdf n eta hdUb hdfb
    exact h.trans (mul_le_of_le_one_right (by positivity) heps1)
  have hJ : |iteratedDeriv n (fun e ↦ U e * df e + f e * dU e + dU e * df e) eta| ≤ H * eps := by
    have h := deriv_add_bound ((hU.mul hdf).add (hf.mul hdU)) (hdU.mul hdf) n eta _ _
      (deriv_add_bound (hU.mul hdf) (hf.mul hdU) n eta _ _ hcross hcross') hsmall
    convert! h using 1; dsimp [H]; ring
  have square (g dg : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hdg : ContDiff ℝ ∞ dg)
      (hgb : ∀ j ≤ n, |iteratedDeriv j g eta| ≤ B)
      (hdgb : ∀ j ≤ n, |iteratedDeriv j dg eta| ≤ eps) :
      |iteratedDeriv n (fun e ↦ 2 * (g e * dg e) + dg e * dg e) eta| ≤ H * eps := by
    have hp := ShapeTransition.product_jet_bound hg hdg n eta hgb hdgb
    have hs := ShapeTransition.product_jet_bound hdg hdg n eta hdgb hdgb
    have hs' : |iteratedDeriv n (fun e ↦ dg e * dg e) eta| ≤ (2 : ℝ) ^ n * eps :=
      hs.trans (mul_le_of_le_one_right (by positivity) heps1)
    have hm := deriv_const_mul_bound (hg.mul hdg) n eta 2 _ hp
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hm
    have hh := deriv_add_bound (contDiff_const.mul (hg.mul hdg)) (hdg.mul hdg) n eta _ _ hm hs'
    convert! hh using 1; dsimp [H]; ring
  have hS := square U dU hU hdU hUb hdUb
  have hP := square f df hf hdf hfb hdfb
  have heq : (fun e ↦ densityAt X (f e + df e) (U e + dU e) - densityAt X (f e) (U e)) =
      fun e ↦ ![dU e, 2 * X * df e, 2 * X * (U e * df e + f e * dU e + dU e * df e),
        (2 * (U e * dU e) + dU e * dU e) - X * (2 * (f e * df e) + df e * df e),
        2 * (f e * df e) + df e * df e] := by
    funext e
    ext j
    fin_cases j <;> dsimp [densityAt] <;> ring
  change |iteratedDeriv n
      (fun e ↦ ((fun e ↦ densityAt X (f e + df e) (U e + dU e) - densityAt X (f e) (U e)) e) i)
      eta| ≤ _
  rw [heq]
  have hK0 : 1 ≤ (1 + 2 * R) * (1 + H) := by nlinarith
  have hK1 : 2 * R ≤ (1 + 2 * R) * (1 + H) := by nlinarith
  have hK2 : (2 * R) * H ≤ (1 + 2 * R) * (1 + H) := by nlinarith
  have hK3 : (1 + R) * H ≤ (1 + 2 * R) * (1 + H) := by nlinarith
  have hK4 : H ≤ (1 + 2 * R) * (1 + H) := by nlinarith
  have hc : |2 * X| ≤ 2 * R := by rw [abs_mul, abs_two]; linarith
  fin_cases i
  · exact (hdUb n le_rfl).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK0 heps)
  · have h := deriv_const_mul_bound hdf n eta (2 * X) eps (hdfb n le_rfl)
    exact h.trans (mul_le_mul_of_nonneg_right (hc.trans hK1) heps)
  · have h := deriv_const_mul_bound ((hU.mul hdf).add (hf.mul hdU) |>.add (hdU.mul hdf))
      n eta (2 * X) (H * eps) hJ
    exact h.trans (by calc
      _ ≤ (2 * R) * (H * eps) := mul_le_mul_of_nonneg_right hc (mul_nonneg hH heps)
      _ = ((2 * R) * H) * eps := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK2 heps)
  · have hm :=
      deriv_const_mul_bound ((contDiff_const.mul (hf.mul hdf)).add (hdf.mul hdf)) n eta X _ hP
    have h := deriv_sub_bound ((contDiff_const.mul (hU.mul hdU)).add (hdU.mul hdU))
      (contDiff_const.mul ((contDiff_const.mul (hf.mul hdf)).add (hdf.mul hdf))) n eta _ _ hS hm
    exact h.trans (by calc
      _ ≤ H * eps + R * (H * eps) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hX (mul_nonneg hH heps)) _
      _ = ((1 + R) * H) * eps := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK3 heps)
  · exact hP.trans (mul_le_mul_of_nonneg_right hK4 heps)

/-- Every fixed parameter derivative of a smooth field is bounded on a compact set. -/
private theorem compact_eta_jet_bound (F : Field) (hF : ContDiff ℝ ∞ F)
    (KX S : Set ℝ) (hKX : IsCompact KX) (hS : IsCompact S) (q : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ X ∈ KX, ∀ eta ∈ S, ∀ j ≤ q,
      |iteratedDeriv j (fun e ↦ F (X, e)) eta| ≤ B := by
  choose B hb using fun j : Fin (q + 1) ↦ (hKX.prod hS).exists_bound_of_continuousOn
    (ShapeTransition.partial_jet_continuous hF j).continuousOn
  obtain ⟨M, hM⟩ := Finite.exists_le B
  exact ⟨max M 1, lt_max_of_lt_right one_pos, fun X hX eta heta j hj ↦
    (hb ⟨j, Nat.lt_succ_of_le hj⟩ (X, eta) ⟨hX, heta⟩).trans ((hM _).trans (le_max_left _ _))⟩

/-- Uniform parameter-derivative bounds for the normalized edits. -/
theorem normalized_edits_eta_bound (P : PositiveInterval) (S : Set ℝ)
    (hS : IsCompact S) (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (q : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ c : ℝ → Coeff, ContDiff ℝ ∞ c → ∀ eps : ℝ, 0 ≤ eps →
      JetBounds.FiniteJetBound q c S eps → ∀ eta ∈ S, ∀ j ≤ q, ∀ X : ℝ,
        |iteratedDeriv j (fun e ↦ editF P A c (X, e)) eta| ≤ K * eps ∧
        |iteratedDeriv j (fun e ↦ editU P A c (X, e)) eta| ≤ K * eps := by
  obtain ⟨J, hJ, hj⟩ := physical_mixed_edits_bound P S hS A hA q
  let t : ℝ := (Real.sqrt (2 * P.left))⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨(1 + t) * J, by positivity, ?_⟩
  intro c hc eps heps hcb eta heta j hjq X
  have h := hj c hc eps heps hcb eta heta 0 (Nat.zero_le q) j hjq X
  simp only [iteratedDeriv_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  have hcost : J * eps ≤ ((1 + t) * J) * eps :=
    mul_le_mul_of_nonneg_right (by nlinarith : J ≤ (1 + t) * J) heps
  refine ⟨?_, h.1.trans hcost⟩
  by_cases hX : X ∈ Ioo P.left P.right
  · have hXs : 0 < Real.sqrt (2 * X) := Real.sqrt_pos.2 (by linarith [P.left_pos, hX.1])
    have hts : (Real.sqrt (2 * X))⁻¹ ≤ t := by
      apply inv_anti₀ (Real.sqrt_pos.2 (by linarith [P.left_pos]))
      exact Real.sqrt_le_sqrt (by linarith [hX.1])
    have he : (fun e ↦ editF P A c (X, e)) =
        fun e ↦ (Real.sqrt (2 * X))⁻¹ * editE P A c (X, e) := by
      funext e
      simp [editF, div_eq_mul_inv, mul_comm]
    rw [he]
    have hec : ContDiff ℝ ∞ (fun e ↦ editE P A c (X, e)) :=
      (editE_contDiff P A c hA hc).comp (contDiff_const.prodMk contDiff_id)
    have hb := deriv_const_mul_bound hec j eta (Real.sqrt (2 * X))⁻¹ (J * eps) h.2
    rw [abs_of_nonneg (inv_nonneg.mpr hXs.le)] at hb
    exact hb.trans (by
      calc
        _ ≤ t * (J * eps) := mul_le_mul_of_nonneg_right hts (mul_nonneg hJ.le heps)
        _ ≤ ((1 + t) * J) * eps := by nlinarith)
  · have he : (fun e ↦ editF P A c (X, e)) = fun _ ↦ (0 : ℝ) := by
      funext e
      exact (edits_zero_outside P A c hX).2.2
    rw [he, iteratedDeriv_fun_const_zero, abs_zero]
    positivity

/-- The density change caused by the moment edit. -/
noncomputable def repairDensity (P : PositiveInterval) (A : ℝ → ℝ)
    (c : ℝ → Coeff) (f U : Field) (p : Point) : Debt :=
  density (applyRepairF P A c f) (applyRepairU P A c U) p - density f U p

/-- The history change caused by the moment edit, integrated over the patch. -/
noncomputable def repairHistoryDifference (P : PositiveInterval) (A : ℝ → ℝ)
    (c : ℝ → Coeff) (f U : Field) (X eta : ℝ) : Debt :=
  fun i ↦ ∫ s in P.left..P.clamp X, repairDensity P A c f U (s, eta) i

/-- The repair density is smooth. -/
private theorem repairDensity_contDiff (P : PositiveInterval) (A : ℝ → ℝ)
    (c : ℝ → Coeff) (f U : Field) (hA : ContDiff ℝ ∞ A) (hc : ContDiff ℝ ∞ c)
    (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U) (i : Fin 5) :
    ContDiff ℝ ∞ (fun p ↦ repairDensity P A c f U p i) :=
  (density_contDiff _ _ (hf.add (editF_contDiff P A c hA hc))
    (hU.add (editU_contDiff P A c hA hc)) i).sub (density_contDiff f U hf hU i)

/-- The repair history change is smooth in the parameter. -/
private theorem repairHistory_smooth (P : PositiveInterval) (A : ℝ → ℝ)
    (c : ℝ → Coeff) (f U : Field) (hA : ContDiff ℝ ∞ A) (hc : ContDiff ℝ ∞ c)
    (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U) (X : ℝ) :
    ContDiff ℝ ∞ (repairHistoryDifference P A c f U X) := by
  apply contDiff_pi.mpr
  intro i
  exact (ShapeTransition.smooth_parameter_interval (P.clamp_mem X).1
    (fun _ _ _ ↦ (repairDensity_contDiff P A c f U hA hc hf hU i).contDiffAt)).1

/-- Each parameter derivative of each repair history change is at most `K * eps` when the
coefficients have jets at most `eps`. -/
private theorem repairHistory_scalar_jets (P : PositiveInterval) (S : Set ℝ)
    (hS : IsCompact S) (A : ℝ → ℝ) (f U : Field)
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U) (q : ℕ) :
    ∃ delta K : ℝ, 0 < delta ∧ 0 < K ∧ ∀ c : ℝ → Coeff, ContDiff ℝ ∞ c →
      ∀ eps : ℝ, 0 ≤ eps → eps ≤ delta → JetBounds.FiniteJetBound q c S eps →
      ∀ X eta : ℝ, eta ∈ S → ∀ j ≤ q, ∀ i : Fin 5,
        |iteratedDeriv j (fun e ↦ repairHistoryDifference P A c f U X e i) eta| ≤ K * eps := by
  obtain ⟨J, hJ, hj⟩ := normalized_edits_eta_bound P S hS A hA q
  obtain ⟨Bf, hBf, hbf⟩ := compact_eta_jet_bound f hf (Icc P.left P.right) S isCompact_Icc hS q
  obtain ⟨BU, hBU, hbU⟩ := compact_eta_jet_bound U hU (Icc P.left P.right) S isCompact_Icc hS q
  let B0 : ℝ := Bf + BU
  let K0 : ℝ := (1 + 2 * P.right) * (1 + (2 : ℝ) ^ q * (2 * B0 + 1)) * J
  have hR : 0 < P.right := P.left_pos.trans P.ordered
  have hB0 : 0 < B0 := add_pos hBf hBU
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  refine ⟨1 / J, K0 * (P.right - P.left), by positivity, mul_pos hK0 (sub_pos.mpr P.ordered), ?_⟩
  intro c hc eps heps hepsJ hcb X eta heta j hjq i
  have hsmall : J * eps ≤ 1 := by
    have h := (le_div_iff₀ hJ).mp hepsJ
    nlinarith
  have hdensity : ∀ s ∈ Ioc P.left (P.clamp X),
      |iteratedDeriv j (fun e ↦ repairDensity P A c f U (s, e) i) eta| ≤ K0 * eps := by
    intro s hs
    have hsP : s ∈ Icc P.left P.right := ⟨hs.1.le, hs.2.trans (P.clamp_mem X).2⟩
    have hsliceF : ContDiff ℝ ∞ (fun e ↦ f (s, e)) := hf.comp (contDiff_const.prodMk contDiff_id)
    have hsliceU : ContDiff ℝ ∞ (fun e ↦ U (s, e)) := hU.comp (contDiff_const.prodMk contDiff_id)
    have hsliceDF : ContDiff ℝ ∞ (fun e ↦ editF P A c (s, e)) :=
      (editF_contDiff P A c hA hc).comp (contDiff_const.prodMk contDiff_id)
    have hsliceDU : ContDiff ℝ ∞ (fun e ↦ editU P A c (s, e)) :=
      (editU_contDiff P A c hA hc).comp (contDiff_const.prodMk contDiff_id)
    have hb := density_perturbation_jet_bound _ _ _ _ hsliceF hsliceU hsliceDF hsliceDU
      j eta s P.right B0 (J * eps) hR.le
      (by rw [abs_of_nonneg (P.left_pos.le.trans hsP.1)]; exact hsP.2)
      hB0.le (mul_nonneg hJ.le heps) hsmall
      (fun k hk ↦ (hbf s hsP eta heta k (hk.trans hjq)).trans (le_add_of_nonneg_right hBU.le))
      (fun k hk ↦ (hbU s hsP eta heta k (hk.trans hjq)).trans (le_add_of_nonneg_left hBf.le))
      (fun k hk ↦ (hj c hc eps heps hcb eta heta k (hk.trans hjq) s).1)
      (fun k hk ↦ (hj c hc eps heps hcb eta heta k (hk.trans hjq) s).2) i
    apply hb.trans
    change ((1 + 2 * P.right) * (1 + 2 ^ j * (2 * B0 + 1))) * (J * eps) ≤ _
    dsimp [K0]
    calc
      _ ≤ ((1 + 2 * P.right) * (1 + 2 ^ q * (2 * B0 + 1))) * (J * eps) := by
        gcongr
        norm_num
      _ = _ := by ring
  have hb := ShapeTransition.integral_jet_bound_on (P.clamp_mem X).1
    (fun _ _ _ ↦ (repairDensity_contDiff P A c f U hA hc hf hU i).contDiffAt) j eta hdensity
  apply hb.trans
  calc
    _ ≤ (K0 * eps) * (P.right - P.left) := mul_le_mul_of_nonneg_left
      (sub_le_sub_right (P.clamp_mem X).2 _) (mul_nonneg hK0.le heps)
    _ = _ := by ring

/-- Vector form of the repair history jet bounds. -/
private theorem repairHistory_jets (P : PositiveInterval) (S : Set ℝ)
    (hS : IsCompact S) (A : ℝ → ℝ) (f U : Field)
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U) (q : ℕ) :
    ∃ delta K : ℝ, 0 < delta ∧ 0 < K ∧ ∀ c : ℝ → Coeff, ContDiff ℝ ∞ c →
      ∀ eps : ℝ, 0 ≤ eps → eps ≤ delta → JetBounds.FiniteJetBound q c S eps → ∀ X : ℝ,
        JetBounds.FiniteJetBound q (repairHistoryDifference P A c f U X) S (K * eps) := by
  obtain ⟨delta, K, hd, hK, hb⟩ := repairHistory_scalar_jets P S hS A f U hA hf hU q
  refine ⟨delta, K, hd, hK, ?_⟩
  intro c hc eps heps hed hcb X j hj eta heta
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK.le heps)).mpr
  intro i
  have he := (ContinuousLinearMap.proj i).iteratedDeriv_comp_left (x := eta)
    ((repairHistory_smooth P A c f U hA hc hf hU X).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).contDiffAt
  simp only [Function.comp_def, ContinuousLinearMap.proj_apply] at he
  rw [← he]
  exact hb c hc eps heps hed hcb X eta heta j hj i

/-- The repair density vanishes outside the patch. -/
private theorem repairDensity_zero_outside (P : PositiveInterval) (A : ℝ → ℝ)
    (c : ℝ → Coeff) (f U : Field) {p : Point} (hp : p.1 ∉ Ioo P.left P.right) :
    repairDensity P A c f U p = 0 := by
  have h := repair_preserves_outside P A c f U hp
  simp only [repairDensity, density, h.1, h.2, sub_self]

/-- The history change of the repaired localized profile is the sum of the modulation and repair
changes. -/
private theorem repair_history_identity
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    (P : PositiveInterval) (hWP : W.right < P.left) (A : ℝ → ℝ) (c : ℝ → Coeff)
    (hA : ContDiff ℝ ∞ A) (hc : ContDiff ℝ ∞ c) (N X eta : ℝ) (hX : 0 ≤ X) :
    axisHistory (applyRepairF P A c (localizedF W r f N))
      (applyRepairU P A c (localizedU W r E U N)) (X, eta) -
      axisHistory (localizedF W r f N) (localizedU W r E U N) (X, eta) =
        repairHistoryDifference P A c f U X eta := by
  have repairDensity_localized (P : PositiveInterval) (hWP : W.right < P.left) (A : ℝ → ℝ)
      (c : ℝ → Coeff) (N : ℝ) (p : Point) :
      repairDensity P A c (localizedF W r f N) (localizedU W r E U N) p =
          repairDensity P A c f U p := by
    by_cases hp : p.1 ∈ Ioo P.left P.right
    · have hf0 : localizedF W r f N p = f p := splice_eq_after W _ _ (hWP.trans hp.1)
      have hU0 : localizedU W r E U N p = U p := splice_eq_after W _ _ (hWP.trans hp.1)
      simp only [repairDensity, density, applyRepairF, applyRepairU, hf0, hU0]
    · rw [repairDensity_zero_outside P A c _ _ hp, repairDensity_zero_outside P A c f U hp]
  ext i
  have hdelta (x : ℝ) := congrFun (repairDensity_localized P hWP A c N (x, eta)) i
  change ∀ x : ℝ, _ at hdelta
  have hi := localized_density_integrable W r f E U ha hm hp₂ hf hE hU N X eta i
  have hd : IntervalIntegrable (fun x ↦ repairDensity P A c f U (x, eta) i) volume 0 X :=
    ((repairDensity_contDiff P A c f U hA hc hf hU i).continuous.comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 X
  have hn : IntervalIntegrable
      (fun x ↦ density (applyRepairF P A c (localizedF W r f N))
        (applyRepairU P A c (localizedU W r E U N)) (x, eta) i) volume 0 X := by
    apply (hi.add hd).congr_ae
    filter_upwards with x
    have he := hdelta x
    dsimp only [repairDensity, Pi.sub_apply] at he
    dsimp only [repairDensity, Pi.sub_apply]
    linarith
  change (∫ x in (0 : ℝ)..X, density (applyRepairF P A c (localizedF W r f N))
      (applyRepairU P A c (localizedU W r E U N)) (x, eta) i) -
    (∫ x in (0 : ℝ)..X, density (localizedF W r f N) (localizedU W r E U N) (x, eta) i) = _
  rw [← intervalIntegral.integral_sub hn hi]
  have he (x : ℝ) : density (applyRepairF P A c (localizedF W r f N))
      (applyRepairU P A c (localizedU W r E U N)) (x, eta) i -
        density (localizedF W r f N) (localizedU W r E U N) (x, eta) i =
        repairDensity P A c f U (x, eta) i := hdelta x
  simp_rw [he]
  have hs : support (fun x ↦ repairDensity P A c f U (x, eta) i) ⊆ Ioc P.left P.right := by
    intro x hx
    by_cases hout : x ∈ Ioo P.left P.right
    · exact ⟨hout.1, hout.2.le⟩
    · exact False.elim (hx (by simp [repairDensity_zero_outside P A c f U (p := (x, eta)) hout]))
  have hiw := integral_indicator_window P (fun x ↦ repairDensity P A c f U (x, eta) i) hX
  change (∫ s in (0 : ℝ)..X, (Ioc P.left P.right).indicator
      (fun x ↦ repairDensity P A c f U (x, eta) i) s) =
      ∫ s in P.left..P.clamp X, repairDensity P A c f U (s, eta) i at hiw
  rwa [indicator_eq_self.mpr hs] at hiw

/-- Uniform in the frequency, the upper endpoint, and every smooth
coefficient curve with the stated small finite jets. In particular choosing
the constructed repair with `eps=C/N` retains the `1/N` rate. -/
theorem repaired_axisHistory_jets
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    (P : PositiveInterval) (hWP : W.right < P.left) (A : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (S : Set ℝ) (hS : IsCompact S) (q : ℕ) :
    ∃ delta C1 C2 : ℝ, 0 < delta ∧ 0 < C1 ∧ 0 < C2 ∧ ∀ N : ℝ, 1 ≤ N →
      ∀ c : ℝ → Coeff, ContDiff ℝ ∞ c → ∀ eps : ℝ, 0 ≤ eps → eps ≤ delta →
        JetBounds.FiniteJetBound q c S eps → ∀ X : ℝ, 0 ≤ X →
        JetBounds.FiniteJetBound q (fun eta ↦
          axisHistory (applyRepairF P A c (localizedF W r f N))
            (applyRepairU P A c (localizedU W r E U N)) (X, eta) - axisHistory f U (X, eta))
          S (C1 / N + C2 * eps) := by
  have repaired_axisHistory_identity (c : ℝ → Coeff) (hc : ContDiff ℝ ∞ c) (N X eta : ℝ)
      (hX : 0 ≤ X) :
      axisHistory (applyRepairF P A c (localizedF W r f N))
        (applyRepairU P A c (localizedU W r E U N)) (X, eta) - axisHistory f U (X, eta) =
          historyDifference W r f E U N X eta + repairHistoryDifference P A c f U X eta := by
    rw [← axisHistory_localized_sub W r f E U ha hm hp₂ hf hE hU N X eta hX,
      ← repair_history_identity W r f E U ha hm hp₂ hf hE hU P hWP A c hA hc N X eta hX]
    abel
  obtain ⟨C1, hC1, hb1⟩ := historyDifference_jets W r f E U ha hm hp₂ hf hE hU S hS q
  obtain ⟨delta, C2, hd, hC2, hb2⟩ := repairHistory_jets P S hS A f U hA hf hU q
  refine ⟨delta, C1, C2, hd, hC1, hC2, ?_⟩
  intro N hN c hc eps heps hed hcb X hX
  have heq : (fun eta ↦ axisHistory (applyRepairF P A c (localizedF W r f N))
      (applyRepairU P A c (localizedU W r E U N)) (X, eta) - axisHistory f U (X, eta)) =
      fun eta ↦ historyDifference W r f E U N X eta + repairHistoryDifference P A c f U X eta := by
    cas
  rw [heq]
  intro j hj eta heta
  rw [fun_iteratedFDeriv_add_apply
    ((historyDifference_smooth W r f E U ha hm hp₂ hf hE hU N X).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).contDiffAt
    ((repairHistory_smooth P A c f U hA hc hf hU X).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hb1 N hN X j hj eta heta)
    (hb2 c hc eps heps hed hcb X j hj eta heta))

end NavierStokes.ModulatedHistories
