/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Activation.Stocks
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Quantitative stock bounds from field and history data

The two lag stocks of a profile are given by exact integrated lag formulas in the field and
history data. On compact sets with positive angular field and radius these formulas are smooth,
so the stocks are Lipschitz in the data, and a small perturbation of the data keeps the angular
field positive and moves the stocks by at most a constant times the data error.

## Main definitions

* `stockMap`: the two integrated lag stocks as functions of the point and the stock data.

## Main results

* `stockMap_small_perturbation`: the stock error is linear in a small data error.
* `profile_stocks_lipschitz`: uniform stability of both profile stocks around a fixed smooth
  positive nominal profile.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 4.2, after Lemma 4.3: the formulas (4.16) are Lipschitz in the profile values and the
  integrals (4.15), as used for (C.16) in the proof of Proposition C.2.
-/

public section

noncomputable section

namespace NavierStokes.ModulatedStockBounds

open Set Filter ProfileHistories
open scoped Topology ContDiff

/-- The twelve field and history values entering the two stocks. -/
abbrev StockData := Fin 12 → ℝ
/-- A point together with its stock data. -/
abbrev StockArgument := Point × StockData

/-- The field values followed by the five histories and their first
parameter derivatives. Pressure includes its prescribed value on the axis. -/
noncomputable def profileData {D : RadialDomain} (P : Profiles D) (p : Point) : StockData :=
  ![P.f p, P.U p, P.M p, parameterPartial P.M p, P.I p, parameterPartial P.I p,
    P.J p, parameterPartial P.J p, P.S p, parameterPartial P.S p,
    P.pressure p, parameterPartial P.pressure p]

/-- The two integrated lag stocks as functions of the point and the stock data. -/
noncomputable def stockMap (h : ℝ) (q : StockArgument) : ℝ × ℝ :=
  (ActivationStocks.stockOne h q.1.1 q.1.2 (q.2 0) (q.2 2) (q.2 3)
      (q.2 4) (q.2 5) (q.2 6) (q.2 7),
    ActivationStocks.stockTwo h q.1.1 q.1.2 (q.2 0) (q.2 1) (q.2 2) (q.2 3)
      (q.2 8) (q.2 9) (q.2 10) (q.2 11))

/-- At a point of positive radius and nonzero angular field, the stock map of the profile data gives
the two profile stocks. -/
private theorem profileData_coordinates {D : RadialDomain} (P : Profiles D) (h : ℝ)
    {p : Point} (hp : p ∈ D.carrier) (hX : 0 < p.1) (hf : P.f p ≠ 0) :
    stockMap h (p, profileData P p) =
      (ActivationStocks.profileStockOne P h p, ActivationStocks.profileStockTwo P h p) := by
  apply Prod.ext
  · exact (ActivationStocks.profileStockOne_eq P h hp hX.ne' hf).symm
  · exact (ActivationStocks.profileStockTwo_eq P h hp hX).symm

/-- The profile data are smooth on the domain. -/
private theorem profileData_smooth {D : RadialDomain} (P : Profiles D) :
    ContDiffOn ℝ ∞ (profileData P) D.carrier := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact P.f_smooth
  · exact P.U_smooth
  · exact P.M_smooth
  · exact parameterPartial_smooth D P.M_smooth
  · exact P.I_smooth
  · exact parameterPartial_smooth D P.I_smooth
  · exact P.J_smooth
  · exact parameterPartial_smooth D P.J_smooth
  · exact P.S_smooth
  · exact parameterPartial_smooth D P.S_smooth
  · exact P.pressure_smooth
  · exact parameterPartial_smooth D P.pressure_smooth

/-- The open set of arguments with positive radius, `L h eta ≠ 0` and positive angular field. -/
noncomputable def stockDomain (h : ℝ) : Set StockArgument :=
  {q | 0 < q.1.1 ∧ NaturalAxisData.L h q.1.2 ≠ 0 ∧ 0 < q.2 0}

/-- The stock domain is open. -/
private theorem isOpen_stockDomain (h : ℝ) : IsOpen (stockDomain h) := by
  have hL : Continuous (fun q : StockArgument ↦ NaturalAxisData.L h q.1.2) := by
    unfold NaturalAxisData.L
    fun_prop
  exact (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
    ((isOpen_ne_fun hL continuous_const).inter
      (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)))

/-- The stock map is smooth on the stock domain. -/
private theorem stockMap_smooth (h : ℝ) : ContDiffOn ℝ ∞ (stockMap h) (stockDomain h) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  have hX : q.1.1 ≠ 0 := hq.1.ne'
  have hf : q.2 0 ≠ 0 := hq.2.2.ne'
  have hs : Real.sqrt (2 * q.1.1) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) hq.1)).ne'
  have hL : NaturalAxisData.L h q.1.2 ≠ 0 := hq.2.1
  have hxc : ContDiffAt ℝ ∞ (fun q : StockArgument ↦ q.1.1) q := contDiffAt_fst.fst
  have hη : ContDiffAt ℝ ∞ (fun q : StockArgument ↦ q.1.2) q := contDiffAt_fst.snd
  have hz (i : Fin 12) : ContDiffAt ℝ ∞ (fun q : StockArgument ↦ q.2 i) q :=
    ((contDiff_apply ℝ (fun _ ↦ ℝ) i).comp contDiff_snd).contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun q : StockArgument ↦ NaturalAxisData.d q.1.2) q :=
    contDiffAt_const.sub (hη.pow 2)
  have hLc : ContDiffAt ℝ ∞ (fun q : StockArgument ↦ NaturalAxisData.L h q.1.2) q :=
    contDiffAt_const.sub (contDiffAt_const.mul (hη.pow 2))
  have hmass : ContDiffAt ℝ ∞ (fun q : StockArgument ↦
      ActivationStocks.massFlux h q.1.1 q.1.2 (q.2 2) (q.2 3)) q :=
    (hxc.sub ((contDiffAt_const.mul hη).mul (hz 2))).sub (hd.mul (hz 3))
  have hrem : ContDiffAt ℝ ∞ (fun q : StockArgument ↦
      ActivationStocks.angularRemainder h q.1.2 (q.2 4) (q.2 5) (q.2 6) (q.2 7)) q :=
    (((contDiffAt_const.mul (hz 4)).sub ((contDiffAt_const.mul hη).mul (hz 5))).sub
      (hd.mul (hz 7))).add ((contDiffAt_const.mul hη).mul (hz 6))
  have hA : ContDiffAt ℝ ∞ (fun q : StockArgument ↦
      ActivationStocks.stockOne h q.1.1 q.1.2 (q.2 0) (q.2 2) (q.2 3)
        (q.2 4) (q.2 5) (q.2 6) (q.2 7)) q :=
    (hmass.neg.add (hrem.div ((contDiffAt_const.mul hxc).mul (hz 0))
      (mul_ne_zero (mul_ne_zero (by norm_num) hX) hf))).div hLc hL
  have hC : ContDiffAt ℝ ∞ (fun q : StockArgument ↦
      ActivationStocks.stockTwo h q.1.1 q.1.2 (q.2 0) (q.2 1) (q.2 2) (q.2 3)
        (q.2 8) (q.2 9) (q.2 10) (q.2 11)) q := by
    have hroot : ContDiffAt ℝ ∞ (fun q : StockArgument ↦ Real.sqrt (2 * q.1.1)) q :=
      (contDiffAt_const.mul hxc).sqrt (mul_ne_zero (by norm_num) hX)
    exact ((((hmass.neg.mul (hz 1)).add
      (contDiffAt_const.mul ((hz 2).sub (hη.mul (hz 3))))).add
      ((contDiffAt_const.mul hη).mul (hz 8))).sub (hd.mul (hz 9)) |>.add
      (hxc.mul (((contDiffAt_const.mul hη).mul (hz 10)).sub (hd.mul (hz 11))))).div
      ((hLc.mul hroot).mul (hz 0)) (mul_ne_zero (mul_ne_zero hL hs) hf)
  exact hA.prodMk hC

/-- The compact set of stock data of norm at most `R` with angular field at least `μ`. -/
noncomputable def dataSet (μ R : ℝ) : Set StockData :=
  Metric.closedBall 0 R ∩ {z | μ ≤ z 0}

/-- Uniform Lipschitz continuity in all field/history data on a compact
positive-radius set. Only the reference coefficients depend on position. -/
private theorem stockMap_lipschitz_on_dataSet (h μ R : ℝ) (hμ : 0 < μ)
    {S : Set Point} (hS : IsCompact S) (hX : ∀ p ∈ S, 0 < p.1)
    (hL : ∀ p ∈ S, NaturalAxisData.L h p.2 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ z ∈ dataSet μ R, ∀ w ∈ dataSet μ R,
      ‖stockMap h (p, w) - stockMap h (p, z)‖ ≤ C * ‖w - z‖ := by
  have convex_dataSet (μ R : ℝ) : Convex ℝ (dataSet μ R) :=
    (convex_closedBall (0 : StockData) R).inter
      (convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 ↦ ℝ) 0).isLinear μ)
  have isCompact_dataSet (μ R : ℝ) : IsCompact (dataSet μ R) :=
    (isCompact_closedBall (0 : StockData) R).inter_right
      (isClosed_le continuous_const (continuous_apply 0))
  have hsub : S ×ˢ dataSet μ R ⊆ stockDomain h := by
    intro q hq
    exact ⟨hX q.1 hq.1, hL q.1 hq.1, hμ.trans_le hq.2.2⟩
  have hds : ContDiffOn ℝ ∞ (fderiv ℝ (stockMap h)) (stockDomain h) :=
    (stockMap_smooth h).fderiv_of_isOpen (isOpen_stockDomain h) (by simp)
  have hd := hds.continuousOn
  obtain ⟨C, hC⟩ := (hS.prod (isCompact_dataSet μ R)).exists_bound_of_continuousOn (hd.mono hsub)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro p hp z hz w hw
  have hconv : Convex ℝ ({p} ×ˢ dataSet μ R) := (convex_singleton p).prod (convex_dataSet μ R)
  have hderiv : ∀ q ∈ ({p} ×ˢ dataSet μ R),
      HasFDerivWithinAt (stockMap h) (fderiv ℝ (stockMap h) q) ({p} ×ˢ dataSet μ R) q := by
    intro q hq
    have hqp : q.1 = p := hq.1
    have hqS : q ∈ S ×ˢ dataSet μ R := ⟨hqp.symm ▸ hp, hq.2⟩
    exact (((stockMap_smooth h).contDiffAt
        ((isOpen_stockDomain h).mem_nhds (hsub hqS))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hbound : ∀ q ∈ ({p} ×ˢ dataSet μ R), ‖fderiv ℝ (stockMap h) q‖ ≤ max C 0 := by
    intro q hq
    have hqp : q.1 = p := hq.1
    exact (hC q ⟨hqp.symm ▸ hp, hq.2⟩).trans (le_max_left _ _)
  have hm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound hconv
    (show (p, z) ∈ ({p} ×ˢ dataSet μ R) from ⟨rfl, hz⟩)
    (show (p, w) ∈ ({p} ×ˢ dataSet μ R) from ⟨rfl, hw⟩)
  simpa only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
    max_eq_right (norm_nonneg (w - z))] using hm

/-- A small data perturbation automatically retains a positive angular
field, and its exact stock error is bounded linearly by the data error. -/
private theorem stockMap_small_perturbation (h μ B : ℝ) (hμ : 0 < μ)
    {S : Set Point} (hS : IsCompact S) (hX : ∀ p ∈ S, 0 < p.1)
    (hL : ∀ p ∈ S, NaturalAxisData.L h p.2 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ z w : StockData,
      ‖z‖ ≤ B → 2 * μ ≤ z 0 → ‖w - z‖ ≤ min 1 μ →
      μ ≤ w 0 ∧ ‖stockMap h (p, w) - stockMap h (p, z)‖ ≤ C * ‖w - z‖ := by
  obtain ⟨C, hC, hb⟩ := stockMap_lipschitz_on_dataSet h μ (B + 1) hμ hS hX hL
  refine ⟨C, hC, ?_⟩
  intro p hp z w hz hz0 hclose
  have hcomp : |w 0 - z 0| ≤ ‖w - z‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (w - z) (0 : Fin 12)
  have hw0 : μ ≤ w 0 := by
    have := (abs_le.mp (hcomp.trans (hclose.trans (min_le_right _ _)))).1
    linarith
  have hzmem : z ∈ dataSet μ (B + 1) := by
    refine ⟨?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using
        (hz.trans (by linarith : B ≤ B + 1))
    · change μ ≤ z 0
      linarith
  have hwmem : w ∈ dataSet μ (B + 1) := by
    refine ⟨?_, hw0⟩
    have hw : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - z) z
    have hn : ‖w‖ ≤ B + 1 := by linarith [hclose.trans (min_le_left _ _)]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hn
  exact ⟨hw0, hb p hp z hzmem w hwmem⟩

/-- Coordinatewise bounds on field/history data give the required
norm bound; all first history derivatives are parameter derivatives. -/
theorem profileData_error_bound {D D' : RadialDomain} (P : Profiles D) (Q : Profiles D')
    (p : Point) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : |P.f p - Q.f p| ≤ ε) (hU : |P.U p - Q.U p| ≤ ε)
    (hH : ∀ r : StressActivation.HistoryRow,
      |StressActivation.profileHistory P r p - StressActivation.profileHistory Q r p| ≤ ε ∧
      |parameterPartial (StressActivation.profileHistory P r) p -
        parameterPartial (StressActivation.profileHistory Q r) p| ≤ ε) :
    ‖profileData P p - profileData Q p‖ ≤ ε := by
  apply (pi_norm_le_iff_of_nonneg hε).mpr
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i
  · exact hf
  · exact hU
  · exact (hH .mass).1
  · exact (hH .mass).2
  · exact (hH .angular).1
  · exact (hH .angular).2
  · exact (hH .transport).1
  · exact (hH .transport).2
  · exact (hH .energy).1
  · exact (hH .energy).2
  · exact (hH .pressure).1
  · exact (hH .pressure).2

/-- Uniform quantitative stability of both profile stocks, around
a fixed smooth positive nominal profile on a compact set. -/
theorem profile_stocks_lipschitz {D : RadialDomain} (Q : Profiles D) (h : ℝ)
    {S : Set Point} (hS : IsCompact S) (hSD : S ⊆ D.carrier)
    (hX : ∀ p ∈ S, 0 < p.1) (hL : ∀ p ∈ S, NaturalAxisData.L h p.2 ≠ 0)
    (hpos : ∀ p ∈ S, 0 < Q.f p) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {D' : RadialDomain} (P : Profiles D'),
      ∀ p ∈ S, p ∈ D'.carrier → ‖profileData P p - profileData Q p‖ ≤ δ →
      0 < P.f p ∧
      |ActivationStocks.profileStockOne P h p - ActivationStocks.profileStockOne Q h p| ≤
        C * ‖profileData P p - profileData Q p‖ ∧
      |ActivationStocks.profileStockTwo P h p - ActivationStocks.profileStockTwo Q h p| ≤
        C * ‖profileData P p - profileData Q p‖ := by
  obtain ⟨fmin, hfmin, hmin⟩ := hS.exists_forall_le' (Q.f_smooth.continuousOn.mono hSD) hpos
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn ((profileData_smooth Q).continuousOn.mono hSD)
  have hμ : 0 < fmin / 2 := by positivity
  obtain ⟨C, hC, hbound⟩ := stockMap_small_perturbation h (fmin / 2) B hμ hS hX hL
  refine ⟨min 1 (fmin / 2), C, lt_min zero_lt_one hμ, hC, ?_⟩
  intro D' P p hp hpD hclose
  have hbase : 2 * (fmin / 2) ≤ profileData Q p 0 := by
    change 2 * (fmin / 2) ≤ Q.f p
    linarith [hmin p hp]
  obtain ⟨hnew, hpair⟩ := hbound p hp (profileData Q p) (profileData P p) (hB p hp) hbase hclose
  have hPpos : 0 < P.f p := hμ.trans_le hnew
  rw [profileData_coordinates P h hpD (hX p hp) hPpos.ne',
    profileData_coordinates Q h (hSD hp) (hX p hp) (hpos p hp).ne'] at hpair
  have hcoords :
      |ActivationStocks.profileStockOne P h p - ActivationStocks.profileStockOne Q h p| ≤
        C * ‖profileData P p - profileData Q p‖ ∧
      |ActivationStocks.profileStockTwo P h p - ActivationStocks.profileStockTwo Q h p| ≤
        C * ‖profileData P p - profileData Q p‖ := by
    simpa only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hpair
  exact ⟨hPpos, hcoords⟩

end NavierStokes.ModulatedStockBounds
