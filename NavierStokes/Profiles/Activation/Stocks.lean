/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Activation.Bounds
public import NavierStokes.Profiles.Natural.Entrance

/-!
# Stocks during the activation ramp

The stocks are the two components `p_s = (X Q_s / L, X N_s / (L E))` of (4.11), written by
Lemma 4.3 as explicit functions (4.16) of the five cumulative integrals (4.15) and their
`η`-derivatives. During the shear reduction of Proposition B.5 the activated and reference stocks
are computed from their own recomputed histories. Their differences from the reference stocks
carry the flat weight `y e_a`, which gives the first half of (B.28). On the natural part of the
reference profile the stocks are the stress-free natural coordinates.

## Main definitions

* `stockOne`, `stockTwo`: the two stocks as functions of the cumulative integrals.
* `SmoothPair`: an activated value, a reference value, and a smooth factor for their difference.
* `StockPair`: smooth pairs whose difference carries the weight `y e_a`.

## Main results

* `profileStockOne_eq`, `profileStockTwo_eq`: Lemma 4.3 for the two stocks.
* `exists_log_stock_factors`: the factorization `p_s - p_{s,r} = y e_a · B`.
* `log_stocks_uniform_jets`: the width-uniform jet bound of the first half of (B.28).
* `reference_stocks_natural`: the reference stocks equal the stress-free natural coordinates.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 4.3 and the proof of Proposition B.5: the stocks (4.11) through (4.16) and the first half
  of (B.28).
-/

public section

noncomputable section

namespace NavierStokes.ActivationStocks

open Set Filter ProfileHistories StressActivation
open scoped Topology ContDiff


/-- The transport coefficient `X W` of (4.8) written through the mass integral `M` and its
`η`-derivative: `X - 2 D η M - d Mη`. -/
@[expose] noncomputable def massFlux (h X η M Mη : ℝ) : ℝ :=
  X - 2 * NaturalAxisData.D h * η * M - NaturalAxisData.d η * Mη

/-- The numerator `(1 - h) I - D η Iη - d Jη + 2 (h - D) η J` of the angular stock in (4.16). -/
@[expose] noncomputable def angularRemainder (h η I Iη J Jη : ℝ) : ℝ :=
  (1 - h) * I - NaturalAxisData.D h * η * Iη - NaturalAxisData.d η * Jη +
    2 * (h - NaturalAxisData.D h) * η * J

/-- The first stock `p₁ = X Q_s / L` of (4.11), expressed by Lemma 4.3 through the integrals
`M, I, J` of (4.15) and their `η`-derivatives. -/
@[expose] noncomputable def stockOne (h X η f M Mη I Iη J Jη : ℝ) : ℝ :=
  (-massFlux h X η M Mη + angularRemainder h η I Iη J Jη / (2 * X * f)) /
    NaturalAxisData.L h η

/-- The second stock `p₂ = X N_s / (L E)` of (4.11), expressed by Lemma 4.3 through the integrals
`M, S, Π` of (4.15) and their `η`-derivatives, with `E = √(2X) f`. -/
@[expose] noncomputable def stockTwo (h X η f U M Mη S Sη P Pη : ℝ) : ℝ :=
  (-massFlux h X η M Mη * U + NaturalAxisData.D h * (M - η * Mη) +
    4 * h * η * S - NaturalAxisData.d η * Sη +
    X * (4 * NaturalAxisData.A h * η * P - NaturalAxisData.d η * Pη)) /
      (NaturalAxisData.L h η * Real.sqrt (2 * X) * f)

/-- The first stock of a profile, `X Q_s / L`, computed from its angular lag. -/
@[expose] noncomputable def profileStockOne {D : RadialDomain} (P : Profiles D) (h : ℝ)
    (p : Point) : ℝ := p.1 * P.angularLag h p / NaturalAxisData.L h p.2

/-- The second stock of a profile, `X N_s / (L E)`, computed from its axial lag. -/
@[expose] noncomputable def profileStockTwo {D : RadialDomain} (P : Profiles D) (h : ℝ)
    (p : Point) : ℝ := p.1 * P.axialLag h p / (NaturalAxisData.L h p.2 * P.E p)

/-- For a profile, `X W` equals `massFlux` evaluated on its mass history. -/
theorem profile_massFlux {D : RadialDomain} (P : Profiles D) (h : ℝ)
    {p : Point} (hp : p ∈ D.carrier) :
    p.1 * P.W h p = massFlux h p.1 p.2 (P.M p) (parameterPartial P.M p) := by
  rw [P.XW_eq_histories]
  have hm : parameterPartial P.M p = primitive (parameterPartial P.U) p :=
    parameterPartial_primitive D P.U_smooth hp
  rw [hm]
  rfl

/-- Lemma 4.3 for the first stock: away from the axis and where `f ≠ 0`, the profile stock is
`stockOne` of its five history values. -/
theorem profileStockOne_eq {D : RadialDomain} (P : Profiles D) (h : ℝ)
    {p : Point} (hp : p ∈ D.carrier) (hX : p.1 ≠ 0) (hf : P.f p ≠ 0) :
    profileStockOne P h p = stockOne h p.1 p.2 (P.f p)
      (P.M p) (parameterPartial P.M p) (P.I p) (parameterPartial P.I p)
      (P.J p) (parameterPartial P.J p) := by
  rw [profileStockOne, P.angularLag_integrated h hp hX (P.H_ne_zero hX hf)]
  change p.1 * (-P.W h p + angularRemainder h p.2 (P.I p)
      (parameterPartial P.I p) (P.J p) (parameterPartial P.J p) / (p.1 * P.H p)) /
        NaturalAxisData.L h p.2 = _
  calc
    _ = (-p.1 * P.W h p + angularRemainder h p.2 (P.I p)
        (parameterPartial P.I p) (P.J p) (parameterPartial P.J p) / P.H p) /
          NaturalAxisData.L h p.2 := by grind
    _ = _ := by
      rw [show -p.1 * P.W h p = -(p.1 * P.W h p) by ring, profile_massFlux P h hp]
      rfl

/-- Lemma 4.3 for the second stock: for `X > 0` the profile stock is `stockTwo` of its history
values. -/
theorem profileStockTwo_eq {D : RadialDomain} (P : Profiles D) (h : ℝ)
    {p : Point} (hp : p ∈ D.carrier) (hX : 0 < p.1) :
    profileStockTwo P h p = stockTwo h p.1 p.2 (P.f p) (P.U p)
      (P.M p) (parameterPartial P.M p) (P.S p) (parameterPartial P.S p)
      (P.pressure p) (parameterPartial P.pressure p) := by
  rw [profileStockTwo, P.axialLag_integrated h hp hX]
  unfold stockTwo
  rw [show NaturalAxisData.L h p.2 * Real.sqrt (2 * p.1) * P.f p =
    NaturalAxisData.L h p.2 * P.E p by dsimp only [Profiles.E]; ring]
  congr 1
  rw [← profile_massFlux P h hp]
  dsimp only [StressAlgebra.axialExponent, StressAlgebra.velocityExponent,
    StressAlgebra.coordinateFactor, NaturalAxisData.D, NaturalAxisData.A, NaturalAxisData.d]
  field_simp; ring

section SmoothPairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An activated value, a reference value, and a smooth factor `factor` with
`activated - reference = w · factor` on `Ω`; all three components are smooth on `Ω`. The
operations `SmoothPair.add`, `SmoothPair.mul` and `SmoothPair.div` build such factors for sums,
products and quotients. -/
structure SmoothPair (Ω : Set E) (w : E → ℝ) where
  /-- The activated value. -/
  activated : E → ℝ
  /-- The reference value. -/
  reference : E → ℝ
  /-- The factor of the difference after division by `w`. -/
  factor : E → ℝ
  /-- The activated value is smooth on `Ω`. -/
  activated_smooth : ContDiffOn ℝ ∞ activated Ω
  /-- The reference value is smooth on `Ω`. -/
  reference_smooth : ContDiffOn ℝ ∞ reference Ω
  /-- The factor is smooth on `Ω`. -/
  factor_smooth : ContDiffOn ℝ ∞ factor Ω
  /-- The difference identity `activated - reference = w · factor` on `Ω`. -/
  difference : ∀ p ∈ Ω, activated p - reference p = w p * factor p

namespace SmoothPair

variable {Ω : Set E} {w : E → ℝ}

/-- The pair with equal activated and reference values and zero factor. -/
noncomputable def common (F : E → ℝ) (hF : ContDiffOn ℝ ∞ F Ω) : SmoothPair Ω w where
  activated := F
  reference := F
  factor := fun _ ↦ 0
  activated_smooth := hF
  reference_smooth := hF
  factor_smooth := contDiffOn_const
  difference := by intro p hp; simp

/-- Sum of two pairs; the factors add. -/
noncomputable def add (A B : SmoothPair Ω w) : SmoothPair Ω w where
  activated := fun p ↦ A.activated p + B.activated p
  reference := fun p ↦ A.reference p + B.reference p
  factor := fun p ↦ A.factor p + B.factor p
  activated_smooth := A.activated_smooth.add B.activated_smooth
  reference_smooth := A.reference_smooth.add B.reference_smooth
  factor_smooth := A.factor_smooth.add B.factor_smooth
  difference := by intro p hp; nlinarith [A.difference p hp, B.difference p hp]

/-- Negation of a pair. -/
noncomputable def neg (A : SmoothPair Ω w) : SmoothPair Ω w where
  activated := fun p ↦ -A.activated p
  reference := fun p ↦ -A.reference p
  factor := fun p ↦ -A.factor p
  activated_smooth := A.activated_smooth.neg
  reference_smooth := A.reference_smooth.neg
  factor_smooth := A.factor_smooth.neg
  difference := by intro p hp; nlinarith [A.difference p hp]

/-- Difference of two pairs. -/
noncomputable def sub (A B : SmoothPair Ω w) : SmoothPair Ω w := A.add B.neg

/-- Product of two pairs, with factor `a' B + A_r b'` from the Leibniz splitting of `AB - A_r B_r`.
-/
noncomputable def mul (A B : SmoothPair Ω w) : SmoothPair Ω w where
  activated := fun p ↦ A.activated p * B.activated p
  reference := fun p ↦ A.reference p * B.reference p
  factor := fun p ↦ A.factor p * B.activated p + A.reference p * B.factor p
  activated_smooth := A.activated_smooth.mul B.activated_smooth
  reference_smooth := A.reference_smooth.mul B.reference_smooth
  factor_smooth :=
      (A.factor_smooth.mul B.activated_smooth).add (A.reference_smooth.mul B.factor_smooth)
  difference p hp := by
    linear_combination B.activated p * A.difference p hp + A.reference p * B.difference p hp

/-- Reciprocal of a pair whose two values never vanish, with factor `-a' / (A A_r)`. -/
noncomputable def inv (A : SmoothPair Ω w)
    (ha : ∀ p ∈ Ω, A.activated p ≠ 0) (hr : ∀ p ∈ Ω, A.reference p ≠ 0) : SmoothPair Ω w where
  activated := fun p ↦ (A.activated p)⁻¹
  reference := fun p ↦ (A.reference p)⁻¹
  factor := fun p ↦ -A.factor p / (A.activated p * A.reference p)
  activated_smooth := A.activated_smooth.inv ha
  reference_smooth := A.reference_smooth.inv hr
  factor_smooth := A.factor_smooth.neg.div (A.activated_smooth.mul A.reference_smooth)
    (fun p hp ↦ mul_ne_zero (ha p hp) (hr p hp))
  difference p hp := by
    have hpa := ha p hp
    have hpr := hr p hp
    cas using A.difference p hp

/-- Quotient of two pairs, as a product with the reciprocal. -/
noncomputable def div (A B : SmoothPair Ω w)
    (ha : ∀ p ∈ Ω, B.activated p ≠ 0) (hr : ∀ p ∈ Ω, B.reference p ≠ 0) : SmoothPair Ω w :=
  A.mul (B.inv ha hr)

end SmoothPair

end SmoothPairs

/-- The partial derivative in `η` of a field on `(y, η)`. -/
noncomputable def etaD (F : Field) (p : Point) : ℝ :=
  deriv (fun η ↦ F (p.1, η)) p.2

/-- The first stock in log radius `y` (with `X = X₀ eʸ`), computed from a field `f` and five history
rows `H` by `stockOne`. -/
noncomputable def logViewOne (h X0 : ℝ) (f : Field) (H : HistoryRow → Field) (p : Point) : ℝ :=
  stockOne h (radius X0 p.1) p.2 (f p) (H .mass p) (etaD (H .mass) p)
    (H .angular p) (etaD (H .angular) p) (H .transport p) (etaD (H .transport) p)

/-- The second stock in log radius `y`, computed from `f`, `U`, and the history rows by `stockTwo`.
-/
noncomputable def logViewTwo (h X0 : ℝ) (f U : Field) (H : HistoryRow → Field) (p : Point) : ℝ :=
  stockTwo h (radius X0 p.1) p.2 (f p) (U p) (H .mass p) (etaD (H .mass) p)
    (H .energy p) (etaD (H .energy) p) (H .pressure p) (etaD (H .pressure) p)

/-- A profile's stocks equal the log-time formulas `logViewOne` and `logViewTwo` whenever the fields
and history rows agree after the change of variables `X = X₀ eʸ`. -/
private theorem profileStocks_logView {D : RadialDomain} (P : Profiles D) (h X0 : ℝ)
    {J : Set ℝ} (hJ : IsOpen J) {p : Point} (hη : p.2 ∈ J)
    (hmem : (radius X0 p.1, p.2) ∈ D.carrier) (hX : 0 < radius X0 p.1)
    {f U : Field} {H : HistoryRow → Field}
    (hfield : f p = P.f (radius X0 p.1, p.2)) (hf : f p ≠ 0)
    (hU : U p = P.U (radius X0 p.1, p.2))
    (hH : ∀ r ξ, ξ ∈ J → H r (p.1, ξ) = profileHistory P r (radius X0 p.1, ξ)) :
    profileStockOne P h (radius X0 p.1, p.2) = logViewOne h X0 f H p ∧
      profileStockTwo P h (radius X0 p.1, p.2) = logViewTwo h X0 f U H p := by
  have hv (r : HistoryRow) : H r p = profileHistory P r (radius X0 p.1, p.2) := hH r p.2 hη
  have hd (r : HistoryRow) : etaD (H r) p =
      parameterPartial (profileHistory P r) (radius X0 p.1, p.2) := by
    have he : (fun ξ ↦ H r (p.1, ξ)) =ᶠ[𝓝 p.2]
        fun ξ ↦ profileHistory P r (radius X0 p.1, ξ) := by
      filter_upwards [hJ.mem_nhds hη] with ξ hξ
      exact hH r ξ hξ
    exact he.deriv_eq.trans (parameterPartial_hasDerivAt D (profileHistory_smooth P r) hmem).deriv
  rw [profileStockOne_eq P h hmem hX.ne' (hfield ▸ hf), profileStockTwo_eq P h hmem hX]
  dsimp only [logViewOne, logViewTwo]
  rw [hfield, hU, hv .mass, hv .angular, hv .transport, hv .energy, hv .pressure,
    hd .mass, hd .angular, hd .transport, hd .energy, hd .pressure]
  exact ⟨rfl, rfl⟩

namespace FromReference

open ReferencePath

variable (N : ReferencePath.Input)

/-- The five history values of the reference profile at the endpoint `X₀`, used as initial data for
the activated histories. -/
noncomputable def initial {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    (P0 : ℝ → ℝ) (hP0 : ContDiff ℝ ∞ P0) : HistoryRow → ℝ → ℝ :=
  fun r η ↦ profileHistory (N.histories hδ hδT P0 hP0) r (N.endpoint, η)

/-- Each initial history row is smooth on the parameter interval. -/
theorem initial_smooth {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    (P0 : ℝ → ℝ) (hP0 : ContDiff ℝ ∞ P0) (r : HistoryRow) :
    ContDiffOn ℝ ∞ (initial N hδ hδT P0 hP0 r) parameterInterval := by
  apply (profileHistory_smooth (N.histories hδ hδT P0 hP0) r).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn
  intro η hη
  simpa only [radius, Real.exp_zero, mul_one, id_eq] using
    StressActivation.FromReference.log_radius_mem N 0 hη

/-- The first stock of the activated profile is `logViewOne` of the activated fields and histories.
-/
theorem stockOne_logView {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < rampLimit) (κ h : ℝ) (P0 : ℝ → ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (y : ℝ) {η : ℝ} (hη : η ∈ parameterInterval) :
    profileStockOne (StressActivation.FromReference.histories N hT hδ hδT κ P0 hP0) h
      (radius N.endpoint y, η) =
      logViewOne h N.endpoint (activatedAngular T κ (StressActivation.FromReference.refLog N δ))
        (logHistory N.endpoint (initial N hδ hδT P0 hP0)
          (activatedAngular T κ (StressActivation.FromReference.refLog N δ))
          (controlled T κ (StressActivation.FromReference.refAxial N δ))) (y, η) :=
  (profileStocks_logView _ h N.endpoint parameterInterval_open (p := (y, η)) hη
    (StressActivation.FromReference.log_radius_mem N y hη) (mul_pos N.endpoint_pos (Real.exp_pos y))
    (StressActivation.FromReference.f_logPullback N hT hδ hδT κ y hη).symm (Real.exp_pos _).ne'
    (StressActivation.FromReference.U_logPullback N hT hδ hδT κ y hη).symm fun r _ hξ ↦
      (StressActivation.FromReference.histories_log_formula N hT hδ hδT κ P0 hP0 r y hξ).symm).1

/-- The second stock of the activated profile is `logViewTwo` of the activated fields and histories.
-/
theorem stockTwo_logView {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < rampLimit) (κ h : ℝ) (P0 : ℝ → ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (y : ℝ) {η : ℝ} (hη : η ∈ parameterInterval) :
    profileStockTwo (StressActivation.FromReference.histories N hT hδ hδT κ P0 hP0) h
      (radius N.endpoint y, η) =
      logViewTwo h N.endpoint (activatedAngular T κ (StressActivation.FromReference.refLog N δ))
        (controlled T κ (StressActivation.FromReference.refAxial N δ))
        (logHistory N.endpoint (initial N hδ hδT P0 hP0)
          (activatedAngular T κ (StressActivation.FromReference.refLog N δ))
          (controlled T κ (StressActivation.FromReference.refAxial N δ))) (y, η) :=
  (profileStocks_logView _ h N.endpoint parameterInterval_open (p := (y, η)) hη
    (StressActivation.FromReference.log_radius_mem N y hη) (mul_pos N.endpoint_pos (Real.exp_pos y))
    (StressActivation.FromReference.f_logPullback N hT hδ hδT κ y hη).symm (Real.exp_pos _).ne'
    (StressActivation.FromReference.U_logPullback N hT hδ hδT κ y hη).symm fun r _ hξ ↦
      (StressActivation.FromReference.histories_log_formula N hT hδ hδT κ P0 hP0 r y hξ).symm).2

/-- The stocks of the reference profile are `logViewOne` and `logViewTwo` of the reference fields
and histories. -/
theorem reference_stocks_logView {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    (h : ℝ) (P0 : ℝ → ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (y : ℝ) {η : ℝ} (hη : η ∈ parameterInterval) :
    let L := StressActivation.FromReference.refLog N δ
    let U := StressActivation.FromReference.refAxial N δ
    let H := logHistory N.endpoint (initial N hδ hδT P0 hP0) (referenceAngular L) U
    profileStockOne (N.histories hδ hδT P0 hP0) h (radius N.endpoint y, η) =
        logViewOne h N.endpoint (referenceAngular L) H (y, η) ∧
      profileStockTwo (N.histories hδ hδT P0 hP0) h (radius N.endpoint y, η) =
        logViewTwo h N.endpoint (referenceAngular L) U H (y, η) :=
  profileStocks_logView _ h N.endpoint parameterInterval_open (p := (y, η)) hη
    (StressActivation.FromReference.log_radius_mem N y hη) (mul_pos N.endpoint_pos (Real.exp_pos y))
    (StressActivation.FromReference.refF_logPullback N hδ hδT y hη).symm (Real.exp_pos _).ne'
    (StressActivation.FromReference.refU_logPullback N hδ hδT y hη).symm fun r _ hξ ↦
      (StressActivation.FromReference.reference_histories_log_formula N hδ hδT P0 hP0 r y hξ).symm

end FromReference

open ActivationBounds (ScaledPoint scaledDomain scaledDistance)

/-- Smooth pairs on the scaled domain whose difference carries the flat weight `y e_a`. -/
abbrev StockPair (J : Set ℝ) := SmoothPair (scaledDomain J) scaledDistance

/-- The `η`-derivative of a stock pair is a stock pair with the same weight, since `y e_a` does not
depend on `η`. -/
noncomputable def etaPair {J : Set ℝ} (hJ : IsOpen J) (A : StockPair J) : StockPair J where
  activated := ActivationBounds.etaD A.activated
  reference := ActivationBounds.etaD A.reference
  factor := ActivationBounds.etaD A.factor
  activated_smooth := ActivationBounds.etaD_smooth hJ A.activated_smooth
  reference_smooth := ActivationBounds.etaD_smooth hJ A.reference_smooth
  factor_smooth := ActivationBounds.etaD_smooth hJ A.factor_smooth
  difference := by
    intro q hq
    have he := ActivationBounds.etaD_congr hJ A.difference hq
    have hs : ActivationBounds.etaD (fun z ↦ A.activated z - A.reference z) q =
        ActivationBounds.etaD A.activated q - ActivationBounds.etaD A.reference q :=
      ((ActivationBounds.etaD_hasDerivAt hJ A.activated_smooth hq).sub
        (ActivationBounds.etaD_hasDerivAt hJ A.reference_smooth hq)).deriv
    rw [hs, ActivationBounds.etaD_scaledDistance_mul] at he
    exact he

/-- The damped axial field against its reference, with factor `controlledErrorFactor`. -/
noncomputable def controlledPair {J : Set ℝ} (hJ : IsOpen J) {U : Field}
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier) : StockPair J where
  activated := ActivationBounds.controlledValue U
  reference := ActivationBounds.rescale U
  factor := ActivationBounds.controlledErrorFactor U
  activated_smooth := ActivationBounds.controlledValue_smooth hJ hU
  reference_smooth := ActivationBounds.rescale_smooth hJ hU
  factor_smooth := ActivationBounds.controlledErrorFactor_smooth hJ hU
  difference := by intro q hq; dsimp only [ActivationBounds.controlledValue]; ring

/-- The activated angular amplitude `ϕ` against `ϕ_r`, with factor `angularErrorFactor`. -/
noncomputable def angularPair {J : Set ℝ} (hJ : IsOpen J) {L : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier) : StockPair J where
  activated := ActivationBounds.angularValue L
  reference := fun q ↦ Real.exp (ActivationBounds.rescale L q)
  factor := ActivationBounds.angularErrorFactor L
  activated_smooth := (ActivationBounds.controlledValue_smooth hJ hL).exp
  reference_smooth := (ActivationBounds.rescale_smooth hJ hL).exp
  factor_smooth := ActivationBounds.angularErrorFactor_smooth hJ hL
  difference q _ := ActivationBounds.angularValue_sub L q

/-- One activated history row against its reference row, with factor `historyErrorFactor`. -/
noncomputable def historyPair (X0 : ℝ) (initial : HistoryRow → ℝ → ℝ)
    {J : Set ℝ} (hJ : IsOpen J) {L U : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier)
    (hi : ∀ r, ContDiffOn ℝ ∞ (initial r) J) (r : HistoryRow) : StockPair J where
  activated :=
      fun q ↦ ActivationBounds.rescale (logHistory X0 initial (referenceAngular L) U r) q +
    scaledDistance q * ActivationBounds.historyErrorFactor X0 L U r q
  reference := ActivationBounds.rescale (logHistory X0 initial (referenceAngular L) U r)
  factor := ActivationBounds.historyErrorFactor X0 L U r
  activated_smooth := (ActivationBounds.rescale_smooth hJ
    (logHistory_smooth X0 initial hJ hL.exp hU r (hi r))).add
      (ActivationBounds.scaledDistance_smooth.contDiffOn.mul
        (ActivationBounds.historyErrorFactor_smooth X0 hJ hL hU r))
  reference_smooth := ActivationBounds.rescale_smooth hJ
    (logHistory_smooth X0 initial hJ hL.exp hU r (hi r))
  factor_smooth := ActivationBounds.historyErrorFactor_smooth X0 hJ hL hU r
  difference := by intro q hq; ring

/-- For `T ≠ 0` the activated value of `historyPair` is the activated history on the fixed clock. -/
private theorem historyPair_activated_eq (X0 : ℝ) (initial : HistoryRow → ℝ → ℝ)
    {J : Set ℝ} (hJ : IsOpen J) {L U : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier)
    (hi : ∀ r, ContDiffOn ℝ ∞ (initial r) J)
    {T : ℝ} (hT : T ≠ 0) (κ : ℝ) (r : HistoryRow) (u : ℝ) {η : ℝ} (hη : η ∈ J) :
    (historyPair X0 initial hJ hL hU hi r).activated ((κ, T), (u, η)) =
      logHistory X0 initial (activatedAngular T κ L) (controlled T κ U) r (T * u, η) := by
  have he := ActivationBounds.history_scaled_factor hT κ X0 initial hJ hL hU r u hη
  dsimp only [historyPair, ActivationBounds.rescale]
  linarith

/-- For `T ≠ 0` the activated value of `angularPair` is `ϕ` on the fixed clock. -/
private theorem angularPair_activated_eq {J : Set ℝ} (hJ : IsOpen J) {L : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    {T : ℝ} (hT : T ≠ 0) (κ u : ℝ) {η : ℝ} (hη : η ∈ J) :
    (angularPair hJ hL).activated ((κ, T), (u, η)) = activatedAngular T κ L (T * u, η) := by
  dsimp only [angularPair, ActivationBounds.angularValue, activatedAngular]
  rw [ActivationBounds.controlledValue_eq hT κ hJ hL u hη]

/-- The physical radius `X = X₀ e^{T u}` on the fixed clock. -/
noncomputable def scaledRadius (X0 : ℝ) (q : ScaledPoint) : ℝ := radius X0 (q.1.2 * q.2.1)

/-- `scaledRadius X₀` is smooth. -/
private theorem scaledRadius_smooth (X0 : ℝ) : ContDiff ℝ ∞ (scaledRadius X0) :=
  (radius_smooth X0).comp (contDiff_fst.snd.mul contDiff_snd.fst)

/-- `scaledRadius X₀` is positive when `X₀` is. -/
private theorem scaledRadius_pos {X0 : ℝ} (hX0 : 0 < X0) (q : ScaledPoint) :
    0 < scaledRadius X0 q :=
  mul_pos hX0 (Real.exp_pos _)

/-- A constant, as a pair with zero factor. -/
noncomputable def constantPair (J : Set ℝ) (c : ℝ) : StockPair J :=
  SmoothPair.common (fun _ ↦ c) contDiffOn_const

/-- A smooth function of `η` alone, as a pair with zero factor. -/
noncomputable def parameterPair (J : Set ℝ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : StockPair J :=
  SmoothPair.common (fun q ↦ g q.2.2) (hg.comp contDiff_snd.snd).contDiffOn

/-- The radius `X`, as a pair with zero factor. -/
noncomputable def radiusPair (J : Set ℝ) (X0 : ℝ) : StockPair J :=
  SmoothPair.common (scaledRadius X0) (scaledRadius_smooth X0).contDiffOn

/-- The factor `√(2X)`, as a pair with zero factor. -/
noncomputable def sqrtRadiusPair (J : Set ℝ) {X0 : ℝ} (hX0 : 0 < X0) : StockPair J :=
  SmoothPair.common (fun q ↦ Real.sqrt (2 * scaledRadius X0 q))
    ((contDiff_const.mul (scaledRadius_smooth X0)).sqrt
      (fun q ↦ (mul_pos (by norm_num) (scaledRadius_pos hX0 q)).ne')).contDiffOn

/-- The coefficient `d(η) = 1 - η²`, as a pair with zero factor. -/
noncomputable def dPair (J : Set ℝ) : StockPair J :=
  parameterPair J NaturalAxisData.d (contDiff_const.sub (contDiff_id.pow 2))

/-- The coefficient `L(h, η)`, as a pair with zero factor. -/
noncomputable def lPair (J : Set ℝ) (h : ℝ) : StockPair J :=
  parameterPair J (NaturalAxisData.L h)
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

/-- The coordinate `η`, as a pair with zero factor. -/
noncomputable def etaPairCommon (J : Set ℝ) : StockPair J := parameterPair J id contDiff_id

/-- The pair version of `massFlux`, built from history pairs `H` and their `η`-derivatives `Hη`. -/
noncomputable def massFluxPair {J : Set ℝ} (h X0 : ℝ)
    (H Hη : HistoryRow → StockPair J) : StockPair J :=
  ((radiusPair J X0).sub
    ((parameterPair J (fun η ↦ 2 * NaturalAxisData.D h * η) (contDiff_const.mul contDiff_id)).mul
      (H .mass))).sub ((dPair J).mul (Hη .mass))

/-- The pair version of `angularRemainder`. -/
noncomputable def angularRemainderPair {J : Set ℝ} (h : ℝ)
    (H Hη : HistoryRow → StockPair J) : StockPair J :=
  ((((constantPair J (1 - h)).mul (H .angular)).sub
    ((parameterPair J (fun η ↦ NaturalAxisData.D h * η) (contDiff_const.mul contDiff_id)).mul
      (Hη .angular))).sub ((dPair J).mul (Hη .transport))).add
        ((parameterPair J (fun η ↦ 2 * (h - NaturalAxisData.D h) * η)
          (contDiff_const.mul contDiff_id)).mul (H .transport))

/-- The pair version of `stockOne`: activated and reference first stocks with a smooth factor for
their difference. -/
noncomputable def stockOnePair {J : Set ℝ} (h : ℝ) {X0 : ℝ} (hX0 : 0 < X0)
    (hcoef : ∀ η ∈ J, NaturalAxisData.L h η ≠ 0)
    (F : StockPair J) (H Hη : HistoryRow → StockPair J)
    (hfa : ∀ q ∈ scaledDomain J, F.activated q ≠ 0)
    (hfr : ∀ q ∈ scaledDomain J, F.reference q ≠ 0) : StockPair J := by
  have hne {g : ScaledPoint → ℝ} (hg : ∀ q ∈ scaledDomain J, g q ≠ 0) (q : ScaledPoint)
      (hq : q ∈ scaledDomain J) : 2 * scaledRadius X0 q * g q ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (scaledRadius_pos hX0 q).ne') (hg q hq)
  let num := (massFluxPair h X0 H Hη).neg.add ((angularRemainderPair h H Hη).div
    (((constantPair J 2).mul (radiusPair J X0)).mul F) (hne hfa) (hne hfr))
  exact num.div (lPair J h) (fun q hq ↦ hcoef q.2.2 hq.2.2) (fun q hq ↦ hcoef q.2.2 hq.2.2)

/-- The pair version of `stockTwo`. -/
noncomputable def stockTwoPair {J : Set ℝ} (h : ℝ) {X0 : ℝ} (hX0 : 0 < X0)
    (hcoef : ∀ η ∈ J, NaturalAxisData.L h η ≠ 0)
    (F U : StockPair J) (H Hη : HistoryRow → StockPair J)
    (hfa : ∀ q ∈ scaledDomain J, F.activated q ≠ 0)
    (hfr : ∀ q ∈ scaledDomain J, F.reference q ≠ 0) : StockPair J := by
  let num := (((((massFluxPair h X0 H Hη).neg.mul U).add
    ((constantPair J (NaturalAxisData.D h)).mul
        ((H .mass).sub ((etaPairCommon J).mul (Hη .mass))))).add
    ((parameterPair J (fun η ↦ 4 * h * η) (contDiff_const.mul contDiff_id)).mul (H .energy))).sub
    ((dPair J).mul (Hη .energy))).add
      ((radiusPair J X0).mul (((parameterPair J (fun η ↦ 4 * NaturalAxisData.A h * η)
        (contDiff_const.mul contDiff_id)).mul (H .pressure)).sub ((dPair J).mul (Hη .pressure))))
  have hne {g : ScaledPoint → ℝ} (hg : ∀ q ∈ scaledDomain J, g q ≠ 0) (q : ScaledPoint)
      (hq : q ∈ scaledDomain J) :
      NaturalAxisData.L h q.2.2 * Real.sqrt (2 * scaledRadius X0 q) * g q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hcoef q.2.2 hq.2.2)
      (Real.sqrt_pos.mpr (mul_pos two_pos (scaledRadius_pos hX0 q))).ne') (hg q hq)
  exact num.div (((lPair J h).mul (sqrtRadiusPair J hX0)).mul F) (hne hfa) (hne hfr)

/-- The two values of `stockOnePair` are `stockOne` of the activated and of the reference inputs. -/
private theorem stockOnePair_values {J : Set ℝ} (h : ℝ) {X0 : ℝ} (hX0 : 0 < X0)
    (hcoef : ∀ η ∈ J, NaturalAxisData.L h η ≠ 0)
    (F : StockPair J) (H Hη : HistoryRow → StockPair J)
    (hfa : ∀ q ∈ scaledDomain J, F.activated q ≠ 0)
    (hfr : ∀ q ∈ scaledDomain J, F.reference q ≠ 0) (q : ScaledPoint) :
    (stockOnePair h hX0 hcoef F H Hη hfa hfr).activated q =
      stockOne h (scaledRadius X0 q) q.2.2 (F.activated q)
        ((H .mass).activated q) ((Hη .mass).activated q)
        ((H .angular).activated q) ((Hη .angular).activated q)
        ((H .transport).activated q) ((Hη .transport).activated q) ∧
    (stockOnePair h hX0 hcoef F H Hη hfa hfr).reference q =
      stockOne h (scaledRadius X0 q) q.2.2 (F.reference q)
        ((H .mass).reference q) ((Hη .mass).reference q)
        ((H .angular).reference q) ((Hη .angular).reference q)
        ((H .transport).reference q) ((Hη .transport).reference q) := by
  dsimp only [stockOnePair, massFluxPair, angularRemainderPair, constantPair, parameterPair,
    radiusPair, dPair, lPair, SmoothPair.common, SmoothPair.add, SmoothPair.sub,
    SmoothPair.neg, SmoothPair.mul, SmoothPair.div, SmoothPair.inv,
    stockOne, massFlux, angularRemainder]
  constructor <;> ring

/-- The two values of `stockTwoPair` are `stockTwo` of the activated and of the reference inputs. -/
private theorem stockTwoPair_values {J : Set ℝ} (h : ℝ) {X0 : ℝ} (hX0 : 0 < X0)
    (hcoef : ∀ η ∈ J, NaturalAxisData.L h η ≠ 0)
    (F U : StockPair J) (H Hη : HistoryRow → StockPair J)
    (hfa : ∀ q ∈ scaledDomain J, F.activated q ≠ 0)
    (hfr : ∀ q ∈ scaledDomain J, F.reference q ≠ 0) (q : ScaledPoint) :
    (stockTwoPair h hX0 hcoef F U H Hη hfa hfr).activated q =
      stockTwo h (scaledRadius X0 q) q.2.2 (F.activated q) (U.activated q)
        ((H .mass).activated q) ((Hη .mass).activated q)
        ((H .energy).activated q) ((Hη .energy).activated q)
        ((H .pressure).activated q) ((Hη .pressure).activated q) ∧
    (stockTwoPair h hX0 hcoef F U H Hη hfa hfr).reference q =
      stockTwo h (scaledRadius X0 q) q.2.2 (F.reference q) (U.reference q)
        ((H .mass).reference q) ((Hη .mass).reference q)
        ((H .energy).reference q) ((Hη .energy).reference q)
        ((H .pressure).reference q) ((Hη .pressure).reference q) := by
  dsimp only [stockTwoPair, massFluxPair, constantPair, parameterPair,
    radiusPair, sqrtRadiusPair, etaPairCommon, dPair, lPair, SmoothPair.common,
    SmoothPair.add, SmoothPair.sub, SmoothPair.neg, SmoothPair.mul, SmoothPair.div,
    SmoothPair.inv, stockTwo, massFlux, id_eq]
  constructor <;> ring

section ConstructedFactors

variable (h : ℝ) {X0 : ℝ} (hX0 : 0 < X0) (initial : HistoryRow → ℝ → ℝ)
    {J : Set ℝ} (hJ : IsOpen J) {L U : Field}
    (hL : ContDiffOn ℝ ∞ L (logDomain J hJ).carrier)
    (hU : ContDiffOn ℝ ∞ U (logDomain J hJ).carrier)
    (hi : ∀ r, ContDiffOn ℝ ∞ (initial r) J)
    (hcoef : ∀ η ∈ J, NaturalAxisData.L h η ≠ 0)

/-- The first stock of the activated and reference profiles, as a stock pair built from the angular
pair and the five history pairs. -/
noncomputable def activationOnePair : StockPair J :=
  stockOnePair h hX0 hcoef (angularPair hJ hL)
    (historyPair X0 initial hJ hL hU hi)
    (fun r ↦ etaPair hJ (historyPair X0 initial hJ hL hU hi r))
    (fun _q _ ↦ (Real.exp_pos _).ne') (fun _q _ ↦ (Real.exp_pos _).ne')

/-- The second stock of the activated and reference profiles, as a stock pair. -/
private noncomputable def activationTwoPair : StockPair J :=
  stockTwoPair h hX0 hcoef (angularPair hJ hL) (controlledPair hJ hU)
    (historyPair X0 initial hJ hL hU hi)
    (fun r ↦ etaPair hJ (historyPair X0 initial hJ hL hU hi r))
    (fun _q _ ↦ (Real.exp_pos _).ne') (fun _q _ ↦ (Real.exp_pos _).ne')

/-- The activated value of the `η`-derivative of a history pair is the `η`-derivative of the
activated history. -/
private theorem historyEtaPair_activated {T : ℝ} (hT : T ≠ 0) (κ u : ℝ)
    {η : ℝ} (hη : η ∈ J) (r : HistoryRow) :
    (etaPair hJ (historyPair X0 initial hJ hL hU hi r)).activated ((κ, T), (u, η)) =
      etaD (logHistory X0 initial (activatedAngular T κ L) (controlled T κ U) r) (T * u, η) := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hJ.mem_nhds hη] with ξ hξ
  exact historyPair_activated_eq X0 initial hJ hL hU hi hT κ r u hξ

include hX0 hJ hL hU hi hcoef in
/-- Both stock differences `p_s - p_{s,r}` factor as `y e_a` times a function smooth on the scaled
domain, including the zero-width face `T = 0`. The hypotheses concern only the fields, the initial
history values, and `L ≠ 0`. -/
theorem exists_log_stock_factors :
    ∃ P Q : ScaledPoint → ℝ,
      ContDiffOn ℝ ∞ P (scaledDomain J) ∧ ContDiffOn ℝ ∞ Q (scaledDomain J) ∧
      ∀ T : ℝ, T ≠ 0 → ∀ κ u η : ℝ, η ∈ J →
        logViewOne h X0 (activatedAngular T κ L)
            (logHistory X0 initial (activatedAngular T κ L) (controlled T κ U)) (T * u, η) -
          logViewOne h X0 (referenceAngular L)
            (logHistory X0 initial (referenceAngular L) U) (T * u, η) =
            scaledDistance ((κ, T), (u, η)) * P ((κ, T), (u, η)) ∧
        logViewTwo h X0 (activatedAngular T κ L) (controlled T κ U)
            (logHistory X0 initial (activatedAngular T κ L) (controlled T κ U)) (T * u, η) -
          logViewTwo h X0 (referenceAngular L) U
            (logHistory X0 initial (referenceAngular L) U) (T * u, η) =
            scaledDistance ((κ, T), (u, η)) * Q ((κ, T), (u, η)) := by
  let A := activationOnePair h hX0 initial hJ hL hU hi hcoef
  let B := activationTwoPair h hX0 initial hJ hL hU hi hcoef
  refine ⟨A.factor, B.factor, A.factor_smooth, B.factor_smooth, ?_⟩
  intro T hT κ u η hη
  have hq : ((κ, T), (u, η)) ∈ scaledDomain J := ⟨mem_univ _, mem_univ _, hη⟩
  constructor
  · convert (activationOnePair h hX0 initial hJ hL hU hi hcoef).difference ((κ, T), (u, η)) hq
      using 2
    · symm
      erw [activationOnePair, (stockOnePair_values ..).1]
      dsimp only [logViewOne, scaledRadius]
      rw [angularPair_activated_eq hJ hL hT κ u hη,
        historyPair_activated_eq X0 initial hJ hL hU hi hT κ .mass u hη,
        historyPair_activated_eq X0 initial hJ hL hU hi hT κ .angular u hη,
        historyPair_activated_eq X0 initial hJ hL hU hi hT κ .transport u hη,
        historyEtaPair_activated initial hJ hL hU hi hT κ u hη .mass,
        historyEtaPair_activated initial hJ hL hU hi hT κ u hη .angular,
        historyEtaPair_activated initial hJ hL hU hi hT κ u hη .transport]
    · erw [activationOnePair, (stockOnePair_values ..).2]
      rfl
  · convert (activationTwoPair h hX0 initial hJ hL hU hi hcoef).difference ((κ, T), (u, η)) hq
      using 2
    · symm
      erw [activationTwoPair, (stockTwoPair_values ..).1]
      dsimp only [logViewTwo, scaledRadius]
      rw [angularPair_activated_eq hJ hL hT κ u hη,
        historyPair_activated_eq X0 initial hJ hL hU hi hT κ .mass u hη,
        historyPair_activated_eq X0 initial hJ hL hU hi hT κ .energy u hη,
        historyPair_activated_eq X0 initial hJ hL hU hi hT κ .pressure u hη,
        historyEtaPair_activated initial hJ hL hU hi hT κ u hη .mass,
        historyEtaPair_activated initial hJ hL hU hi hT κ u hη .energy,
        historyEtaPair_activated initial hJ hL hU hi hT κ u hη .pressure]
      change stockTwo _ _ _ _ (ActivationBounds.controlledValue U ((κ, T), (u, η))) _ _ _ _ _ _ = _
      rw [ActivationBounds.controlledValue_eq hT κ hJ hU u hη]
    · erw [activationTwoPair, (stockTwoPair_values ..).2]
      rfl

include hX0 hJ hL hU hi hcoef in
/-- The first half of (B.28): every fixed `η`-derivative of `p_s - p_{s,r}` is bounded by `M y e_a`,
with one constant for all widths `0 < T ≤ T₀` and all `κ ∈ [0, 1]`. -/
theorem log_stocks_uniform_jets {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J)
    (T0 : ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T ∈ Ioc (0 : ℝ) T0, ∀ κ ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) T, ∀ η ∈ K,
        |iteratedDeriv n (fun ξ ↦
          logViewOne h X0 (activatedAngular T κ L)
              (logHistory X0 initial (activatedAngular T κ L) (controlled T κ U)) (y, ξ) -
            logViewOne h X0 (referenceAngular L)
              (logHistory X0 initial (referenceAngular L) U) (y, ξ)) η| ≤ M * y * activation T κ y ∧
        |iteratedDeriv n (fun ξ ↦
          logViewTwo h X0 (activatedAngular T κ L) (controlled T κ U)
              (logHistory X0 initial (activatedAngular T κ L) (controlled T κ U)) (y, ξ) -
            logViewTwo h X0 (referenceAngular L) U
              (logHistory X0 initial (referenceAngular L) U) (y, ξ)) η| ≤
                  M * y * activation T κ y := by
  obtain ⟨P, Q, hP, hQ, hfactor⟩ := exists_log_stock_factors h hX0 initial hJ hL hU hi hcoef
  obtain ⟨M₁, hM₁, hb₁⟩ := ActivationBounds.width_uniform_jet_bound hJ hK hKJ hP
    (E := fun κ T y η ↦ logViewOne h X0 (activatedAngular T κ L)
      (logHistory X0 initial (activatedAngular T κ L) (controlled T κ U)) (y, η) -
        logViewOne h X0 (referenceAngular L) (logHistory X0 initial (referenceAngular L) U) (y, η))
    (fun κ T hT u η hη ↦ (hfactor T hT.ne' κ u η hη).1) T0 n
  obtain ⟨M₂, _, hb₂⟩ := ActivationBounds.width_uniform_jet_bound hJ hK hKJ hQ
    (E := fun κ T y η ↦ logViewTwo h X0 (activatedAngular T κ L) (controlled T κ U)
      (logHistory X0 initial (activatedAngular T κ L) (controlled T κ U)) (y, η) -
        logViewTwo h X0 (referenceAngular L) U (logHistory X0 initial (referenceAngular L) U)
            (y, η))
    (fun κ T hT u η hη ↦ (hfactor T hT.ne' κ u η hη).2) T0 n
  refine ⟨max M₁ M₂, hM₁.trans (le_max_left _ _), ?_⟩
  intro T hT κ hκ y hy η hη
  have hb1 := hb₁ T hT κ hκ y hy η hη
  have hb2 := hb₂ T hT κ hκ y hy η hη
  have ha : 0 ≤ y * activation T κ y := mul_nonneg hy.1 (activation_nonneg T κ y hκ.2)
  have hinc1 := mul_nonneg (sub_nonneg.mpr (le_max_left M₁ M₂)) ha
  have hinc2 := mul_nonneg (sub_nonneg.mpr (le_max_right M₁ M₂)) ha
  constructor <;> nlinarith

end ConstructedFactors

/-! ## Agreement of the reference stocks with the natural stress-free stocks -/

/-- Two profiles, possibly on different domains, whose fields agree on `[0, X]` and whose initial
values agree have the same history rows at `X`. -/
theorem profileHistory_congr_across {D E : RadialDomain} (P : Profiles D) (Q : Profiles E)
    (r : HistoryRow) {X η : ℝ} (hX : 0 ≤ X)
    (h0 : profileInitial P r η = profileInitial Q r η)
    (hf : ∀ x ∈ Icc (0 : ℝ) X, P.f (x, η) = Q.f (x, η))
    (hu : ∀ x ∈ Icc (0 : ℝ) X, P.U (x, η) = Q.U (x, η)) :
    profileHistory P r (X, η) = profileHistory Q r (X, η) := by
  rw [profileHistory_eq_initial_add_primitive, profileHistory_eq_initial_add_primitive]
  dsimp only
  rw [h0]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hX] at hx
  dsimp only [profileDensity]
  rw [hf x hx, hu x hx]

/-- Two profiles with equal fields at `(X, η)` and equal history rows for all nearby `η` have the
same stocks at `(X, η)`. -/
theorem profiles_stocks_congr {D E : RadialDomain} (P : Profiles D) (Q : Profiles E)
    (h : ℝ) {J : Set ℝ} (hJ : IsOpen J) {X η : ℝ} (hη : η ∈ J)
    (hp : (X, η) ∈ D.carrier) (hq : (X, η) ∈ E.carrier) (hX : 0 < X)
    (hf : P.f (X, η) = Q.f (X, η)) (hfne : Q.f (X, η) ≠ 0)
    (hu : P.U (X, η) = Q.U (X, η))
    (hH : ∀ r ξ, ξ ∈ J → profileHistory P r (X, ξ) = profileHistory Q r (X, ξ)) :
    profileStockOne P h (X, η) = profileStockOne Q h (X, η) ∧
      profileStockTwo P h (X, η) = profileStockTwo Q h (X, η) := by
  have hD (r : HistoryRow) : parameterPartial (profileHistory P r) (X, η) =
      parameterPartial (profileHistory Q r) (X, η) := by
    have he : (fun ξ ↦ profileHistory P r (X, ξ)) =ᶠ[𝓝 η]
        fun ξ ↦ profileHistory Q r (X, ξ) := by
      filter_upwards [hJ.mem_nhds hη] with ξ hξ
      exact hH r ξ hξ
    exact (parameterPartial_hasDerivAt D (profileHistory_smooth P r) hp).deriv.symm.trans
      (he.deriv_eq.trans (parameterPartial_hasDerivAt E (profileHistory_smooth Q r) hq).deriv)
  constructor
  · rw [profileStockOne_eq P h hp hX.ne' (hf.trans_ne hfne),
      profileStockOne_eq Q h hq hX.ne' hfne]
    change stockOne h X η (P.f (X, η))
      (profileHistory P .mass (X, η)) (parameterPartial (profileHistory P .mass) (X, η))
      (profileHistory P .angular (X, η)) (parameterPartial (profileHistory P .angular) (X, η))
      (profileHistory P .transport (X, η)) (parameterPartial (profileHistory P .transport) (X, η)) =
          _
    rw [hf, hH .mass η hη, hH .angular η hη, hH .transport η hη,
      hD .mass, hD .angular, hD .transport]
    rfl
  · rw [profileStockTwo_eq P h hp hX, profileStockTwo_eq Q h hq hX]
    change stockTwo h X η (P.f (X, η)) (P.U (X, η))
      (profileHistory P .mass (X, η)) (parameterPartial (profileHistory P .mass) (X, η))
      (profileHistory P .energy (X, η)) (parameterPartial (profileHistory P .energy) (X, η))
      (profileHistory P .pressure (X, η)) (parameterPartial (profileHistory P .pressure) (X, η)) = _
    rw [hf, hu, hH .mass η hη, hH .energy η hη, hH .pressure η hη,
      hD .mass, hD .energy, hD .pressure]
    rfl

/-- The domain of the natural axis profile as a `RadialDomain`, star-shaped toward the axis. -/
noncomputable def naturalDomain {Λ : ℝ} (hΛ : 0 < Λ) : RadialDomain where
  carrier := NaturalProfile.domain Λ
  isOpen := NaturalProfile.domain_isOpen Λ
  scale_mem := by
    intro p hp t ht
    apply NaturalProfile.domain_segment hΛ hp
    rcases le_total 0 p.1 with hx | hx
    · rw [uIcc_of_le hx]
      exact ⟨mul_nonneg ht.1 hx, mul_le_of_le_one_left hx ht.2⟩
    · rw [uIcc_of_ge hx]
      constructor
      · nlinarith [ht.2]
      · exact mul_nonpos_of_nonneg_of_nonpos ht.1 hx

section NaturalHistories

open NaturalProfile NaturalAxisBridge

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
    (F : ProfileFamily d Λ C) (hΛ : 0 < Λ) (hP0 : ContDiff ℝ ∞ P0)

/-- The natural axis profile packaged with its five history rows. -/
noncomputable def naturalHistories : Profiles (naturalDomain hΛ) where
  f := F.f
  U := F.U
  f_smooth := F.natural.f_smooth
  U_smooth := F.natural.U_smooth
  pressure0 := P0
  pressure0_smooth := fun _ _ ↦ hP0.contDiffAt

include hΛ in
/-- On the natural domain `radialPartial` agrees with the coordinate partial `∂_y`. -/
theorem radialPartial_natural_field {G : Field} (hG : ContDiffOn ℝ ∞ G (domain Λ))
    {p : Point} (hp : p ∈ domain Λ) : radialPartial G p = partialY G p :=
  (radialPartial_hasDerivAt (naturalDomain hΛ) hG hp).deriv.symm

include hΛ in
/-- On the natural domain `parameterPartial` agrees with the coordinate partial `∂_η`. -/
private theorem parameterPartial_natural_field {G : Field} (hG : ContDiffOn ℝ ∞ G (domain Λ))
    {p : Point} (hp : p ∈ domain Λ) : parameterPartial G p = partialEta G p :=
  (parameterPartial_hasDerivAt (naturalDomain hΛ) hG hp).deriv.symm

/-- The average history of `naturalHistories` is the natural radial average `Ū`. -/
theorem naturalHistories_average {p : Point} (hp : p ∈ domain Λ) :
    (naturalHistories F hΛ hP0).Ubar p = F.Ubar p := by
  change average F.U p = F.Ubar p
  by_cases hx : p.1 = 0
  · have he : p = (0, p.2) := Prod.ext hx rfl
    have hu0 : F.U (0, p.2) = NaturalAxisData.U j p.2 := F.natural.U_axis p.2 hp.2
    have hv0 : F.Ubar (0, p.2) = NaturalAxisData.U j p.2 := F.natural.average_axis p.2 hp.2
    rw [he, average_at_axis, hu0, hv0]
  · rw [average_eq_quotient F.U hx]
    change (∫ x in (0 : ℝ)..p.1, F.U (x, p.2)) / p.1 = F.Ubar p
    have hint : p.1 * F.Ubar p = ∫ x in (0 : ℝ)..p.1, F.U (x, p.2) :=
      F.natural.average_integral p hp
    rw [← hint, mul_div_cancel_left₀ _ hx]

/-- The pressure history of `naturalHistories` is the natural pressure `Π`. -/
theorem naturalHistories_pressure {p : Point} (hp : p ∈ domain Λ) :
    (naturalHistories F hΛ hP0).pressure p = F.Pi p := by
  have he := F.natural.pressure_integral p hp
  change F.Pi p - P0 p.2 = ∫ x in (0 : ℝ)..p.1, F.f (x, p.2) ^ 2 at he
  change P0 p.2 + (∫ x in (0 : ℝ)..p.1, F.f (x, p.2) ^ 2) = F.Pi p
  linarith

include hΛ in
/-- A field agreeing on the natural domain with a smooth field `G` has `η`-derivative `∂_η G`. -/
private theorem parameterPartial_eq_partialEta {G H : Field} (hG : ContDiffOn ℝ ∞ G (domain Λ))
    (he : ∀ q ∈ domain Λ, H q = G q) {p : Point} (hp : p ∈ domain Λ) :
    parameterPartial H p = partialEta G p := by
  change fderiv ℝ _ p (0, 1) = _
  rw [(Filter.eventuallyEq_of_mem ((domain_isOpen Λ).mem_nhds hp) he).fderiv_eq]
  exact parameterPartial_natural_field hΛ hG hp

/-- The transport coefficient `W` of `naturalHistories` is the natural `transportW`. -/
private theorem naturalHistories_W {p : Point} (hp : p ∈ domain Λ) :
    (naturalHistories F hΛ hP0).W h p = transportW h F.Ubar p := by
  rw [Profiles.W_formula _ h hp, naturalHistories_average F hΛ hP0 hp,
    parameterPartial_eq_partialEta hΛ F.natural.average_smooth
      (fun _ hq ↦ naturalHistories_average F hΛ hP0 hq) hp]
  rfl

/-- The sources of `naturalHistories` are `2 X f · S_q` and `S_n`, with both from (4.9). -/
private theorem naturalHistories_sources {p : Point} (hp : p ∈ domain Λ) (hf : F.f p ≠ 0) :
    (naturalHistories F hΛ hP0).angularSource h p =
      (2 * p.1 * F.f p) * NaturalEntrance.Sq h F.f F.U F.Ubar p ∧
    (naturalHistories F hΛ hP0).axialSource h p = NaturalEntrance.Sn h F.U F.Ubar F.Pi p := by
  let P := naturalHistories F hΛ hP0
  constructor
  · have hrad : radialPartial P.H p = 2 * F.f p + 2 * p.1 * partialY F.f p := by
      have hd := ((hasDerivAt_id p.1).const_mul 2).mul
        (radialPartial_hasDerivAt (naturalDomain hΛ) (F := F.f) F.natural.f_smooth hp)
      have he := (radialPartial_hasDerivAt (naturalDomain hΛ) P.H_smooth hp).unique hd
      simpa only [one_mul, mul_one, id_eq, Prod.eta,
        radialPartial_natural_field hΛ (G := F.f) F.natural.f_smooth hp] using he
    have heta : parameterPartial P.H p = 2 * p.1 * partialEta F.f p := by
      rw [P.parameterPartial_H hp]
      exact congrArg (fun t ↦ 2 * p.1 * t)
        (parameterPartial_natural_field hΛ (G := F.f) F.natural.f_smooth hp)
    change P.angularSource h p = _
    rw [Profiles.angularSource, hrad, heta, naturalHistories_W F hΛ hP0 hp]
    dsimp only [StressAlgebra.angularSource, P, naturalHistories, Profiles.H,
      NaturalEntrance.Sq, transportH, NaturalAxisData.D, NaturalAxisData.d,
      StressAlgebra.axialExponent, StressAlgebra.coordinateFactor]
    field_simp
  · rw [Profiles.axialSource, naturalHistories_W F hΛ hP0 hp,
      naturalHistories_pressure F hΛ hP0 hp, parameterPartial_eq_partialEta hΛ
        F.natural.pressure_smooth (fun _ hq ↦ naturalHistories_pressure F hΛ hP0 hq) hp]
    change StressAlgebra.axialSource h p.2 p.1 (transportW h F.Ubar p) (F.U p)
      (radialPartial F.U p) (parameterPartial F.U p) (F.Pi p) (F.f p ^ 2) (partialEta F.Pi p) = _
    rw [radialPartial_natural_field hΛ (G := F.U) F.natural.U_smooth hp,
      parameterPartial_natural_field hΛ (G := F.U) F.natural.U_smooth hp]
    dsimp only [NaturalEntrance.Sn]
    have hpressure : partialY F.Pi p = F.f p ^ 2 := F.natural.pressure_equation p hp
    rw [hpressure]
    dsimp only [StressAlgebra.axialSource, StressAlgebra.axialExponent,
      StressAlgebra.velocityExponent, StressAlgebra.coordinateFactor,
      NaturalAxisData.A, NaturalAxisData.D, NaturalAxisData.d, transportH]
    ring

/-- On the natural domain the integral-defined stocks equal the natural stress-free coordinates
`p₁`, `p₂`. -/
private theorem naturalHistories_stocks {p : Point} (hp : p ∈ domain Λ) (hX : 0 < p.1)
    (hL : NaturalAxisData.L h p.2 ≠ 0)
    (hf : ∀ x ∈ uIcc (0 : ℝ) p.1, F.f (x, p.2) ≠ 0) :
    profileStockOne (naturalHistories F hΛ hP0) h p = NaturalEntrance.p1 F.f p ∧
      profileStockTwo (naturalHistories F hΛ hP0) h p = NaturalEntrance.p2 F.f F.U p := by
  let P := naturalHistories F hΛ hP0
  have hi : primitive (P.angularSource h) p =
      ∫ x in (0 : ℝ)..p.1, (2 * x * F.f (x, p.2)) * NaturalEntrance.Sq h F.f F.U F.Ubar (x, p.2) :=
    intervalIntegral.integral_congr fun x hx ↦
      (naturalHistories_sources F hΛ hP0 (domain_segment hΛ hp hx) (hf x hx)).1
  have hn : primitive (P.axialSource h) p =
      ∫ x in (0 : ℝ)..p.1, NaturalEntrance.Sn h F.U F.Ubar F.Pi (x, p.2) :=
    intervalIntegral.integral_congr fun x hx ↦
      (naturalHistories_sources F hΛ hP0 (domain_segment hΛ hp hx) (hf x hx)).2
  constructor
  · change p.1 * (primitive (P.angularSource h) p / (p.1 * (2 * p.1 * F.f p))) /
      NaturalAxisData.L h p.2 = _
    rw [hi]
    exact (NaturalEntrance.p1_eq_scaled_regularAngularLag F.natural hΛ hp hX.ne' hL hf).symm
  · change p.1 * (primitive (P.axialSource h) p / p.1) /
      (NaturalAxisData.L h p.2 * (Real.sqrt (2 * p.1) * F.f p)) = _
    rw [hn]
    dsimp only [NaturalEntrance.p2, NaturalEntrance.angularVelocity]
    rw [show NaturalEntrance.ns F.U p = NaturalEntrance.regularAxialLag h F.U F.Ubar F.Pi p /
      NaturalAxisData.L h p.2 from NaturalEntrance.ns_eq_scaled_regularAxialLag F.natural hΛ hp
          hX.ne' hL]
    dsimp only [NaturalEntrance.regularAxialLag]
    ring

/-- On the natural part of the reference profile, endpoint included, the integral-defined stocks
equal the stress-free coordinates. The proof transfers the five history rows and their
`η`-derivatives from the natural solution. -/
theorem reference_stocks_natural {δ : ℝ} (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit)
    (y : ℝ) (hy : y ≤ δ) {η : ℝ} (hη : η ∈ ReferencePath.parameterInterval)
    (hL : NaturalAxisData.L h η ≠ 0) :
    let N := ReferencePath.Input.ofNatural hΛ F
    let p := N.fromLog (y, η)
    profileStockOne (N.histories hδ hδT P0 hP0) h p = NaturalEntrance.p1 F.f p ∧
      profileStockTwo (N.histories hδ hδT P0 hP0) h p = NaturalEntrance.p2 F.f F.U p := by
  let N := ReferencePath.Input.ofNatural hΛ F
  let P := N.histories hδ hδT P0 hP0
  let Q := naturalHistories F hΛ hP0
  let p := N.fromLog (y, η)
  change profileStockOne P h p = NaturalEntrance.p1 F.f p ∧
    profileStockTwo P h p = NaturalEntrance.p2 F.f F.U p
  have hyT : y < ReferencePath.rampLimit := by linarith
  have hp : p ∈ domain Λ := N.fromLog_mem ⟨hyT, hη⟩
  have hpN : p ∈ N.radialDomain.carrier :=
    StressActivation.FromReference.log_radius_mem N y hη
  have hX : 0 < p.1 := mul_pos N.endpoint_pos (Real.exp_pos _)
  have hupper : p.1 ≤ N.endpoint * Real.exp δ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) N.endpoint_pos.le
  have hfp : 0 < Q.f p := N.fromLog_f_pos ⟨hyT, hη⟩
  have hfields : P.f p = Q.f p := N.refF_eq_natural hδ hδT hη hupper
  have hUfields : P.U p = Q.U p := N.refU_eq_natural hδ hδT hη hupper
  have hagree := profiles_stocks_congr P Q h ReferencePath.parameterInterval_open hη
    hpN hp hX hfields hfp.ne' hUfields fun r ξ hξ ↦ profileHistory_congr_across P Q r hX.le
      (by cases r <;> rfl) (fun x hx ↦ N.refF_eq_natural hδ hδT hξ (hx.2.trans hupper))
      (fun x hx ↦ N.refU_eq_natural hδ hδT hξ (hx.2.trans hupper))
  have hY : Λ * p.1 ≤ 41 / 10 := by
    have hs : Λ * p.1 = 4 * Real.exp y := N.fromLog_scaled (y, η)
    have he : Real.exp y < 41 / 40 := by
      simpa only [ReferencePath.rampLimit, Real.exp_log (by norm_num : (0 : ℝ) < 41 / 40)] using
        Real.exp_lt_exp.mpr hyT
    rw [hs]
    linarith
  have hf (x) (hx : x ∈ uIcc (0 : ℝ) p.1) : F.f (x, p.2) ≠ 0 := by
    rw [uIcc_of_le hX.le] at hx
    exact (F.positive (x, p.2) (domain_segment hΛ hp (uIcc_of_le hX.le ▸ hx))
      (mul_nonneg hΛ.le hx.1) ((mul_le_mul_of_nonneg_left hx.2 hΛ.le).trans hY)).ne'
  have hnat := naturalHistories_stocks F hΛ hP0 hp hX hL hf
  exact ⟨hagree.1.trans hnat.1, hagree.2.trans hnat.2⟩

end NaturalHistories

end NavierStokes.ActivationStocks

end
