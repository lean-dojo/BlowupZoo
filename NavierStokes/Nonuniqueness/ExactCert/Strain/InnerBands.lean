/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNumbers
import FloatLib.Tactic.Interval

/-!
# The numbers of the bands of the bound (4.71) inside the ball

## Motivation

`cell_lower` proves the bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) on a
row of cells from its tests and the numbers of its band (`BandNumbers`). Do the 28 bands of
the rows `j < 869` have these numbers?

## The idea

Yes. For every band the generator prints the range of bands of `Q` that hold its lines with
the largest hints `qD0`, `qD1` on that range, the mantissa of its shift, and four Frobenius
bounds in units of `2⁻⁸⁰`. The kernel decides the checks on natural numbers of
`bandNumbers_of_checks`, and FloatLib's `interval` proves the margin, the one inequality with
`π`. The terms of the fourth derivatives enter by two tables of hints, `epsBetaHint` and
`epsThetaHint`, in units of `2⁻⁸⁰`; `interval` proves them from the hints of the fourth
differences. The smallest room of a margin is about `6.4·10⁻²⁴` when `π²` is replaced by
`9.8696066`, by the exact rational arithmetic of the generator.

## Main results

* `epsBetaHint_le`, `epsThetaHint_le` (one example, the November profile, the six entries):
  `4 · 10⁻¹¹ / 44 + epsBeta e ≤ epsBetaHint e / 2⁸⁰` and its twin.
* `bandNumbers00`, …, `bandNumbers27` (one example, the 28 bands): `BandNumbers` with the
  printed numbers. No hypothesis.
* `bandNumbers_all` (one example, all 28 bands): every band `k < 28` has `BandNumbers` with
  some numbers. No hypothesis.

## Relations

`bandNumbers_of_checks`, `epsBeta_le_of`, `epsTheta_le_of` (`Strain/InnerNumbers.lean`), the
bands `innerBand00`, … of `Strain/InnerNodes.lean`, the hints `Bands.qD0`, `Bands.qD1`,
`Bands.qG0`, `Bands.qG1` of the certificate of (4.72). `Strain/InnerFinal.lean` uses
`bandNumbers_all`.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-strain-inner.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

open NavierStokes.SpectralProfile CAS.Numerics NavierStokes.Nonuniqueness.Exact.Compensation

/-- Hints of `4 · 10⁻¹¹ / 44 + epsBeta e`, in units of `2⁻⁸⁰`. -/
def epsBetaHint (e : ℕ) : ℕ :=
  pick6 69348577418943111810 56127321781824043004
    7776513096440434125 69929582194222608788
    2164052608788688132 1589931379039353803 e

/-- Hints of `4 · 10⁻¹¹ / 44 + epsTheta e`, in units of `2⁻⁸⁰`. -/
def epsThetaHint (e : ℕ) : ℕ :=
  pick6 3739942068936218674 4667699190519797196
    399740426466320761 3686106773003292837
    2346395836917314916 258030068366160104 e

/-- **The terms of the fourth derivatives across the rows** are at most their hints. -/
theorem epsBetaHint_le (e : Fin 6) :
    4 * (1 / (44 * 10 ^ 11)) + epsBeta e ≤ (epsBetaHint e : ℝ) / 2 ^ 80 := by
  fin_cases e
  · exact epsBeta_le_of (e := 0) (f := 45086084986254099) (m := 5037591253621114)
      (H := 69348577418943111810) (by cega) (by cega) (by
        unfold closureFourthBeta closureMixed
        push_cast
        interval (precision := 120))
  · exact epsBeta_le_of (e := 1) (f := 37232021009594975) (m := 1941180827407369)
      (H := 56127321781824043004) (by cega) (by cega) (by
        unfold closureFourthBeta closureMixed
        push_cast
        interval (precision := 120))
  · exact epsBeta_le_of (e := 2) (f := 5195072839953456) (m := 163726265355945)
      (H := 7776513096440434125) (by cega) (by cega) (by
        unfold closureFourthBeta closureMixed
        push_cast
        interval (precision := 120))
  · exact epsBeta_le_of (e := 3) (f := 45474732073337587) (m := 5048359041982235)
      (H := 69929582194222608788) (by cega) (by cega) (by
        unfold closureFourthBeta closureMixed
        push_cast
        interval (precision := 120))
  · exact epsBeta_le_of (e := 4) (f := 1322438932006684) (m := 400556771347384)
      (H := 2164052608788688132) (by cega) (by cega) (by
        unfold closureFourthBeta closureMixed
        push_cast
        interval (precision := 120))
  · exact epsBeta_le_of (e := 5) (f := 1020918144490448) (m := 152222004667897)
      (H := 1589931379039353803) (by cega) (by cega) (by
        unfold closureFourthBeta closureMixed
        push_cast
        interval (precision := 120))

/-- **The terms of the fourth derivatives along the rows** are at most their hints. -/
theorem epsThetaHint_le (e : Fin 6) :
    4 * (1 / (44 * 10 ^ 11)) + epsTheta e ≤ (epsThetaHint e : ℝ) / 2 ^ 80 := by
  fin_cases e
  · exact epsTheta_le_of (e := 0) (f := 1908336044047565) (m := 5037591253621114)
      (H := 3739942068936218674) (by cega) (by cega) (by
        unfold closureFourthTheta closureMixed
        push_cast
        interval (precision := 120))
  · exact epsTheta_le_of (e := 1) (f := 6088169713314628) (m := 1941180827407369)
      (H := 4667699190519797196) (by cega) (by cega) (by
        unfold closureFourthTheta closureMixed
        push_cast
        interval (precision := 120))
  · exact epsTheta_le_of (e := 2) (f := 523528075916649) (m := 163726265355945)
      (H := 399740426466320761) (by cega) (by cega) (by
        unfold closureFourthTheta closureMixed
        push_cast
        interval (precision := 120))
  · exact epsTheta_le_of (e := 3) (f := 1809840826350400) (m := 5048359041982235)
      (H := 3686106773003292837) (by cega) (by cega) (by
        unfold closureFourthTheta closureMixed
        push_cast
        interval (precision := 120))
  · exact epsTheta_le_of (e := 4) (f := 3551033907062285) (m := 400556771347384)
      (H := 2346395836917314916) (by cega) (by cega) (by
        unfold closureFourthTheta closureMixed
        push_cast
        interval (precision := 120))
  · exact epsTheta_le_of (e := 5) (f := 298243209918842) (m := 152222004667897)
      (H := 258030068366160104) (by cega) (by cega) (by
        unfold closureFourthTheta closureMixed
        push_cast
        interval (precision := 120))

/-- **The numbers of the band of the rows `0` to `31`**: its lines lie in the bands `0`
to `0` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers00 : BandNumbers innerBand00 0 0
    231166978259911779196002204013441492610127103459705352126512234502
    5831105218356061297024496834307814745909152863508796708782866438
    (((1592793606657801663175 : ℕ) : ℝ) / 2 ^ 80) (((36642649772202454151 : ℕ) : ℝ) / 2 ^ 80)
    (((150931853650074905083 : ℕ) : ℝ) / 2 ^ 80) (((9273820883825448637 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154531178181213806959) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand00, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `32` to `63`**: its lines lie in the bands `0`
to `1` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers01 : BandNumbers innerBand01 0 1
    231166978259911779196002204013441492610127103459705352126512234502
    8567482865005429244861042812687305978745828233546785605623480326
    (((508199106673162585410 : ℕ) : ℝ) / 2 ^ 80) (((45728414339370890647 : ℕ) : ℝ) / 2 ^ 80)
    (((142381486117242785226 : ℕ) : ℝ) / 2 ^ 80) (((9449180327099950992 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154674665120023924459) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand01, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `64` to `95`**: its lines lie in the bands `1`
to `2` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers02 : BandNumbers innerBand02 1 2
    51596588139502725314061102935161399878081639780130564600229789702
    15183174411198441900465228203126895374492013258100052976367304710
    (((289719159873548612851 : ℕ) : ℝ) / 2 ^ 80) (((70009606377241740300 : ℕ) : ℝ) / 2 ^ 80)
    (((130088341962624403775 : ℕ) : ℝ) / 2 ^ 80) (((9738587127844035401 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154802283223428499157) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand02, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `96` to `127`**: its lines lie in the bands `2`
to `3` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers03 : BandNumbers innerBand03 2 3
    34583981996081313077563561524496874049986706759863260001316372486
    28959583821809905257781147333235121870393327580159565776893771782
    (((235493496743058040992 : ℕ) : ℝ) / 2 ^ 80) (((114376087257901369554 : ℕ) : ℝ) / 2 ^ 80)
    (((128393123437626998927 : ℕ) : ℝ) / 2 ^ 80) (((10188295922853251250 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154807038988964078309) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand03, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `128` to `159`**: its lines lie in the bands `3`
to `3` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers04 : BandNumbers innerBand04 3 3
    25775338652610329104257824060447297710402525922269535521975828486
    28959583821809905257781147333235121870393327580159565776893771782
    (((208103951371759238673 : ℕ) : ℝ) / 2 ^ 80) (((183814962337600756301 : ℕ) : ℝ) / 2 ^ 80)
    (((127917375406196915691 : ℕ) : ℝ) / 2 ^ 80) (((10893666230075657109 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154802437147227966097) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand04, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `160` to `191`**: its lines lie in the bands `3`
to `4` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers05 : BandNumbers innerBand05 3 4
    25775338652610329104257824060447297710402525922269535521975828486
    50288543071505338257743631000698923067599029583288959517249765382
    (((191145153327828009503 : ℕ) : ℝ) / 2 ^ 80) (((282972070026564255476 : ℕ) : ℝ) / 2 ^ 80)
    (((127727783363314901073 : ℕ) : ℝ) / 2 ^ 80) (((11998620603156349954 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154784048543576608567) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand05, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `192` to `223`**: its lines lie in the bands `4`
to `5` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers06 : BandNumbers innerBand06 4 5
    23855375654637858649372176240217253936775568856770523680305315846
    79955471549447067174454402833899814932614146527144315982828273670
    (((177452909040059421157 : ℕ) : ℝ) / 2 ^ 80) (((416148140147429718659 : ℕ) : ℝ) / 2 ^ 80)
    (((127666054763595196598 : ℕ) : ℝ) / 2 ^ 80) (((13695508386221091095 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154760902597834185528) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand06, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `224` to `255`**: its lines lie in the bands `5`
to `6` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers07 : BandNumbers innerBand07 5 6
    122084966429760659781899503332539405458260426661484256430909292550
    118554542301745170224298844010275177302139438316590681277885054982
    (((165661668396766452340 : ℕ) : ℝ) / 2 ^ 80) (((587344497025636688522 : ℕ) : ℝ) / 2 ^ 80)
    (((127713870213217529707 : ℕ) : ℝ) / 2 ^ 80) (((16213883363473726635 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154672138387387169428) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand07, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `256` to `287`**: its lines lie in the bands `6`
to `7` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers08 : BandNumbers innerBand08 6 7
    182755368363232369340702201968182219162405706308732470660666753030
    166578969942941645713190812855416324149269295513450123206175227910
    (((157039615667280697902 : ℕ) : ℝ) / 2 ^ 80) (((800301911970190545078 : ℕ) : ℝ) / 2 ^ 80)
    (((127852471982044761015 : ℕ) : ℝ) / 2 ^ 80) (((19800021944043255381 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154600211739974464156) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand08, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `288` to `319`**: its lines lie in the bands `7`
to `8` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers09 : BandNumbers innerBand09 7 8
    182755368363232369340702201968182219162405706308732470660666753030
    224262332531073550565611709683018669502711201451861790264462934022
    (((156776656399119993961 : ℕ) : ℝ) / 2 ^ 80) (((1058387554535797885275 : ℕ) : ℝ) / 2 ^ 80)
    (((128071029618939972344 : ℕ) : ℝ) / 2 ^ 80) (((24697066604288005614 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154556426326151865334) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand09, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `320` to `351`**: its lines lie in the bands `8`
to `9` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers10 : BandNumbers innerBand10 8 9
    84372780231640546591654599671719379650651629005889365344071450630
    298406551609709582397407206428175126666436613641461987644037660678
    (((167998094419264264749 : ℕ) : ℝ) / 2 ^ 80) (((1364754728154204290959 : ℕ) : ℝ) / 2 ^ 80)
    (((128431309621086810426 : ℕ) : ℝ) / 2 ^ 80) (((31122033924157442394 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154566764150761741976) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand10, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `352` to `383`**: its lines lie in the bands `9`
to `10` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers11 : BandNumbers innerBand11 9 10
    45233226563840187563812997444773737191790869084856375299482320902
    428414413543370249132892688076672689786936074467078404834454405126
    (((186795023703909712833 : ℕ) : ℝ) / 2 ^ 80) (((1722396065457306952505 : ℕ) : ℝ) / 2 ^ 80)
    (((128822732273370049924 : ℕ) : ℝ) / 2 ^ 80) (((39271947748346597724 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154528999434475822619) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand11, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `384` to `415`**: its lines lie in the bands `10`
to `10` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers12 : BandNumbers innerBand12 10 10
    45233226563840187563812997444773737191790869084856375299482320902
    428414413543370249132892688076672689786936074467078404834454405126
    (((219761718059492026294 : ℕ) : ℝ) / 2 ^ 80) (((2134968014972785290994 : ℕ) : ℝ) / 2 ^ 80)
    (((129265544825446258323 : ℕ) : ℝ) / 2 ^ 80) (((49308434643972864248 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154478645528509539631) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand12, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `416` to `447`**: its lines lie in the bands `10`
to `11` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers13 : BandNumbers innerBand13 10 11
    47792487325307629520368308224416526448505171855121113302333128710
    607857998315217162943792804200723476231979076663658839437723303942
    (((259749581236557808539 : ℕ) : ℝ) / 2 ^ 80) (((2607379709163540599662 : ℕ) : ℝ) / 2 ^ 80)
    (((130197074238388317481 : ℕ) : ℝ) / 2 ^ 80) (((61435237081304824814 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154396557198029166929) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand13, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `448` to `479`**: its lines lie in the bands `11`
to `13` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers14 : BandNumbers innerBand14 11 13
    47792487325307629520368308224416526448505171855121113302333128710
    1159699866803370514971302083810734723985894790389148039164641411078
    (((285205806007116590397 : ℕ) : ℝ) / 2 ^ 80) (((3152002075759348556978 : ℕ) : ℝ) / 2 ^ 80)
    (((133260780555655587849 : ℕ) : ℝ) / 2 ^ 80) (((75976405632126826251 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154414687155895269434) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand14, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `480` to `511`**: its lines lie in the bands `13`
to `14` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers15 : BandNumbers innerBand15 13 14
    34153740895164710875529556779083923370500616639923802836236763142
    1491565222383166186214904312043738317259785559497942842526220156934
    (((430397130460047259274 : ℕ) : ℝ) / 2 ^ 80) (((3805481346023255519883 : ℕ) : ℝ) / 2 ^ 80)
    (((138843894462579497101 : ℕ) : ℝ) / 2 ^ 80) (((94126808864911783951 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154435623526852624720) epsBetaHint_le epsThetaHint_le
    (Or.inr ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand15, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `512` to `543`**: its lines lie in the bands `14`
to `15` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers16 : BandNumbers innerBand16 14 15
    46840997523796031102132118854757035704758509493482074866859376646
    1758518369184675916617392799136865808424122456629468866797237174278
    (((724941362032616395101 : ℕ) : ℝ) / 2 ^ 80) (((4631709269920053417678 : ℕ) : ℝ) / 2 ^ 80)
    (((159879833533380537343 : ℕ) : ℝ) / 2 ^ 80) (((118269969186278823060 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154458204160466814278) epsBetaHint_le epsThetaHint_le
    (Or.inr ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand16, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `544` to `575`**: its lines lie in the bands `15`
to `16` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers17 : BandNumbers innerBand17 15 16
    112759047166852879041371190396960567175894167361177344654857732102
    1941339064944730204309083909218493890633102539533624566913404239878
    (((1683873059754905445926 : ℕ) : ℝ) / 2 ^ 80) (((5465471550962928442375 : ℕ) : ℝ) / 2 ^ 80)
    (((188897869963538276399 : ℕ) : ℝ) / 2 ^ 80) (((147625558958174479088 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154453392908338659504) epsBetaHint_le epsThetaHint_le
    (Or.inr ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand17, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `576` to `607`**: its lines lie in the bands `16`
to `17` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers18 : BandNumbers innerBand18 16 17
    409461854447651052244965959760966551757132743759472958795516215302
    2347660956782315822027371062033001324708480769251960323242358472710
    (((4186535193739337637916 : ℕ) : ℝ) / 2 ^ 80) (((5647996069937665771078 : ℕ) : ℝ) / 2 ^ 80)
    (((272767135518198990696 : ℕ) : ℝ) / 2 ^ 80) (((167750407329991473689 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154522884499082911005) epsBetaHint_le epsThetaHint_le
    (Or.inr ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand18, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `608` to `639`**: its lines lie in the bands `17`
to `19` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers19 : BandNumbers innerBand19 17 19
    794827434494994836706716246798327532064659107489607478794623385606
    2375409314907793587031714662550152566106270816953862709185207074822
    (((6478773911300875570320 : ℕ) : ℝ) / 2 ^ 80) (((5377797775363587867076 : ℕ) : ℝ) / 2 ^ 80)
    (((405653096809767625304 : ℕ) : ℝ) / 2 ^ 80) (((180722843486406031139 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154415431965604680176) epsBetaHint_le epsThetaHint_le
    (Or.inr ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand19, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `640` to `671`**: its lines lie in the bands `19`
to `20` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers20 : BandNumbers innerBand20 19 20
    794827434494994836706716246798327532064659107489607478794623385606
    952701498504519340868269768796791495421797996258464829035960598534
    (((13849228375364068557938 : ℕ) : ℝ) / 2 ^ 80) (((4803780394491922143189 : ℕ) : ℝ) / 2 ^ 80)
    (((620228152414935259287 : ℕ) : ℝ) / 2 ^ 80) (((157488156487421945084 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154426071626212739685) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand20, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `672` to `703`**: its lines lie in the bands `20`
to `21` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers21 : BandNumbers innerBand21 20 21
    624920259116909442806815507426880644259738604826213057912041897990
    577078748395889139802553971405989501097468541222445938473810526214
    (((14300996857335113884513 : ℕ) : ℝ) / 2 ^ 80) (((4575135717538561120623 : ℕ) : ℝ) / 2 ^ 80)
    (((696835773008358934035 : ℕ) : ℝ) / 2 ^ 80) (((117045642541012688112 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154414546881104618464) epsBetaHint_le epsThetaHint_le
    (Or.inr ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand21, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `704` to `735`**: its lines lie in the bands `21`
to `23` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers22 : BandNumbers innerBand22 21 23
    350250888864549413728696834884030789226005020076350746857993928710
    520882940318005343901990047547526531053994792403688597335446650886
    (((5446189677866613695276 : ℕ) : ℝ) / 2 ^ 80) (((1979745636367474210131 : ℕ) : ℝ) / 2 ^ 80)
    (((267900319162128491518 : ℕ) : ℝ) / 2 ^ 80) (((75243735938410352565 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154478748578551106204) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand22, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `736` to `767`**: its lines lie in the bands `23`
to `25` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers23 : BandNumbers innerBand23 23 25
    95876103584973751114800193932113473118555928035926302193233166342
    66866060582344488007173735845822155610673706408477966395231961094
    (((1636195601874923630203 : ℕ) : ℝ) / 2 ^ 80) (((310558126322928291319 : ℕ) : ℝ) / 2 ^ 80)
    (((172905476212631409343 : ℕ) : ℝ) / 2 ^ 80) (((17892074478585784867 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154440320286216764699) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand23, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `768` to `799`**: its lines lie in the bands `25`
to `27` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers24 : BandNumbers innerBand24 25 27
    15012825069071438495712887316830432305418870340406506395948548102
    10965802737169482024401875022372911925247941450034793521761746950
    (((415725077830917808364 : ℕ) : ℝ) / 2 ^ 80) (((74471952268639618929 : ℕ) : ℝ) / 2 ^ 80)
    (((135830172217277485322 : ℕ) : ℝ) / 2 ^ 80) (((10638573476862231917 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154486794316136834281) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand24, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `800` to `831`**: its lines lie in the bands `27`
to `29` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers25 : BandNumbers innerBand25 27 29
    11499004859868580210203397984746969741651924094897894682242580486
    3125478225352544338113151430216928046987031613334389819053178886
    (((144087650226636203447 : ℕ) : ℝ) / 2 ^ 80) (((25504874568723200326 : ℕ) : ℝ) / 2 ^ 80)
    (((129419702442008047298 : ℕ) : ℝ) / 2 ^ 80) (((9498693518530167442 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154467382473423421498) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand25, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `832` to `863`**: its lines lie in the bands `29`
to `31` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers26 : BandNumbers innerBand26 29 31
    16185906745170549662664960300276076399810260462153075047345946630
    1865585303938075313483854789150994854758102541948957697056440326
    (((61914969678302563669 : ℕ) : ℝ) / 2 ^ 80) (((12127435926272069415 : ℕ) : ℝ) / 2 ^ 80)
    (((127847987256414220652 : ℕ) : ℝ) / 2 ^ 80) (((9234260462390591707 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154439506244127258927) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand26, Nat.cast_ofNat]
      interval (precision := 120))

/-- **The numbers of the band of the rows `864` to `868`**: its lines lie in the bands `31`
to `31` of `Q`, and the shift of its tests, three errors at a point, the loss on a
rectangle of the mesh of `Q` and the loss of the model add up to at most `η₁`. -/
theorem bandNumbers27 : BandNumbers innerBand27 31 31
    16185906745170549662664960300276076399810260462153075047345946630
    339401429953498277394775576395433158253624430049315684811276294
    (((31362035034050480194 : ℕ) : ℝ) / 2 ^ 80) (((7827776063818098327 : ℕ) : ℝ) / 2 ^ 80)
    (((127358592305638137818 : ℕ) : ℝ) / 2 ^ 80) (((9154881296004666902 : ℕ) : ℝ) / 2 ^ 80) :=
  bandNumbers_of_checks (sm := 154508148173081506328) epsBetaHint_le epsThetaHint_le
    (Or.inl ⟨rfl, rfl⟩) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega) (by
      unfold compLoss compLossθ meshStep eta1 Bands.qG0 Bands.qG1
      simp only [innerBand27, Nat.cast_ofNat]
      interval (precision := 120))

/-- **Every band has its numbers**: for `k < 28` the band `innerBand k` satisfies `BandNumbers`
with some range of bands of `Q`, hints and Frobenius bounds. -/
theorem bandNumbers_all (k : ℕ) (hk : k < 28) :
    ∃ lo hi F2n E1n c₀ c₁ e₀ e₁, BandNumbers (innerBand k) lo hi F2n E1n c₀ c₁ e₀ e₁ := by
  interval_cases k
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers00⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers01⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers02⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers03⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers04⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers05⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers06⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers07⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers08⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers09⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers10⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers11⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers12⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers13⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers14⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers15⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers16⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers17⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers18⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers19⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers20⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers21⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers22⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers23⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers24⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers25⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers26⟩
  · exact ⟨_, _, _, _, _, _, _, _, bandNumbers27⟩

end NavierStokes.Nonuniqueness.Exact.November.Strain
