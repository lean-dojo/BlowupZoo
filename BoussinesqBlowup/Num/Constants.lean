/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import BoussinesqBlowup.Lit.FlatConstants
import BoussinesqBlowup.Num.Cert.DAll
import BoussinesqBlowup.Num.DressedAssembly
import BoussinesqBlowup.ReducedSystem.LandingWindows
import Constants.Propagate

/-!
# The certified numbers of the landing windows in the web of constants

## Motivation

The interval certificates of `BoussinesqBlowup/Num/` prove the landing windows
`BoussinesqBlowup.LandingWindowsW`: numbers that bound every solution of the stage equation (5.8)
from the box of stage parameters, for every dressing in a box of perturbations. The forced Euler
proof of level 6 reads them through `Tower.theoremH_landing_in_W_aux_cert` and the crossing
windows. Which number does each certificate prove, which later bounds follow from it, and how much
room is left where the perturbed stages are folded into the boxes of the certificates? This module
puts these numbers into the web of constants (`Constants.Web`).

## The idea

Each window is one inequality, at every run of the stage equation (`EveryRun`) or at the end of
every hump after it (`AtHumpEnds`), and each side of it is a constant. Its proved values are the
windows that the dressed cell `Cert.dSubBoxes` proves against the smooth-step table `hTab`
(`dressedBig_cert`, `dressedSmall_cert`, `realizedBig_cert`). The certificate proves most windows
twice, a wide window (`W4`, `W1`, `W3`) and its narrow hull
(`W4_hull`, `W1_hull`, `GT_hull`, `W3_hull`), and both are sources of the same constant.

Three families of windows are certified: the big additive box `(0.0015, 0.002)` with hump lengths
in `[rbZlo, rbZhi]` (`fb.big`), the small additive box `(0.0008, 0.0002)` with hump lengths in
`[rsZlo, rsZhi]` (`fb.small`), and the crossing windows of the realized big box (`fb.rbig`). The
small box lies in the big box and its bracket in the big bracket, so every window of the hump of
the big family is also a derivation of the same window of the small family
(`AtHumpEnds.small_of_big`).

The tower delivers dressings in the realized boxes, whose part `Λ C` of the error of `C'` is not
additive. Folding along a `C¹` curve that follows `C` moves it into the additive part
(`ReducedSystem.Dressing.fold`), and the folded dressing lies in the additive box when
`λ̄ c + ā ≤ η̄`, with `c` the bound of the curve (`fb.curve`, `6` by `stretch_bound`). These two
inequalities are the conditions `fb.fold.big` and `fb.fold.small`, and the hump windows of the
realized boxes (`fb.rbig`, `fb.rsmall`) are derived from those of the additive boxes through them
(`FoldsInto.atHumpEnds`).

The normalizing constant `flatZ` of the smooth step has three enclosures: the crude one of
`Lit.crude_bounds`, the certified one of `Lit.flatZ_mem` that the windows carry, and a sharper one
of width `2.1 · 10⁻¹³` that the certificate of the smooth-step table proves on the way
(`tableCertOK_sound` at `hTab_cert`). The slope of the smooth step is at most `exp (-4) / flatZ`
(`ReducedSystem.flatStep_deriv_le`), a derivation of `fb.step.slope` from the lower bound of
`flatZ`.

## Main results

* The constants `fb.step.Z.lo`, `fb.step.Z.hi` and `fb.step.slope` of the smooth step, with the
  values `0.0070298584058 ≤ flatZ ≤ 0.0070298584238` of `Lit.flatZ_mem`, the values
  `0.00702985840660 ≤ flatZ ≤ 0.00702985840682` of the table certificate (`flatZ_ge_table`,
  `flatZ_le_table`) and the derivation `stepSlope_le`. The web compares values to one part in
  `10⁷`, so it does not tell the table enclosure from that of `Lit.flatZ_mem`: `#constants` reports
  the latter, and `fb.step.slope` is derived from it.
* The windows of the big additive box: `fb.big.end` (the stage ends by slow time `3.5`),
  `fb.big.Phi.lo`, `fb.big.Phi.hi`, `fb.big.C.lo`, `fb.big.C.hi`, `fb.big.hold.lo`,
  `fb.big.hold.hi` (the state at the end of the hump), `fb.big.tilt` (the over-tilt) and
  `fb.big.hump.lo`, `fb.big.hump.hi` (the hump height).
* The windows of the small additive box: the crossing time, coast slope and ratio `V / Θ`
  (`fb.small.cross`, `fb.small.coast`, `fb.small.ratio`) and the windows of the hump, each also
  derived from the big box.
* The crossing windows of the realized big box, `fb.rbig.cross`, `fb.rbig.coast` and
  `fb.rbig.ratio`.
* The bound `fb.curve` of the curve that follows `C`, the conditions `fb.fold.big` and
  `fb.fold.small` (`foldsInto_realizedBig`, `foldsInto_realizedSmall`), and the hump windows of
  the realized boxes `fb.rbig` and `fb.rsmall` derived through them.
* `propagate_constants BoussinesqBlowup.Num.certified` proves the values that follow.

## Relations

The windows are the fields of `FlatWindowsDressedBig`, `FlatWindowsDressedSmall` and
`FlatCrossingRealizedBig` (`ReducedSystem/LandingWindows/Basic.lean`), proved by
`flatWindowsDressedBig_of_certs`, `flatWindowsDressedSmall_of_certs` and
`flatCrossingRealizedBig_of_certs` (`Num/DressedAssembly.lean`) from the smooth-step table `hTab`
and the dressed cell `Cert.dSubBoxes`, the certificate from which `landingWindowsW_of_dcerts`
gives the windows to the forced Euler proof (`EulerBlowup.Num.Cert.landingWindowsW_cert`). The
curve is the one of `stretch_bound`, and folding uses `fold_trajectories`, `fold_fields` and
`fold_mem_box` (`ReducedSystem/LandingWindows.lean`), as `realized_overTilt_windows` does for the
constant `6`. Nothing in the library imports this module.

## What stays open

The windows are certified on the first cell `ψ₀ c₀ ∈ [0, 1/800]`, and a constant here is a bound
over that cell only. The brackets `rbZlo`, `rbZhi`, `rsZlo`, `rsZhi` of the landing root and the
signs at their ends are not constants of the web, since the sign at the upper end is no bound
that improves. The proofs that read the windows, in `EulerBlowup`, are not registered. The over-tilt
window and the hump height are registered for the big box only: `realized_overTilt_windows` passes
them on, and no later proof uses them.
-/

open Real Set
open BoussinesqBlowup.ReducedSystem

namespace BoussinesqBlowup.Num

/-! ### Runs, humps and folds -/

/-- Every pre-crossing run of the stage equation under the smooth-step control, from a box point
and under a `C¹` dressing that satisfies `box`, satisfies `P ψ₀ d sv x`, with `sv` its crossing
time and `x` its state. Every window of `LandingWindowsW` has this form. -/
def EveryRun (box : Dressing → Prop) (P : ℝ → Dressing → ℝ → (ℝ → St) → Prop) : Prop :=
  ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 → box d →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d, P ψ₀ d R.sv R.x

/-- `EveryRun` is monotone in the property. -/
theorem EveryRun.mono {box : Dressing → Prop} {P Q : ℝ → Dressing → ℝ → (ℝ → St) → Prop}
    (h : ∀ ψ₀ d sv x, P ψ₀ d sv x → Q ψ₀ d sv x) (hP : EveryRun box P) : EveryRun box Q :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦ h _ _ _ _ (hP ψ₀ c₀ Θ₀ w hb d hd hbox R)

/-- What holds for the runs of a box holds for the runs of a smaller box. -/
theorem EveryRun.box_mono {box box' : Dressing → Prop} {P : ℝ → Dressing → ℝ → (ℝ → St) → Prop}
    (hb : ∀ d, box' d → box d) (hP : EveryRun box P) : EveryRun box' P :=
  fun ψ₀ c₀ Θ₀ w hp d hd hbox R ↦ hP ψ₀ c₀ Θ₀ w hp d hd (hb d hbox) R

/-- `AtHumpEnds zlo zhi Q ψ₀ d sv x`: after the crossing at `sv` of the run `x` under the
dressing `d`, every over-tilt trajectory `y` of a hump length `D ∈ [zlo, zhi]` satisfies
`Q ψ₀ σ sv D y`, with `σ` the dressed coast slope at the crossing. -/
def AtHumpEnds (zlo zhi : ℝ) (Q : ℝ → ℝ → ℝ → ℝ → (ℝ → St) → Prop) (ψ₀ : ℝ) (d : Dressing)
    (sv : ℝ) (x : ℝ → St) : Prop :=
  ∀ D ∈ Icc zlo zhi, ∀ y : ℝ → St,
    IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d sv (x sv)) D sv d (x sv) y →
      Q ψ₀ (dressedCoastSigma ψ₀ d sv (x sv)) sv D y

/-- `AtHumpEnds` is monotone in the property and antitone in the bracket. -/
theorem AtHumpEnds.mono {zlo zhi zlo' zhi' : ℝ} {Q Q' : ℝ → ℝ → ℝ → ℝ → (ℝ → St) → Prop}
    (hlo : zlo ≤ zlo') (hhi : zhi' ≤ zhi) (h : ∀ ψ₀ σ sv D y, Q ψ₀ σ sv D y → Q' ψ₀ σ sv D y)
    {ψ₀ : ℝ} {d : Dressing} {sv : ℝ} {x : ℝ → St} (hQ : AtHumpEnds zlo zhi Q ψ₀ d sv x) :
    AtHumpEnds zlo' zhi' Q' ψ₀ d sv x :=
  fun D hD y hy ↦ h _ _ _ _ _ (hQ D ⟨hlo.trans hD.1, hD.2.trans hhi⟩ y hy)

/-- The big additive box `(0.0015, 0.002)` of the certificates. -/
abbrev bigBox : Dressing → Prop := Dressing.InAdditiveBox 0.0015 0.002

/-- The small additive box `(0.0008, 0.0002)` of the certificates. -/
abbrev smallBox : Dressing → Prop := Dressing.InAdditiveBox 0.0008 0.0002

/-- The small additive box lies in the big one. -/
theorem smallBox_le_bigBox (d : Dressing) (h : smallBox d) : bigBox d :=
  ⟨fun s ↦ (h.eps1 s).trans (by norm_num), fun s ↦ (h.eps2 s).trans (by norm_num),
    fun s ↦ (h.eps3 s).trans (by norm_num), h.lam, fun s ↦ (h.eta s).trans (by norm_num)⟩

/-- The bracket of the small box lies in the bracket of the big box. -/
theorem rbZlo_le_rsZlo : rbZlo ≤ rsZlo := by unfold rbZlo rsZlo; norm_num

/-- The bracket of the small box lies in the bracket of the big box. -/
theorem rsZhi_le_rbZhi : rsZhi ≤ rbZhi := by unfold rsZhi rbZhi; norm_num

/-- A window at the hump ends of every run of the big additive box holds for the small one. -/
theorem AtHumpEnds.small_of_big {Q : ℝ → ℝ → ℝ → ℝ → (ℝ → St) → Prop}
    (h : EveryRun bigBox (AtHumpEnds rbZlo rbZhi Q)) :
    EveryRun smallBox (AtHumpEnds rsZlo rsZhi Q) :=
  (h.box_mono smallBox_le_bigBox).mono fun _ _ _ _ ↦
    AtHumpEnds.mono rbZlo_le_rsZlo rsZhi_le_rbZhi fun _ _ _ _ _ ↦ id

/-- The box of `stretch_bound`: `|εᵢ| ≤ 0.0015`, `|Λ| ≤ 0.00032` and `|ηadd| ≤ 0.002`. Both
realized boxes lie in it. -/
def StretchBox (d : Dressing) : Prop :=
  (∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015) ∧ (∀ s, |d.Λ s| ≤ 0.00032) ∧
    ∀ s, |d.ηadd s| ≤ 0.002

/-- `FoldsInto box εb ηb`: for every run of `box` and every hump after it of length in
`(0, rbD2]`, the dressing folded along some curve `Cfun` that follows `C` on the run and on the
hump is `C¹` and lies in the additive box `(εb, ηb)`. -/
def FoldsInto (box : Dressing → Prop) (εb ηb : ℝ) : Prop :=
  EveryRun box fun ψ₀ d sv x ↦ ∀ D ∈ Ioc 0 rbD2, ∀ y : ℝ → St,
    IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d sv (x sv)) D sv d (x sv) y →
      ∃ Cfun : ℝ → ℝ, (d.fold Cfun).IsC1 ∧ (d.fold Cfun).InAdditiveBox εb ηb ∧
        (∀ s ∈ Icc 0 sv, Cfun s = (x s).C) ∧ ∀ s ∈ Icc sv (sv + D), Cfun s = (y s).C

/-- A window at the hump ends of every run of the additive box `(εb, ηb)` holds for every run of
a box that folds into it, for a bracket inside `(0, rbD2]`: the folded run has the same crossing
time, state and coast slope, and the hump stays a trajectory of the folded dressing. -/
theorem FoldsInto.atHumpEnds {box : Dressing → Prop} {εb ηb zlo zhi : ℝ}
    {Q : ℝ → ℝ → ℝ → ℝ → (ℝ → St) → Prop} (hf : FoldsInto box εb ηb) (hlo : 0 < zlo)
    (hhi : zhi ≤ rbD2) (hQ : EveryRun (Dressing.InAdditiveBox εb ηb) (AtHumpEnds zlo zhi Q)) :
    EveryRun box (AtHumpEnds zlo zhi Q) := by
  intro ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy
  obtain ⟨Cfun, hC1, hmem, hCR, hCy⟩ :=
    hf ψ₀ c₀ Θ₀ w hb d hd hbox R D ⟨hlo.trans_le hD.1, hD.2.trans hhi⟩ y hy
  obtain ⟨hfR, hfy, -⟩ := fold_trajectories ψ₀ c₀ Θ₀ w d Cfun
  obtain ⟨R', hx, hsv⟩ := hfR R hCR
  have hσ : dressedCoastSigma ψ₀ d R.sv (R.x R.sv) =
      dressedCoastSigma ψ₀ (d.fold Cfun) R.sv (R.x R.sv) :=
    (fold_fields ψ₀ 0 0 0 R.sv 0 d Cfun (R.x R.sv) (hCR R.sv ⟨R.sv_pos.le, le_rfl⟩)).2.2
  have h := hQ ψ₀ c₀ Θ₀ w hb (d.fold Cfun) hC1 hmem R'
  unfold AtHumpEnds at h
  rw [hsv, hx, ← hσ] at h
  exact h D hD y (hfy _ D R.sv (R.x R.sv) y hy hCy)

/-! ### The smooth step -/

register_constant fb.step.Z.lo
  "a lower bound on the normalizing constant flatZ = ∫₀¹ exp(-1/(y(1-y))) dy of the smooth step"
  lower := flatZ

register_constant fb.step.Z.hi
  "an upper bound on the normalizing constant flatZ = ∫₀¹ exp(-1/(y(1-y))) dy of the smooth step"
  upper := flatZ

/-- The crude lower bound of `Lit.crude_bounds`, which `Num.FlatStepLookup` reads. -/
@[bounds fb.step.Z.lo] theorem flatZ_ge_crude : (0.00702 : ℝ) ≤ flatZ := Lit.crude_bounds.1

/-- The crude upper bound of `Lit.crude_bounds`. -/
@[bounds fb.step.Z.hi] theorem flatZ_le_crude : flatZ ≤ (0.00704 : ℝ) := Lit.crude_bounds.2.1

/-- The certified lower bound of `Lit.flatZ_mem`. -/
@[bounds fb.step.Z.lo] theorem flatZ_ge : (0.0070298584058 : ℝ) ≤ flatZ := Lit.flatZ_mem.1

/-- The certified upper bound of `Lit.flatZ_mem`. -/
@[bounds fb.step.Z.hi] theorem flatZ_le : flatZ ≤ (0.0070298584238 : ℝ) := Lit.flatZ_mem.2

/-- The lower bound that the certificate of the smooth-step table proves on the way
(`tableCertOK_sound` at `hTab_cert`), rounded down to fourteen decimals. `hTab_sound` keeps only
the table, and the windows carry the wider enclosure of `Lit.flatZ_mem`. -/
@[bounds fb.step.Z.lo] theorem flatZ_ge_table : (0.00702985840660 : ℝ) ≤ flatZ := by
  refine le_trans ?_ (tableCertOK_sound _ _ _ _ _ hTab_cert).2.1
  rw [flatZlo]
  push_cast [Rat.mkRat_eq_div]
  norm_num

/-- The upper bound that the certificate of the smooth-step table proves on the way, rounded up
to fourteen decimals. -/
@[bounds fb.step.Z.hi] theorem flatZ_le_table : flatZ ≤ (0.00702985840682 : ℝ) := by
  refine (tableCertOK_sound _ _ _ _ _ hTab_cert).2.2.trans ?_
  rw [flatZhi]
  push_cast [Rat.mkRat_eq_div]
  norm_num

register_constant fb.step.slope "an upper bound on the slope of the smooth step flatStep" upper
  mono (fun _ _ h hvw x ↦ (h x).trans hvw) := fun v ↦ ∀ x : ℝ, deriv flatStep x ≤ v

/-- The slope of the smooth step from a lower bound `z` of `flatZ`: its derivative is at most
`exp (-4) / flatZ` (`ReducedSystem.flatStep_deriv_le`), the value at `1/2`. -/
@[derives fb.step.slope] theorem stepSlope_le (z : ℝ) (hz : z ≤ flatZ) (hpos : 0 < z) :
    ∀ x : ℝ, deriv flatStep x ≤ Real.exp (-4) / z := fun x ↦
  (flatStep_deriv_le x).trans (div_le_div_of_nonneg_left (Real.exp_pos _).le hpos hz)

/-! ### The windows of the big additive box -/

/-- The windows of the big additive box, from the smooth-step table `hTab` and the dressed cell
`Cert.dSubBoxes`. -/
theorem dressedBig_cert : FlatWindowsDressedBig :=
  flatWindowsDressedBig_of_certs hTab hTab_sound Cert.dSubBoxes Cert.dSubBoxes_ok
    Cert.dSubBoxes_cover

/-- The windows of the small additive box, from the smooth-step table and the dressed cell. -/
theorem dressedSmall_cert : FlatWindowsDressedSmall :=
  flatWindowsDressedSmall_of_certs hTab hTab_sound Cert.dSubBoxes Cert.dSubBoxes_ok
    Cert.dSubBoxes_cover

/-- The crossing windows of the realized big box, from the dressed cell. -/
theorem realizedBig_cert : FlatCrossingRealizedBig :=
  flatCrossingRealizedBig_of_certs hTab Cert.dSubBoxes Cert.dSubBoxes_ok Cert.dSubBoxes_cover

register_constant fb.big.end
  "the slow time by which every stage of the big additive box ends, for hump lengths in the \
    bracket" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ h D hD ↦ (h D hD).trans hvw)
  := fun v ↦ EveryRun bigBox fun _ _ sv _ ↦ ∀ D ∈ Icc rbZlo rbZhi, sv + D ≤ v

/-- `W4_hull`: every stage of the big additive box ends by slow time `3.5`. -/
@[bounds fb.big.end] theorem big_end_le : fb.big.end.holds 3.5 := dressedBig_cert.W4_hull

/-- `W4`, the wide window: every stage of the big additive box ends by slow time `3.8`. -/
@[bounds fb.big.end] theorem big_end_le_wide : fb.big.end.holds 3.8 := dressedBig_cert.W4

register_constant fb.big.Phi.lo
  "a lower bound on Φ at the end of every hump of the big additive box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun bigBox (AtHumpEnds rbZlo rbZhi fun _ _ sv D y ↦ v ≤ (y (sv + D)).Φ)

register_constant fb.big.Phi.hi
  "an upper bound on Φ at the end of every hump of the big additive box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun bigBox (AtHumpEnds rbZlo rbZhi fun _ _ sv D y ↦ (y (sv + D)).Φ ≤ v)

/-- `W1_hull`: `Φ ≥ 2.13` at the end of every hump of the big additive box. -/
@[bounds fb.big.Phi.lo] theorem big_Phi_ge : fb.big.Phi.lo.holds 2.13 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedBig_cert.W1_hull ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).1

/-- `W1_hull`: `Φ ≤ 2.41` at the end of every hump of the big additive box. -/
@[bounds fb.big.Phi.hi] theorem big_Phi_le : fb.big.Phi.hi.holds 2.41 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedBig_cert.W1_hull ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).2

/-- `W1`, the wide window: `Φ ≥ 2.12`. -/
@[bounds fb.big.Phi.lo] theorem big_Phi_ge_wide : fb.big.Phi.lo.holds 2.12 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedBig_cert.W1 ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).1

/-- `W1`, the wide window: `Φ ≤ 2.42`. -/
@[bounds fb.big.Phi.hi] theorem big_Phi_le_wide : fb.big.Phi.hi.holds 2.42 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedBig_cert.W1 ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).2

register_constant fb.big.C.lo
  "a lower bound on C at the end of every hump of the big additive box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun bigBox (AtHumpEnds rbZlo rbZhi fun _ _ sv D y ↦ v ≤ (y (sv + D)).C)

register_constant fb.big.C.hi
  "an upper bound on C at the end of every hump of the big additive box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun bigBox (AtHumpEnds rbZlo rbZhi fun _ _ sv D y ↦ (y (sv + D)).C ≤ v)

/-- `GT_hull`: `C ≥ 3.90` at the end of every hump of the big additive box. -/
@[bounds fb.big.C.lo] theorem big_C_ge : fb.big.C.lo.holds 3.90 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedBig_cert.GT_hull ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).1

/-- `GT_hull`: `C ≤ 4.10` at the end of every hump of the big additive box. -/
@[bounds fb.big.C.hi] theorem big_C_le : fb.big.C.hi.holds 4.10 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedBig_cert.GT_hull ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).2

/-- `W3`, the wide window: `C ≥ 3.2`. -/
@[bounds fb.big.C.lo] theorem big_C_ge_wide : fb.big.C.lo.holds 3.2 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedBig_cert.W3 ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).1

/-- `W3`, the wide window: `C ≤ 5.7`. -/
@[bounds fb.big.C.hi] theorem big_C_le_wide : fb.big.C.hi.holds 5.7 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedBig_cert.W3 ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).2

register_constant fb.big.hold.lo
  "a lower bound on the hold control arctan(ψ₀/C)/ψ₀ at the end of every hump of the big \
    additive box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun bigBox
    (AtHumpEnds rbZlo rbZhi fun ψ₀ _ sv D y ↦ v ≤ arctan (ψ₀ / (y (sv + D)).C) / ψ₀)

register_constant fb.big.hold.hi
  "an upper bound on the hold control arctan(ψ₀/C)/ψ₀ at the end of every hump of the big \
    additive box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun bigBox
    (AtHumpEnds rbZlo rbZhi fun ψ₀ _ sv D y ↦ arctan (ψ₀ / (y (sv + D)).C) / ψ₀ ≤ v)

/-- `W2`: the hold control is at least `0.175` at the end of every hump of the big box. -/
@[bounds fb.big.hold.lo] theorem big_hold_ge : fb.big.hold.lo.holds 0.175 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedBig_cert.W2 ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).1

/-- `W2`: the hold control is at most `0.311` at the end of every hump of the big box. -/
@[bounds fb.big.hold.hi] theorem big_hold_le : fb.big.hold.hi.holds 0.311 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedBig_cert.W2 ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).2

register_constant fb.big.tilt
  "an upper bound on the excess β - 1 of the over-tilt during every hump of the big additive \
    box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h s hs ↦ (h s hs).trans hvw)
  := fun v ↦ EveryRun bigBox (AtHumpEnds rbZlo rbZhi fun ψ₀ σ sv D y ↦
    ∀ s ∈ Icc sv (sv + D), flatBeta ψ₀ σ D (s - sv) (y s).C - 1 ≤ v)

/-- `W9`: the over-tilt exceeds one by at most `0.35` during every hump of the big box. -/
@[bounds fb.big.tilt] theorem big_tilt_le : fb.big.tilt.holds 0.35 := dressedBig_cert.W9

register_constant fb.big.hump.lo
  "a lower bound on the hump height 4σD/27 for every hump length D in the bracket of the big \
    additive box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ h D hD ↦ hwv.trans (h D hD))
  := fun v ↦ EveryRun bigBox fun ψ₀ d sv x ↦
    ∀ D ∈ Icc rbZlo rbZhi, v ≤ 4 * dressedCoastSigma ψ₀ d sv (x sv) * D / 27

register_constant fb.big.hump.hi
  "an upper bound on the hump height 4σD/27 for every hump length D in the bracket of the big \
    additive box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ h D hD ↦ (h D hD).trans hvw)
  := fun v ↦ EveryRun bigBox fun ψ₀ d sv x ↦
    ∀ D ∈ Icc rbZlo rbZhi, 4 * dressedCoastSigma ψ₀ d sv (x sv) * D / 27 ≤ v

/-- `bhat`: the hump height is at least `0.305` on the bracket of the big box. -/
@[bounds fb.big.hump.lo] theorem big_hump_ge : fb.big.hump.lo.holds 0.305 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD ↦ (dressedBig_cert.bhat ψ₀ c₀ Θ₀ w hb d hd hbox R D hD).1

/-- `bhat`: the hump height is at most `0.3275` on the bracket of the big box. -/
@[bounds fb.big.hump.hi] theorem big_hump_le : fb.big.hump.hi.holds 0.3275 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD ↦ (dressedBig_cert.bhat ψ₀ c₀ Θ₀ w hb d hd hbox R D hD).2

/-! ### The windows of the small additive box -/

register_constant fb.small.cross.lo
  "a lower bound on the crossing time of every run of the small additive box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun smallBox fun _ _ sv _ ↦ v ≤ sv

register_constant fb.small.cross.hi
  "an upper bound on the crossing time of every run of the small additive box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun smallBox fun _ _ sv _ ↦ sv ≤ v

register_constant fb.small.coast.lo
  "a lower bound on the dressed coast slope at the crossing of every run of the small additive \
    box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun smallBox fun ψ₀ d sv x ↦ v ≤ dressedCoastSigma ψ₀ d sv (x sv)

register_constant fb.small.coast.hi
  "an upper bound on the dressed coast slope at the crossing of every run of the small additive \
    box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun smallBox fun ψ₀ d sv x ↦ dressedCoastSigma ψ₀ d sv (x sv) ≤ v

register_constant fb.small.ratio.lo
  "a lower bound on V/Θ at the crossing of every run of the small additive box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun smallBox fun _ _ sv x ↦ v ≤ (x sv).V / (x sv).Θ

register_constant fb.small.ratio.hi
  "an upper bound on V/Θ at the crossing of every run of the small additive box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun smallBox fun _ _ sv x ↦ (x sv).V / (x sv).Θ ≤ v

register_constant fb.small.ratio.max
  "an upper bound on V/Θ along every run of the small additive box up to its crossing" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ h s hs ↦ (h s hs).trans hvw)
  := fun v ↦ EveryRun smallBox fun _ _ sv x ↦ ∀ s ∈ Icc 0 sv, (x s).V / (x s).Θ ≤ v

/-- The crossing time of every run of the small additive box is at least `1.8994`. -/
@[bounds fb.small.cross.lo] theorem small_cross_ge : fb.small.cross.lo.holds 1.8994 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦ (dressedSmall_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).1.1

/-- The crossing time of every run of the small additive box is at most `1.9084`. -/
@[bounds fb.small.cross.hi] theorem small_cross_le : fb.small.cross.hi.holds 1.9084 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦ (dressedSmall_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).1.2

/-- The dressed coast slope at the crossing is at least `1.3965` in the small box. -/
@[bounds fb.small.coast.lo] theorem small_coast_ge : fb.small.coast.lo.holds 1.3965 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦
    (dressedSmall_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).2.1.1

/-- The dressed coast slope at the crossing is at most `1.4112` in the small box. -/
@[bounds fb.small.coast.hi] theorem small_coast_le : fb.small.coast.hi.holds 1.4112 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦
    (dressedSmall_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).2.1.2

/-- `V / Θ` at the crossing is at least `0.2912` in the small box. -/
@[bounds fb.small.ratio.lo] theorem small_ratio_ge : fb.small.ratio.lo.holds 0.2912 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦
    (dressedSmall_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).2.2.1.1

/-- `V / Θ` at the crossing is at most `0.2977` in the small box. -/
@[bounds fb.small.ratio.hi] theorem small_ratio_le : fb.small.ratio.hi.holds 0.2977 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦
    (dressedSmall_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).2.2.1.2

/-- `V / Θ` stays at most `0.3012` up to the crossing in the small box. -/
@[bounds fb.small.ratio.max] theorem small_ratio_max : fb.small.ratio.max.holds 0.3012 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦
    (dressedSmall_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).2.2.2

register_constant fb.small.end
  "the slow time by which every stage of the small additive box ends, for hump lengths in the \
    bracket" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ h D hD ↦ (h D hD).trans hvw)
  := fun v ↦ EveryRun smallBox fun _ _ sv _ ↦ ∀ D ∈ Icc rsZlo rsZhi, sv + D ≤ v

/-- `W4_hull`: every stage of the small additive box ends by slow time `3.5`. -/
@[bounds fb.small.end] theorem small_end_le : fb.small.end.holds 3.5 :=
  dressedSmall_cert.W4_hull

/-- `W4`, the wide window: every stage of the small additive box ends by slow time `3.8`. -/
@[bounds fb.small.end] theorem small_end_le_wide : fb.small.end.holds 3.8 :=
  dressedSmall_cert.W4

/-- The end of the stages of the small box from that of the big box. -/
@[derives fb.small.end] theorem small_end_of_big (x : ℝ) (hx : fb.big.end.holds x) :
    fb.small.end.holds x :=
  (hx.box_mono smallBox_le_bigBox).mono fun _ _ _ _ h D hD ↦
    h D ⟨rbZlo_le_rsZlo.trans hD.1, hD.2.trans rsZhi_le_rbZhi⟩

register_constant fb.small.Phi.lo
  "a lower bound on Φ at the end of every hump of the small additive box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun smallBox (AtHumpEnds rsZlo rsZhi fun _ _ sv D y ↦ v ≤ (y (sv + D)).Φ)

register_constant fb.small.Phi.hi
  "an upper bound on Φ at the end of every hump of the small additive box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun smallBox (AtHumpEnds rsZlo rsZhi fun _ _ sv D y ↦ (y (sv + D)).Φ ≤ v)

/-- `W1_hull`: `Φ ≥ 2.13` at the end of every hump of the small additive box. -/
@[bounds fb.small.Phi.lo] theorem small_Phi_ge : fb.small.Phi.lo.holds 2.13 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedSmall_cert.W1_hull ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).1

/-- `W1_hull`: `Φ ≤ 2.41` at the end of every hump of the small additive box. -/
@[bounds fb.small.Phi.hi] theorem small_Phi_le : fb.small.Phi.hi.holds 2.41 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedSmall_cert.W1_hull ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).2

/-- `W1`, the wide window: `Φ ≥ 2.12`. -/
@[bounds fb.small.Phi.lo] theorem small_Phi_ge_wide : fb.small.Phi.lo.holds 2.12 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedSmall_cert.W1 ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).1

/-- `W1`, the wide window: `Φ ≤ 2.42`. -/
@[bounds fb.small.Phi.hi] theorem small_Phi_le_wide : fb.small.Phi.hi.holds 2.42 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedSmall_cert.W1 ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).2

/-- The lower window of `Φ` of the small box from that of the big box. -/
@[derives fb.small.Phi.lo] theorem small_Phi_ge_of_big (x : ℝ) (hx : fb.big.Phi.lo.holds x) :
    fb.small.Phi.lo.holds x := AtHumpEnds.small_of_big hx

/-- The upper window of `Φ` of the small box from that of the big box. -/
@[derives fb.small.Phi.hi] theorem small_Phi_le_of_big (x : ℝ) (hx : fb.big.Phi.hi.holds x) :
    fb.small.Phi.hi.holds x := AtHumpEnds.small_of_big hx

register_constant fb.small.C.lo
  "a lower bound on C at the end of every hump of the small additive box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun smallBox (AtHumpEnds rsZlo rsZhi fun _ _ sv D y ↦ v ≤ (y (sv + D)).C)

register_constant fb.small.C.hi
  "an upper bound on C at the end of every hump of the small additive box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun smallBox (AtHumpEnds rsZlo rsZhi fun _ _ sv D y ↦ (y (sv + D)).C ≤ v)

/-- `W3_hull`: `C ≥ 3.90` at the end of every hump of the small additive box. -/
@[bounds fb.small.C.lo] theorem small_C_ge : fb.small.C.lo.holds 3.90 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedSmall_cert.W3_hull ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).1

/-- `W3_hull`: `C ≤ 4.10` at the end of every hump of the small additive box. -/
@[bounds fb.small.C.hi] theorem small_C_le : fb.small.C.hi.holds 4.10 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedSmall_cert.W3_hull ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).2

/-- `W3`, the wide window: `C ≥ 3.2`. -/
@[bounds fb.small.C.lo] theorem small_C_ge_wide : fb.small.C.lo.holds 3.2 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedSmall_cert.W3 ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).1

/-- `W3`, the wide window: `C ≤ 5.7`. -/
@[bounds fb.small.C.hi] theorem small_C_le_wide : fb.small.C.hi.holds 5.7 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedSmall_cert.W3 ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).2

/-- The lower window of `C` of the small box from that of the big box. -/
@[derives fb.small.C.lo] theorem small_C_ge_of_big (x : ℝ) (hx : fb.big.C.lo.holds x) :
    fb.small.C.lo.holds x := AtHumpEnds.small_of_big hx

/-- The upper window of `C` of the small box from that of the big box. -/
@[derives fb.small.C.hi] theorem small_C_le_of_big (x : ℝ) (hx : fb.big.C.hi.holds x) :
    fb.small.C.hi.holds x := AtHumpEnds.small_of_big hx

register_constant fb.small.hold.lo
  "a lower bound on the hold control arctan(ψ₀/C)/ψ₀ at the end of every hump of the small \
    additive box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun smallBox
    (AtHumpEnds rsZlo rsZhi fun ψ₀ _ sv D y ↦ v ≤ arctan (ψ₀ / (y (sv + D)).C) / ψ₀)

register_constant fb.small.hold.hi
  "an upper bound on the hold control arctan(ψ₀/C)/ψ₀ at the end of every hump of the small \
    additive box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun smallBox
    (AtHumpEnds rsZlo rsZhi fun ψ₀ _ sv D y ↦ arctan (ψ₀ / (y (sv + D)).C) / ψ₀ ≤ v)

/-- `W2`: the hold control is at least `0.175` at the end of every hump of the small box. -/
@[bounds fb.small.hold.lo] theorem small_hold_ge : fb.small.hold.lo.holds 0.175 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedSmall_cert.W2 ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).1

/-- `W2`: the hold control is at most `0.311` at the end of every hump of the small box. -/
@[bounds fb.small.hold.hi] theorem small_hold_le : fb.small.hold.hi.holds 0.311 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy ↦
    (dressedSmall_cert.W2 ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy).2

/-- The lower window of the hold control of the small box from that of the big box. -/
@[derives fb.small.hold.lo] theorem small_hold_ge_of_big (x : ℝ) (hx : fb.big.hold.lo.holds x) :
    fb.small.hold.lo.holds x := AtHumpEnds.small_of_big hx

/-- The upper window of the hold control of the small box from that of the big box. -/
@[derives fb.small.hold.hi] theorem small_hold_le_of_big (x : ℝ) (hx : fb.big.hold.hi.holds x) :
    fb.small.hold.hi.holds x := AtHumpEnds.small_of_big hx

/-! ### The crossing windows of the realized big box -/

register_constant fb.rbig.cross.lo
  "a lower bound on the crossing time of every run of the realized big box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox fun _ _ sv _ ↦ v ≤ sv

register_constant fb.rbig.cross.hi
  "an upper bound on the crossing time of every run of the realized big box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox fun _ _ sv _ ↦ sv ≤ v

register_constant fb.rbig.coast.lo
  "a lower bound on the dressed coast slope at the crossing of every run of the realized big box"
  lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox fun ψ₀ d sv x ↦
    v ≤ dressedCoastSigma ψ₀ d sv (x sv)

register_constant fb.rbig.coast.hi
  "an upper bound on the dressed coast slope at the crossing of every run of the realized big \
    box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox fun ψ₀ d sv x ↦
    dressedCoastSigma ψ₀ d sv (x sv) ≤ v

register_constant fb.rbig.ratio.lo
  "a lower bound on V/Θ at the crossing of every run of the realized big box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox fun _ _ sv x ↦ v ≤ (x sv).V / (x sv).Θ

register_constant fb.rbig.ratio.hi
  "an upper bound on V/Θ at the crossing of every run of the realized big box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox fun _ _ sv x ↦ (x sv).V / (x sv).Θ ≤ v

register_constant fb.rbig.ratio.max
  "an upper bound on V/Θ along every run of the realized big box up to its crossing" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ h s hs ↦ (h s hs).trans hvw)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox fun _ _ sv x ↦
    ∀ s ∈ Icc 0 sv, (x s).V / (x s).Θ ≤ v

/-- The crossing time of every run of the realized big box is at least `1.8990`. -/
@[bounds fb.rbig.cross.lo] theorem rbig_cross_ge : fb.rbig.cross.lo.holds 1.8990 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦ (realizedBig_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).1.1

/-- The crossing time of every run of the realized big box is at most `1.9087`. -/
@[bounds fb.rbig.cross.hi] theorem rbig_cross_le : fb.rbig.cross.hi.holds 1.9087 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦ (realizedBig_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).1.2

/-- The dressed coast slope at the crossing is at least `1.3965` in the realized big box. -/
@[bounds fb.rbig.coast.lo] theorem rbig_coast_ge : fb.rbig.coast.lo.holds 1.3965 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦
    (realizedBig_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).2.1.1

/-- The dressed coast slope at the crossing is at most `1.4112` in the realized big box. -/
@[bounds fb.rbig.coast.hi] theorem rbig_coast_le : fb.rbig.coast.hi.holds 1.4112 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦
    (realizedBig_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).2.1.2

/-- `V / Θ` at the crossing is at least `0.2908` in the realized big box. -/
@[bounds fb.rbig.ratio.lo] theorem rbig_ratio_ge : fb.rbig.ratio.lo.holds 0.2908 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦
    (realizedBig_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).2.2.1.1

/-- `V / Θ` at the crossing is at most `0.2981` in the realized big box. -/
@[bounds fb.rbig.ratio.hi] theorem rbig_ratio_le : fb.rbig.ratio.hi.holds 0.2981 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦
    (realizedBig_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).2.2.1.2

/-- `V / Θ` stays at most `0.3015` up to the crossing in the realized big box. -/
@[bounds fb.rbig.ratio.max] theorem rbig_ratio_max : fb.rbig.ratio.max.holds 0.3015 :=
  fun ψ₀ c₀ Θ₀ w hb d hd hbox R ↦
    (realizedBig_cert.crossing ψ₀ c₀ Θ₀ w hb d hd hbox R).2.2.2

/-! ### Folding the realized boxes into the additive boxes -/

register_constant fb.curve
  "a bound on a C¹ curve that follows C along every run and every hump of the box of \
    stretch_bound" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ h D hD y hy ↦
    (h D hD y hy).imp fun _ hC ↦ ⟨hC.1, fun s ↦ (hC.2.1 s).trans hvw, hC.2.2⟩)
  := fun c ↦ EveryRun StretchBox fun ψ₀ d sv x ↦ ∀ D ∈ Ioc 0 rbD2, ∀ y : ℝ → St,
    IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d sv (x sv)) D sv d (x sv) y →
      ∃ Cfun : ℝ → ℝ, ContDiff ℝ 1 Cfun ∧ (∀ s, |Cfun s| ≤ c) ∧
        (∀ s ∈ Icc 0 sv, Cfun s = (x s).C) ∧ ∀ s ∈ Icc sv (sv + D), Cfun s = (y s).C

/-- `stretch_bound`: the curve that follows `C` is bounded by `6`. -/
@[bounds fb.curve] theorem curve_le : fb.curve.holds 6 := by
  intro ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy
  obtain ⟨heps, hΛ, hη⟩ := hbox
  obtain ⟨-, -, Cfun, hC1, hCb, -, hCR, hCy⟩ :=
    stretch_bound ψ₀ c₀ Θ₀ w hb d hd heps hΛ hη R D hD y hy
  exact ⟨Cfun, hC1, hCb, hCR, hCy⟩

register_condition fb.fold.big
  "the realized big box folds into the additive big box: 0.00032 c + 10⁻¹⁰ ≤ 0.002 for the bound \
    c of the curve"
  := FoldsInto Dressing.InRealizedBigBox 0.0015 0.002

register_condition fb.fold.small
  "the realized small box folds into the additive small box: 4·10⁻¹² c + 10⁻¹⁰ ≤ 0.0002 for the \
    bound c of the curve"
  := FoldsInto Dressing.InRealizedSmallBox 0.0008 0.0002

/-- The realized big box folds into the big additive box when the bound `c` of the curve has
`0.00032 c + 10⁻¹⁰ ≤ 0.002` (`fold_mem_box`). -/
@[closes fb.fold.big] theorem foldsInto_realizedBig (c : ℝ) (hc : fb.curve.holds c)
    (h : 0.00032 * c + 1e-10 ≤ 0.002) : FoldsInto Dressing.InRealizedBigBox 0.0015 0.002 := by
  intro ψ₀ c₀ Θ₀ w hb d hd hr R D hD y hy
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hr.eps1 s, hr.eps2 s, hr.eps3 s⟩
  obtain ⟨Cfun, hC1, hCb, hCR, hCy⟩ :=
    hc ψ₀ c₀ Θ₀ w hb d hd ⟨heps, hr.lam, fun s ↦ (hr.eta s).trans (by norm_num)⟩ R D hD y hy
  obtain ⟨hm1, hm2, -⟩ :=
    fold_mem_box d hd 0.0015 0.00032 1e-10 c 0.002 heps hr.lam hr.eta Cfun hC1 hCb h
  exact ⟨Cfun, hm1, hm2, hCR, hCy⟩

/-- The realized small box folds into the small additive box when the bound `c` of the curve has
`4·10⁻¹² c + 10⁻¹⁰ ≤ 0.0002` (`fold_mem_box`). -/
@[closes fb.fold.small] theorem foldsInto_realizedSmall (c : ℝ) (hc : fb.curve.holds c)
    (h : 4e-12 * c + 1e-10 ≤ 0.0002) : FoldsInto Dressing.InRealizedSmallBox 0.0008 0.0002 := by
  intro ψ₀ c₀ Θ₀ w hb d hd hr R D hD y hy
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0008 ∧ |d.ε₂ s| ≤ 0.0008 ∧ |d.ε₃ s| ≤ 0.0008 :=
    fun s ↦ ⟨hr.eps1 s, hr.eps2 s, hr.eps3 s⟩
  have hbox : StretchBox d :=
    ⟨fun s ↦ ⟨(hr.eps1 s).trans (by norm_num), (hr.eps2 s).trans (by norm_num),
      (hr.eps3 s).trans (by norm_num)⟩, fun s ↦ (hr.lam s).trans (by norm_num),
      fun s ↦ (hr.eta s).trans (by norm_num)⟩
  obtain ⟨Cfun, hC1, hCb, hCR, hCy⟩ := hc ψ₀ c₀ Θ₀ w hb d hd hbox R D hD y hy
  obtain ⟨hm1, hm2, -⟩ :=
    fold_mem_box d hd 0.0008 4e-12 1e-10 c 0.0002 heps hr.lam hr.eta Cfun hC1 hCb h
  exact ⟨Cfun, hm1, hm2, hCR, hCy⟩

/-- The bracket of the big box lies in `(0, rbD2]`. -/
theorem rbZlo_pos : 0 < rbZlo := by unfold rbZlo; norm_num

/-- The bracket of the big box lies in `(0, rbD2]`. -/
theorem rbZhi_le_rbD2 : rbZhi ≤ rbD2 := by unfold rbZhi rbD2; norm_num

/-- The bracket of the small box lies in `(0, rbD2]`. -/
theorem rsZlo_pos : 0 < rsZlo := rbZlo_pos.trans_le rbZlo_le_rsZlo

/-- The bracket of the small box lies in `(0, rbD2]`. -/
theorem rsZhi_le_rbD2 : rsZhi ≤ rbD2 := rsZhi_le_rbZhi.trans rbZhi_le_rbD2

/-! ### The windows of the realized boxes -/

register_constant fb.rbig.end
  "the slow time by which every stage of the realized big box ends, at the end of every hump" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox (AtHumpEnds rbZlo rbZhi fun _ _ sv D _ ↦ sv + D ≤ v)

register_constant fb.rbig.Phi.lo
  "a lower bound on Φ at the end of every hump of the realized big box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox
    (AtHumpEnds rbZlo rbZhi fun _ _ sv D y ↦ v ≤ (y (sv + D)).Φ)

register_constant fb.rbig.Phi.hi
  "an upper bound on Φ at the end of every hump of the realized big box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox
    (AtHumpEnds rbZlo rbZhi fun _ _ sv D y ↦ (y (sv + D)).Φ ≤ v)

register_constant fb.rbig.C.lo
  "a lower bound on C at the end of every hump of the realized big box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox
    (AtHumpEnds rbZlo rbZhi fun _ _ sv D y ↦ v ≤ (y (sv + D)).C)

register_constant fb.rbig.C.hi
  "an upper bound on C at the end of every hump of the realized big box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox
    (AtHumpEnds rbZlo rbZhi fun _ _ sv D y ↦ (y (sv + D)).C ≤ v)

register_constant fb.rbig.hold.lo
  "a lower bound on the hold control arctan(ψ₀/C)/ψ₀ at the end of every hump of the realized \
    big box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox
    (AtHumpEnds rbZlo rbZhi fun ψ₀ _ sv D y ↦ v ≤ arctan (ψ₀ / (y (sv + D)).C) / ψ₀)

register_constant fb.rbig.hold.hi
  "an upper bound on the hold control arctan(ψ₀/C)/ψ₀ at the end of every hump of the realized \
    big box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun Dressing.InRealizedBigBox
    (AtHumpEnds rbZlo rbZhi fun ψ₀ _ sv D y ↦ arctan (ψ₀ / (y (sv + D)).C) / ψ₀ ≤ v)

/-- The end of the stages of the realized big box from that of the big additive box, through the
fold. -/
@[derives fb.rbig.end] theorem rbig_end (x c : ℝ) (hx : fb.big.end.holds x)
    (hc : fb.curve.holds c) (h : 0.00032 * c + 1e-10 ≤ 0.002) : fb.rbig.end.holds x :=
  (foldsInto_realizedBig c hc h).atHumpEnds rbZlo_pos rbZhi_le_rbD2
    (hx.mono fun _ _ _ _ h D hD _ _ ↦ h D hD)

/-- The lower window of `Φ` of the realized big box, through the fold. -/
@[derives fb.rbig.Phi.lo] theorem rbig_Phi_ge (x c : ℝ) (hx : fb.big.Phi.lo.holds x)
    (hc : fb.curve.holds c) (h : 0.00032 * c + 1e-10 ≤ 0.002) : fb.rbig.Phi.lo.holds x :=
  (foldsInto_realizedBig c hc h).atHumpEnds rbZlo_pos rbZhi_le_rbD2 hx

/-- The upper window of `Φ` of the realized big box, through the fold. -/
@[derives fb.rbig.Phi.hi] theorem rbig_Phi_le (x c : ℝ) (hx : fb.big.Phi.hi.holds x)
    (hc : fb.curve.holds c) (h : 0.00032 * c + 1e-10 ≤ 0.002) : fb.rbig.Phi.hi.holds x :=
  (foldsInto_realizedBig c hc h).atHumpEnds rbZlo_pos rbZhi_le_rbD2 hx

/-- The lower window of `C` of the realized big box, through the fold. -/
@[derives fb.rbig.C.lo] theorem rbig_C_ge (x c : ℝ) (hx : fb.big.C.lo.holds x)
    (hc : fb.curve.holds c) (h : 0.00032 * c + 1e-10 ≤ 0.002) : fb.rbig.C.lo.holds x :=
  (foldsInto_realizedBig c hc h).atHumpEnds rbZlo_pos rbZhi_le_rbD2 hx

/-- The upper window of `C` of the realized big box, through the fold. -/
@[derives fb.rbig.C.hi] theorem rbig_C_le (x c : ℝ) (hx : fb.big.C.hi.holds x)
    (hc : fb.curve.holds c) (h : 0.00032 * c + 1e-10 ≤ 0.002) : fb.rbig.C.hi.holds x :=
  (foldsInto_realizedBig c hc h).atHumpEnds rbZlo_pos rbZhi_le_rbD2 hx

/-- The lower window of the hold control of the realized big box, through the fold. -/
@[derives fb.rbig.hold.lo] theorem rbig_hold_ge (x c : ℝ) (hx : fb.big.hold.lo.holds x)
    (hc : fb.curve.holds c) (h : 0.00032 * c + 1e-10 ≤ 0.002) : fb.rbig.hold.lo.holds x :=
  (foldsInto_realizedBig c hc h).atHumpEnds rbZlo_pos rbZhi_le_rbD2 hx

/-- The upper window of the hold control of the realized big box, through the fold. -/
@[derives fb.rbig.hold.hi] theorem rbig_hold_le (x c : ℝ) (hx : fb.big.hold.hi.holds x)
    (hc : fb.curve.holds c) (h : 0.00032 * c + 1e-10 ≤ 0.002) : fb.rbig.hold.hi.holds x :=
  (foldsInto_realizedBig c hc h).atHumpEnds rbZlo_pos rbZhi_le_rbD2 hx

register_constant fb.rsmall.end
  "the slow time by which every stage of the realized small box ends, at the end of every hump"
  upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun Dressing.InRealizedSmallBox
    (AtHumpEnds rsZlo rsZhi fun _ _ sv D _ ↦ sv + D ≤ v)

register_constant fb.rsmall.Phi.lo
  "a lower bound on Φ at the end of every hump of the realized small box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun Dressing.InRealizedSmallBox
    (AtHumpEnds rsZlo rsZhi fun _ _ sv D y ↦ v ≤ (y (sv + D)).Φ)

register_constant fb.rsmall.Phi.hi
  "an upper bound on Φ at the end of every hump of the realized small box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun Dressing.InRealizedSmallBox
    (AtHumpEnds rsZlo rsZhi fun _ _ sv D y ↦ (y (sv + D)).Φ ≤ v)

register_constant fb.rsmall.C.lo
  "a lower bound on C at the end of every hump of the realized small box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun Dressing.InRealizedSmallBox
    (AtHumpEnds rsZlo rsZhi fun _ _ sv D y ↦ v ≤ (y (sv + D)).C)

register_constant fb.rsmall.C.hi
  "an upper bound on C at the end of every hump of the realized small box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun Dressing.InRealizedSmallBox
    (AtHumpEnds rsZlo rsZhi fun _ _ sv D y ↦ (y (sv + D)).C ≤ v)

register_constant fb.rsmall.hold.lo
  "a lower bound on the hold control arctan(ψ₀/C)/ψ₀ at the end of every hump of the realized \
    small box" lower
  mono (fun _ _ h hwv ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ hwv.trans h)
  := fun v ↦ EveryRun Dressing.InRealizedSmallBox
    (AtHumpEnds rsZlo rsZhi fun ψ₀ _ sv D y ↦ v ≤ arctan (ψ₀ / (y (sv + D)).C) / ψ₀)

register_constant fb.rsmall.hold.hi
  "an upper bound on the hold control arctan(ψ₀/C)/ψ₀ at the end of every hump of the realized \
    small box" upper
  mono (fun _ _ h hvw ↦ h.mono fun _ _ _ _ ↦
    AtHumpEnds.mono le_rfl le_rfl fun _ _ _ _ _ h ↦ h.trans hvw)
  := fun v ↦ EveryRun Dressing.InRealizedSmallBox
    (AtHumpEnds rsZlo rsZhi fun ψ₀ _ sv D y ↦ arctan (ψ₀ / (y (sv + D)).C) / ψ₀ ≤ v)

/-- The end of the stages of the realized small box from that of the small additive box, through
the fold. -/
@[derives fb.rsmall.end] theorem rsmall_end (x c : ℝ) (hx : fb.small.end.holds x)
    (hc : fb.curve.holds c) (h : 4e-12 * c + 1e-10 ≤ 0.0002) : fb.rsmall.end.holds x :=
  (foldsInto_realizedSmall c hc h).atHumpEnds rsZlo_pos rsZhi_le_rbD2
    (hx.mono fun _ _ _ _ h D hD _ _ ↦ h D hD)

/-- The lower window of `Φ` of the realized small box, through the fold. -/
@[derives fb.rsmall.Phi.lo] theorem rsmall_Phi_ge (x c : ℝ) (hx : fb.small.Phi.lo.holds x)
    (hc : fb.curve.holds c) (h : 4e-12 * c + 1e-10 ≤ 0.0002) : fb.rsmall.Phi.lo.holds x :=
  (foldsInto_realizedSmall c hc h).atHumpEnds rsZlo_pos rsZhi_le_rbD2 hx

/-- The upper window of `Φ` of the realized small box, through the fold. -/
@[derives fb.rsmall.Phi.hi] theorem rsmall_Phi_le (x c : ℝ) (hx : fb.small.Phi.hi.holds x)
    (hc : fb.curve.holds c) (h : 4e-12 * c + 1e-10 ≤ 0.0002) : fb.rsmall.Phi.hi.holds x :=
  (foldsInto_realizedSmall c hc h).atHumpEnds rsZlo_pos rsZhi_le_rbD2 hx

/-- The lower window of `C` of the realized small box, through the fold. -/
@[derives fb.rsmall.C.lo] theorem rsmall_C_ge (x c : ℝ) (hx : fb.small.C.lo.holds x)
    (hc : fb.curve.holds c) (h : 4e-12 * c + 1e-10 ≤ 0.0002) : fb.rsmall.C.lo.holds x :=
  (foldsInto_realizedSmall c hc h).atHumpEnds rsZlo_pos rsZhi_le_rbD2 hx

/-- The upper window of `C` of the realized small box, through the fold. -/
@[derives fb.rsmall.C.hi] theorem rsmall_C_le (x c : ℝ) (hx : fb.small.C.hi.holds x)
    (hc : fb.curve.holds c) (h : 4e-12 * c + 1e-10 ≤ 0.0002) : fb.rsmall.C.hi.holds x :=
  (foldsInto_realizedSmall c hc h).atHumpEnds rsZlo_pos rsZhi_le_rbD2 hx

/-- The lower window of the hold control of the realized small box, through the fold. -/
@[derives fb.rsmall.hold.lo] theorem rsmall_hold_ge (x c : ℝ) (hx : fb.small.hold.lo.holds x)
    (hc : fb.curve.holds c) (h : 4e-12 * c + 1e-10 ≤ 0.0002) : fb.rsmall.hold.lo.holds x :=
  (foldsInto_realizedSmall c hc h).atHumpEnds rsZlo_pos rsZhi_le_rbD2 hx

/-- The upper window of the hold control of the realized small box, through the fold. -/
@[derives fb.rsmall.hold.hi] theorem rsmall_hold_le (x c : ℝ) (hx : fb.small.hold.hi.holds x)
    (hc : fb.curve.holds c) (h : 4e-12 * c + 1e-10 ≤ 0.0002) : fb.rsmall.hold.hi.holds x :=
  (foldsInto_realizedSmall c hc h).atHumpEnds rsZlo_pos rsZhi_le_rbD2 hx

propagate_constants BoussinesqBlowup.Num.certified

end BoussinesqBlowup.Num
