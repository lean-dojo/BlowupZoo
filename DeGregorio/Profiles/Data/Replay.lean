/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics
public import FloatLib.Floats.Formats.BinaryInterchange.Spec.Dyadic
public import CAS.Analysis.Approximation.Splines.Hermite
public import CAS.CEGA
public meta import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime
public meta import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics
public meta import CAS.Analysis.Approximation.Splines.Hermite
public import DeGregorio.Profiles.Data.SmoothingTables
public import DeGregorio.Profiles.Data.Smoothing.Checks
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Proof
public import CAS.Numerics.Tactic

/-!
# Reference samples and their exact preprocessing

Chen, Hou and Huang published their approximate steady state as 8001 binary64 values at the
points `i / 800` of `[0, 10]`. Their script `Post_Processing/Fine_profile.m` sets the last value
to zero and applies thirty smoothing sweeps before the Hermite interpolation. We define the
values, this boundary assignment and the sweeps in FloatLib's binary64 arithmetic, in the
operation order of the script, and check all thirty sweeps window by window against stored
candidates (`GlobalReplay.stage_matches`). The Hermite construction uses the exact real values
of the result.

## Implementation notes

The values and the scripts come from the public folder of MATLAB codes of Chen, Hou and Huang
(reference [3] of their paper). `DeGregorio/Profiles/provenance.json` records the folder, the
files used and their SHA-256 hashes. The folder's Readme says "You may download them to your
own devices" and states no license.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.1 and reference [3], the MATLAB codes; supplementary material, Sections 7.2 and
  7.3.1.
-/

/-!
## Exact words from the public De Gregorio dataset

The JSON preserves all 8001 binary64 words from `Post_Processing/w8000.mat`,
including its nonzero final value. The original source file has SHA-256
`d29aab2de3d411b95565859493fb9bdc1b107932c7f3ba767dbd31ef5bd18cb2`.
The public snapshot, source hashes, and extraction conventions are recorded
in `DeGregorio/Profiles/provenance.json`.

The grouping of 128 words matches the smoothing replay's dependency windows.
Each group is one natural literal of 64-bit slots, and the arrays below read
their words. Normalization, source-order smoothing, and the complete replay
certificate are defined below.
-/

@[expose] public section

namespace DeGregorio.Profiles

/-- The original binary64 words, grouped into the smoothing replay's 63 windows.
The final window contains 65 words; all preceding windows contain 128. -/
def rawProfileWords : Array (Array Nat) :=
  Array.ofFn (n := 63) fun r ↦
    Array.ofFn (n := min 128 (8001 - 128 * r.val)) fun j ↦
      ReplayTables.rawWord (128 * r.val + j.val)

/-- Word `i` of the grouped input is the packed original word. -/
theorem rawProfileWords_getD {i : ℕ} (hi : i < 8001) :
    (rawProfileWords.getD (i / 128) #[]).getD (i % 128) 0 = ReplayTables.rawWord i := by
  have h1 : i / 128 < 63 := by omega
  have h2 : i % 128 < min 128 (8001 - 128 * (i / 128)) := by omega
  simp only [rawProfileWords, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h1, h2,
    dite_true, Option.getD_some]
  congr 1
  omega

end DeGregorio.Profiles
end

/-!
## Exact input transformations from `Fine_profile.m`

The MATLAB codes of Chen, Hou and Huang (reference [3] of their paper) supply `w8000.mat`.
`Post_Processing/Fine_profile.m`, lines 9–24, loads it, assigns `w(end) = 0`,
then applies thirty simultaneous smoothing sweeps. We represent those operations
with FloatLib's binary64 arithmetic, retaining the expression's addition order.

The resulting value vector is concrete. The slope vector from `CS_Process_w.m`
is not saved as an input vector in the retrieved files, so it remains an explicit
parameter.

`referenceMesh` uses the exact knots `i / 800`, as in Section 4.1 and supplementary Sections 7.2
and 7.3.1 of Chen, Hou and Huang. The rounded sampling path in `CS_Interpolate.m` is a separate
object.
-/

@[expose] public section

namespace DeGregorio.Profiles

open FloatLib.Floats.Formats.BinaryInterchange CAS.Splines

/-- Decode a word of the unmodified public input vector. -/
def rawProfile (i : Fin 8001) : Model FloatFormat.binary64 :=
  Model.ofNatBits ((rawProfileWords.getD (i.val / 128) #[]).getD (i.val % 128) 0)

/-- The explicit boundary assignment in `Fine_profile.m`, before smoothing. -/
def normalizeProfile (input : Fin 8001 → Model FloatFormat.binary64)
    (i : Fin 8001) : Model FloatFormat.binary64 :=
  if i = Fin.last 8000 then Model.zero FloatFormat.binary64 false else input i

/-- One simultaneous sweep of `(left / 4.0 + 0.5 * center) + 0.25 * right`,
with binary64 rounding after each operation, as in `Fine_profile.m:21--24`.
The coefficient words decode exactly to `4.0`, `0.5`, and `0.25`, in that order. -/
def smoothProfile (input : Fin 8001 → Model FloatFormat.binary64)
    (i : Fin 8001) : Model FloatFormat.binary64 :=
  if hi : 0 < i.val ∧ i.val < 8000 then
    let left : Fin 8001 := ⟨i.val - 1, by omega⟩
    let right : Fin 8001 := ⟨i.val + 1, by omega⟩
    Model.add
      (Model.add (Model.div (input left) (Model.ofNatBits 0x4010000000000000))
        (Model.mul (Model.ofNatBits 0x3fe0000000000000) (input i)))
      (Model.mul (Model.ofNatBits 0x3fd0000000000000) (input right))
  else input i

/-- The normalized vector after the indicated number of sweeps. -/
def smoothedProfile : ℕ → Fin 8001 → Model FloatFormat.binary64
  | 0 => normalizeProfile rawProfile
  | k + 1 => smoothProfile (smoothedProfile k)

/-- The original stored left value is positive zero. -/
private theorem rawProfile_zero :
    rawProfile 0 = Model.zero FloatFormat.binary64 false := by
  cega [fast]

/-- Every simultaneous sweep preserves both endpoints without evaluating the interior. -/
private theorem smoothProfile_endpoints (input : Fin 8001 → Model FloatFormat.binary64) :
    smoothProfile input 0 = input 0 ∧
      smoothProfile input (Fin.last 8000) = input (Fin.last 8000) := by
  simp [smoothProfile]

/-- Normalization and any number of sweeps give zero endpoint words. -/
private theorem smoothedProfile_endpoints (k : ℕ) :
    smoothedProfile k 0 = Model.zero FloatFormat.binary64 false ∧
      smoothedProfile k (Fin.last 8000) = Model.zero FloatFormat.binary64 false := by
  induction k with
  | zero => simp [smoothedProfile, normalizeProfile, rawProfile_zero]
  | succ k ih =>
    exact ⟨(smoothProfile_endpoints _).1.trans ih.1,
      (smoothProfile_endpoints _).2.trans ih.2⟩

/-- The exact uniform mesh described in the paper, with 8000 panels on `[0,10]`. -/
noncomputable def referenceMesh : StrictKnotMesh 8000 :=
  ⟨fun i ↦ (i.val : ℝ) / 800, by
    intro i j hij
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)⟩

/-- The paper mesh has precisely the prescribed support endpoints. -/
theorem referenceMesh_endpoints :
    referenceMesh.knot 0 = 0 ∧ referenceMesh.knot (Fin.last 8000) = 10 := by
  norm_num [referenceMesh, StrictKnotMesh.knot]

/-- Every physical panel in the canonical mesh has width `1/800`. -/
theorem referenceMesh_panel_width (i : Fin 8000) :
    referenceMesh.panelRight i - referenceMesh.panelLeft i = 1 / 800 := by
  simp only [StrictKnotMesh.panelRight, StrictKnotMesh.panelLeft, referenceMesh,
    StrictKnotMesh.knot, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  cas

/-- The concrete transformed values, with the slope vector as a parameter. -/
noncomputable def referenceInput (slopes : Fin 8001 → ℝ) : HermiteData 8000 where
  value i := Model.toReal (smoothedProfile 30 i)
  slope := slopes

/-- Both transformed endpoint values are exactly zero in real semantics. -/
theorem referenceInput_endpoints (slopes : Fin 8001 → ℝ) :
    (referenceInput slopes).value 0 = 0 ∧ (referenceInput slopes).value (Fin.last 8000) = 0 := by
  unfold referenceInput
  dsimp only
  constructor
  · rw [(smoothedProfile_endpoints 30).1, Model.toReal_zero]
  · rw [(smoothedProfile_endpoints 30).2, Model.toReal_zero]

/-- Every choice of shared slopes gives a cubic spline with checked first jet matches. -/
noncomputable def referenceSpline (slopes : Fin 8001 → ℝ) : PolynomialSpline referenceMesh 3 1 :=
  (referenceInput slopes).toSpline referenceMesh

/-- The final panel interpolates zero at ten, for every slope vector. -/
theorem referenceSpline_endpoint (slopes : Fin 8001 → ℝ) :
    polynomialJet 0 ((referenceSpline slopes).piece (Fin.last 7999)) 10 = 0 := by
  change polynomialJet 0
    (((referenceInput slopes).polynomialData referenceMesh).piece (Fin.last 7999)) 10 = 0
  have hx : referenceMesh.panelRight (Fin.last 7999) = 10 := referenceMesh_endpoints.2
  rw [← hx, HermiteData.value_right]
  exact (referenceInput_endpoints slopes).2

end DeGregorio.Profiles
end

/-!
## Local replay certificates for the public smoothing computation

An array records a consecutive window of one smoothing stage. A checked
transition reads only the preceding array; its soundness theorem transports
agreement with `smoothedProfile` without expanding earlier stages.

The binary64 operation order is the one in `Fine_profile.m:21--24`, in the
public MATLAB codes of Chen, Hou and Huang. Candidate arrays are
untrusted: every transition is checked against FloatLib's arithmetic specification.
Windows may shrink when only a local dependency region is needed.
-/

@[expose] public section

namespace DeGregorio.Profiles

open FloatLib.Floats.Formats.BinaryInterchange

/-- A consecutive array of candidate binary64 words at one smoothing stage. -/
structure SmoothingWindow where
  /-- Zero-based index of the first recorded node. -/
  start : ℕ
  /-- Candidate words, before interpretation as real numbers. -/
  words : Array ℕ

namespace SmoothingWindow

/-- The window contains this absolute node index. -/
def Covers (w : SmoothingWindow) (i : ℕ) : Prop :=
  w.start ≤ i ∧ i < w.start + w.words.size

/-- Decode a candidate at an absolute index; certificates require `Covers`. -/
def value (w : SmoothingWindow) (i : ℕ) : Model FloatFormat.binary64 :=
  Model.ofNatBits (w.words.getD (i - w.start) 0)

/-- Every node covered by the window agrees with the source-order computation. -/
def Matches (w : SmoothingWindow) (k : ℕ) : Prop :=
  ∀ i : Fin 8001, w.Covers i.val → smoothedProfile k i = w.value i.val

/-- The original input decoder with the source's explicit final zero assignment. -/
def normalizedValue (i : ℕ) : Model FloatFormat.binary64 :=
  if i = 8000 then Model.zero FloatFormat.binary64 false else
    Model.ofNatBits ((rawProfileWords.getD (i / 128) #[]).getD (i % 128) 0)

/-- Initial candidates are compared directly with the raw input words. -/
def InitialCheck (w : SmoothingWindow) : Prop :=
  ∀ j : Fin w.words.size,
    normalizedValue (w.start + j.val) = w.value (w.start + j.val)

instance (w : SmoothingWindow) : Decidable (InitialCheck w) := by
  unfold InitialCheck
  infer_instance

/-- FloatLib's independent specification of `(a / 4.0 + 0.5 * b) + 0.25 * c`.
The coefficient words decode exactly to `4.0`, `0.5`, and `0.25`, matching
the operation order in `Fine_profile.m:21--24`. -/
def cellSpec (a b c : Model FloatFormat.binary64) : Model FloatFormat.binary64 :=
  Model.Spec.add
    (Model.Spec.add (Model.Spec.div a (Model.ofNatBits 0x4010000000000000))
      (Model.Spec.mul (Model.ofNatBits 0x3fe0000000000000) b))
    (Model.Spec.mul (Model.ofNatBits 0x3fd0000000000000) c)

/-- Every next-stage cell has all required predecessors and passes an exact arithmetic check. -/
def TransitionCheck (previous next : SmoothingWindow) : Prop :=
  ∀ j : Fin next.words.size,
    let i := next.start + j.val
    if 0 < i ∧ i < 8000 then
      previous.Covers (i - 1) ∧ previous.Covers i ∧ previous.Covers (i + 1) ∧
        cellSpec (previous.value (i - 1)) (previous.value i) (previous.value (i + 1)) =
          next.value i
    else previous.Covers i ∧ previous.value i = next.value i

instance (previous next : SmoothingWindow) : Decidable (TransitionCheck previous next) := by
  unfold TransitionCheck Covers
  infer_instance

/-- A successful initial check identifies the normalized source data on the window. -/
private theorem initialCheck_sound (w : SmoothingWindow) (h : w.InitialCheck) : w.Matches 0 := by
  intro i hi
  let j : Fin w.words.size := ⟨i.val - w.start, by
    obtain ⟨hlo, hhi⟩ := hi
    omega⟩
  have hj : w.start + j.val = i.val := by
    obtain ⟨hlo, hhi⟩ := hi
    dsimp only [j]
    omega
  have hc := h j
  rw [hj] at hc
  simpa only [smoothedProfile, normalizeProfile, rawProfile, normalizedValue,
    Fin.ext_iff, Fin.val_last] using hc

/-- Checking one stage against a previously certified array proves the next stage,
without recursively evaluating any earlier smoothing operations. -/
private theorem transitionCheck_sound (previous next : SmoothingWindow) (k : ℕ)
    (hprevious : previous.Matches k) (h : TransitionCheck previous next) :
    next.Matches (k + 1) := by
  intro i hi
  let j : Fin next.words.size := ⟨i.val - next.start, by
    obtain ⟨hlo, hhi⟩ := hi
    omega⟩
  have hj : next.start + j.val = i.val := by
    obtain ⟨hlo, hhi⟩ := hi
    dsimp only [j]
    omega
  have hc := h j
  dsimp only at hc
  rw [hj] at hc
  by_cases hinterior : 0 < i.val ∧ i.val < 8000
  · rw [ite_eq_left hinterior] at hc
    obtain ⟨hleft, hcenter, hright, hcell⟩ := hc
    simp only [smoothedProfile, smoothProfile, dite_eq_left hinterior]
    rw [hprevious _ hleft, hprevious _ hcenter, hprevious _ hright]
    simpa only [cellSpec, Model.Proof.add_eq_spec, Model.Proof.div_eq_spec,
      Model.Proof.mul_eq_spec] using hcell
  · rw [ite_eq_right hinterior] at hc
    simpa only [smoothedProfile, smoothProfile, dite_eq_right hinterior] using
      (hprevious i hc.1).trans hc.2

end SmoothingWindow

end DeGregorio.Profiles
end

/-!
## Exact replay of all thirty smoothing sweeps

The JSON stores the original dependency windows for each of the 63 final
128-node regions, at all 31 stages. Decimal integer strings preserve every
binary64 word exactly. Importing these candidates proves nothing: initial
checks compare with the normalized public input, and every transition checks
FloatLib's independent arithmetic specification and predecessor coverage.
The checks run with natural-number operations on the packed windows; their
soundness theorems state them for `SmoothingWindow`. One induction transports
these checks to the source-order computation.
-/

@[expose] public section

namespace DeGregorio.Profiles.GlobalReplay

open FloatLib.Floats.Formats.BinaryInterchange CAS.Numerics
  CAS.Numerics.Binary64Word SmoothingWindow ReplayTables

/-- The words of recorded window `t`, read from its packed literal. -/
def windowWords (t : ℕ) : Array ℕ := Array.ofFn (n := windowLength t) fun j ↦ windowWord t j.val

/-- Recorded window `t`, which holds stage `t % 31` of region `t / 31`. -/
def tableWindow (t : ℕ) : SmoothingWindow := ⟨windowStart t, windowWords t⟩

/-- The original dependency window for a region after `k` sweeps.
The replay theorems cover the recorded stages `0 ≤ k ≤ 30`. -/
def stage (region : Fin 63) (k : ℕ) : SmoothingWindow :=
  let index := 31 * region.val + k
  ⟨windowStart index, windowWords index⟩

/-- Stage `k` of `region` is the table window `31 * region + k`. -/
theorem stage_eq (region : Fin 63) (k : ℕ) :
    stage region k = tableWindow (31 * region.val + k) := rfl

/-- Table window `t` covers `i` exactly when
`windowStart t ≤ i < windowStart t + windowLength t`. -/
theorem tableWindow_covers {t i : ℕ} :
    (tableWindow t).Covers i ↔ windowStart t ≤ i ∧ i < windowStart t + windowLength t := by
  simp [SmoothingWindow.Covers, tableWindow, windowWords]

/-- At an index `i` it covers, table window `t` has the stored word at `i - windowStart t`. -/
theorem tableWindow_value {t i : ℕ} (h : (tableWindow t).Covers i) :
    (tableWindow t).value i = Model.ofNatBits (windowWord t (i - windowStart t)) := by
  obtain ⟨hlo, hhi⟩ := tableWindow_covers.1 h
  simp only [SmoothingWindow.value, tableWindow, windowWords, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, dite_eq_left (show i - windowStart t < windowLength t by omega),
    Option.getD_some]

/-- A successful natural-number initial check of a window gives `InitialCheck`. -/
private theorem initialCheck_of_table {t : ℕ} (h : initialCheck t = true) :
    (tableWindow t).InitialCheck := by
  intro j
  have hj : j.val < windowLength t := by simpa [tableWindow, windowWords] using j.isLt
  have hc := natAll_spec h hj
  change normalizedValue (windowStart t + j.val) = (tableWindow t).value (windowStart t + j.val)
  rw [tableWindow_value (tableWindow_covers.2 ⟨by omega, by omega⟩), Nat.add_sub_cancel_left]
  unfold normalizedValue
  simp only [Nat.add_eq, beq_eq_decide, blt_eq_decide, Bool.cond_decide] at hc
  by_cases h8 : windowStart t + j.val = 8000
  · rw [ite_eq_left h8, decide_eq_true_eq] at hc
    rw [ite_eq_left h8, hc]
    rfl
  · rw [ite_eq_right h8, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    rw [ite_eq_right h8, rawProfileWords_getD (by omega), hc.2]

/-- A successful natural-number transition check of window `t` against window `t + 1` gives
`TransitionCheck`. -/
private theorem transitionCheck_of_table {t : ℕ} (h : transitionCheck t = true) :
    TransitionCheck (tableWindow t) (tableWindow (t + 1)) := by
  intro j
  have hj : j.val < windowLength (t + 1) := by simpa [tableWindow, windowWords] using j.isLt
  have hc := transitionCheck_sound h hj
  have hnext : (tableWindow (t + 1)).value (windowStart (t + 1) + j.val) =
      Model.ofNatBits (windowWord (t + 1) j.val) := by
    rw [tableWindow_value (tableWindow_covers.2 ⟨by omega, by omega⟩), Nat.add_sub_cancel_left]
  change (if 0 < windowStart (t + 1) + j.val ∧ windowStart (t + 1) + j.val < 8000 then
      (tableWindow t).Covers (windowStart (t + 1) + j.val - 1) ∧
        (tableWindow t).Covers (windowStart (t + 1) + j.val) ∧
        (tableWindow t).Covers (windowStart (t + 1) + j.val + 1) ∧
        cellSpec ((tableWindow t).value (windowStart (t + 1) + j.val - 1))
          ((tableWindow t).value (windowStart (t + 1) + j.val))
          ((tableWindow t).value (windowStart (t + 1) + j.val + 1)) =
        (tableWindow (t + 1)).value (windowStart (t + 1) + j.val)
    else (tableWindow t).Covers (windowStart (t + 1) + j.val) ∧
      (tableWindow t).value (windowStart (t + 1) + j.val) =
        (tableWindow (t + 1)).value (windowStart (t + 1) + j.val))
  unfold NodeSpec at hc
  by_cases hint : 0 < windowStart (t + 1) + j.val ∧ windowStart (t + 1) + j.val < 8000
  · rw [ite_eq_left hint] at hc ⊢
    obtain ⟨h1, h2, h3⟩ := hc
    have c1 : (tableWindow t).Covers (windowStart (t + 1) + j.val - 1) :=
      tableWindow_covers.2 ⟨by omega, by omega⟩
    have c2 : (tableWindow t).Covers (windowStart (t + 1) + j.val) :=
      tableWindow_covers.2 ⟨by omega, by omega⟩
    have c3 : (tableWindow t).Covers (windowStart (t + 1) + j.val + 1) :=
      tableWindow_covers.2 ⟨by omega, by omega⟩
    refine ⟨c1, c2, c3, ?_⟩
    rw [tableWindow_value c1, tableWindow_value c2, tableWindow_value c3, hnext]
    have e1 : windowStart (t + 1) + j.val - 1 - windowStart t =
        windowStart (t + 1) + j.val - windowStart t - 1 := by omega
    have e3 : windowStart (t + 1) + j.val + 1 - windowStart t =
        windowStart (t + 1) + j.val - windowStart t + 1 := by omega
    rw [e1, e3]
    exact h3
  · rw [ite_eq_right hint] at hc ⊢
    obtain ⟨h1, h2, h3⟩ := hc
    have c2 : (tableWindow t).Covers (windowStart (t + 1) + j.val) :=
      tableWindow_covers.2 ⟨h1, h2⟩
    refine ⟨c2, ?_⟩
    rw [tableWindow_value c2, hnext]
    exact congrArg _ h3

/-- Each initial window agrees with the normalized public input. -/
private theorem initial_checks : ∀ region : Fin 63, (stage region 0).InitialCheck := by
  intro region
  exact initialCheck_of_table (natAll_spec ReplayTables.initial_checked region.isLt)

/-- Every stage has the required predecessors and obeys FloatLib's full specification.
The natural-number checks of the transitions are kernel-checked in ranges of regions. -/
private theorem transition_checks : ∀ region : Fin 63, ∀ k : Fin 30,
    TransitionCheck (stage region k.val) (stage region (k.val + 1)) := by
  intro region k
  rw [stage_eq, stage_eq, ← Nat.add_assoc]
  exact transitionCheck_of_table
    (natAll_spec (ReplayTables.transitions_checked region.isLt) k.isLt)

/-- Each recorded dependency window equals the source-order smoothing computation. -/
theorem stage_matches (region : Fin 63) : ∀ k ≤ 30, (stage region k).Matches k := by
  intro k
  induction k with
  | zero =>
      intro _
      exact initialCheck_sound (stage region 0) (initial_checks region)
  | succ k ih =>
      intro hk
      exact transitionCheck_sound (stage region k) (stage region (k + 1)) k
        (ih (by omega)) (transition_checks region ⟨k, by omega⟩)

end DeGregorio.Profiles.GlobalReplay
end

/-!
## Exact values decoded from the endpoint smoothing replay

The three interior words are checked against the complete thirty-sweep
computation on their dependency windows. Their real values are exact dyadic
rationals. Keeping these facts with the profile data lets interpolation and
nonvanishing arguments use them independently of the slope certificates.
-/

@[expose] public section

namespace DeGregorio.Profiles.EndpointReplay

open FloatLib.Floats.Formats.BinaryInterchange

/-- The first interior word after the complete source-order thirty-sweep replay. -/
private theorem smoothed_one_bits :
    smoothedProfile 30 1 = Model.ofNatBits 0xbf547adecccf3d21 := by
  calc
    smoothedProfile 30 1 = (GlobalReplay.stage 0 30).value 1 :=
      (GlobalReplay.stage_matches 0 30 le_rfl) 1 (by unfold SmoothingWindow.Covers; cega [fast])
    _ = Model.ofNatBits 0xbf547adecccf3d21 := by cega [fast]

/-- The penultimate interior word needed by the endpoint backward difference. -/
private theorem smoothed_7998_bits :
    smoothedProfile 30 7998 = Model.ofNatBits 0xbf5b2edd0f8bd5e1 := by
  calc
    smoothedProfile 30 7998 = (GlobalReplay.stage 62 30).value 7998 :=
      (GlobalReplay.stage_matches 62 30 le_rfl) 7998 (by unfold SmoothingWindow.Covers; cega [fast])
    _ = Model.ofNatBits 0xbf5b2edd0f8bd5e1 := by cega [fast]

/-- The last interior word needed by the endpoint backward difference. -/
private theorem smoothed_7999_bits :
    smoothedProfile 30 7999 = Model.ofNatBits 0xbf4b2dd45fd8080c := by
  calc
    smoothedProfile 30 7999 = (GlobalReplay.stage 62 30).value 7999 :=
      (GlobalReplay.stage_matches 62 30 le_rfl) 7999 (by unfold SmoothingWindow.Covers; cega [fast])
    _ = Model.ofNatBits 0xbf4b2dd45fd8080c := by cega [fast]

/-- The normalized final endpoint stays positive zero after all thirty sweeps. -/
private theorem smoothed_last_bits :
    smoothedProfile 30 8000 = Model.zero FloatFormat.binary64 false := by
  change smoothedProfile 30 (Fin.last 8000) = _
  exact (smoothedProfile_endpoints 30).2

/-- Exact real interpretation of the source-order rounded nodal values. -/
noncomputable def sourceRoundedValues (i : Fin 8001) : ℝ :=
  Model.toReal (smoothedProfile 30 i)

/-- The source preserves positive zero at the origin. -/
theorem sourceRoundedValues_zero : sourceRoundedValues 0 = 0 := by
  unfold sourceRoundedValues
  rw [(smoothedProfile_endpoints 30).1, Model.toReal_zero]

/-- The source preserves its explicitly normalized final zero. -/
theorem sourceRoundedValues_last : sourceRoundedValues 8000 = 0 := by
  unfold sourceRoundedValues
  rw [smoothed_last_bits, Model.toReal_zero]

/-- The decoded first interior value is an exact dyadic, not a decimal approximation. -/
theorem sourceRoundedValues_one :
    sourceRoundedValues 1 = (-5764596871675169 : ℝ) / 4611686018427387904 := by
  unfold sourceRoundedValues
  rw [smoothed_one_bits]
  have h : Model.toRat? (Model.ofNatBits (fmt := FloatFormat.binary64) 0xbf547adecccf3d21) =
      some ((-5764596871675169 : ℚ) / 4611686018427387904) := by
    cega [fast]
  simpa using Model.Algebraic.toReal_of_toRat?_eq_some h

/-- Exact real value of the second-to-last interior node. -/
theorem sourceRoundedValues_7998 :
    sourceRoundedValues 7998 = (-7651351354660321 : ℝ) / 4611686018427387904 := by
  unfold sourceRoundedValues
  rw [smoothed_7998_bits]
  have h : Model.toRat? (Model.ofNatBits (fmt := FloatFormat.binary64) 0xbf5b2edd0f8bd5e1) =
      some ((-7651351354660321 : ℚ) / 4611686018427387904) := by
    cega [fast]
  simpa using Model.Algebraic.toReal_of_toRat?_eq_some h

/-- Exact real value of the last interior node. -/
theorem sourceRoundedValues_7999 :
    sourceRoundedValues 7999 = (-1912553633874435 : ℝ) / 2305843009213693952 := by
  unfold sourceRoundedValues
  rw [smoothed_7999_bits]
  have h : Model.toRat? (Model.ofNatBits (fmt := FloatFormat.binary64) 0xbf4b2dd45fd8080c) =
      some ((-1912553633874435 : ℚ) / 2305843009213693952) := by
    cega [fast]
  simpa using Model.Algebraic.toReal_of_toRat?_eq_some h

end DeGregorio.Profiles.EndpointReplay
end
