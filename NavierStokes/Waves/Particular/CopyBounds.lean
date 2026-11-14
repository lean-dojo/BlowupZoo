/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Signed.CopyBounds

/-!
# Joint native-copy bounds for the particular inverse

The particular waves of Proposition 7.2 in the paper are solved on each lattice copy of the
common torus and bounded in the coefficient classes of §6.4. The modal input bounds quantify
their constants before the lattice copy is chosen. The velocity is the finite-path Volterra
solve and the pressure is its projected pressure coefficient (7.13). No output jet estimate is
assumed, and no assertion that separate copy classes have uniform constants is used. The second
half makes these bounds uniform over an arbitrary label type by pulling the controls back along
a band and label enumeration.

## Main definitions

* `ModalControl`: the modal bounds near the native support cells.
* `UniformModalControl`: the same with constants chosen before the external label.

## Main results

* `ModalControl.smooth_at`: the copy solve is smooth at every cell point of the strip.
* `uniform_coefficients_jets`: bounds for the particular velocity and its pressure, uniform over
  external labels.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.2: the bounds (7.14) and (7.15) of the solution (7.13) on each copy.
-/

noncomputable section

namespace NavierStokes.ParticularCopyBounds

open Set Function Filter WeightedClasses PeriodizedWaveBounds
open CommonCoverSolve TorusInverse ParticularWaveBounds PrimaryODE
open PrimaryPulseBounds
open scoped Topology ContDiff InnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Primitive modal bounds on neighborhoods of the native support cells.
Every quantitative constant precedes the band and lattice copy. -/
structure ModalControl (s : StripData (P × Plane)) (α : ℝ)
    (d : ℕ → PrimaryODE.FrameData (P × ℝ)) (t : ℕ → TangentData P ℝ^3)
    (harmonic : ℤ) (g : ℕ → Geometry) (L : ℕ → ℝ) (envelope : ℕ → ℝ → ℝ)
    (cells : ℕ → Frequency → Set (P × Plane)) where
  /-- An open neighborhood of each native support cell, on which the copy is solved. -/
  neighborhood : ℕ → Frequency → Set (P × Plane)
  /-- The chosen neighborhood of each native cell is open. -/
  open_neighborhood : ∀ n k, IsOpen (neighborhood n k)
  /-- Each native support cell lies in its chosen neighborhood within the strip domain. -/
  contains : ∀ n k x, x ∈ s.domain → x ∈ cells n k → x ∈ neighborhood n k
  /-- An open time interval containing the slot `[0, L]`. -/
  interval : ℕ → Set ℝ
  /-- The extended time interval of each band is open. -/
  open_interval : ∀ n, IsOpen (interval n)
  /-- The extended time interval contains the closed solving slot. -/
  contains_interval : ∀ n, Icc 0 (L n) ⊆ interval n
  /-- The modal and ambient systems satisfy the copy-bridge assumptions on each cell
  neighborhood. -/
  bridge : ∀ n k, PrimaryCopyBridge.Inputs (d n) (t n) harmonic (g n) k (neighborhood n k) 0 (L n)
  /-- The modal ODE coefficient is smooth on the extended cell-time cylinder. -/
  coefficient_smooth : ∀ n k, ContDiffOn ℝ ∞
    ((PrimaryCopyBridge.copyFrame (d n) (g n) k).coefficient harmonic)
        (neighborhood n k ×ˢ interval n)
  /-- The modal ODE forcing is smooth on the extended cell-time cylinder. -/
  forcing_smooth : ∀ n k, ContDiffOn ℝ ∞
    ((PrimaryCopyBridge.copyFrame (d n) (g n) k).forcing
      (PrimaryCopyBridge.copySource (t n).source (g n) k)) (neighborhood n k ×ˢ interval n)
  /-- Both synthesis columns are smooth on the extended cell-time cylinder. -/
  columns_smooth : ∀ n k (i : Fin 2), ContDiffOn ℝ ∞
    (synthesisColumn (PrimaryCopyBridge.copyFrame (d n) (g n) k) i) (neighborhood n k ×ˢ interval n)
  /-- Every point in a cell neighborhood has its current time strictly inside the slot. -/
  current_slot : ∀ n k x, x ∈ neighborhood n k → ((g n).coordinates k x.2).2 ∈ Ioo 0 (L n)
  /-- The logarithmic derivative of the envelope, which controls the energy growth. -/
  rate : ℕ → ℝ → ℝ
  /-- The energy envelope is positive at every time. -/
  envelope_pos : ∀ n v, 0 < envelope n v
  /-- The energy envelope has the prescribed logarithmic derivative at every time. -/
  envelope_deriv : ∀ n v, HasDerivAt (envelope n) (rate n v * envelope n v) v
  /-- The additional exponential growth rate of the energy estimate. -/
  errorRate : ℕ → ℝ
  /-- The additional exponential energy-growth rate is nonnegative. -/
  errorRate_nonneg : ∀ n, 0 ≤ errorRate n
  /-- The common constant of the length, exponential and coordinate bounds. -/
  constant : ℝ
  /-- The common geometric and growth bound is at least one. -/
  constant_ge_one : 1 ≤ constant
  /-- The power of the slow scale that bounds the argument cost of the geometry. -/
  coordinatePower : ℕ
  /-- The solving slot length is bounded by the common constant times the slow scale. -/
  length_bound : ∀ n, L n ≤ constant * s.slow n
  /-- The exponential energy error over the slot is uniformly bounded. -/
  exponential_bound : ∀ n, Real.exp (errorRate n * L n) ≤ constant
  /-- The chart argument cost has the prescribed polynomial slow-scale bound. -/
  coordinate_bound : ∀ n, CommonCoverClass.argumentCost (g n) ≤
      constant * s.slow n ^ coordinatePower
  /-- The modal coefficient's quadratic form is bounded by the envelope rate plus the error
  rate. -/
  energy : ∀ n k x, x ∈ s.domain → x ∈ cells n k → ∀ v ∈ Icc 0 (L n), ∀ z : PrimaryODE.State,
    ⟪z, (PrimaryCopyBridge.copyFrame (d n) (g n) k).coefficient harmonic (x,v) z⟫_ℝ ≤
      (rate n v + errorRate n) * ‖z‖^2
  /-- Finite jets of the coefficient, weighted forcing and synthesis columns have common bounds. -/
  input_jets : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ,
    ∀ n k x, x ∈ s.domain → x ∈ cells n k → ∀ j ≤ N, ∀ v ∈ Icc 0 (L n),
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame (d n) (g n) k).coefficient harmonic)
          (x,v)‖ ≤
        C * s.growth n x ^ m ∧
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame (d n) (g n) k).forcing
        (PrimaryCopyBridge.copySource (t n).source (g n) k)) (x,v)‖ ≤
        (s.epsilon n ^ α * Real.sqrt (s.zeta x)) * C * s.growth n x ^ m * envelope n v ∧
      ∀ i : Fin 2, ‖iteratedFDeriv ℝ j
        (synthesisColumn (PrimaryCopyBridge.copyFrame (d n) (g n) k) i) (x,v)‖ ≤
            C * s.growth n x ^ m

namespace ModalControl

variable {s : StripData (P × Plane)} {α : ℝ}
  {d : ℕ → PrimaryODE.FrameData (P × ℝ)} {t : ℕ → TangentData P ℝ^3}
  {harmonic : ℤ} {g : ℕ → Geometry} {L : ℕ → ℝ} {envelope : ℕ → ℝ → ℝ}
  {cells : ℕ → Frequency → Set (P × Plane)}
  (h : ModalControl s α d t harmonic g L envelope cells)

include h

/-- The copy solve is smooth at every cell point of the strip. -/
theorem smooth_at (hL : ∀ n, 0 < L n) {n : ℕ} {k : Frequency} {x : P × Plane}
    (hx : x ∈ s.domain) (hk : x ∈ cells n k) :
    ContDiffAt ℝ ∞ ((t n).linearData.copySolve (g n) (hL n).le k) x :=
  (copySolve_contDiffOn_from_modal (d n) (t n) harmonic (g n) k (hL n)
    (h.open_neighborhood n k) (h.open_interval n) (h.contains_interval n) (h.bridge n k)
    (h.coefficient_smooth n k) (h.forcing_smooth n k) (h.columns_smooth n k)
    (h.current_slot n k)).contDiffAt ((h.open_neighborhood n k).mem_nhds (h.contains n k x hx hk))

/-- A modal control gives local jets of the copy solves on the cells. -/
private theorem localJets (hL : ∀ n, 0 < L n) (W : ℕ → P × Plane → ℝ)
    (hW : ∀ n k x, x ∈ s.domain → x ∈ cells n k → envelope n ((g n).coordinates k x.2).2 ≤ W n x) :
    LocalJets s (fun n x ↦ Real.sqrt (s.zeta x) * W n x) α cells
      (fun n k ↦ (t n).linearData.copySolve (g n) (hL n).le k) := by
  refine ⟨fun _ _ _ hx hk ↦ h.smooth_at hL hx hk, ?_⟩
  intro N
  obtain ⟨C, hC, m, hm⟩ := h.input_jets N
  let K := C + h.constant + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith [h.constant_ge_one]
  have hCK : C ≤ K := by dsimp [K]; linarith [h.constant_ge_one]
  have hK₀K : h.constant ≤ K := by dsimp [K]; linarith
  let B := (2 : ℝ) ^ (N + 1) * rescaleConstant N K ^ 3
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (hK.trans (le_rescaleConstant N K)))
  have hconst : 0 ≤ ambientJetConstant N := by unfold ambientJetConstant; positivity
  have hK₀ : 0 ≤ h.constant := zero_le_one.trans h.constant_ge_one
  refine ⟨ambientJetConstant N * B ^ (N + 1) * K * h.constant ^ N,
    by positivity, (m + 2) * (N + 1) + m + h.coordinatePower * N, ?_⟩
  intro n k p hp hcell j hj
  have hG := s.one_le_growth n p
  have hG0 := s.growth_nonneg n p
  have hw : 0 ≤ s.epsilon n ^ α * Real.sqrt (s.zeta p) :=
    mul_nonneg (Real.rpow_pos_of_pos (s.epsilon_pos n) α).le (Real.sqrt_nonneg _)
  have hAj : ∀ i ≤ N, ∀ v ∈ Icc 0 (L n),
      ‖iteratedFDeriv ℝ i ((PrimaryCopyBridge.copyFrame (d n) (g n) k).coefficient harmonic)
        (p,v)‖ ≤ K * s.growth n p ^ m := by
    intro i hi v hv
    exact (hm n k p hp hcell i hi v hv).1.trans (mul_le_mul_of_nonneg_right hCK (pow_nonneg hG0 _))
  have hfj : ∀ i ≤ N, ∀ v ∈ Icc 0 (L n),
      ‖iteratedFDeriv ℝ i ((PrimaryCopyBridge.copyFrame (d n) (g n) k).forcing
        (PrimaryCopyBridge.copySource (t n).source (g n) k)) (p,v)‖ ≤
        (s.epsilon n ^ α * Real.sqrt (s.zeta p)) * K * s.growth n p ^ m * envelope n v := by
    intro i hi v hv
    exact (hm n k p hp hcell i hi v hv).2.1.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCK hw) (pow_nonneg hG0 _)) (h.envelope_pos n v).le)
  have hcj : ∀ i : Fin 2, ∀ q ≤ N, ∀ v ∈ Icc 0 (L n),
      ‖iteratedFDeriv ℝ q (synthesisColumn (PrimaryCopyBridge.copyFrame (d n) (g n) k) i)
        (p,v)‖ ≤ K * s.growth n p ^ m := by
    intro i q hq v hv
    exact (hm n k p hp hcell q hq v hv).2.2 i |>.trans
      (mul_le_mul_of_nonneg_right hCK (pow_nonneg hG0 _))
  have hh := copySolve_jet_bound_from_modal (d n) (t n) harmonic (g n) k (hL n) hG hK
    (h.errorRate_nonneg n) hw
    ((h.length_bound n).trans (mul_le_mul hK₀K (s.slow_le_growth n p)
      (zero_le_one.trans (s.one_le_slow n)) (zero_le_one.trans hK)))
    ((h.exponential_bound n).trans hK₀K) (h.neighborhood n k) (h.interval n)
    (h.open_neighborhood n k) (h.open_interval n) (h.contains_interval n) (h.bridge n k)
    (h.coefficient_smooth n k) (h.forcing_smooth n k) (h.columns_smooth n k)
    (envelope n) (h.rate n) (h.envelope_pos n) (h.envelope_deriv n) (h.contains n k p hp hcell)
    (h.current_slot n k p (h.contains n k p hp hcell)) (h.energy n k p hp hcell)
    m N hAj hfj hcj j hj
  have hcg : CommonCoverClass.argumentCost (g n) ≤ h.constant * s.growth n p ^ h.coordinatePower :=
    (h.coordinate_bound n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (s.one_le_slow n)) (s.slow_le_growth n p) _)
      (zero_le_one.trans h.constant_ge_one))
  have hcp : CommonCoverClass.argumentCost (g n) ^ j ≤
      h.constant ^ N * s.growth n p ^ (h.coordinatePower * N) := by
    calc
      _ ≤ (h.constant * s.growth n p ^ h.coordinatePower) ^ j := pow_le_pow_left₀
        (zero_le_one.trans (CommonCoverClass.one_le_argumentCost (g n))) hcg j
      _ ≤ (h.constant * s.growth n p ^ h.coordinatePower) ^ N := pow_le_pow_right₀
        (one_le_mul_of_one_le_of_one_le h.constant_ge_one (one_le_pow₀ hG)) hj
      _ = _ := by rw [mul_pow, pow_mul]
  apply hh.trans
  have hen := (h.envelope_pos n ((g n).coordinates k p.2).2).le
  calc
    _ ≤ ambientJetConstant N *
        ((s.epsilon n ^ α * Real.sqrt (s.zeta p)) * B ^ (N + 1) *
          s.growth n p ^ ((m + 2) * (N + 1)) * envelope n ((g n).coordinates k p.2).2) *
        (K * s.growth n p ^ m) * (h.constant ^ N * s.growth n p ^ (h.coordinatePower * N)) := by
      apply mul_le_mul_of_nonneg_left hcp
      exact mul_nonneg (mul_nonneg hconst (by positivity)) (by positivity)
    _ ≤ ambientJetConstant N *
        ((s.epsilon n ^ α * Real.sqrt (s.zeta p)) * B ^ (N + 1) *
          s.growth n p ^ ((m + 2) * (N + 1)) * W n p) *
        (K * s.growth n p ^ m) * (h.constant ^ N * s.growth n p ^ (h.coordinatePower * N)) := by
      gcongr
      exact hW n k p hp hcell
    _ = _ := by unfold majorant; simp only [pow_add]; ring

end ModalControl

section Pressure

open SignedCopyBounds

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {s : StripData D} {cells : ℕ → I → Set D} {w : ℕ → D → ℝ} {α : ℝ}
  {normal normalDot velocity forcing : ℕ → I → D → ℝ^3}
  {action : ℕ → I → D → ℝ^3 →L[ℝ] ℝ^3}

/-- The forcing contributes its normal projection to pressure. -/
private theorem forced_pressureCoefficient
    (hN : LocalJets s (fun _ _ ↦ 1) 0 cells normal)
    (hNd : LocalJets s (fun _ _ ↦ 1) 0 cells normalDot)
    (hA : LocalJets s (fun _ _ ↦ 1) 0 cells action)
    (hu : LocalJets s w α cells velocity) (hf : LocalJets s w α cells forcing)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    {b M : ℝ} (hb : 0 < b)
    (hl : ∀ n k x, x ∈ s.domain → x ∈ cells n k → b ≤ ‖normal n k x‖)
    (hh : ∀ n k x, x ∈ s.domain → x ∈ cells n k → ‖normal n k x‖ ≤ M) :
    LocalJets s w α cells (fun n k x ↦ TangentProjection.pressureCoefficient
      (normal n k x) (normalDot n k x) (velocity n k x)
      (action n k x (velocity n k x)) (forcing n k x)) := by
  have hAu : LocalJets s w α cells (fun n k x ↦ action n k x (velocity n k x)) := by
    have he := hA.bilinear hu (ContinuousLinearMap.apply ℝ ℝ^3).flip
    simp only [one_mul, zero_add] at he
    exact he
  have hnum := (local_sub (local_inner hN hAu) (local_inner hNd hu) hw).add (local_inner hN hf) hw
  have hp := local_coeff_mul (local_normalInverse hN hb hl hh) hnum
  simpa only [TangentProjection.pressureCoefficient, real_inner_self_eq_norm_sq,
    div_eq_mul_inv, mul_comm] using hp

/-- Local jets of the normal, its motion, the action, the velocity and the
forcing give local jets of the projected pressure. -/
private theorem forced_projectedPressure
    (hN : LocalJets s (fun _ _ ↦ 1) 0 cells normal)
    (hNd : LocalJets s (fun _ _ ↦ 1) 0 cells normalDot)
    (hA : LocalJets s (fun _ _ ↦ 1) 0 cells action)
    (hu : LocalJets s w α cells velocity) (hf : LocalJets s w α cells forcing)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    {b M : ℝ} (hb : 0 < b)
    (hl : ∀ n k x, x ∈ s.domain → x ∈ cells n k → b ≤ ‖normal n k x‖)
    (hh : ∀ n k x, x ∈ s.domain → x ∈ cells n k → ‖normal n k x‖ ≤ M)
    {frequency : ℕ → ℝ} (hfrequency : BandBound s (1 / 2) (fun n ↦ 1 / frequency n)) :
    LocalJets s w (α+1/2) cells (fun n k ↦ projectedPressure (frequency n)
      (normal n k) (normalDot n k) (velocity n k) (fun x ↦ action n k x (velocity n k x))
      (forcing n k)) := by
  have hp := (forced_pressureCoefficient hN hNd hA hu hf hw hb hl hh).map
    (Complex.I • Complex.ofRealCLM)
  have hp' := local_band_smul hp hfrequency
  apply local_of_eq hp'
  intro n k x
  simp only [projectedPressure, _root_.smul_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, Complex.real_smul,
    div_eq_mul_inv, mul_comm, mul_one, Complex.ofReal_inv]

end Pressure

section Complex

open HarmonicCalculus LinearWaveBounds

variable {s : StripData (P × Plane)} {α : ℝ}
  (base : WaveCoefficients (P × Plane))
  (t : ℕ → TangentData P ℝ^3) (source : ℕ → P × Plane → ComplexVector)
  (g : ℕ → Geometry) (L : ℕ → ℝ) (hL : ∀ n, 0 < L n)
  (envelope : ℕ → ℝ → ℝ) (W : ℕ → P × Plane → ℝ)
  (d : ℕ → PrimaryODE.FrameData (P × ℝ)) (harmonic : ℤ)
  (cells : ℕ → Frequency → Set (P × Plane))

/-- Native bounds for the complex particular velocity and its
forced pressure, with constants preceding every copy selector. -/
private theorem coefficients_jets
    (hr : ModalControl s α d (fun n ↦ realData (t n) (source n)) harmonic g L envelope cells)
    (hi : ModalControl s α d (fun n ↦ imagData (t n) (source n)) harmonic g L envelope cells)
    (hW : ∀ n x, x ∈ s.domain → 0 ≤ W n x)
    (hcompare : ∀ n k x, x ∈ s.domain → x ∈ cells n k →
      envelope n ((g n).coordinates k x.2).2 ≤ W n x)
    (hN : LocalJets s (fun _ _ ↦ 1) 0 cells
      (fun n k x ↦ (t n).normal (nativePoint (g n) k x)))
    (hNd : LocalJets s (fun _ _ ↦ 1) 0 cells
      (fun n k x ↦ (t n).normalDot (nativePoint (g n) k x)))
    (hA : LocalJets s (fun _ _ ↦ 1) 0 cells
      (fun n k x ↦ (t n).action (nativePoint (g n) k x)))
    (hf : LocalJets s (fun n x ↦ Real.sqrt (s.zeta x) * W n x) α cells (fun n _ ↦ source n))
    {b M : ℝ} (hb : 0 < b)
    (hl : ∀ n k x, x ∈ s.domain → x ∈ cells n k → b ≤ ‖(t n).normal (nativePoint (g n) k x)‖)
    (hh : ∀ n k x, x ∈ s.domain → x ∈ cells n k → ‖(t n).normal (nativePoint (g n) k x)‖ ≤ M)
    (hfrequency : BandBound s (1 / 2) (fun n ↦ 1 / base.frequency n)) :
    LocalJets s (fun n x ↦ Real.sqrt (s.zeta x) * W n x) α cells
      (fun n k ↦ (complexCopyCoefficients base t source g (fun _ ↦ k) L hL).amplitude n) ∧
    LocalJets s (fun n x ↦ Real.sqrt (s.zeta x) * W n x) (α+1/2) cells
      (fun n k ↦ (complexCopyCoefficients base t source g (fun _ ↦ k) L hL).pressure n) := by
  have hweight n x hx := mul_nonneg (Real.sqrt_nonneg (s.zeta x)) (hW n x hx)
  have hur := hr.localJets hL W hcompare
  have hui := hi.localJets hL W hcompare
  have hva := (hur.map CurlClassBounds.complexify).add
    ((hui.map CurlClassBounds.complexify).map (complexScale Complex.I)) hweight
  refine ⟨hva, ?_⟩
  have hpr := forced_projectedPressure hN hNd hA hur (hf.map realPart) hweight hb hl hh hfrequency
  have hpi := forced_projectedPressure hN hNd hA hui (hf.map imagPart) hweight hb hl hh hfrequency
  exact hpr.add (hpi.map ((ContinuousLinearMap.mul ℝ ℂ) Complex.I)) hweight

end Complex

section UniformLabels

variable {Label : Type}

/-- All primitive constants are chosen before the external spatial label
as well as the band and native lattice copy. -/
structure UniformModalControl (s : StripData (P × Plane)) (α : ℝ)
    (d : Label → ℕ → PrimaryODE.FrameData (P × ℝ))
    (t : Label → ℕ → TangentData P ℝ^3)
    (harmonic : ℤ) (g : Label → ℕ → Geometry) (L : Label → ℕ → ℝ)
    (envelope : Label → ℕ → ℝ → ℝ) (cells : Label → ℕ → Frequency → Set (P × Plane)) where
  /-- An open neighborhood of each native support cell, on which the copy is solved. -/
  neighborhood : Label → ℕ → Frequency → Set (P × Plane)
  /-- The chosen neighborhood of every labeled native cell is open. -/
  open_neighborhood : ∀ l n k, IsOpen (neighborhood l n k)
  /-- Every labeled support cell lies in its chosen neighborhood within the strip domain. -/
  contains : ∀ l n k x, x ∈ s.domain → x ∈ cells l n k → x ∈ neighborhood l n k
  /-- An open time interval containing the slot `[0, L]`. -/
  interval : Label → ℕ → Set ℝ
  /-- The extended time interval of every label and band is open. -/
  open_interval : ∀ l n, IsOpen (interval l n)
  /-- Each labeled extended interval contains its closed solving slot. -/
  contains_interval : ∀ l n, Icc 0 (L l n) ⊆ interval l n
  /-- Every labeled modal and ambient system satisfies the copy-bridge assumptions. -/
  bridge : ∀ l n k, PrimaryCopyBridge.Inputs (d l n) (t l n) harmonic (g l n) k
    (neighborhood l n k) 0 (L l n)
  /-- Every labeled modal coefficient is smooth on its extended cell-time cylinder. -/
  coefficient_smooth : ∀ l n k, ContDiffOn ℝ ∞
    ((PrimaryCopyBridge.copyFrame (d l n) (g l n) k).coefficient harmonic)
      (neighborhood l n k ×ˢ interval l n)
  /-- Every labeled modal forcing is smooth on its extended cell-time cylinder. -/
  forcing_smooth : ∀ l n k, ContDiffOn ℝ ∞
    ((PrimaryCopyBridge.copyFrame (d l n) (g l n) k).forcing
      (PrimaryCopyBridge.copySource (t l n).source (g l n) k)) (neighborhood l n k ×ˢ interval l n)
  /-- Both synthesis columns of each label are smooth on its extended cell-time cylinder. -/
  columns_smooth : ∀ l n k (i : Fin 2), ContDiffOn ℝ ∞
    (synthesisColumn (PrimaryCopyBridge.copyFrame (d l n) (g l n) k) i)
      (neighborhood l n k ×ˢ interval l n)
  /-- Every labeled neighborhood point has its current time strictly inside the slot. -/
  current_slot : ∀ l n k x, x ∈ neighborhood l n k → ((g l n).coordinates k x.2).2 ∈ Ioo 0 (L l n)
  /-- The logarithmic derivative of the envelope, which controls the energy growth. -/
  rate : Label → ℕ → ℝ → ℝ
  /-- Every labeled energy envelope is positive at every time. -/
  envelope_pos : ∀ l n v, 0 < envelope l n v
  /-- Each energy envelope has its prescribed logarithmic derivative at every time. -/
  envelope_deriv : ∀ l n v, HasDerivAt (envelope l n) (rate l n v * envelope l n v) v
  /-- The additional exponential growth rate of the energy estimate. -/
  errorRate : Label → ℕ → ℝ
  /-- Every labeled additional exponential energy-growth rate is nonnegative. -/
  errorRate_nonneg : ∀ l n, 0 ≤ errorRate l n
  /-- The common constant of the length, exponential and coordinate bounds. -/
  constant : ℝ
  /-- The common bound for all labels is at least one. -/
  constant_ge_one : 1 ≤ constant
  /-- The power of the slow scale that bounds the argument cost of the geometry. -/
  coordinatePower : ℕ
  /-- All slot lengths are bounded by one common multiple of the slow scale. -/
  length_bound : ∀ l n, L l n ≤ constant * s.slow n
  /-- The exponential energy errors over the slots have one common bound. -/
  exponential_bound : ∀ l n, Real.exp (errorRate l n * L l n) ≤ constant
  /-- All chart argument costs have one common polynomial slow-scale bound. -/
  coordinate_bound : ∀ l n, CommonCoverClass.argumentCost (g l n) ≤
      constant * s.slow n ^ coordinatePower
  /-- Every modal quadratic form is bounded by its envelope rate plus its error rate. -/
  energy : ∀ l n k x, x ∈ s.domain → x ∈ cells l n k → ∀ v ∈ Icc 0 (L l n), ∀ z : PrimaryODE.State,
    ⟪z, (PrimaryCopyBridge.copyFrame (d l n) (g l n) k).coefficient harmonic (x,v) z⟫_ℝ ≤
      (rate l n v + errorRate l n) * ‖z‖^2
  /-- Finite input jets have common weighted bounds uniform in the label and band. -/
  input_jets : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ,
    ∀ l n k x, x ∈ s.domain → x ∈ cells l n k → ∀ j ≤ N, ∀ v ∈ Icc 0 (L l n),
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame (d l n) (g l n) k).coefficient harmonic)
          (x,v)‖ ≤
        C * s.growth n x ^ m ∧
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame (d l n) (g l n) k).forcing
        (PrimaryCopyBridge.copySource (t l n).source (g l n) k)) (x,v)‖ ≤
        (s.epsilon n ^ α * Real.sqrt (s.zeta x)) * C * s.growth n x ^ m * envelope l n v ∧
      ∀ i : Fin 2, ‖iteratedFDeriv ℝ j
        (synthesisColumn (PrimaryCopyBridge.copyFrame (d l n) (g l n) k) i) (x,v)‖ ≤
            C * s.growth n x ^ m

namespace UniformModalControl

variable {s : StripData (P × Plane)} {α : ℝ}
  {d : Label → ℕ → PrimaryODE.FrameData (P × ℝ)}
  {t : Label → ℕ → TangentData P ℝ^3}
  {harmonic : ℤ} {g : Label → ℕ → Geometry} {L : Label → ℕ → ℝ}
  {envelope : Label → ℕ → ℝ → ℝ} {cells : Label → ℕ → Frequency → Set (P × Plane)}

/-- Pull a uniform modal control back along a band and label enumeration. -/
noncomputable def pull (h : UniformModalControl s α d t harmonic g L envelope cells)
    (e : ℕ → ℕ × Label) :
    ModalControl (UniformPrimaryWeights.reindexedStrip s e) α
      (fun n ↦ d (e n).2 (e n).1) (fun n ↦ t (e n).2 (e n).1) harmonic
      (fun n ↦ g (e n).2 (e n).1) (fun n ↦ L (e n).2 (e n).1)
      (fun n ↦ envelope (e n).2 (e n).1) (fun n ↦ cells (e n).2 (e n).1) where
  neighborhood n := h.neighborhood (e n).2 (e n).1
  open_neighborhood n := h.open_neighborhood (e n).2 (e n).1
  contains n := h.contains (e n).2 (e n).1
  interval n := h.interval (e n).2 (e n).1
  open_interval n := h.open_interval (e n).2 (e n).1
  contains_interval n := h.contains_interval (e n).2 (e n).1
  bridge n := h.bridge (e n).2 (e n).1
  coefficient_smooth n := h.coefficient_smooth (e n).2 (e n).1
  forcing_smooth n := h.forcing_smooth (e n).2 (e n).1
  columns_smooth n := h.columns_smooth (e n).2 (e n).1
  current_slot n := h.current_slot (e n).2 (e n).1
  rate n := h.rate (e n).2 (e n).1
  envelope_pos n := h.envelope_pos (e n).2 (e n).1
  envelope_deriv n := h.envelope_deriv (e n).2 (e n).1
  errorRate n := h.errorRate (e n).2 (e n).1
  errorRate_nonneg n := h.errorRate_nonneg (e n).2 (e n).1
  constant := h.constant
  constant_ge_one := h.constant_ge_one
  coordinatePower := h.coordinatePower
  length_bound n := h.length_bound (e n).2 (e n).1
  exponential_bound n := h.exponential_bound (e n).2 (e n).1
  coordinate_bound n := h.coordinate_bound (e n).2 (e n).1
  energy n := h.energy (e n).2 (e n).1
  input_jets N := by
    obtain ⟨C, hC, m, hb⟩ := h.input_jets N
    exact ⟨C, hC, m, fun n ↦ hb (e n).2 (e n).1⟩

end UniformModalControl

/-- Wave coefficients reindexed along a band and label enumeration. -/
noncomputable def reindexedBase {D : Type*} (base : Label → LinearWaveBounds.WaveCoefficients D)
    (e : ℕ → ℕ × Label) : LinearWaveBounds.WaveCoefficients D where
  radius n := (base (e n).2).radius (e n).1
  radialBase n := (base (e n).2).radialBase (e n).1
  frequencyBase n := (base (e n).2).frequencyBase (e n).1
  axialBase n := (base (e n).2).axialBase (e n).1
  phase n := (base (e n).2).phase (e n).1
  amplitude n := (base (e n).2).amplitude (e n).1
  pressure n := (base (e n).2).pressure (e n).1
  frequency n := (base (e n).2).frequency (e n).1

open HarmonicCalculus LinearWaveBounds SignedCopyBounds

variable [Countable Label]
  {s : StripData (P × Plane)} {α : ℝ}
  (base : Label → WaveCoefficients (P × Plane))
  (t : Label → ℕ → TangentData P ℝ^3)
  (source : Label → ℕ → P × Plane → ComplexVector)
  (g : Label → ℕ → Geometry) (L : Label → ℕ → ℝ) (hL : ∀ l n, 0 < L l n)
  (envelope : Label → ℕ → ℝ → ℝ) (W : Label → ℕ → P × Plane → ℝ)
  (d : Label → ℕ → PrimaryODE.FrameData (P × ℝ)) (harmonic : ℤ)
  (cells : Label → ℕ → Frequency → Set (P × Plane))

/-- Uniformity includes external countable spatial labels without
changing their envelopes or selecting separate output constants. -/
theorem uniform_coefficients_jets
    (hr : UniformModalControl s α d
      (fun l n ↦ realData (t l n) (source l n)) harmonic g L envelope cells)
    (hi : UniformModalControl s α d
      (fun l n ↦ imagData (t l n) (source l n)) harmonic g L envelope cells)
    (hW : ∀ l n x, x ∈ s.domain → 0 ≤ W l n x)
    (hcompare : ∀ l n k x, x ∈ s.domain → x ∈ cells l n k →
      envelope l n ((g l n).coordinates k x.2).2 ≤ W l n x)
    (hN : UniformLocalJets s (fun _ _ _ ↦ 1) 0 cells
      (fun l n k x ↦ (t l n).normal (nativePoint (g l n) k x)))
    (hNd : UniformLocalJets s (fun _ _ _ ↦ 1) 0 cells
      (fun l n k x ↦ (t l n).normalDot (nativePoint (g l n) k x)))
    (hA : UniformLocalJets s (fun _ _ _ ↦ 1) 0 cells
      (fun l n k x ↦ (t l n).action (nativePoint (g l n) k x)))
    (hf : UniformLocalJets s (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x) α cells
      (fun l n _ ↦ source l n))
    {b M : ℝ} (hb : 0 < b)
    (hl : ∀ l n k x, x ∈ s.domain → x ∈ cells l n k → b ≤
      ‖(t l n).normal (nativePoint (g l n) k x)‖)
    (hh : ∀ l n k x, x ∈ s.domain → x ∈ cells l n k → ‖(t l n).normal (nativePoint (g l n) k x)‖ ≤
      M)
    (hfrequency : UniformPrimaryWeights.UniformBandBound s (1 / 2)
      (fun l n ↦ 1 / (base l).frequency n)) :
    UniformLocalJets s (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x) α cells
      (fun l n k ↦ (complexCopyCoefficients (base l) (t l) (source l) (g l) (fun _ ↦ k) (L l)
        (hL l)).amplitude n) ∧
    UniformLocalJets s (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x) (α+1/2) cells
      (fun l n k ↦ (complexCopyCoefficients (base l) (t l) (source l) (g l) (fun _ ↦ k) (L l)
        (hL l)).pressure n) := by
  rcases isEmpty_or_nonempty Label
  · exact ⟨.of_isEmpty, .of_isEmpty⟩
  let e := UniformPrimaryWeights.enumeration Label
  have he : Surjective e := UniformPrimaryWeights.enumeration_surjective Label
  have hboth := coefficients_jets (reindexedBase base e)
    (fun n ↦ t (e n).2 (e n).1) (fun n ↦ source (e n).2 (e n).1)
    (fun n ↦ g (e n).2 (e n).1) (fun n ↦ L (e n).2 (e n).1) (fun n ↦ hL (e n).2 (e n).1)
    (fun n ↦ envelope (e n).2 (e n).1) (fun n ↦ W (e n).2 (e n).1)
    (fun n ↦ d (e n).2 (e n).1) harmonic (fun n ↦ cells (e n).2 (e n).1)
    (hr.pull e) (hi.pull e) (fun n ↦ hW (e n).2 (e n).1)
    (fun n ↦ hcompare (e n).2 (e n).1) (local_pull hN e) (local_pull hNd e) (local_pull hA e)
    (local_pull hf e) hb (fun n ↦ hl (e n).2 (e n).1) (fun n ↦ hh (e n).2 (e n).1)
    (UniformPrimaryWeights.pull_bandBound hfrequency e)
  exact ⟨uniform_local_of_pull he hboth.1, uniform_local_of_pull he hboth.2⟩

end UniformLabels

end NavierStokes.ParticularCopyBounds

end
