/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Periodic.PeriodizedWaveBounds
import NavierStokes.Waves.Primary.UniformWeights

/-!
# Uniform native-cell bounds for signed coefficients

The constants in every `LocalJets` conclusion precede both band and copy. The input functions
need smoothness and jets only on their own native cells. The matrix inverse, signed square-root
quotient and projected pressure are computed from the primitive input functions. The signed
quotient is the amplitude increment `δa = dΣ / (2 a)` of (7.31) in the paper, and the
projected pressure is the homogeneous pressure (7.13). The coefficient bounds are made uniform in
an external label by reindexing bands and labels along a surjection.

## Main definitions

* `NativeCovariance`: the primitive matrix and target jets with their zeroth-order margins.
* `UniformNativeCovariance`: the same data with constants uniform in an external label.

## Main results

* `local_coeff_mul`, `local_band_smul`, `local_inner`: local jet bounds under products with an
  unweighted family, band scalings and inner products.
* `signedScalar_jets`: local jets of the masked signed scalar amplitude.
* `uniform_smul`: uniform local jets under multiplication by a uniformly bounded scalar family.
* `uniform_coefficients_jets`: the amplitude and pressure bounds uniform in all labels.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 7.6: the local jets of the increments (7.31), as in (7.33), and of
  the pressure (7.13).
-/

noncomputable section

namespace NavierStokes.SignedCopyBounds

open Set Function Filter WeightedClasses PeriodizedWaveBounds
open scoped ContDiff Topology BigOperators

variable {D E F G I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The quantitative chain rule needs only the finite jet at the
point. No common smooth extension of the native copies is required. -/
private theorem comp_jet_bound_at {f : D → ℝ} {g : ℝ → ℝ} {x : D}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (n : ℕ) {C B : ℝ}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hB : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ B ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * B ^ n := by
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) (by simp)
  obtain ⟨V, hV, hgV⟩ := hg.contDiffOn (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) (by simp)
  obtain ⟨T, hTV, hT, hfxT⟩ := mem_nhds_iff.mp hV
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp
    (inter_mem hU (hf.continuousAt.eventually (hT.mem_nhds hfxT)))
  have hmap : MapsTo f O T := fun y hy ↦ (hOsub hy).2
  have hh := norm_iteratedFDerivWithin_comp_le (hgV.mono hTV)
    (hfU.mono (fun y hy ↦ (hOsub hy).1)) (le_refl (n : WithTop ℕ∞))
    hT.uniqueDiffOn hO.uniqueDiffOn hmap hxO
    (by intro i hi; rw [iteratedFDerivWithin_of_isOpen i hT (hmap hxO)]; exact hC i hi)
    (by intro i hi hin; rw [iteratedFDerivWithin_of_isOpen i hO hxO]; exact hB i hi hin)
  simpa only [iteratedFDerivWithin_of_isOpen n hO hxO] using hh

section LocalOperations

variable {s : StripData D} {K : ℕ → I → Set D} {w v : ℕ → D → ℝ} {α β : ℝ}

/-- Local jet bounds transfer to any family that agrees near every point of
every native cell. -/
private theorem local_congr {f g : ℕ → I → D → E} (hf : LocalJets s w α K f)
    (he : ∀ n i x, x ∈ s.domain → x ∈ K n i → f n i =ᶠ[𝓝 x] g n i) :
    LocalJets s w α K g := by
  refine ⟨fun n i x hx hi ↦ (hf.smooth n i x hx hi).congr_of_eventuallyEq
    (he n i x hx hi).symm, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro n i x hx hi j hj
  rw [← ((he n i x hx hi).iteratedFDeriv ℝ j).self_of_nhds]
  exact hb n i x hx hi j hj

/-- Local jet bounds transfer along pointwise equality. -/
theorem local_of_eq {f g : ℕ → I → D → E} (hf : LocalJets s w α K f)
    (he : ∀ n i x, f n i x = g n i x) : LocalJets s w α K g :=
  local_congr hf (fun n i _ _ _ ↦ Eventually.of_forall (he n i))

/-- Local jet bounds with a common nonnegative weight are preserved by
subtraction. -/
theorem local_sub {f g : ℕ → I → D → E} (hf : LocalJets s w α K f)
    (hg : LocalJets s w α K g) (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) :
    LocalJets s w α K (fun n i x ↦ f n i x - g n i x) := by
  simpa only [sub_eq_add_neg, _root_.neg_apply, ContinuousLinearMap.id_apply] using
    hf.add (hg.map (-(ContinuousLinearMap.id ℝ E))) hw

/-- Local jet bounds multiply: the weights multiply and the band exponents add. -/
private theorem local_mul {f g : ℕ → I → D → ℝ}
    (hf : LocalJets s w α K f) (hg : LocalJets s v β K g) :
    LocalJets s (fun n x ↦ w n x * v n x) (α + β) K (fun n i x ↦ f n i x * g n i x) := by
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
    hf.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ)

/-- Multiplying by a family with unweighted local jets preserves the weight and
exponent. -/
theorem local_coeff_mul {f g : ℕ → I → D → ℝ}
    (hf : LocalJets s (fun _ _ ↦ 1) 0 K f) (hg : LocalJets s w α K g) :
    LocalJets s w α K (fun n i x ↦ f n i x * g n i x) := by
  simpa only [one_mul, zero_add] using local_mul hf hg

/-- A band coefficient may itself depend on the copy. Its bound is still
chosen before that index, so this also permits a joint label/copy index. -/
private theorem local_indexed_band_smul {r : I → ℕ → ℝ} {f : ℕ → I → D → E}
    (hf : LocalJets s w α K f) (hr : UniformPrimaryWeights.UniformBandBound s β r) :
    LocalJets s w (α + β) K (fun n i x ↦ r i n • f n i x) := by
  obtain ⟨C, hC, p, hb⟩ := hr
  have hc : LocalJets s (fun _ _ ↦ 1) β K (fun n i (_ : D) ↦ r i n) := by
    refine ⟨fun _ _ _ _ _ ↦ contDiffAt_const, fun _ ↦ ⟨C, hC, p, ?_⟩⟩
    intro n i x _ _ j hj
    by_cases hj0 : j = 0
    · subst j
      rw [norm_iteratedFDeriv_zero]
      simp only [majorant, mul_one]
      exact (hb i n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (s.one_le_slow n)) (s.slow_le_growth n x) p)
        (mul_nonneg hC (Real.rpow_pos_of_pos (s.epsilon_pos n) β).le))
    · rw [iteratedFDeriv_const_of_ne hj0]
      simpa only [Pi.zero_apply, norm_zero] using majorant_nonneg s
          (fun _ _ ↦ 1) β hC p n x zero_le_one
  have hh := hc.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ)
  simp only [one_mul, add_comm] at hh
  exact hh

/-- Scaling by a band sequence bounded by `ε^β` times a slow polynomial adds
`β` to the band exponent. -/
theorem local_band_smul {r : ℕ → ℝ} {f : ℕ → I → D → E}
    (hf : LocalJets s w α K f) (hr : BandBound s β r) :
    LocalJets s w (α + β) K (fun n i x ↦ r n • f n i x) :=
  let ⟨C, hC, p, hb⟩ := hr
  local_indexed_band_smul (r := fun (_ : I) ↦ r) hf ⟨C, hC, p, fun _ ↦ hb⟩

/-- Compactness controls only the fixed outer scalar function. The native
input jets have one bound before every band and copy index. -/
private theorem local_compact_comp {f : ℕ → I → D → ℝ}
    (hf : LocalJets s (fun _ _ ↦ 1) 0 K f)
    {g : ℝ → ℝ} {U C : Set ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hC : IsCompact C) (hCU : C ⊆ U)
    (hmap : ∀ n i x, x ∈ s.domain → x ∈ K n i → f n i x ∈ C) :
    LocalJets s (fun _ _ ↦ 1) 0 K (fun n i x ↦ g (f n i x)) := by
  refine ⟨fun n i x hx hi ↦ (hg.contDiffAt (hU.mem_nhds (hCU (hmap n i x hx hi)))).comp x
    (hf.smooth n i x hx hi), ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := hf.bounds m
  obtain ⟨B, hB, hb⟩ := JetBounds.compact_jet_bound hU hg hC hCU m
  refine ⟨m.factorial * B * (A + 1) ^ m, by positivity, p * m, ?_⟩
  intro n i x hx hi j hj
  have hG := s.one_le_growth n x
  have hJ : 1 ≤ (A + 1) * s.growth n x ^ p :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hG)
  have hfJ (k : ℕ) (hk : k ≤ m) :
      ‖iteratedFDeriv ℝ k (f n i) x‖ ≤ (A + 1) * s.growth n x ^ p := by
    have h := ha n i x hx hi k hk
    simp only [majorant, Real.rpow_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (s.growth_nonneg n x) p))
  have hh := comp_jet_bound_at (hf.smooth n i x hx hi)
    (hg.contDiffAt (hU.mem_nhds (hCU (hmap n i x hx hi)))) j
    (fun k hk ↦ hb k (hk.trans hj) (f n i x) (hmap n i x hx hi))
    (fun k hk hkj ↦ (hfJ k (hkj.trans hj)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hJ hk))
  calc
    _ ≤ j.factorial * B * ((A + 1) * s.growth n x ^ p) ^ j := hh
    _ ≤ m.factorial * B * ((A + 1) * s.growth n x ^ p) ^ m := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj)
          (zero_le_one.trans hB)
      · exact pow_le_pow_right₀ hJ hj
      · positivity
      · positivity
    _ = _ := by simp only [majorant, Real.rpow_zero, mul_one, mul_pow, ← pow_mul]; ring

/-- The reciprocal of a family bounded between `b > 0` and `M` in absolute value
has unweighted local jets. -/
private theorem local_inv {f : ℕ → I → D → ℝ}
    (hf : LocalJets s (fun _ _ ↦ 1) 0 K f) {b M : ℝ} (hb : 0 < b)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → b ≤ |f n i x|)
    (hu : ∀ n i x, x ∈ s.domain → x ∈ K n i → |f n i x| ≤ M) :
    LocalJets s (fun _ _ ↦ 1) 0 K (fun n i x ↦ (f n i x)⁻¹) := by
  let C : Set ℝ := Metric.closedBall 0 M ∩ {x | b ≤ |x|}
  apply local_compact_comp hf isClosed_singleton.isOpen_compl
    (contDiffOn_id.inv (fun _ h ↦ h))
    ((isCompact_closedBall 0 M).inter_right (isClosed_le continuous_const continuous_abs))
    (C := C)
  · intro x hx he
    have hh : b ≤ |x| := hx.2
    rw [Set.mem_singleton_iff.mp he, abs_zero] at hh
    linarith
  · intro n i x hx hi
    exact ⟨by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hu n i x hx hi,
      hl n i x hx hi⟩

end LocalOperations

/-! ## The square-root quotient at a native point -/

section QuotientAt

open WeightedQuotients

/-- Jet bound at a point for `f ^ p`, when `f`, `f⁻¹`, `f ^ p` and the jets of
`f` up to order `m` are bounded by `B ≥ 1`. -/
private theorem rpow_comp_jets_at {f : D → ℝ} {x : D} (hf : ContDiffAt ℝ ∞ f x)
    (hpos : 0 < f x) (p : ℝ) (m : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hpow : f x ^ p ≤ B) (hinv : (f x)⁻¹ ≤ B)
    (hjet : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ B) {j : ℕ} (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f y ^ p) x‖ ≤ orderBound p m * B ^ (2 * m + 1) := by
  have hh := comp_jet_bound_at hf (Real.contDiffAt_rpow_const_of_ne hpos.ne') j
    (fun i hi ↦ rpow_jet_bound p hB hpos hpow hinv hi)
    (fun i hi hij ↦ (hjet i (hij.trans hj)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hB hi))
  have he : (j.factorial : ℝ) * (coeffBound p j * B ^ (j + 1)) * B ^ j =
      (j.factorial * coeffBound p j) * B ^ (2 * j + 1) := by ring
  rw [he] at hh
  exact hh.trans (mul_le_mul (orderBound_le p hj) (pow_le_pow_right₀ hB (by omega))
    (pow_nonneg (zero_le_one.trans hB) _) (orderBound_nonneg p m))

/-- Dividing by the weight `w > 0` turns a jet bound `w * B` into `B`. -/
private theorem normalized_jet_at {f : D → ℝ} {x : D} (hf : ContDiffAt ℝ ∞ f x)
    {w B : ℝ} (hw : 0 < w) (j : ℕ)
    (hjet : ‖iteratedFDeriv ℝ j f x‖ ≤ w * B) :
    ‖iteratedFDeriv ℝ j (normalizeAt w f) x‖ ≤ B := by
  change ‖iteratedFDeriv ℝ j (fun y ↦ w⁻¹ * f y) x‖ ≤ B
  rw [norm_jet_const_mul hf, abs_of_pos (inv_pos.mpr hw)]
  have hh := mul_le_mul_of_nonneg_left hjet (inv_pos.mpr hw).le
  simpa only [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul] using hh

/-- Jet bound at a point for the signed quotient `r / (2 √g)`, when `g` is at
least `w / B` and both jets are at most `w * B`.  The bound carries `√w`. -/
private theorem signed_jet_at {g r : D → ℝ} {x : D}
    (hg : ContDiffAt ℝ ∞ g x) (hr : ContDiffAt ℝ ∞ r x) (hpos : 0 < g x)
    {w B : ℝ} (hw : 0 < w) (hB : 1 ≤ B) (m : ℕ)
    (hlo : w / B ≤ g x)
    (hgj : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ ≤ w * B)
    (hrj : ∀ i ≤ m, ‖iteratedFDeriv ℝ i r x‖ ≤ w * B) :
    ‖iteratedFDeriv ℝ m (fun y ↦ r y / (2 * Real.sqrt (g y))) x‖ ≤
      Real.sqrt w * SignedCovariance.signedJetCost m * B ^ (2 * m + 2) := by
  have hhi : g x ≤ w * B := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hpos] using hgj 0
        (Nat.zero_le m)
  have hsingleton : ∀ y ∈ ({x} : Set D), 0 < g y := by grind
  obtain ⟨_, hi⟩ := normalized_bounds hw hB hsingleton (Set.mem_singleton x) hlo hhi
  have hG : ContDiffAt ℝ ∞ (normalizeAt w g) x := contDiffAt_const.mul hg
  have hR : ContDiffAt ℝ ∞ (normalizeAt w r) x := contDiffAt_const.mul hr
  have hGp : 0 < normalizeAt w g x := mul_pos (inv_pos.mpr hw) hpos
  have hP : ContDiffAt ℝ ∞ (fun y ↦ normalizeAt w g y ^ (-(1/2 : ℝ))) x :=
    hG.rpow_const_of_ne hGp.ne'
  have hPj : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun y ↦ normalizeAt w g y ^ (-(1/2 : ℝ))) x‖ ≤
      orderBound (-(1/2 : ℝ)) m * B ^ (2 * m + 1) := fun i hi' ↦
    rpow_comp_jets_at hG hGp _ m hB (neg_half_power_bound hB hGp hi) hi
      (fun k hk ↦ normalized_jet_at hg hw k (hgj k hk)) hi'
  have hmul := Core.norm_iteratedFDeriv_mul_le_of_bounds hR hP (Core.natCast_le_infty m) le_rfl
    (fun i hi' ↦ normalized_jet_at hr hw i (hrj i hi')) hPj
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp (hg.continuousAt.eventually (Ioi_mem_nhds hpos))
  have he := signed_rescale_eventually hO (fun y hy ↦ hOsub hy) hxO hw (r := r)
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, norm_jet_const_mul (hR.mul hP),
    abs_of_pos (div_pos (Real.sqrt_pos.mpr hw) (by norm_num))]
  apply (mul_le_mul_of_nonneg_left hmul (div_pos (Real.sqrt_pos.mpr hw) (by norm_num)).le).trans_eq
  unfold SignedCovariance.signedJetCost
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]
  ring

end QuotientAt

section LocalQuotient

variable {s : StripData D} {K : ℕ → I → Set D} {w : ℕ → D → ℝ}
  {g r : ℕ → I → D → ℝ}

/-- All finite input jet bounds and the positive weight margin are collected
before choosing a band, a copy, or a spatial point. -/
private theorem local_input_envelope (hw : ∀ n x, x ∈ s.domain → 0 < w n x)
    (hg : LocalJets s w 0 K g) (hr : LocalJets s w 0 K r)
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → c * w n x ≤ g n i x) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ, ∀ n i x, x ∈ s.domain → x ∈ K n i →
      1 ≤ C * s.growth n x ^ p ∧ w n x / (C * s.growth n x ^ p) ≤ g n i x ∧
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (g n i) x‖ ≤ w n x * (C * s.growth n x ^ p)) ∧
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (r n i) x‖ ≤ w n x * (C * s.growth n x ^ p)) := by
  obtain ⟨Cg, hCg, pg, hgj⟩ := hg.bounds m
  obtain ⟨Cr, hCr, pr, hrj⟩ := hr.bounds m
  let C := Cg + Cr + c⁻¹ + 1
  let p := pg + pr
  have hC : 1 ≤ C := by dsimp [C]; linarith [(inv_pos.mpr hc).le]
  refine ⟨C, hC, p, ?_⟩
  intro n i x hx hi
  have hm (A : ℝ) (hA : 0 ≤ A) (hAC : A ≤ C) (k : ℕ) (hkp : k ≤ p) :
      A * s.growth n x ^ k ≤ C * s.growth n x ^ p :=
    mul_le_mul hAC (pow_le_pow_right₀ (s.one_le_growth n x) hkp)
      (pow_nonneg (s.growth_nonneg n x) k) (zero_le_one.trans hC)
  have hB : 1 ≤ C * s.growth n x ^ p :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (s.one_le_growth n x))
  have hp : 0 < g n i x := (mul_pos hc (hw n x hx)).trans_le (hl n i x hx hi)
  refine ⟨hB, ?_, ?_, ?_⟩
  · have hwg : w n x ≤ c⁻¹ * g n i x := by
      have hh := mul_le_mul_of_nonneg_left (hl n i x hx hi) (inv_pos.mpr hc).le
      simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hh
    have hratio : w n x / g n i x ≤ c⁻¹ := (div_le_iff₀ hp).mpr hwg
    have hC0 : c⁻¹ ≤ C := by dsimp [C]; linarith
    have hb0 := hm (c⁻¹) (inv_pos.mpr hc).le hC0 0 (Nat.zero_le _)
    have hh : w n x / g n i x ≤ C * s.growth n x ^ p := hratio.trans
      (by simpa only [pow_zero, mul_one] using hb0)
    apply (div_le_iff₀ (zero_lt_one.trans_le hB)).mpr
    simpa only [mul_comm] using (div_le_iff₀ hp).mp hh
  · intro j hj
    have hh := hgj n i x hx hi j hj
    simp only [majorant, Real.rpow_zero, mul_one] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right
      (hm Cg hCg (by dsimp [C]; linarith [(inv_pos.mpr hc).le]) pg (by dsimp [p]; omega))
          (hw n x hx).le).trans_eq (by ring))
  · intro j hj
    have hh := hrj n i x hx hi j hj
    simp only [majorant, Real.rpow_zero, mul_one] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right
      (hm Cr hCr (by dsimp [C]; linarith [(inv_pos.mpr hc).le]) pr (by dsimp [p]; omega))
          (hw n x hx).le).trans_eq (by ring))

/-- Local jets of the signed quotient `r / (2 √g)` at band exponent zero, with
weight `√w`, when `g ≥ c * w` on the cells. -/
private theorem local_signed_quotient_zero (hw : ∀ n x, x ∈ s.domain → 0 < w n x)
    (hg : LocalJets s w 0 K g) (hr : LocalJets s w 0 K r)
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → c * w n x ≤ g n i x) :
    LocalJets s (fun n x ↦ Real.sqrt (w n x)) 0 K
      (fun n i x ↦ r n i x / (2 * Real.sqrt (g n i x))) := by
  have hp n i x hx hi : 0 < g n i x := (mul_pos hc (hw n x hx)).trans_le (hl n i x hx hi)
  refine ⟨?_, ?_⟩
  · intro n i x hx hi
    exact (hr.smooth n i x hx hi).div
      (contDiffAt_const.mul ((hg.smooth n i x hx hi).sqrt (hp n i x hx hi).ne'))
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hp n i x hx hi)).ne')
  · intro m
    obtain ⟨C, hC, p, henv⟩ := local_input_envelope hw hg hr hc hl m
    refine ⟨SignedCovariance.prefixJetCost m * C ^ (2 * m + 2),
      mul_nonneg (SignedCovariance.prefixJetCost_pos m).le (pow_nonneg (zero_le_one.trans hC) _),
      p * (2 * m + 2), ?_⟩
    intro n i x hx hi j hj
    obtain ⟨hB, hlo, hgj, hrj⟩ := henv n i x hx hi
    have hb := signed_jet_at (hg.smooth n i x hx hi) (hr.smooth n i x hx hi) (hp n i x hx hi)
      (hw n x hx) hB j hlo (fun k hk ↦ hgj k (hk.trans hj)) (fun k hk ↦ hrj k (hk.trans hj))
    calc
      _ ≤ Real.sqrt (w n x) * SignedCovariance.signedJetCost j *
          (C * s.growth n x ^ p) ^ (2 * j + 2) := hb
      _ ≤ Real.sqrt (w n x) * SignedCovariance.prefixJetCost m *
          (C * s.growth n x ^ p) ^ (2 * m + 2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (SignedCovariance.signedJetCost_le hj)
          (Real.sqrt_nonneg _)) (pow_le_pow_right₀ hB (by omega))
          (pow_nonneg (zero_le_one.trans hB) _)
          (mul_nonneg (Real.sqrt_nonneg _) (SignedCovariance.prefixJetCost_pos m).le)
      _ = _ := by simp only [majorant, Real.rpow_zero, mul_one, mul_pow, pow_mul]; ring

/-- Local jets of the signed quotient `r / (2 √g)` at band exponent `β`, with
weight `√w`. -/
private theorem local_signed_quotient {β : ℝ} (hw : ∀ n x, x ∈ s.domain → 0 < w n x)
    (hg : LocalJets s w 0 K g) (hr : LocalJets s w β K r)
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → c * w n x ≤ g n i x) :
    LocalJets s (fun n x ↦ Real.sqrt (w n x)) β K
      (fun n i x ↦ r n i x / (2 * Real.sqrt (g n i x))) := by
  have hr0 : LocalJets s w 0 K (fun n i x ↦ s.epsilon n ^ (-β) * r n i x) := by
    simpa only [smul_eq_mul, add_neg_cancel] using local_band_smul hr (bandBound_rpow s (-β))
  have hh := local_band_smul (local_signed_quotient_zero hw hg hr0 hc hl) (bandBound_rpow s β)
  apply local_of_eq (by simpa only [zero_add] using hh)
  intro n i x
  simp only [smul_eq_mul, ← mul_div_assoc, ← mul_assoc, ← Real.rpow_add (s.epsilon_pos n),
    add_neg_cancel, Real.rpow_zero, one_mul]

end LocalQuotient

/-! ## Cramer's solve, uniformly on the native cells -/

/-- Only primitive matrix/target jets and zeroth-order margins occur here.
There is no inverse-jet or signed-output estimate in this record. -/
structure NativeCovariance (s : StripData D) (K : ℕ → I → Set D)
    (H : I → ℕ → D → Mat2) (T : I → ℕ → D → Vec2) where
  /-- The covariance matrix entries have localized jet bounds with unit weight. -/
  matrix_jets : ∀ a b, LocalJets s (fun _ _ ↦ 1) 0 K (fun n i x ↦ H i n x a b)
  /-- The target entries have localized jet bounds with strip weight. -/
  target_jets : ∀ a, LocalJets s (fun _ x ↦ s.zeta x) 0 K (fun n i x ↦ T i n x a)
  /-- The strip weight is positive throughout the domain. -/
  zeta_pos : ∀ x ∈ s.domain, 0 < s.zeta x
  /-- The lower bound on the determinant of the normalized covariance matrix. -/
  determinantGap : ℝ
  /-- The bound on the entries of the covariance matrix scaled by `√(slow n)`. -/
  entryBound : ℝ
  /-- The constant in the lower bound on the primary weights. -/
  primaryLower : ℝ
  /-- The normalized covariance determinant gap is positive. -/
  gap_pos : 0 < determinantGap
  /-- The normalized covariance entry bound is at least one. -/
  entry_one : 1 ≤ entryBound
  /-- The lower covariance-weight coefficient is positive. -/
  lower_pos : 0 < primaryLower
  /-- The normalized covariance determinant stays away from zero on each cell. -/
  determinant : ∀ n i x, x ∈ s.domain → x ∈ K n i →
    determinantGap ≤ |(PrimaryPulseBounds.normalizedMatrix (Real.sqrt (s.slow n)) (H i n x)).det|
  /-- The normalized covariance entries obey the common bound on each cell. -/
  entries : ∀ n i x, x ∈ s.domain → x ∈ K n i → ∀ a b,
    |Real.sqrt (s.slow n) * H i n x a b| ≤ entryBound
  /-- Each covariance weight is at least the lower coefficient times strip weight. -/
  lower : ∀ n i x, x ∈ s.domain → x ∈ K n i → ∀ j,
    primaryLower * s.zeta x ≤ SmoothCovariance.weights (H i n x) (T i n x) j

namespace NativeCovariance

variable {s : StripData D} {K : ℕ → I → Set D}
  {H : I → ℕ → D → Mat2} {T : I → ℕ → D → Vec2} (h : NativeCovariance s K H T)

include h

/-- The covariance matrix stays invertible near every point of every native
cell. -/
private theorem det_eventually (n : ℕ) (i : I) {x : D} (hx : x ∈ s.domain) (hi : x ∈ K n i) :
    ∀ᶠ y in 𝓝 x, (H i n y).det ≠ 0 := by
  have hh : ContDiffAt ℝ ∞ (fun y ↦ (H i n y).det) x := by
    simpa only [Matrix.det_fin_two] using
      (((h.matrix_jets 0 0).smooth n i x hx hi).mul ((h.matrix_jets 1 1).smooth n i x hx hi)).sub
        (((h.matrix_jets 0 1).smooth n i x hx hi).mul ((h.matrix_jets 1 0).smooth n i x hx hi))
  refine hh.continuousAt.eventually (isOpen_ne.mem_nhds fun he ↦ not_le_of_gt h.gap_pos ?_)
  simpa only [PrimaryPulseBounds.normalizedMatrix_det, he, mul_zero, abs_zero] using
    h.determinant n i x hx hi

/-- The Cramer weights `H⁻¹ R` inherit the local jets of the right side `R`. -/
private theorem weights_jets {R : I → ℕ → D → Vec2} {w : ℕ → D → ℝ} {β : ℝ}
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    (hR : ∀ a, LocalJets s w β K (fun n i x ↦ R i n x a)) (j : Fin 2) :
    LocalJets s w β K (fun n i x ↦ SmoothCovariance.weights (H i n x) (R i n x) j) := by
  have h1 : ∀ (_ : ℕ) (x : D), x ∈ s.domain → 0 ≤ (1 : ℝ) := fun _ _ _ ↦ zero_le_one
  have hr : LocalJets s (fun _ _ ↦ 1) 0 K (fun n _ (_ : D) ↦ Real.sqrt (s.slow n)) :=
    LocalJets.of_memClass (CurlClassBounds.polynomialJets_unweighted
        (PrimaryPulseBounds.sqrt_slow_polynomial s))
  have hN (a b : Fin 2) := local_coeff_mul hr (h.matrix_jets a b)
  have hD : LocalJets s (fun _ _ ↦ 1) 0 K
      (fun n i x ↦ (PrimaryPulseBounds.normalizedMatrix (Real.sqrt (s.slow n))
          (H i n x)).det) := by
    simpa only [Matrix.det_fin_two, PrimaryPulseBounds.normalizedMatrix] using
      local_sub (local_coeff_mul (hN 0 0) (hN 1 1)) (local_coeff_mul (hN 0 1) (hN 1 0)) h1
  have hupper : ∀ n i x, x ∈ s.domain → x ∈ K n i →
      |(PrimaryPulseBounds.normalizedMatrix (Real.sqrt (s.slow n)) (H i n x)).det| ≤
          2 * h.entryBound ^ 2 := by
    intro n i x hx hi
    simp only [Matrix.det_fin_two, PrimaryPulseBounds.normalizedMatrix]
    apply (abs_sub _ _).trans
    have hA := mul_le_mul (h.entries n i x hx hi 0 0) (h.entries n i x hx hi 1 1)
      (abs_nonneg _) (zero_le_one.trans h.entry_one)
    have hB := mul_le_mul (h.entries n i x hx hi 0 1) (h.entries n i x hx hi 1 0)
      (abs_nonneg _) (zero_le_one.trans h.entry_one)
    simp only [abs_mul] at hA hB ⊢
    nlinarith
  have hinv := local_inv hD h.gap_pos h.determinant hupper
  have hscale := local_coeff_mul (local_coeff_mul hr hr) hinv
  have hprod (a b k : Fin 2) := local_coeff_mul (h.matrix_jets a b) (hR k)
  have hnum : LocalJets s w β K
      (fun n i x ↦ SmoothCovariance.cramerNumerator (H i n x) (R i n x) j) := by
    fin_cases j
    · have hh := local_sub (hprod 1 1 0) (hprod 0 1 1) hw
      simp only [SmoothCovariance.cramerNumerator, mul_comm] at hh ⊢
      exact hh
    · have hh := local_sub (hprod 0 0 1) (hprod 1 0 0) hw
      simp only [SmoothCovariance.cramerNumerator, mul_comm] at hh ⊢
      exact hh
  apply local_congr (local_coeff_mul hscale hnum)
  intro n i x hx hi
  filter_upwards [h.det_eventually n i hx hi] with y hy
  simpa only [pow_two] using (PrimaryPulseBounds.weights_eq_normalized
    (Real.sqrt (s.slow n)) (H i n y) (R i n y)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le (s.one_le_slow n))).ne' hy j).symm

/-- The covariance increment of (7.31) has local jets with weight `√ζ`. -/
private theorem increment_jets {R : I → ℕ → D → Vec2} {β : ℝ}
    (hR : ∀ a, LocalJets s (fun _ x ↦ s.zeta x) β K (fun n i x ↦ R i n x a)) (j : Fin 2) :
    LocalJets s (fun _ x ↦ Real.sqrt (s.zeta x)) β K
      (fun n i x ↦ SignedCovariance.increment (H i n x) (T i n x) (R i n x) j) := by
  have hg := h.weights_jets (fun _ x hx ↦ s.zeta_nonneg x hx) h.target_jets j
  have hr := h.weights_jets (fun _ x hx ↦ s.zeta_nonneg x hx) hR j
  have hq := local_signed_quotient (fun _ x hx ↦ h.zeta_pos x hx) hg hr h.lower_pos
    (fun n i x hx hi ↦ h.lower n i x hx hi j)
  apply local_congr hq
  intro n i x hx hi
  filter_upwards [h.det_eventually n i hx hi] with y hy
  simp only [SignedCovariance.increment, SmoothCovariance.amplitudes,
    SmoothCovariance.inverse_formula _ _ hy]

end NativeCovariance

/-! ## The signed amplitude and homogeneous pressure -/

section SignedAmplitude

variable {s : StripData D} {K : ℕ → I → Set D}
  {H : I → ℕ → D → Mat2} {T R : I → ℕ → D → Vec2}
  {mask : I → ℕ → D → ℝ} {v : I → ℕ → D → ℝ^3}
  {W : ℕ → D → ℝ} {β : ℝ}

/-- The masked signed scalar amplitude has local jets with weight `√ζ` at band
exponent `β + 1 / 2`. -/
theorem signedScalar_jets (h : NativeCovariance s K H T)
    (hR : ∀ a, LocalJets s (fun _ x ↦ s.zeta x) β K (fun n i x ↦ R i n x a))
    (hm : LocalJets s (fun _ _ ↦ 1) 0 K (fun n i ↦ mask i n)) (j : Fin 2) :
    LocalJets s (fun _ x ↦ Real.sqrt (s.zeta x)) (β + 1 / 2) K
      (fun n i ↦ SignedWaveUpdate.signedScalar s (H i) (T i) (R i) (mask i) j n) := by
  have hh := local_coeff_mul hm (h.increment_jets hR j)
  have he := local_band_smul hh (bandBound_rpow s (1 / 2))
  apply local_of_eq he
  intro n i x
  simp only [SignedWaveUpdate.signedScalar, smul_eq_mul, ← Real.sqrt_eq_rpow]
  ring

/-- The masked signed vector amplitude has local jets with weight `√ζ * W` at
band exponent `β + 1 / 2`. -/
private theorem signedVector_jets (h : NativeCovariance s K H T)
    (hR : ∀ a, LocalJets s (fun _ x ↦ s.zeta x) β K (fun n i x ↦ R i n x a))
    (hm : LocalJets s (fun _ _ ↦ 1) 0 K (fun n i ↦ mask i n))
    (hv : LocalJets s W 0 K (fun n i ↦ v i n)) (j : Fin 2) :
    LocalJets s (fun n x ↦ Real.sqrt (s.zeta x) * W n x) (β + 1 / 2) K
      (fun n i ↦ SignedWaveUpdate.signedVector s (H i) (T i) (R i) (mask i) (v i) j n) := by
  have hh := (signedScalar_jets h hR hm j).bilinear hv (ContinuousLinearMap.lsmul ℝ ℝ)
  simp only [add_zero, ContinuousLinearMap.lsmul_apply] at hh ⊢
  exact hh

end SignedAmplitude

section Pressure

open scoped InnerProductSpace

variable {s : StripData D} {K : ℕ → I → Set D} {w : ℕ → D → ℝ} {α : ℝ}

/-- Inner products of an unweighted family with a weighted family keep the
weight and exponent. -/
theorem local_inner {u v : ℕ → I → D → ℝ^3}
    (hu : LocalJets s (fun _ _ ↦ 1) 0 K u) (hv : LocalJets s w α K v) :
    LocalJets s w α K (fun n i x ↦ ⟪u n i x, v n i x⟫_ℝ) := by
  have hh := hu.bilinear hv (innerSL ℝ)
  simp only [one_mul, zero_add] at hh
  exact hh

/-- The inverse squared norm of a normal bounded between `b > 0` and `M` has
unweighted local jets. -/
theorem local_normalInverse {N : ℕ → I → D → ℝ^3}
    (hN : LocalJets s (fun _ _ ↦ 1) 0 K N) {b M : ℝ} (hb : 0 < b)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → b ≤ ‖N n i x‖)
    (hu : ∀ n i x, x ∈ s.domain → x ∈ K n i → ‖N n i x‖ ≤ M) :
    LocalJets s (fun _ _ ↦ 1) 0 K (fun n i x ↦ (‖N n i x‖ ^ 2)⁻¹) := by
  have hsq : LocalJets s (fun _ _ ↦ 1) 0 K (fun n i x ↦ ‖N n i x‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using local_inner hN hN
  apply local_inv hsq (sq_pos_of_pos hb)
  · intro n i x hx hi
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ hb.le (norm_nonneg _)).2 (hl n i x hx hi)
  · intro n i x hx hi
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hu n i x hx hi))).2 (hu n i x hx hi)

/-- Local jets of the tangent pressure coefficient built from the normal, its
time derivative, the background gradient and the velocity. -/
private theorem local_pressureCoefficient {N Ndot u : ℕ → I → D → ℝ^3}
    {A : ℕ → I → D → ℝ^3 →L[ℝ] ℝ^3}
    (hN : LocalJets s (fun _ _ ↦ 1) 0 K N)
    (hNdot : LocalJets s (fun _ _ ↦ 1) 0 K Ndot)
    (hA : LocalJets s (fun _ _ ↦ 1) 0 K A)
    (ha : LocalJets s w α K u) (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    {b M : ℝ} (hb : 0 < b)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → b ≤ ‖N n i x‖)
    (hu : ∀ n i x, x ∈ s.domain → x ∈ K n i → ‖N n i x‖ ≤ M) :
    LocalJets s w α K (fun n i x ↦ TangentProjection.pressureCoefficient
      (N n i x) (Ndot n i x) (u n i x) (A n i x (u n i x)) 0) := by
  have hAu : LocalJets s w α K (fun n i x ↦ A n i x (u n i x)) := by
    have hh := hA.bilinear ha (ContinuousLinearMap.apply ℝ ℝ^3).flip
    simp only [one_mul, zero_add] at hh
    exact hh
  have hn := local_sub (local_inner hN hAu) (local_inner hNdot ha) hw
  have hh := local_coeff_mul (local_normalInverse hN hb hl hu) hn
  simpa only [TangentProjection.pressureCoefficient, inner_zero_right, add_zero,
    real_inner_self_eq_norm_sq, div_eq_mul_inv, mul_comm] using hh

/-- Local jets of the projected pressure (7.13), gaining a half power of the
band parameter. -/
private theorem local_projectedPressure {N Ndot u : ℕ → I → D → ℝ^3}
    {A : ℕ → I → D → ℝ^3 →L[ℝ] ℝ^3} {frequency : I → ℕ → ℝ}
    (hN : LocalJets s (fun _ _ ↦ 1) 0 K N)
    (hNdot : LocalJets s (fun _ _ ↦ 1) 0 K Ndot)
    (hA : LocalJets s (fun _ _ ↦ 1) 0 K A)
    (ha : LocalJets s w α K u) (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    {b M : ℝ} (hb : 0 < b)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → b ≤ ‖N n i x‖)
    (hu : ∀ n i x, x ∈ s.domain → x ∈ K n i → ‖N n i x‖ ≤ M)
    (hK : UniformPrimaryWeights.UniformBandBound s (1 / 2) (fun i n ↦ 1 / frequency i n)) :
    LocalJets s w (α + 1 / 2) K (fun n i ↦ ParticularWaveBounds.projectedPressure
      (frequency i n) (N n i) (Ndot n i) (u n i) (fun x ↦ A n i x (u n i x)) (fun _ ↦ 0)) := by
  have hpc := (local_pressureCoefficient hN hNdot hA ha hw hb hl hu).map
    (Complex.I • Complex.ofRealCLM)
  have hh := local_indexed_band_smul hpc hK
  apply local_of_eq hh
  intro n i x
  simp only [ParticularWaveBounds.projectedPressure, _root_.smul_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul, div_eq_mul_inv, mul_comm, mul_one,
        Complex.ofReal_inv]

end Pressure

/-! ## Uniformity in an external label as well as the native copy -/

section UniformLabels

variable {L : Type} {s : StripData D} {α : ℝ}
  {w : L → ℕ → D → ℝ} {K : L → ℕ → I → Set D}
  {f : L → ℕ → I → D → E}

/-- Reindexing the discrete band/label pair preserves the spatial
derivatives and the full inverse-edge majorant. -/
theorem local_pull (hf : UniformLocalJets s w α K f) (e : ℕ → ℕ × L) :
    LocalJets (UniformPrimaryWeights.reindexedStrip s e)
      (fun k ↦ w (e k).2 (e k).1) α (fun k ↦ K (e k).2 (e k).1)
      (fun k ↦ f (e k).2 (e k).1) := by
  refine ⟨fun k ↦ hf.smooth (e k).2 (e k).1, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, fun k ↦ hb (e k).2 (e k).1⟩

/-- Surjectivity recovers all labels with the same constants. A collection
of separately bounded label outputs would not suffice here. -/
theorem uniform_local_of_pull {e : ℕ → ℕ × L} (he : Surjective e)
    (hf : LocalJets (UniformPrimaryWeights.reindexedStrip s e)
      (fun k ↦ w (e k).2 (e k).1) α (fun k ↦ K (e k).2 (e k).1)
      (fun k ↦ f (e k).2 (e k).1)) : UniformLocalJets s w α K f := by
  refine ⟨?_, ?_⟩
  · intro l n i x hx hi
    obtain ⟨k, hk⟩ := he (n, l)
    have hi' : x ∈ K (e k).2 (e k).1 i := by simpa only [hk] using hi
    simpa only [hk] using hf.smooth k i x hx hi'
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hf.bounds m
    refine ⟨C, hC, p, ?_⟩
    intro l n i x hx hi j hj
    obtain ⟨k, hk⟩ := he (n, l)
    have hi' : x ∈ K (e k).2 (e k).1 i := by simpa only [hk] using hi
    have hh := hb k i x hx hi' j hj
    simpa only [majorant, UniformPrimaryWeights.reindexedStrip, StripData.growth, hk] using hh

/-- Uniform local jets are preserved by multiplication by a uniformly bounded
scalar family. -/
theorem uniform_smul {r : L → ℕ → I → D → ℝ}
    (hr : UniformLocalJets s (fun _ _ _ ↦ 1) 0 K r)
    (hf : UniformLocalJets s w α K f) :
    UniformLocalJets s w α K (fun l n i x ↦ r l n i x • f l n i x) := by
  refine ⟨fun l n i x hx hi ↦ (hr.smooth l n i x hx hi).smul (hf.smooth l n i x hx hi),
    fun m ↦ ?_⟩
  obtain ⟨A, hA, p, ha⟩ := hr.bounds m
  obtain ⟨B, hB, q, hb⟩ := hf.bounds m
  refine ⟨‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖ * 2 ^ m * A * B, by positivity,
    p + q, fun l n i x hx hi j hj ↦ ?_⟩
  have h := norm_iteratedFDeriv_bilinear_le_majorant (ContinuousLinearMap.lsmul ℝ ℝ)
    (hr.smooth l n i x hx hi) (hf.smooth l n i x hx hi) (Core.natCast_le_infty j) hj
    (fun k hk ↦ ha l n i x hx hi k hk) (fun k hk ↦ hb l n i x hx hi k hk)
  simp only [ContinuousLinearMap.lsmul_apply, one_mul, zero_add] at h
  exact h

end UniformLabels

/-- Primitive covariance data with one determinant gap, entry bound,
positive weight margin, and finite-jet constants for all external labels. -/
structure UniformNativeCovariance {L : Type} (s : StripData D)
    (K : L → ℕ → I → Set D) (H : L → I → ℕ → D → Mat2)
    (T : L → I → ℕ → D → Vec2) where
  /-- Covariance matrix jets have unit-weight bounds uniform in labels. -/
  matrix_jets : ∀ a b, UniformLocalJets s (fun _ _ _ ↦ 1) 0 K (fun l n i x ↦ H l i n x a b)
  /-- Target jets have strip-weight bounds uniform in labels. -/
  target_jets : ∀ a, UniformLocalJets s (fun _ _ x ↦ s.zeta x) 0 K (fun l n i x ↦ T l i n x a)
  /-- The strip weight is positive throughout the domain. -/
  zeta_pos : ∀ x ∈ s.domain, 0 < s.zeta x
  /-- The lower bound on the determinant of the normalized covariance matrix. -/
  determinantGap : ℝ
  /-- The bound on the entries of the covariance matrix scaled by `√(slow n)`. -/
  entryBound : ℝ
  /-- The constant in the lower bound on the primary weights. -/
  primaryLower : ℝ
  /-- The normalized covariance determinant gap is positive. -/
  gap_pos : 0 < determinantGap
  /-- The normalized covariance entry bound is at least one. -/
  entry_one : 1 ≤ entryBound
  /-- The lower covariance-weight coefficient is positive. -/
  lower_pos : 0 < primaryLower
  /-- All labels have the same positive normalized determinant gap. -/
  determinant : ∀ l n i x, x ∈ s.domain → x ∈ K l n i →
    determinantGap ≤ |(PrimaryPulseBounds.normalizedMatrix (Real.sqrt (s.slow n)) (H l i n x)).det|
  /-- Normalized covariance entries obey a bound uniform in labels. -/
  entries : ∀ l n i x, x ∈ s.domain → x ∈ K l n i → ∀ a b,
    |Real.sqrt (s.slow n) * H l i n x a b| ≤ entryBound
  /-- All labels share the stated strip-weight lower bound on covariance weights. -/
  lower : ∀ l n i x, x ∈ s.domain → x ∈ K l n i → ∀ j,
    primaryLower * s.zeta x ≤ SmoothCovariance.weights (H l i n x) (T l i n x) j

namespace UniformNativeCovariance

variable {L : Type} {s : StripData D} {K : L → ℕ → I → Set D}
  {H : L → I → ℕ → D → Mat2} {T : L → I → ℕ → D → Vec2}

/-- Reindexing uniform covariance data along `e : ℕ → ℕ × L` gives native
covariance data on the reindexed strip. -/
noncomputable def pull (h : UniformNativeCovariance s K H T) (e : ℕ → ℕ × L) :
    NativeCovariance (UniformPrimaryWeights.reindexedStrip s e)
      (fun k ↦ K (e k).2 (e k).1) (fun i k ↦ H (e k).2 i (e k).1)
      (fun i k ↦ T (e k).2 i (e k).1) where
  matrix_jets a b := local_pull (h.matrix_jets a b) e
  target_jets a := local_pull (h.target_jets a) e
  zeta_pos := h.zeta_pos
  determinantGap := h.determinantGap
  entryBound := h.entryBound
  primaryLower := h.primaryLower
  gap_pos := h.gap_pos
  entry_one := h.entry_one
  lower_pos := h.lower_pos
  determinant k := h.determinant (e k).2 (e k).1
  entries k := h.entries (e k).2 (e k).1
  lower k := h.lower (e k).2 (e k).1

end UniformNativeCovariance

section UniformCoefficients

variable {L : Type} [Countable L]
  {s : StripData D} {K : L → ℕ → I → Set D}
  {a : L → I → LinearWaveBounds.WaveCoefficients D}
  {d : L → I → LinearWaveBounds.GraphDirections D}
  {H : L → I → ℕ → D → Mat2} {T R : L → I → ℕ → D → Vec2}
  {mask : L → I → ℕ → D → ℝ} {v Ndot : L → I → ℕ → D → ℝ^3}
  {A : L → I → ℕ → D → ℝ^3 →L[ℝ] ℝ^3} {W : L → ℕ → D → ℝ} {β : ℝ}

/-- The amplitude and projected-pressure estimates are simultaneous in
all spatial labels, all bands and all lattice copies. Label-dependent
envelopes are retained. -/
theorem uniform_coefficients_jets (h : UniformNativeCovariance s K H T)
    (hR : ∀ q, UniformLocalJets s (fun _ _ x ↦ s.zeta x) β K (fun l n i x ↦ R l i n x q))
    (hm : UniformLocalJets s (fun _ _ _ ↦ 1) 0 K (fun l n i ↦ mask l i n))
    (hv : UniformLocalJets s W 0 K (fun l n i ↦ v l i n))
    (hW : ∀ l n x, x ∈ s.domain → 0 ≤ W l n x)
    (hN : UniformLocalJets s (fun _ _ _ ↦ 1) 0 K (fun l n i ↦ (a l i).normal s (d l i) n))
    (hNdot : UniformLocalJets s (fun _ _ _ ↦ 1) 0 K (fun l n i ↦ Ndot l i n))
    (hA : UniformLocalJets s (fun _ _ _ ↦ 1) 0 K (fun l n i ↦ A l i n))
    {b M : ℝ} (hb : 0 < b)
    (hl : ∀ l n i x, x ∈ s.domain → x ∈ K l n i → b ≤ ‖(a l i).normal s (d l i) n x‖)
    (hu : ∀ l n i x, x ∈ s.domain → x ∈ K l n i → ‖(a l i).normal s (d l i) n x‖ ≤ M)
    (hK : UniformPrimaryWeights.UniformBandBound s (1 / 2)
      (fun li : L × I ↦ fun n ↦ 1 / (a li.1 li.2).frequency n)) (j : Fin 2) :
    UniformLocalJets s (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x) (β + 1 / 2) K
      (fun l n i ↦ (SignedWaveUpdate.coefficients (a l i) s (d l i) (H l i) (T l i) (R l i)
        (mask l i) (v l i) (Ndot l i) (A l i) j).amplitude n) ∧
    UniformLocalJets s (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x) (β + 1) K
      (fun l n i ↦ (SignedWaveUpdate.coefficients (a l i) s (d l i) (H l i) (T l i) (R l i)
        (mask l i) (v l i) (Ndot l i) (A l i) j).pressure n) := by
  rcases isEmpty_or_nonempty L
  · exact ⟨.of_isEmpty, .of_isEmpty⟩
  let e := UniformPrimaryWeights.enumeration L
  have he : Surjective e := UniformPrimaryWeights.enumeration_surjective L
  have hs := signedVector_jets (h.pull e) (fun q ↦ local_pull (hR q) e)
    (local_pull hm e) (local_pull hv e) j
  have hK' : UniformPrimaryWeights.UniformBandBound
      (UniformPrimaryWeights.reindexedStrip s e) (1 / 2)
      (fun i k ↦ 1 / (a (e k).2 i).frequency (e k).1) := by
    obtain ⟨C, hC, p, hc⟩ := hK
    exact ⟨C, hC, p, fun i k ↦ hc ((e k).2, i) (e k).1⟩
  have hp := local_projectedPressure (local_pull hN e) (local_pull hNdot e)
    (local_pull hA e) hs
    (fun k x hx ↦ mul_nonneg (Real.sqrt_nonneg _) (hW (e k).2 (e k).1 x hx)) hb
    (fun k ↦ hl (e k).2 (e k).1) (fun k ↦ hu (e k).2 (e k).1) hK'
  exact ⟨uniform_local_of_pull he (hs.map CurlClassBounds.complexify),
    uniform_local_of_pull he (by rwa [show β + 1 / 2 + 1 / 2 = β + 1 by ring] at hp)⟩

end UniformCoefficients

end NavierStokes.SignedCopyBounds
