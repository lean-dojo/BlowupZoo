module

public import Upstream.PDEAtlas.Analysis.Integration.CappedObservations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite observations with stopping jumps

## Motivation
What price covers every history with the same coefficient bounds?

## The idea
A live jump uses the coefficient at a time between zero and the observation time.
Bound its absolute value before summing and factor the common scale out of the price.

## Main results
* `abs_stopped_atom_sum_le` (all): a price for the two atomic terms.
* `ofReal_abs_le_stopped_price` (all): add an integrated cost at the same scale.

* `exists_stopped_sign_history` (all): a sign test attaining both atoms and the density.
* `weighted_prefix_le_of_stopped_offsets` (all): a joint signed cap pays the prefix price.

## Relations
Used by `enorm_residual_edge_le_prefix` for the observed mode evolution.

## What stays open
The signed observations and integrated costs must still be bounded on each spatial cell.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.Evolution

open MeasureTheory Set

/-- Bound the absolute sum of initial observations and jumps at nonnegative stopping times
by the coefficient caps on the observed time interval. -/
theorem abs_stopped_atom_sum_le {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t)
    {T I J C : ι → ℝ} (hT : ∀ m, 0 ≤ T m) {a : ι → ℝ → ℝ}
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) :
    |∑ m, (a m t * I m + if T m ≤ t then a m (t - T m) * J m else 0)| ≤
      ∑ m, C m * (|I m| + |J m|) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  have hi := mul_le_mul_of_nonneg_right (hc m t ⟨ht, le_rfl⟩) (abs_nonneg (I m))
  rw [mul_add]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  refine add_le_add hi ?_
  split_ifs with hs
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hc m _ ⟨sub_nonneg.mpr hs, sub_le_self _ (hT m)⟩)
      (abs_nonneg _)
  · rw [abs_zero]; exact mul_nonneg ((abs_nonneg _).trans (hc m t ⟨ht, le_rfl⟩)) (abs_nonneg _)

/-- The normalized history scale factors out of both the atomic and integrated costs. -/
theorem ofReal_abs_le_stopped_price {ι : Type*} [Fintype ι] {t q v : ℝ} (ht : 0 ≤ t)
    (hq : 0 ≤ q) {a : ι → ℝ → ℝ} {T c : ι → ℝ} (hT : ∀ m, 0 ≤ T m)
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ q * c m) (init jump mass : ι → ℝ)
    (h : |v| ≤ |∑ m, (a m t * init m + if T m ≤ t then a m (t - T m) * jump m else 0)| +
        ∑ m, q * c m * mass m) :
    ENNReal.ofReal |v| ≤ ENNReal.ofReal q * ENNReal.ofReal
      (∑ m, c m * (|init m| + |jump m| + mass m)) := by
  rw [← ENNReal.ofReal_mul hq]
  apply ENNReal.ofReal_le_ofReal
  have hatom := abs_stopped_atom_sum_le (I := init) (J := jump) ht hT hc
  exact (h.trans (add_le_add hatom le_rfl)).trans_eq
    (by simp only [← Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_assoc])

/-- Two distinct atoms can be assigned independently of the time density: they form a
null set for the integral, but their signs determine both atomic prices. -/
theorem exists_stopped_sign_history (k I J t T : ℝ) (hT : 0 < T) (ht : T ≤ t) (G : ℝ → ℝ) :
    ∃ a : ℝ → ℝ, (∀ s, |a s| = |k|) ∧
      (AEStronglyMeasurable (fun s ↦ G (t - s)) (volume.restrict (Ioc 0 t)) →
        AEStronglyMeasurable a (volume.restrict (Ioc 0 t))) ∧
      (a t * I + (if T ≤ t then a (t - T) * J else 0) + (∫ s in 0..t, a s * G (t - s))) =
        k * (|I| + |J| + ∫ s in 0..t, |G s|) := by
  let charge (u : ℝ) := if 0 ≤ u then k else -k
  have habs (u : ℝ) : |charge u| = |k| := by simp [charge, apply_ite abs]
  have hmul (u : ℝ) : charge u * u = k * |u| := by
    by_cases h : 0 ≤ u <;> simp [charge, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  let a (s : ℝ) := if s = t then charge I else if s = t - T then charge J else charge (G (t - s))
  refine ⟨a, fun s ↦ by simp [a, apply_ite abs, habs], ?_, ?_⟩
  · intro hG
    have hm : Measurable charge := measurable_const.ite measurableSet_Ici measurable_const
    apply (hm.comp_aemeasurable hG.aemeasurable).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_of_ae (volume.ae_ne t), ae_restrict_of_ae (volume.ae_ne (t - T))]
      with s hs hj
    simp [a, hs, hj, Function.comp_apply]
  have hconv : (∫ s in 0..t, a s * G (t - s)) = k * ∫ s in 0..t, |G s| := by
    calc _ = ∫ s in 0..t, k * |G (t - s)| := by
              apply intervalIntegral.integral_congr_ae
              filter_upwards [volume.ae_ne t, volume.ae_ne (t - T)] with s hs hj
              intro _; simp only [a, ite_eq_right hs, ite_eq_right hj, hmul]
         _ = _ := by
              rw [intervalIntegral.integral_const_mul]
              congr 1
              simpa using intervalIntegral.integral_comp_sub_left (fun s ↦ |G s|)
                (a := 0) (b := t) t
  rw [hconv, ite_eq_left ht]
  simp [a, (sub_lt_self t hT).ne, hmul, mul_add]

/-- A uniform test on the signed scalar observation pays the fixed offset and the entire
direct price on every prefix. Test after all stops so even the prepaid jumps are live. -/
theorem weighted_prefix_le_of_stopped_offsets {ι : Type*} [Fintype ι] {c T I J : ι → ℝ}
    {G : ι → ℝ → ℝ} (hc : ∀ m, 0 ≤ c m) (hT : ∀ m, 0 < T m)
    (hi : ∀ m t, 0 ≤ t → IntervalIntegrable (G m) volume 0 t)
    (F w cap : ℝ) (hw : 0 ≤ w)
    (h : ∀ t, 0 ≤ t → (∀ m, T m ≤ t) → ∀ a : ι → ℝ → ℝ,
      (∀ m, Continuous (a m)) → (∀ m s, |a m s| ≤ c m) →
      w * |F - ∑ m, (a m t * I m + (if T m ≤ t then a m (t - T m) * J m else 0) +
        (∫ s in 0..t, a m s * G m (t - s)))| ≤ cap) (u : ℝ) (hu : 0 ≤ u) :
    w * (|F| + ∑ m, c m * (|I m| + |J m| + ∫ s in 0..u, |G m s|)) ≤ cap := by
  classical
  let t := u + ∑ m, |T m|
  have hut : u ≤ t := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have ht (m : ι) : T m ≤ t := ((le_abs_self _).trans (Finset.single_le_sum
    (fun i _ ↦ abs_nonneg (T i)) (Finset.mem_univ m))).trans (le_add_of_nonneg_left hu)
  let price (s : ℝ) := ∑ m, c m * (|I m| + |J m| + ∫ v in 0..s, |G m v|)
  have hmono : price u ≤ price t := Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
    (add_le_add_right (intervalIntegral.integral_mono_interval le_rfl hu hut
      (.of_forall fun _ ↦ abs_nonneg _) (hi m t (hu.trans hut)).abs) _) (hc m)
  have htest (k : ι → ℝ) (hk : ∀ m, |k m| ≤ c m) :
      w * |F - ∑ m, k m * (|I m| + |J m| + ∫ s in 0..t, |G m s|)| ≤ cap := by
    choose a ha hmeas he using fun m ↦ exists_stopped_sign_history (k m) (I m) (J m) t (T m)
      (hT m) (ht m) (G m)
    let μ := volume.restrict (Ioc 0 t)
    have hit (m) : Integrable (fun s ↦ G m (t - s)) μ := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hu.trans hut)).mp
      simpa only [sub_self, sub_zero] using ((hi m t (hu.trans hut)).comp_sub_left t).symm
    let pt (m : ι) : Fin 2 → ℝ := ![t, t - T m]
    let val (m : ι) : Fin 2 → ℝ := ![I m, J m]
    let A : Set (ι → ℝ) := {v | w * |F - ∑ m, v m| ≤ cap}
    have hA : IsClosed A := isClosed_le (by fun_prop) continuous_const
    have hdraw := mem_closed_of_continuous_observations hit (fun m ↦ hmeas m (hit m).1) hc
      (fun m s ↦ (ha m s).le.trans (hk m)) pt val hA
    have hobs (m) (f : ℝ → ℝ) : (∫ s, f s * G m (t - s) ∂μ) + ∑ i, f (pt m i) * val m i =
        f t * I m + (if T m ≤ t then f (t - T m) * J m else 0) +
          ∫ s in 0..t, f s * G m (t - s) := by
      simp [μ, pt, val, Fin.sum_univ_two, ht, intervalIntegral.integral_of_le (hu.trans hut),
        add_comm]
    simpa only [A, mem_ofPred_eq, hobs, he] using hdraw (fun b hcont hcap ↦ by
      simpa only [A, mem_ofPred_eq, hobs] using h t (hu.trans hut) ht b hcont hcap)
  apply (mul_le_mul_of_nonneg_left (add_le_add_right hmono |F|) hw).trans
  by_cases hF : 0 ≤ F
  · have hm := htest (fun m ↦ -c m) (by simp [abs_of_nonneg, hc])
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add] at hm
    rw [abs_of_nonneg hF]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hw).trans hm
  · have hp := htest c (by simp [abs_of_nonneg, hc])
    rw [abs_of_nonpos (le_of_not_ge hF)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [neg_le_abs (F - price t)] :
      -F + price t ≤ |F - price t|) hw).trans hp

end PDE.Analysis.Evolution
