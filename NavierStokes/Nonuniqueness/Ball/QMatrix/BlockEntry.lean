/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.EntryError

/-!
# The pairing of two modes from the exact sum of a block

For the block of a row group `G` and a column group `G'` with checked angular rows, the exact
integer `blockExact` of the entry `(x, y)` is the composite rule of the radial integrand of the
pairing up to the errors of the factors: `integral_block_entry_le` bounds
`|∫_{B(0,32)} ⟪φ, Q φ'⟫ - 2π κ κ' blockExact / 2 ^ 144|` by `2π |κ κ'|` times the node errors of
the radial factors (`δ`, `δ'`), their magnitudes (`μ`, `μ'`), the sum `Γ` of the absolute node
weights, the node weight error `900 / 2 ^ 48`, and the remainder of the rule, at most
`a a' / 2 ^ 44` for the amplitude bounds `a`, `a'` of the radial factors.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile Finset Real
open PDE.Analysis
open scoped RealInnerProductSpace

/-- The stored factor of the row mode `G.start + x` at node `k` for frame slot pair `j`. -/
def rowFactor (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (x k j : ℕ) : ℝ :=
  ((slot 210 (G.start + x) (nodeRowAt nodeRow (fpRow G.kind G'.kind j) k) : ℝ) - 2 ^ 61) / 2 ^ 48

/-- The stored factor of the column mode `G'.start + y` at node `k` for frame slot pair `j`. -/
def colFactor (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (y k j : ℕ) : ℝ :=
  ((slot 210 (G'.start + y) (nodeRowAt nodeRow (fpCol G.kind G'.kind j) k) : ℝ) - 2 ^ 61) / 2 ^ 48

/-- The node weight of frame slot pair `j` at node `k`, as a real number. -/
def weightReal (G G' : ModeGroup) (k j : ℕ) : ℝ :=
  ((weightAt G G' (blockAngularRows G G') k j : ℝ) - 2 ^ 140) / 2 ^ 48

/-- Dividing the exact block integer by `2^144` decodes its three `2^48`-scale factors into the real
weighted sum over all 768 nodes and valid frame pairs. -/
theorem blockExact_div (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (x y : ℕ) :
    (blockExact nodeRow G G' (blockAngularRows G G') x y : ℝ) / 2 ^ 144 =
      ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
        weightReal G G' k j * rowFactor nodeRow G G' x k j * colFactor nodeRow G G' y k j := by
  unfold blockExact weightReal rowFactor colFactor
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- Flattening `P` panels of 32 nodes preserves the sum, with node address `32*p + i` and total
length `32*P`. -/
theorem sum_panels_eq (F : ℕ → ℝ) (P : ℕ) :
    ∑ p ∈ range P, ∑ i : Fin 32, F (32 * p + i) = ∑ k ∈ range (32 * P), F k := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [sum_range_succ, ih, show 32 * (P + 1) = 32 * P + 32 by ring, sum_range_add,
      Fin.sum_univ_eq_sum_range (fun i ↦ F (32 * P + i)) 32]

/-- The flattened node address `32*p + i` denotes node `i` of panel `p` of the 24-panel radial rule
on `[0,32]`. -/
theorem nodeR_eq (p : ℕ) (i : Fin 32) :
    nodeR (32 * p + i) = radialRule.panelNode 0 32 24 p i := by
  have h1 : (32 * p + i) / 32 = p := by omega
  have h2 : (⟨(32 * p + i) % 32, Nat.mod_lt _ (by norm_num)⟩ : Fin 32) = i := by
    ext; simp only; omega
  unfold nodeR
  rw [h2, h1]

/-- At a flattened node, the real weight is the panel half-width times the rule weight times the
squared physical radius. -/
theorem nodeWAt_eq (p : ℕ) (i : Fin 32) :
    nodeWAt (32 * p + i) = 32 / 24 / 2 * radialRule.weight i * nodeR (32 * p + i) ^ 2 := by
  have h1 : (32 * p + i) / 32 = p := by omega
  have h2 : (⟨(32 * p + i) % 32, Nat.mod_lt _ (by norm_num)⟩ : Fin 32) = i := by
    ext; simp only; omega
  rw [nodeR_eq]
  unfold nodeWAt nodeW
  rw [h2, h1]

/-- **One node.** At node `k` the weighted integrand `h wᵢ f(xₖ)` is within `E_k` of
`κ κ' ∑ⱼ cⱼ aⱼ bⱼ` for the stored node weights and factors. -/
theorem abs_node_sub_le {G G' : ModeGroup} {nodeRow : ℕ → ℕ → ℕ → ℕ} {x y k : ℕ}
    {α α' κ κ' δ δ' μ μ' : ℝ} (hk : k < 768) (hl : G.degree < 100) (hl' : G'.degree < 100)
    (hang : blockAngularCheck G G' = true)
    (hA : ∀ j < fpCount G.kind G'.kind, |basisFrameRadial 32 G.kind G.degree α (nodeR k)
      (fpI G.kind G'.kind j) - κ * rowFactor nodeRow G G' x k j| ≤ |κ| * δ)
    (hB : ∀ j < fpCount G.kind G'.kind, |basisFrameRadial 32 G'.kind G'.degree α' (nodeR k)
      (fpJ G.kind G'.kind j) - κ' * colFactor nodeRow G G' y k j| ≤ |κ'| * δ')
    (hμ : ∀ j < fpCount G.kind G'.kind, |rowFactor nodeRow G G' x k j| ≤ μ)
    (hμ' : ∀ j < fpCount G.kind G'.kind, |colFactor nodeRow G G' y k j| ≤ μ')
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    |nodeWAt k * ∑ i, ∑ j, basisFrameRadial 32 G.kind G.degree α (nodeR k) i *
        basisFrameRadial 32 G'.kind G'.degree α' (nodeR k) j *
          pairFactor G.kind G.degree G'.kind G'.degree i j (nodeR k) -
        κ * κ' * ∑ j ∈ range (fpCount G.kind G'.kind),
          weightReal G G' k j * rowFactor nodeRow G G' x k j * colFactor nodeRow G G' y k j| ≤
      ∑ j ∈ range (fpCount G.kind G'.kind), |κ * κ'| * ((δ * (μ' + δ') + μ * δ') *
        (|weightReal G G' k j| + 900 / 2 ^ 48) + μ * μ' * (900 / 2 ^ 48)) := by
  rw [sum_frame_eq_sum_fp (frameSupported_basisFrameRadial _ _ _ _ _)
    (frameSupported_basisFrameRadial _ _ _ _ _), mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
  have hj' := mem_range.mp hj
  have hc : angularPairCheck G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j) = true := by
    unfold blockAngularCheck at hang
    exact natAll_eq_true.mp hang j hj'
  have hw := abs_weightAt_sub_le hk hj' hl hl' hc
  rw [fpEntry_eq hj'] at hw
  have hC : |weightReal G G' k j - nodeWAt k * pairFactor G.kind G.degree G'.kind G'.degree
      (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) (nodeR k)| ≤ 900 / 2 ^ 48 := by
    unfold weightReal pairFactor
    exact hw
  have h := abs_prod_sub_le (hA j hj') (hB j hj') (hμ j hj') (hμ' j hj') hC hδ hδ'
  calc _ = |basisFrameRadial 32 G.kind G.degree α (nodeR k) (fpI G.kind G'.kind j) *
        basisFrameRadial 32 G'.kind G'.degree α' (nodeR k) (fpJ G.kind G'.kind j) *
          (nodeWAt k * pairFactor G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
            (fpJ G.kind G'.kind j) (nodeR k)) - κ * κ' * (weightReal G G' k j *
              rowFactor nodeRow G G' x k j * colFactor nodeRow G G' y k j)| := by ring_nf
    _ ≤ _ := h

/-! ### Derivatives of the integrand -/

/-- The angular integrals of a checked frame slot pair are below `513`. -/
theorem abs_compensationAngularIntegral_le {G G' : ModeGroup} (hl : G.degree < 100)
    (hl' : G'.degree < 100) (hang : blockAngularCheck G G' = true) {j : ℕ}
    (hj : j < fpCount G.kind G'.kind) {n : ℕ} (hn : n < 150) :
    |compensationAngularIntegral G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j) n| ≤ 513 := by
  have hc : angularPairCheck G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j) = true := by
    unfold blockAngularCheck at hang
    exact natAll_eq_true.mp hang j hj
  obtain ⟨-, hT⟩ := angularPairCheck_spec hl hl' hc
  obtain ⟨h1, h2⟩ := hT n hn
  set A := compensationAngularIntegral G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
    (fpJ G.kind G'.kind j) n
  set T : ℝ := (angularModeFixed G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
    (fpJ G.kind G'.kind j) n : ℝ)
  have h3 : |(2 : ℝ) ^ 54 * A| ≤ 2 ^ 63 + 7 := by
    calc |(2 : ℝ) ^ 54 * A| = |T - (T - 2 ^ 54 * A)| := by ring_nf
      _ ≤ |T| + |T - 2 ^ 54 * A| := abs_sub _ _
      _ ≤ 2 ^ 63 + 7 := add_le_add h1.le h2
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)] at h3
  have : (2 : ℝ) ^ 54 * 513 ≥ 2 ^ 63 + 7 := by norm_num
  nlinarith [abs_nonneg A]

/-- **Derivative bounds from the coefficient budgets.** If the weighted budgets
`∑ₘ (∑ₙ |qₘₙ|) (ρ₀ + (2m + 2) π / 64) ^ k` with `ρ₀ = 2 / 32 + ρ + ρ'` are at most `K` for every
stored entry, the derivative of order `k` of the integrand is at most
`32² (|κ| a) (|κ'| a') 513 K` on `[0, 32]`. -/
theorem abs_iteratedDeriv_compensationRadialFunction_le {G G' : ModeGroup} {α α' κ κ' AQ AQ' K : ℝ}
    (hl : G.degree < 100) (hl' : G'.degree < 100) (hang : blockAngularCheck G G' = true)
    (hamp : ∑ i, basisRadialAmplitude G.kind G.degree α i ≤ |κ| * AQ)
    (hamp' : ∑ i, basisRadialAmplitude G'.kind G'.degree α' i ≤ |κ'| * AQ') (k : ℕ)
    (hK : ∀ s : Fin 6, ∑ m ∈ range 300, (∑ n ∈ range 150, |(qNum s m n : ℝ)| / 2 ^ 128) *
      (2 / 32 + (basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α') +
        (2 * (m : ℝ) + 2) * π / 64) ^ k ≤ K) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 32) :
    |iteratedDeriv k (compensationRadialFunction publishedCompensation G.kind G.degree α
        G'.kind G'.degree α') x| ≤ 32 ^ 2 * (|κ| * AQ) * (|κ'| * AQ') * 513 * K := by
  have hb := iteratedDerivBoundOn_compensationRadialFunction_rates publishedCompensation
    G.kind G.degree α G'.kind G'.degree α' k x hx
  refine hb.trans ?_
  beta_reduce
  set ρ0 := 2 / 32 + (basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α')
  have hρ0 : 0 ≤ ρ0 := by
    have := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) G.degree α
    have := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) G'.degree α'
    positivity
  set amp := basisRadialAmplitude G.kind G.degree α
  set amp' := basisRadialAmplitude G'.kind G'.degree α'
  have hamp0 : ∀ i, 0 ≤ amp i := basisRadialAmplitude_nonneg _ _ _
  have hamp0' : ∀ i, 0 ≤ amp' i := basisRadialAmplitude_nonneg _ _ _
  set X : Fin 3 → Fin 3 → ℝ := fun i j ↦ ∑ m : Fin 300,
    |compensationRadialCoefficient publishedCompensation G.kind G.degree G'.kind G'.degree i j m| *
      (2 / 32 + (basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α' +
        (2 * (m : ℝ) + 2) * π / 64)) ^ k with hXdef
  have hX : ∀ j < fpCount G.kind G'.kind, X (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) ≤
      513 * K := by
    intro j hj
    set s := compensationSlot (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j)
    have hcoef : ∀ m : Fin 300, |compensationRadialCoefficient publishedCompensation G.kind
        G.degree G'.kind G'.degree (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) m| ≤
        513 * ∑ n ∈ range 150, |(qNum s m n : ℝ)| / 2 ^ 128 := by
      intro m
      unfold compensationRadialCoefficient
      calc _ ≤ ∑ n : Fin 150, |publishedCompensation.coefficient s m n *
            compensationAngularIntegral G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
              (fpJ G.kind G'.kind j) n| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ n : Fin 150, 513 * (|(qNum s m n : ℝ)| / 2 ^ 128) := by
            refine sum_le_sum fun n _ ↦ ?_
            rw [abs_mul, publishedCompensation_coefficient_qNum, mul_comm, abs_div,
              abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
            exact mul_le_mul_of_nonneg_right (abs_compensationAngularIntegral_le hl hl' hang hj
              n.isLt) (by positivity)
        _ = 513 * ∑ n ∈ range 150, |(qNum s m n : ℝ)| / 2 ^ 128 := by
            rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun n ↦ |(qNum s m n : ℝ)| / 2 ^ 128) 150]
    calc X (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j)
        ≤ ∑ m : Fin 300, 513 * (∑ n ∈ range 150, |(qNum s m n : ℝ)| / 2 ^ 128) *
            (ρ0 + (2 * (m : ℝ) + 2) * π / 64) ^ k := by
          refine sum_le_sum fun m _ ↦ ?_
          rw [show 2 / 32 + (basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α' +
            (2 * (m : ℝ) + 2) * π / 64) = ρ0 + (2 * (m : ℝ) + 2) * π / 64 by ring]
          exact mul_le_mul_of_nonneg_right (hcoef m) (by positivity)
      _ = 513 * ∑ m ∈ range 300, (∑ n ∈ range 150, |(qNum s m n : ℝ)| / 2 ^ 128) *
            (ρ0 + (2 * (m : ℝ) + 2) * π / 64) ^ k := by
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ 513 * (∑ n ∈ range 150,
            |(qNum s m n : ℝ)| / 2 ^ 128) * (ρ0 + (2 * (m : ℝ) + 2) * π / 64) ^ k) 300, mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          ring
      _ ≤ 513 * K := mul_le_mul_of_nonneg_left (hK s) (by norm_num)
  have hsum : ∑ j ∈ range (fpCount G.kind G'.kind), amp (fpI G.kind G'.kind j) *
      amp' (fpJ G.kind G'.kind j) ≤ (|κ| * AQ) * (|κ'| * AQ') := by
    have e := sum_frame_eq_sum_fp (frameSupported_basisRadialAmplitude G.kind G.degree α)
      (frameSupported_basisRadialAmplitude G'.kind G'.degree α') (fun _ _ ↦ 1)
    simp only [mul_one] at e
    rw [← e, ← sum_mul_sum]
    exact mul_le_mul hamp hamp' (sum_nonneg fun i _ ↦ hamp0' i)
      ((sum_nonneg fun i _ ↦ hamp0 i).trans hamp)
  rw [sum_frame_eq_sum_fp (frameSupported_basisRadialAmplitude G.kind G.degree α)
    (frameSupported_basisRadialAmplitude G'.kind G'.degree α') X]
  calc (32 : ℝ) ^ 2 * ∑ j ∈ range (fpCount G.kind G'.kind), amp (fpI G.kind G'.kind j) *
        amp' (fpJ G.kind G'.kind j) * X (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j)
      ≤ 32 ^ 2 * ∑ j ∈ range (fpCount G.kind G'.kind), amp (fpI G.kind G'.kind j) *
        amp' (fpJ G.kind G'.kind j) * (513 * K) := by
        gcongr with j hj
        · exact mul_nonneg (hamp0 _) (hamp0' _)
        · exact hX j (mem_range.mp hj)
    _ = 32 ^ 2 * (∑ j ∈ range (fpCount G.kind G'.kind), amp (fpI G.kind G'.kind j) *
        amp' (fpJ G.kind G'.kind j)) * (513 * K) := by rw [← sum_mul]; ring
    _ ≤ 32 ^ 2 * ((|κ| * AQ) * (|κ'| * AQ')) * (513 * K) := by
        have hK0 : 0 ≤ 513 * K := by
          refine le_trans ?_ (hX 0 ?_)
          · refine sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg ?_ k)
            have h1 := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) G.degree α
            have h2 := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) G'.degree α'
            have h3 : (0 : ℝ) ≤ (2 * ((m : ℕ) : ℝ) + 2) * π / 64 := by positivity
            linarith
          · cases G.kind <;> cases G'.kind <;> simp [fpCount]
        gcongr
    _ = _ := by ring

/-- The weighted budget of order `1`: at most `516` for base rates `ρ ≤ 201 / 16`. -/
theorem slopeWeight_le (s : Fin 6) {ρ : ℝ} (hρ : ρ ≤ 201 / 16) :
    ∑ m ∈ range 300, (∑ n ∈ range 150, |(qNum s m n : ℝ)| / 2 ^ 128) *
      (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ 1 ≤ 516 := by
  have hQ := sum_abs_qNum_le s
  have hpi := Real.pi_lt_d4
  calc _ ≤ ∑ m ∈ range 300, (∑ n ∈ range 150, |(qNum s m n : ℝ)| / 2 ^ 128) * 43 := by
        refine sum_le_sum fun m hm ↦ ?_
        rw [pow_one]
        refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun n _ ↦ by positivity)
        have hm' : (m : ℝ) ≤ 299 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hm)
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h1 : (2 * (m : ℝ) + 2) * π ≤ 600 * 3.1416 := by
          have := mul_le_mul (by linarith : 2 * (m : ℝ) + 2 ≤ 600) hpi.le pi_pos.le (by norm_num)
          linarith
        norm_num at h1 ⊢
        linarith
    _ = 43 * ((∑ m ∈ range 300, ∑ n ∈ range 150, |(qNum s m n : ℝ)|) / 2 ^ 128) := by
        rw [← sum_mul, sum_div]
        simp only [sum_div]
        ring
    _ ≤ 43 * ((12 * 2 ^ 128) / 2 ^ 128) := by gcongr
    _ = 516 := by norm_num

/-- The remainder constant of the composite rule with `24` panels. -/
theorem remainder_constant_le :
    24 * ((32 / 24 / 2 : ℝ) ^ 2 * (32 ^ 2 * 513 * 516) * (1 / 10 ^ 29) +
      (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * ((32 ^ 2 * 513 * (6 * 10 ^ 98)) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ 1 / 2 ^ 44 := by
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  rw [hf]
  norm_num

/-! ### The entry bound -/

/-- Each closed panel of the 24-panel partition lies inside `[0,32]`, so derivative bounds on the
full radius interval apply throughout that panel. -/
theorem panelPoint_mem {p : ℕ} (hp : p < 24) {z : ℝ}
    (hz : z ∈ Set.Icc (CAS.Continuum.HermiteRule.panelPoint 0 32 24 p)
      (CAS.Continuum.HermiteRule.panelPoint 0 32 24 (p + 1))) :
    z ∈ Set.Icc (0 : ℝ) 32 := by
  unfold CAS.Continuum.HermiteRule.panelPoint at hz
  have hp' : ((p : ℕ) : ℝ) + 1 ≤ 24 := by exact_mod_cast hp
  constructor
  · have := hz.1
    have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith
  · have := hz.2
    push_cast at this
    nlinarith

/-- **Entry bound of a block.** For checked angular rows, node factors within `δ`, `δ'` of the
radial factors in units of the frame weights `κ`, `κ'`, magnitudes `μ`, `μ'`, the sum `Γ` of the
absolute node weights, amplitude bounds `a`, `a'` and rates summing to at most `25 / 2`, the
pairing of the two modes is `2π κ κ' blockExact / 2 ^ 144` up to
`2π |κ κ'| ((δ (μ' + δ') + μ δ') (Γ + 3072 ε) + 3072 ε μ μ' + a a' / 2 ^ 44)`,
`ε = 900 / 2 ^ 48`. -/
theorem integral_block_entry_le {G G' : ModeGroup} {nodeRow : ℕ → ℕ → ℕ → ℕ} {x y : ℕ}
    {α α' κ κ' δ δ' μ μ' Γ AQ AQ' : ℝ}
    (hP : BasisParameters G.kind G.degree α) (hP' : BasisParameters G'.kind G'.degree α')
    (hl : G.degree < 100) (hl' : G'.degree < 100) (hang : blockAngularCheck G G' = true)
    (hA : ∀ k < 768, ∀ j < fpCount G.kind G'.kind, |basisFrameRadial 32 G.kind G.degree α
      (nodeR k) (fpI G.kind G'.kind j) - κ * rowFactor nodeRow G G' x k j| ≤ |κ| * δ)
    (hB : ∀ k < 768, ∀ j < fpCount G.kind G'.kind, |basisFrameRadial 32 G'.kind G'.degree α'
      (nodeR k) (fpJ G.kind G'.kind j) - κ' * colFactor nodeRow G G' y k j| ≤ |κ'| * δ')
    (hμ : ∀ k < 768, ∀ j < fpCount G.kind G'.kind, |rowFactor nodeRow G G' x k j| ≤ μ)
    (hμ' : ∀ k < 768, ∀ j < fpCount G.kind G'.kind, |colFactor nodeRow G G' y k j| ≤ μ')
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hΓ : ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind), |weightReal G G' k j| ≤ Γ)
    (hamp : ∑ i, basisRadialAmplitude G.kind G.degree α i ≤ |κ| * AQ)
    (hamp' : ∑ i, basisRadialAmplitude G'.kind G'.degree α' i ≤ |κ'| * AQ')
    (hrate : basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α' ≤ 25 / 2) :
    |(∫ z in Metric.ball (0 : ℝ^3) 32, ⟪besselBasis 32 G.kind G.degree α z,
        publishedCompensation.cartesianOperator z (besselBasis 32 G'.kind G'.degree α' z)⟫) -
        2 * π * (κ * κ' * ((blockExact nodeRow G G' (blockAngularRows G G') x y : ℝ) / 2 ^ 144))| ≤
      2 * π * (|κ * κ'| * ((δ * (μ' + δ') + μ * δ') * (Γ + 3072 * (900 / 2 ^ 48)) +
        3072 * (900 / 2 ^ 48) * (μ * μ') + AQ * AQ' / 2 ^ 44)) := by
  set f := compensationRadialFunction publishedCompensation G.kind G.degree α G'.kind G'.degree α'
  set ε : ℝ := 900 / 2 ^ 48 with hε
  set S : ℕ → ℝ := fun k ↦ ∑ j ∈ range (fpCount G.kind G'.kind),
    weightReal G G' k j * rowFactor nodeRow G G' x k j * colFactor nodeRow G G' y k j
  set E : ℕ → ℝ := fun k ↦ ∑ j ∈ range (fpCount G.kind G'.kind), |κ * κ'| *
    ((δ * (μ' + δ') + μ * δ') * (|weightReal G G' k j| + ε) + μ * μ' * ε)
  set yv : ℕ → Fin 32 → ℝ := fun p i ↦ κ * κ' * S (32 * p + i) / (32 / 24 / 2 * radialRule.weight i)
  set ev : ℕ → Fin 32 → ℝ := fun p i ↦ E (32 * p + i) / (32 / 24 / 2 * radialRule.weight i)
  set c0 : ℝ := 32 ^ 2 * (|κ| * AQ) * (|κ'| * AQ')
  have hc0 : 0 ≤ c0 := by
    have h1 := (sum_nonneg fun i _ ↦ basisRadialAmplitude_nonneg G.kind G.degree α i).trans hamp
    have h2 := (sum_nonneg fun i _ ↦ basisRadialAmplitude_nonneg G'.kind G'.degree α' i).trans
      hamp'
    positivity
  have hwpos : ∀ i : Fin 32, (0 : ℝ) < 32 / 24 / 2 * radialRule.weight i := fun i ↦ by
    have := radialRule_weight_pos i
    have : (0 : ℝ) < radialRule.weight i := by exact_mod_cast this
    positivity
  have hρ0 : 0 ≤ 2 / 32 + (basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α') := by
    have := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) G.degree α
    have := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) G'.degree α'
    positivity
  have hρ1 : 2 / 32 + (basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α') ≤
      201 / 16 := by linarith
  have hBd : ∀ p < 24, ∀ z ∈ Set.Icc (CAS.Continuum.HermiteRule.panelPoint 0 32 24 p)
      (CAS.Continuum.HermiteRule.panelPoint 0 32 24 (p + 1)),
      |iteratedDeriv (2 * 32) f z| ≤ c0 * 513 * (6 * 10 ^ 98) := fun p hp z hz ↦
    abs_iteratedDeriv_compensationRadialFunction_le hl hl' hang hamp hamp' (2 * 32)
      (fun s' ↦ remainderWeight_le s' hρ0 hρ1) (panelPoint_mem hp hz)
  have hDd : ∀ p < 24, ∀ z ∈ Set.Icc (CAS.Continuum.HermiteRule.panelPoint 0 32 24 p)
      (CAS.Continuum.HermiteRule.panelPoint 0 32 24 (p + 1)),
      |deriv f z| ≤ c0 * 513 * 516 := fun p hp z hz ↦ by
    rw [← iteratedDeriv_one]
    exact abs_iteratedDeriv_compensationRadialFunction_le hl hl' hang hamp hamp' 1
      (fun s' ↦ slopeWeight_le s' hρ1) (panelPoint_mem hp hz)
  have hyv : ∀ p < 24, ∀ i, |f (radialRule.panelNode 0 32 24 p i) - yv p i| ≤ ev p i := by
    intro p hp i
    have hk : 32 * p + i < 768 := by omega
    have hn := abs_node_sub_le hk hl hl' hang (hA _ hk) (hB _ hk) (hμ _ hk) (hμ' _ hk) hδ hδ'
    rw [← nodeR_eq p i]
    have hf : (32 / 24 / 2 * radialRule.weight i) * f (nodeR (32 * p + i)) =
        nodeWAt (32 * p + i) * ∑ i', ∑ j', basisFrameRadial 32 G.kind G.degree α
          (nodeR (32 * p + i)) i' *
            basisFrameRadial 32 G'.kind G'.degree α' (nodeR (32 * p + i)) j' *
              pairFactor G.kind G.degree G'.kind G'.degree i' j' (nodeR (32 * p + i)) := by
      simp only [f]
      rw [compensationRadialFunction_published, nodeWAt_eq]
      ring
    have hw := hwpos i
    have e : f (nodeR (32 * p + i)) - yv p i =
        ((32 / 24 / 2 * radialRule.weight i) * f (nodeR (32 * p + i)) - κ * κ' * S (32 * p + i)) /
          (32 / 24 / 2 * radialRule.weight i) := by
      simp only [yv]
      rw [sub_div, mul_div_cancel_left₀ _ hw.ne']
    rw [e, hf, abs_div, abs_of_pos hw]
    exact div_le_div_of_nonneg_right hn hw.le
  have hmem := integral_ball_inner_besselBasis_cartesianOperator_mem publishedCompensation
    radialRule radialRule_valid (P := 24) (by norm_num) hP hP'
    (fun _ ↦ c0 * 513 * (6 * 10 ^ 98)) (fun _ ↦ c0 * 513 * 516) hBd hDd yv ev hyv
  have hV : ballQuadratureValue radialRule 32 24 yv =
      κ * κ' * ((blockExact nodeRow G G' (blockAngularRows G G') x y : ℝ) / 2 ^ 144) := by
    unfold ballQuadratureValue
    simp only [Nat.cast_ofNat]
    have h1 : ∀ p ∈ range 24, (32 : ℝ) / 24 / 2 * ∑ i, (radialRule.weight i : ℝ) * yv p i =
        ∑ i : Fin 32, κ * κ' * S (32 * p + i) := fun p _ ↦ by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      have hw0 : (radialRule.weight i : ℝ) ≠ 0 := by
        have := radialRule_weight_pos i
        have : (0 : ℝ) < radialRule.weight i := by exact_mod_cast this
        exact this.ne'
      simp only [yv]
      field_simp
    rw [sum_congr rfl h1, sum_panels_eq (fun k ↦ κ * κ' * S k) 24, ← mul_sum, blockExact_div]
  have hE : ∑ k ∈ range 768, E k ≤ |κ * κ'| * ((δ * (μ' + δ') + μ * δ') * (Γ + 3072 * ε) +
      3072 * ε * (μ * μ')) := by
    have hμ0 : 0 ≤ μ := (abs_nonneg _).trans (hμ 0 (by norm_num) 0 (by
      cases G.kind <;> cases G'.kind <;> simp [fpCount]))
    have hμ0' : 0 ≤ μ' := (abs_nonneg _).trans (hμ' 0 (by norm_num) 0 (by
      cases G.kind <;> cases G'.kind <;> simp [fpCount]))
    have hcount : fpCount G.kind G'.kind ≤ 4 := by
      cases G.kind <;> cases G'.kind <;> simp [fpCount]
    set a := δ * (μ' + δ') + μ * δ'
    have ha : 0 ≤ a := by positivity
    have e : ∑ k ∈ range 768, E k = |κ * κ'| * (a * (∑ k ∈ range 768, ∑ j ∈ range
        (fpCount G.kind G'.kind), |weightReal G G' k j|) +
          (768 * fpCount G.kind G'.kind : ℕ) * (a * ε + μ * μ' * ε)) := by
      calc ∑ k ∈ range 768, E k = ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
            (|κ * κ'| * a * |weightReal G G' k j| + |κ * κ'| * (a * ε + μ * μ' * ε)) := by
            simp only [E]
            exact sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ by ring
        _ = |κ * κ'| * a * (∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
            |weightReal G G' k j|) + ((768 * fpCount G.kind G'.kind : ℕ) : ℝ) *
              (|κ * κ'| * (a * ε + μ * μ' * ε)) := by
            simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
            push_cast
            ring
        _ = _ := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hc : ((768 * fpCount G.kind G'.kind : ℕ) : ℝ) ≤ 3072 := by
      have : 768 * fpCount G.kind G'.kind ≤ 3072 := by omega
      exact_mod_cast this
    have hε0 : 0 ≤ ε := by positivity
    have h1 : a * (∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
        |weightReal G G' k j|) ≤ a * Γ := mul_le_mul_of_nonneg_left hΓ ha
    have h2 : ((768 * fpCount G.kind G'.kind : ℕ) : ℝ) * (a * ε + μ * μ' * ε) ≤
        3072 * (a * ε + μ * μ' * ε) := mul_le_mul_of_nonneg_right hc (by positivity)
    nlinarith
  have hR : ∑ p ∈ range 24, ((32 / 24 / 2 : ℝ) ^ 2 * (c0 * 513 * 516) * radialRule.slopeMass +
      (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * (c0 * 513 * (6 * 10 ^ 98) / ((2 * 32).factorial : ℝ) *
        radialRule.nodalSquareIntegral)) ≤ |κ * κ'| * (AQ * AQ' / 2 ^ 44) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    have hs : (radialRule.slopeMass : ℝ) ≤ 1 / 10 ^ 29 := by
      have h := (Rat.cast_le (K := ℝ)).mpr radialRule_slopeMass_le
      push_cast at h
      exact h
    have hn : (radialRule.nodalSquareIntegral : ℝ) ≤ 17 / 10 ^ 20 := by
      have h := (Rat.cast_le (K := ℝ)).mpr radialRule_nodalSquareIntegral_le
      push_cast at h
      exact h
    have hc := remainder_constant_le
    have e : c0 = 32 ^ 2 * (|κ * κ'| * (AQ * AQ')) := by simp only [c0, abs_mul]; ring
    have hk : 0 ≤ |κ * κ'| * (AQ * AQ') := by
      have : 0 ≤ 32 ^ 2 * (|κ * κ'| * (AQ * AQ')) := e ▸ hc0
      linarith
    calc ((24 : ℕ) : ℝ) * ((32 / 24 / 2 : ℝ) ^ 2 * (c0 * 513 * 516) * radialRule.slopeMass +
          (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * (c0 * 513 * (6 * 10 ^ 98) /
            ((2 * 32).factorial : ℝ) * radialRule.nodalSquareIntegral))
        ≤ 24 * ((32 / 24 / 2 : ℝ) ^ 2 * (c0 * 513 * 516) * (1 / 10 ^ 29) +
          (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * (c0 * 513 * (6 * 10 ^ 98) /
            ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) := by
          push_cast
          gcongr
      _ = |κ * κ'| * (AQ * AQ') * (24 * ((32 / 24 / 2 : ℝ) ^ 2 * (32 ^ 2 * 513 * 516) *
          (1 / 10 ^ 29) + (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * ((32 ^ 2 * 513 * (6 * 10 ^ 98)) /
            ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20)))) := by rw [e]; ring
      _ ≤ |κ * κ'| * (AQ * AQ') * (1 / 2 ^ 44) := mul_le_mul_of_nonneg_left hc hk
      _ = _ := by ring
  have hErr : ballQuadratureError radialRule 32 24 (fun _ ↦ c0 * 513 * (6 * 10 ^ 98))
      (fun _ ↦ c0 * 513 * 516) ev ≤ |κ * κ'| * ((δ * (μ' + δ') + μ * δ') *
        (Γ + 3072 * ε) + 3072 * ε * (μ * μ') + AQ * AQ' / 2 ^ 44) := by
    unfold ballQuadratureError
    simp only [Nat.cast_ofNat]
    rw [sum_add_distrib]
    have h1 : ∑ p ∈ range 24, (32 : ℝ) / 24 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * ev p i =
        ∑ k ∈ range 768, E k := by
      have h1' : ∀ p ∈ range 24, (32 : ℝ) / 24 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * ev p i =
          ∑ i : Fin 32, E (32 * p + i) := fun p _ ↦ by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        have hw' : (0 : ℝ) < radialRule.weight i := by exact_mod_cast radialRule_weight_pos i
        rw [abs_of_pos hw']
        simp only [ev]
        field_simp
      rw [sum_congr rfl h1', sum_panels_eq E 24]
    rw [h1]
    refine (add_le_add hE hR).trans (le_of_eq ?_)
    ring
  obtain ⟨hlo, hhi⟩ := hmem
  rw [hV] at hlo hhi
  rw [abs_le]
  constructor <;> nlinarith [pi_pos, hErr]

end NavierStokes.Nonuniqueness.Ball
