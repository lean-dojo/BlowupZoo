/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.JointBalance

/-!
# Dependence of local fields on inactive angles

Estimates for the difference between a local field and the same field with its inactive angles
erased. `ShiftSmall` requires this difference to be of every order in the norm weighted by the time
envelope of the packet; `JetTrace` is the corresponding unweighted condition on the germs of three
scalar coefficients along the support. `ShiftSmall` is preserved by products with suitable
multipliers, sums, directional derivatives, angular means, oscillatory parts and mean-zero periodic
primitives. `ShiftSmall.solve` treats the scalar two-point problem with either endpoint convention
and gives the property for the solution and its first two time derivatives, without dividing by the
minimum of the envelope.

`Flow.temperatureGradient` recovers the temperature gradient from the acceleration tensor and the
stress matrix, and `actualControls` deduces that the coefficients and the driving factor of the
actual scalar amplitude equation belong to any class that contains the deformation tensor and the
stress matrix.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Freeze

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {S : Set P} {L : Hom P P} {T r E : ℝ} {u : Field (P × ℝ) T}

/-- Averaging over the active angle with the weight `s` on `[0, 1]`, that is `(p, z) ↦ ∫₀¹ s u (p, z
+ s) ds`, commutes with the composition of `u` with `(p, z) ↦ (L p, z)`, for every continuous linear
map `L` of the label space. -/
lemma mix_project (L : Hom P P) (u : Field (P × ℝ) T) :
    rampK.mix (u ∘ withAngle L) = (rampK.mix u) ∘ withAngle L := by
  funext p
  have e (s : ℝ) : withAngle L ((0:P),s) = ((0:P),s) := Prod.ext (map_zero L) rfl
  simp only [Kernel.mix,Function.comp_apply,map_add,e]

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Freeze

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Set Filter Scales CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} {S : Cover D} {L : D.Erasure}
    {φ : ℕ → Hom Plane ℝ} {y : (D.push φ).Fn}

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales CompactRepair.Paired Endpoint

variable {m : Horizon ℕ} {D : Deck m} {S : Cover D} {L : D.Erasure}
    {f g : D.Fn} {v y : D.J1} {K M r : ℕ → ℝ} {bc : Bool} {η : Bool}

/-- The weighted discrepancy condition for a scalar family `f`, a cover `S` and an erasure `L` of
inactive angles. For every real `a`, however negative, there are admissible radii and constants of
rate at most `a` such that eventually the difference `f i - f i ∘ L i` vanishes outside `S.set i`
and, after division by the time envelope `S.clock i`, has the Gevrey bound with this radius and
constant. -/
def ShiftSmall (S : Cover D) (L : D.Erasure) (f : D.Fn) :=
  ∀ a : ℝ, Gauge m a (fun i r e => Fast (S.set i) (S.clock i) r e (f i - f i ∘ L i))

/-- The bound defining `ShiftSmall` at one index survives decreasing the radius to a smaller
positive one and increasing the constant. -/
lemma ShiftSmall.flex (S : Cover D) (L : D.Erasure) (f : D.Fn) :
    Flexible (fun i r e => Fast (S.set i) (S.clock i) r e (f i - f i ∘ L i)) :=
  fun _ _ _ h _ _ i j k => (h.shrink i j).mono k

/-- A local family that eventually does not change under the erasure `L` satisfies `ShiftSmall`,
since the difference is eventually zero. -/
lemma FrozenLocal.shift (h : FrozenLocal S L f) : ShiftSmall S L f := by
  intro a
  have z : Cost m a 0 := fun _ _ => Eventually.of_forall fun _ =>
    (abs_zero (α:=ℝ)).le.trans (level_pos _ _ _).le
  refine ⟨_,_,Broad.constant m zero_lt_one,z,?_⟩
  filter_upwards [h.2] with i e
  rw [e,sub_self]
  exact Fast.zero zero_lt_one

/-- The weighted condition `ShiftSmall S L f` implies the unweighted condition `RapidTrace S L f`,
because the maximum of the time envelope has rate at most zero. -/
lemma ShiftSmall.trace (h : ShiftSmall S L f) : RapidTrace S L f := by
  intro a
  obtain ⟨_,_,b,d,l⟩ := h a
  refine ⟨_,_,b,S.small.mul_left d,?_⟩
  filter_upwards [l] with i v
  exact Freeze.Trace.of_bound _ (v.plain le_rfl)

/-- If `f` is local for `S` and satisfies `ShiftSmall`, the cover `S` is saturated for `L`, and `g`
has order zero (in either mode) and a rapidly small trace on `S`, then the product `f g` satisfies
`ShiftSmall`. -/
lemma ShiftSmall.product (i : Local S f) (j : ShiftSmall S L f)
    (p : Saturated S L) (k : Order D η 0 g) (z : RapidTrace S L g) :
    ShiftSmall S L (f*g) := by
  intro a
  obtain ⟨_,_,b,d,l⟩ := Gauge.pair (j a) (z a) (ShiftSmall.flex _ _ _) (RapidTrace.flex _ _ _)
  obtain ⟨_,_,b',d',l'⟩ := Gauge.pair i k (WeightedBound.flex _ _) (Checks.flex _ _ _)
  refine ⟨_,_,b.inf b',(d.mul_right d').plus (d'.mul_left d),?_⟩
  filter_upwards [l,l',p,(b.inf b').pos] with n u v w h
  obtain ⟨x,t,y⟩ := u.2
  have fast := v.1.fast.shrink h (min_le_right _ _)
  have e := pullFast _ w.1.small (fun q => (w.1.sat q).mp) fast
  have l := (u.1.shrink h (min_le_left _ _)).mul (v.2.mult.sup.shrink h (min_le_right _ _))
  have r := e.mul (t.shrink h (min_le_left _ _))
  have eq : (f*g) n - (f*g) n ∘ L n =
      (f n - f n ∘ L n)*g n + (f n ∘ L n)*x := by
    funext q
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Function.comp_apply]
    by_cases c : q ∈ S.set n
    · have h' : x q = g n q - g n (L n q) := (y q c).eq_of_nhds.symm
      rw [h']
      ring
    rw [fast.support q c,fast.support _ (mt (w.1.sat q).mp c)]
    ring
  rw [eq]
  exact l.add r

/-- The trace condition for a sequence of scalar triples `v`, here the coefficients of a scalar
second order equation. For every real `a` there are admissible radii and constants of rate at most
`a`, common to the three slots, such that eventually, for each slot, the difference between it and
its composition with `L i` coincides near every point of `S.set i` with a field having the Gevrey
bound in the sup norm. The time envelope does not enter. -/
def JetTrace (S : Cover D) (L : D.Erasure) (v : D.J1) :=
  ∀ a : ℝ, Gauge m a (fun i r e => Three (Freeze.Trace (S.set i) (L i) r e) (v i))

/-- If each of the three slots of `v` has a rapidly small trace on `S`, then `v` satisfies
`JetTrace`; the radii and constants can be chosen in common. -/
lemma JetTrace.combine (i : RapidTrace S L (fun n => (v n).1))
    (j : RapidTrace S L (fun n => (v n).2.1))
    (k : RapidTrace S L (fun n => (v n).2.2)) : JetTrace S L v := by
  intro a
  have x := Gauge.pair (j a) (k a) (RapidTrace.flex S L (fun n => (v n).2.1))
    (RapidTrace.flex S L (fun n => (v n).2.2))
  have r := Gauge.pair (i a) x (RapidTrace.flex S L (fun n => (v n).1))
    (fun n _ _ w _ _ b c d =>
      ⟨RapidTrace.flex S L (fun i => (v i).2.1) n _ _ w.1 _ _ b c d,
        RapidTrace.flex S L (fun i => (v i).2.2) n _ _ w.2 _ _ b c d⟩)
  exact Gauge.map r (Eventually.of_forall fun _ _ _ h => ⟨h.1,h.2.1,h.2.2⟩)

/-- The bound defining `JetTrace` at one index survives decreasing the radius to a smaller positive
one and increasing the constant. -/
lemma JetTrace.flex (S : Cover D) (L : D.Erasure) (v : D.J1) :
    Flexible (fun i r e => Three (Freeze.Trace (S.set i) (L i) r e) (v i)) := by
  intro n r u h s w a b c
  exact h.pass fun x => by
    obtain ⟨g,k,l⟩ := x
    exact ⟨g,(k.shrink a b).mono c,l⟩

/-- Propagation of the weighted discrepancy through the scalar equation. Let the cover `S` be
saturated for `L`, let the right side `f` be local for `S` and satisfy `ShiftSmall`, and let the
coefficients `v` satisfy `JetTrace`. Suppose that eventually `y` solves `ode v y = f` with the
endpoint conditions `Ends` of type `bc` (zero position at both ends for `true`, zero position and
velocity at the initial time for `false`), and that the hypotheses `ModeBound` of the weighted
scalar inverse hold at admissible radii with constants whose `modeCost` has rate at most zero. Then
for every real `a` the difference between `y` and `y ∘ L`, together with its first two time
derivatives, has the weighted Gevrey bound on `S` at admissible radii with constants of rate at most
`a`.

The discrepancy of the coefficients is needed only near the support and only in the sup norm, and
the proof does not divide by the minimum of the time envelope. -/
theorem ShiftSmall.solve (p : Saturated S L) (i : Local S f) (j : ShiftSmall S L f)
    (z : JetTrace S L v) (h : Broad m r)
    (k : Cost m 0 (fun n => modeCost (D.T n) (K n) (M n)))
    (d : ∀ᶠ n in m.along, Ends (D.ht n) bc (y n) ∧ ode (v n) (y n) = f n ∧
      ∃ B, ∃ U : D.P n → Transverse.Datum (D.T n) (K n) bc,
        ModeBound (S.set n) (S.clock n) (r n) B (M n) (v n) U) :
    ∀ a : ℝ, Gauge m a (fun n s e => FastJet (S.set n) (S.clock n) s e
      (y n - CompactRepair.Paired.project (L n) (y n))) := by
  intro a
  obtain ⟨_,_,b,c,l⟩ := Gauge.pair (j a) (z a) (ShiftSmall.flex _ _ _) (JetTrace.flex _ _ _)
  obtain ⟨_,_,b',c',l'⟩ := Gauge.fit i h (WeightedBound.flex _ _)
  have price := k.mul_left (c.plus (((Growth.num _ _ 3).mul_left c).mul_right (k.mul c')))
  refine ⟨_,_,b.inf b',price,?_⟩
  filter_upwards [p,d,l,l',(b.inf b').pos] with n w x u v' t
  obtain ⟨a,o,B,U,b₀⟩ := x
  have b₁ := b₀.shrink t ((min_le_right _ _).trans v'.2)
  rw [(answer_spec (D.ht n) b₁.data _).2.2 _ a o]
  exact w.1.resolve b₁ (JetTrace.flex S L v n _ _ u.2 _ _ t (min_le_left _ _) le_rfl)
    (v'.1.fast.shrink t (min_le_right _ _)) (u.1.shrink t (min_le_left _ _))

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales CompactRepair.Paired Endpoint

variable {m : Horizon ℕ} {D : Deck m} {S : Cover D} {L : D.Erasure}
    {f g : D.Fn} {v : D.J1} {φ : ℕ → Hom Plane ℝ} {y : (D.push φ).Fn}

/-- If `f` has a rapidly small trace on `S` under `L`, then its lift, constant in one new angle, has
a rapidly small trace on the lifted cover under the erasure that keeps the new angle and applies `L`
to the old labels. -/
lemma RapidTrace.up (t : RapidTrace S L f) (φ : ℕ → Hom Plane ℝ) :
    RapidTrace (S.push φ) (keepActive L φ) (raiseFn (D:=D) φ f) := by
  intro a
  apply Gauge.map (t a)
  apply Eventually.of_forall
  intro i r u z
  exact z.lift (ContinuousLinearMap.fst ℝ (D.P i) ℝ) (Freeze.withAngle (L i))
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun p => (le_max_left _ _).trans_eq (one_mul _).symm))
    (fun _ j => j.1) (fun _ => rfl)

/-- If `f` satisfies `ShiftSmall`, then its lift, constant in one new angle, satisfies `ShiftSmall`
for the lifted cover and the erasure that keeps the new angle and applies `L` to the old labels. -/
lemma ShiftSmall.up (t : ShiftSmall S L f) (φ : ℕ → Hom Plane ℝ) :
    ShiftSmall (S.push φ) (keepActive L φ) (raiseFn (D:=D) φ f) :=
  fun a => Gauge.map (t a) (Eventually.of_forall fun _ _ _ k => k.up)

/-- The sum of two families that satisfy `ShiftSmall` for the same cover and erasure satisfies
`ShiftSmall`. -/
lemma ShiftSmall.add (t : ShiftSmall S L f) (w : ShiftSmall S L g) :
    ShiftSmall S L (f+g) := by
  intro a
  apply Gauge.combine (t a) (w a) (ShiftSmall.flex _ _ _) (ShiftSmall.flex _ _ _)
    (· + ·) (fun _ _ v k => v.plus k)
  intro i r u v h k
  have z : (f+g) i - (f+g) i ∘ L i = (f i-f i ∘ L i) + (g i-g i ∘ L i) := by
    funext p
    simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply]
    abel
  rw [z]
  exact h.add k

/-- If for every real `a` the difference between a scalar triple `v` and its composition with `L`
has the weighted Gevrey bound in all three slots at admissible radii with constants of rate at most
`a`, then each of the three slots of `v` satisfies `ShiftSmall`. -/
lemma ShiftSmall.parts (t : ∀ a : ℝ, Gauge m a (fun n s e =>
      FastJet (S.set n) (S.clock n) s e (v n - CompactRepair.Paired.project (L n) (v n)))) :
    ShiftSmall S L (fun n => (v n).1) ∧ ShiftSmall S L (fun n => (v n).2.1) ∧
      ShiftSmall S L (fun n => (v n).2.2) :=
  ⟨fun a => Gauge.map (t a) (Eventually.of_forall fun _ _ _ h => h.a),
    fun a => Gauge.map (t a) (Eventually.of_forall fun _ _ _ h => h.b),
    fun a => Gauge.map (t a) (Eventually.of_forall fun _ _ _ h => h.c)⟩

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} {S : Cover D} {L : D.Erasure}
    {f : D.Fn} {φ : ℕ → Hom Plane ℝ} {y : (D.push φ).Fn}

private lemma weightedAngles {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {W : Set P} {M : Hom P P} {T r E : ℝ} {u : Field (P × ℝ) T} {ρ : Clock T}
    (c : Continuous u) (d : Fast (tube W) ρ r E (u - u ∘ Freeze.withAngle M)) :
    Fast W ρ r E (mean u - mean u ∘ M) ∧
    Fast (tube W) ρ r (2*E) (osc u - osc u ∘ Freeze.withAngle M) ∧
    Fast (tube W) ρ r (2*E) (prim u - prim u ∘ Freeze.withAngle M) := by
  have k := c.comp (Freeze.withAngle M).continuous
  have l := d.mean
  have m := d.osc
  have n := d.prim
  rw [mean_sub c k] at l
  rw [osc_sub c k] at m
  rw [prim_sub c k] at n
  simp only [prim,Freeze.mix_project] at n
  exact ⟨l,m,n⟩

/-- Let `y` be a family with one active angle that is local for the lifted cover and satisfies
`ShiftSmall` for the erasure that keeps this angle. Then its mean over one period of the angle
satisfies `ShiftSmall` on the old deck, and its oscillatory part and its mean-zero periodic
primitive satisfy `ShiftSmall` on the deck with the angle. -/
theorem ShiftSmall.angular (loc : Local (S.push φ) y)
    (h : ShiftSmall (S.push φ) (keepActive L φ) y) :
    ShiftSmall S L (fun i => Fiber.mean (y i)) ∧
    ShiftSmall (S.push φ) (keepActive L φ) (fun i => Fiber.osc (y i)) ∧
    ShiftSmall (S.push φ) (keepActive L φ) (fun i => Fiber.prim (y i)) := by
  obtain ⟨_,_,_,_,a⟩ := loc
  refine ⟨?_,?_,?_⟩ <;> intro c <;> obtain ⟨_,_,b,d,e⟩ := h c
  · refine ⟨_,_,b,d,?_⟩
    filter_upwards [a,e] with i v k
    exact (weightedAngles (W:=S.set i) (M:=L i) v.fast.reg.continuous k).1
  · refine ⟨_,_,b,(Growth.num _ _ 2).mul_left d,?_⟩
    filter_upwards [a,e] with i v k
    exact (weightedAngles (W:=S.set i) (M:=L i) v.fast.reg.continuous k).2.1
  refine ⟨_,_,b,(Growth.num _ _ 2).mul_left d,?_⟩
  filter_upwards [a,e] with i v k
  exact (weightedAngles (W:=S.set i) (M:=L i) v.fast.reg.continuous k).2.2

/-- Let `f` be local for a cover `S` that is saturated for `L`, and let `f` satisfy `ShiftSmall`. If
the label directions `w n` have norms of rate at most zero, then the directional derivatives of `f`
along `w` satisfy `ShiftSmall`. -/
lemma ShiftSmall.col (h : ShiftSmall S L f) (p : Saturated S L) (l : Local S f)
    {w : D.Dir} (d : Cost m 0 (fun n => ‖w n‖)) :
    ShiftSmall S L (fun n => column (w n) (f n)) := by
  intro a
  obtain ⟨_,_,b,j,t⟩ := h a
  have c := d.mul_left (b.tax.mul_left j)
  refine ⟨_,_,b.half,c.plus c,?_⟩
  filter_upwards [p,l.energy.reg,t] with i q r v
  have x := v.halfColumn (S.closed i) (w i) le_rfl
  rw [col_sub _ r (r.comp (L i).contDiff)] at x
  have y := x.sub (pullFast (L i) q.1.small (fun p => (q.1.sat p).mp) x)
  have e : column (w i) (f i ∘ L i) ∘ L i = column (w i) (f i ∘ L i) := by
    rw [column_pull r]
    exact funext fun p => congrArg (column (L i (w i)) (f i)) (q.1.twice p)
  change Fast _ _ _ _ (_ - (column (w i) (f i) ∘ L i -
    column (w i) (f i ∘ L i) ∘ L i)) at y
  rwa [e,sub_sub_sub_cancel_right] at y

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales CompactRepair.Paired

variable {m : Horizon ℕ} {D : Deck m} {S R : Cover D} {L M : D.Erasure}
    {φ ψ : ℕ → Hom Plane ℝ} {y : (D.push φ).Fn} {v : (D.push ψ).Fn}

/-- Let `y` be a family depending on the first new angle that is local for the lifted cover `S` and
has a rapidly small trace under the erasure that keeps this angle. If `S` and `R` are saturated for
`L` and `M` and are eventually disjoint, then the lift of `y`, constant in the second new angle,
belongs to the energy version of the paired class over any class `C`. -/
lemma Local.pairedLeft (l : Local (S.push φ) y)
    (r : RapidTrace (S.push φ) (keepActive L φ) y)
    (C : Space D) (p : Saturated S L) (q : Saturated R M)
    (z : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) (ψ : ℕ → Hom Plane ℝ) :
    InSpace (paired C p q φ ψ) true (raiseFn (D:=D.push φ) ψ y) := by
  refine ⟨⟨(l.raised C true).up (R.push φ) ψ,?_⟩,
    RapidTrace.off (q.right φ ψ) ((disjointPair z φ ψ).mono fun _ i => i.symm) (l.up ψ)⟩
  intro a
  apply Gauge.map (r a)
  apply Eventually.of_forall
  intro i s e k
  exact k.lift (ContinuousLinearMap.fst ℝ (D.P i × ℝ) ℝ) (Layer.leftProjection (L i))
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun x => (le_max_left _ _).trans_eq (one_mul _).symm))
    (fun _ j => j.1) (fun _ => rfl)

/-- Let `v` be a family depending on the second new angle that is local for the lifted cover `R` and
has a rapidly small trace under the erasure that keeps this angle. If `S` and `R` are saturated for
`L` and `M` and are eventually disjoint, then the family `v`, extended to be constant in the first
new angle, belongs to the energy version of the paired class over any class `C`. -/
lemma Local.pairedRight (l : Local (R.push ψ) v)
    (r : RapidTrace (R.push ψ) (keepActive M ψ) v)
    (C : Space D) (p : Saturated S L) (q : Saturated R M)
    (z : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) (φ : ℕ → Hom Plane ℝ) :
    InSpace (paired C p q φ ψ) true (liftRight D φ ψ v) := by
  have h := l.right φ
  refine ⟨⟨h.raised (Phase.raised C S φ) true,RapidTrace.off (p.left φ ψ) (disjointPair z φ ψ) h⟩,
    ?_⟩
  intro a
  apply Gauge.map (r a)
  apply Eventually.of_forall
  intro i s e k
  exact k.lift (Layer.keepRight (D.P i)) (Layer.rightProjection (M i))
    Layer.norm_keepRight (fun _ j => ⟨j.1.1,j.2⟩) (fun _ => rfl)

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales CompactRepair.Paired Endpoint

variable {m : Horizon ℕ} {D : Deck m} {S : Cover D} {L : D.Erasure}
    {f : D.Fn} {v : D.J1} {K M r : ℕ → ℝ} {bc : Bool}

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales CompactRepair.Paired Endpoint

variable {m : Horizon ℕ} {D : Deck m} {C : Space D} {S R : Cover D} {L M : D.Erasure}
    {J : D.J4} {F : D.F4} {x : D.F2} {n : ℕ → Plane} {f : D.Fn} {v : D.J1}

/-- If the tensors `J` and the stress matrices `F` belong to the multiplier version of `C`, and
eventually the third matrix of `J` minus `F` has first row zero and second row `x`, then `x` belongs
to the multiplier version of `C`. For `J = (1 + D X, D X_t, D X_tt)` and `F = D (X_tt - (0, θ))` the
vector `x` is the temperature gradient. -/
lemma Flow.temperatureGradient (a : Flow C J) (b : Coef C F)
    (j : ∀ᶠ i in m.along, tangent (J i) (F i) (x i)) : Part C false x :=
  (a.c.y.sub b.y).congr (j.mono fun _ t => congrArg Prod.snd t)

/-- If the tensors `J = (F, F_t, F_tt)` belong to the multiplier version of `C` and the covectors `n
i` have norms of rate at most zero, then the vector triples `(F n^⊥, F_t n^⊥, F_tt n^⊥)`, with `n^⊥
= (-n₂, n₁)`, belong to the multiplier version of `C`. -/
lemma Flow.branchVector (a : Flow C J) (b : Cost m 0 (fun i => ‖n i‖)) :
    Curve C false (fun i => branch (J i) (n i)) := by
  have e := (Part.face C (n:=n) b).perp
  exact ⟨a.a.times e,a.b.times e,a.c.times e⟩

/-- If the tensors `J` and the vector fields `x` belong to the multiplier version of `C` and the
covectors `n i` have norms of rate at most zero, then the coefficient triples `(-β w₂, w' · w + w ·
w', w · w)` belong to the multiplier version of `C`. Here `w = F n^⊥` with `F` the first matrix of
`J`, `w'` is the same expression with the second matrix, and `β = -x · n^⊥`. -/
lemma Flow.pitchJet (a : Flow C J) (b : Part C false x) (c : Cost m 0 (fun i => ‖n i‖)) :
    Trio C false (fun i => Fiber.pitchJet (J i) (x i) (n i)) := by
  have u := a.branchVector (n:=n) c
  have v := (b.pair (Part.face C (n:=n) c).perp).neg
  exact ⟨(v.mul u.a.y).neg,(u.b.pair u.a).add (u.a.pair u.b),u.a.pair u.a⟩

/-- If members of the class `C` have rapidly small traces on the two covers `S` and `R` under the
erasures `L` and `M`, then every sequence of scalar triples in the multiplier version of `C`
satisfies `JetTrace` for `S` and `L` and for `R` and `M`. -/
lemma Traced.jet (t : Traced C S R L M) (b : Trio C false v) :
    JetTrace S L v ∧ JetTrace R M v :=
  ⟨JetTrace.combine (t b.a).1 (t b.b).1 (t b.c).1,
   JetTrace.combine (t b.a).2 (t b.b).2 (t b.c).2⟩

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Filter Set Scales Phase Endpoint

variable {s : Start} {a : State s} {T : ℝ}

namespace Insertion

variable (z : Insertion a)

/-- Let `z` be the insertion data over the stage `a`, whose beam is built for the solution
translated by the label of `(1,1)`. Translating back by the opposite label, the coefficient triple
of the beam equals `pitchJet` of the deformation tensor and the temperature gradient of the
untranslated solution in the direction `a.dir`, and the horizontal ray component equals the second
component of `F n^⊥`, with `F` the deformation gradient, `n = a.dir` and `n^⊥ = (-n₂, n₁)`. All
fields are taken on `[0, a.endTime]`. -/
lemma uncentered :
    (on3 (offset (-(a.ι core))) z.beam.coeff =
      pitchJet (frames a.ι a.path0) (grad a.ι a.temp0) a.dir) ∧
    (offset (-(a.ι core)) z.beam.horizontal = (branch (frames a.ι a.path0) a.dir).1.2) := by
  let w := a.ι core
  have j : frames a.ι a.path = on3 (slides w) (frames a.ι a.path0) :=
    Prod.ext (Raw.shiftFrame a.ι w a.path0.1)
      (Prod.ext (Raw.shiftD a.ι w a.path0.2.1) (Raw.shiftD a.ι w a.path0.2.2))
  have u : grad a.ι a.temp = slide w (grad a.ι a.temp0) :=
    Prod.ext (Raw.shiftColumn w _ _) (Raw.shiftColumn w _ _)
  have e (f : Field a.P a.endTime) : offset (-w) (offset w f) = f := by
    funext p
    unfold offset
    rw [add_assoc,neg_add_cancel,add_zero]
  rw [z.res.pitchJet,z.res.toTracks.x,j,u]
  let x := pitchJet (frames a.ι a.path0) (grad a.ι a.temp0) a.dir
  exact ⟨Prod.ext (e x.1) (Prod.ext (e x.2.1) (e x.2.2)),
    e (branch (frames a.ι a.path0) a.dir).1.2⟩

/-- The two identities of `Insertion.uncentered` after restriction to a shorter interval `[0, T]`
with `T ≤ a.endTime`: the translated coefficient triple of the beam and its translated horizontal
component are given by the deformation tensor and the temperature gradient of the stage restricted
to `[0, T]`. -/
lemma actualPitch (l : T ≤ a.endTime) :
    cutJ l (on3 (offset (-(a.ι core))) z.beam.coeff) =
      pitchJet (frames a.ι (cutB (l.trans a.valid) a.X))
        (grad a.ι (Fiber.cut (l.trans a.valid) a.θ)) a.dir ∧
    Fiber.cut l (offset (-(a.ι core)) z.beam.horizontal) =
      (branch (frames a.ι (cutB (l.trans a.valid) a.X)) a.dir).1.2 := by
  have u : frames a.ι (cutB (l.trans a.valid) a.X) = cutT l (frames a.ι a.path0) :=
    cut_frames a.original.energy.nice _ _
  have v : grad a.ι (Fiber.cut (l.trans a.valid) a.θ) = cutV l (grad a.ι a.temp0) :=
    cut_grad a.original.heat.smooth _ _
  rw [z.uncentered.1,z.uncentered.2,u,v]
  exact ⟨rfl,rfl⟩

end Insertion

namespace Start

variable (s : Start) (k : ℕ) {T : ℕ → ℝ} (ht : ∀ i, 0 < T i)
    (l : ∀ i, T i ≤ (s.old k i).endTime)

/-- At every depth `k` the norms of the directions `n` chosen at the stages `s.old k i` have growth
rate at most zero at index 19. -/
lemma directionPrice : Cost s.horizon 0 (fun i => ‖(s.old k i).dir‖) := by
  apply ((s.oldLevel k 12 1).up (by decide : 12<19)).via
  filter_upwards with i
  let a := s.old k i
  exact ⟨norm_nonneg _, (a.c.direction_norm (track a.pos a.ι a.temp a.path)).trans
      (a.real 0 (clampTime a.pos a.c.t)).frame⟩

/-- The coefficient triple of the scalar amplitude equation at depth `k`: the coefficients of the
beam inserted at the stage `s.old k i`, translated by minus the label of `(1,1)` and restricted to
the interval `[0, T i]`. -/
def actualCoeff : (s.atDepth k ht).J1 := fun i =>
  let a := s.old k i
  cutJ (l i) (on3 (offset (-(a.ι core))) a.add.beam.coeff)

/-- The factor multiplying the temperature amplitude in the scalar equation at depth `k`: the
horizontal ray component of the beam inserted at the stage `s.old k i`, translated by minus the
label of `(1,1)` and restricted to `[0, T i]`. -/
def actualDrive : (s.atDepth k ht).Fn := fun i =>
  let a := s.old k i
  Fiber.cut (l i) (offset (-(a.ι core)) a.add.beam.horizontal)

variable {s k ht l}

/-- Let `0 < T i` with `T i` at most the end time of `s.old k i`. If a class `C` contains, in its
multiplier version, the exact deformation tensors and stress matrices of depth `k` on `[0, T i]`,
then it also contains, in the multiplier version, the coefficient triples `s.actualCoeff k` and the
factors `s.actualDrive k` of the scalar amplitude equation. -/
theorem actualControls {C : Space (s.atDepth k ht)}
    (a : Phase.Flow C (fun i =>
      frames (P:=(s.old k i).P) (T:=T i) (s.old k i).ι
      (cutB ((l i).trans (s.old k i).valid) (s.old k i).X)))
    (b : Coef C (fun i => D (P:=(s.old k i).P) (T:=T i) (s.old k i).ι
      (net (Fiber.cut ((l i).trans (s.old k i).valid)
      (s.old k i).θ) (cutB ((l i).trans (s.old k i).valid) (s.old k i).X)))) :
    Trio C false (s.actualCoeff k ht l) ∧ InSpace C false (s.actualDrive k ht l) := by
  let x : (s.atDepth k ht).F2 := fun i =>
    grad (P:=(s.old k i).P) (T:=T i) (s.old k i).ι
      (Fiber.cut ((l i).trans (s.old k i).valid) (s.old k i).θ)
  let n := fun i => (s.old k i).dir
  have u := a.temperatureGradient (x:=x) b (Eventually.of_forall fun i =>
    ((s.old k i).mat.cut (ht i) ((l i).trans (s.old k i).valid)).sheet.tangent)
  have e := a.pitchJet (n:=n) u (s.directionPrice k)
  have h := (a.branchVector (n:=n) (s.directionPrice k)).a.y
  have d (i : ℕ) := ((s.old k i).add.actualPitch (l i)).1.symm
  exact ⟨⟨e.a.congr (Eventually.of_forall fun i => congrArg Prod.fst (d i)),
    e.b.congr (Eventually.of_forall fun i => congrArg (fun j => j.2.1) (d i)),
    e.c.congr (Eventually.of_forall fun i => congrArg (fun j => j.2.2) (d i))⟩,
    h.congr (Eventually.of_forall fun i => ((s.old k i).add.actualPitch (l i)).2.symm)⟩

end Start

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Balance

noncomputable section

open Endpoint Set Split

open scoped RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {T μ δ : ℝ} {ht : 0<T}
    {J : Tensor P T} {C : Mat P T} {V : Body P T} {x : Vec P T}
    {A B : Set P}
    {X Y U W : Body (P × ℝ) T} {u v : Vec (P × ℝ) T}

/-- The combined remedy of two packets and its balance. Let `A` and `B` be disjoint, let the scenes
of `a` and `b` agree with the old data outside `A` and `B`, and let each packet have a `Remedy` on
its own one-angle deck, with the same relative size `μ`, for its transverse shift and its axial
term. Then the sums of the lifted remedies form a `Remedy` on the deck with both angles. Moreover
the joint principal operator applied to the lift of `V` plus the two lifted shifts, minus the joint
load `loadPair a b x`, equals the lift of the old residual `linear J C V - (x + a.load + b.load)`
plus the two lifted axial terms. -/
theorem localPair (a b : Branch J C) (s : Disjoint A B)
    (h : a.localOn A V) (i : b.localOn B V)
    (x : Vec P T)
    (r : Remedy (tower ι a.n δ) (liftAnchor π) ht μ X (a.shift V) U (a.axial V) u)
    (t : Remedy (tower ι b.n δ) (liftAnchor π) ht μ Y (b.shift V) W (b.axial V) v)
    :
    let l := leftDrop ι {0} a.n b.n δ
    let m := rightDrop ι {0} a.n b.n δ
    let N := l.body (a.shift V) + m.body (b.shift V)
    let f := l.vec (a.axial V) + m.vec (b.axial V)
    Remedy (tower (tower ι a.n δ) b.n δ) (liftAnchor (liftAnchor π)) ht μ
      (l.body X + m.body Y) N (l.body U + m.body W) f (l.vec u + m.vec v) ∧
    linear (together a b V).1 (together a b V).2.1 (upB (upB V) + N) - loadPair a b x =
      upV (upV (linear J C V - (x+a.load+b.load))) + f := by
  intro l m N f
  have c := (r.drop (π':=liftAnchor (liftAnchor π)) l (fun _ => rfl)).add
    (t.drop m (fun _ => rfl))
  have e : (together a b V).2.2 =
      upB (upB V) + (l.body (a.shift V) + m.body (b.shift V)) := by
    change upB (upB V) + l.body (a.shift V) + (upB (upB V) + m.body (b.shift V))
        - upB (upB V) = _
    abel
  refine ⟨c,?_⟩
  change linear _ _ (upB (upB V) + (l.body (a.shift V) + m.body (b.shift V))) - _ = _
  rw [←e]
  have p := pairedPrincipal s a b V x h i
  rw [add_assoc (liftV oldDrop (linear J C V - (x+a.load+b.load)))] at p
  exact p

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Balance
