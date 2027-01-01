/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Reflection

/-!
# Reflection symmetry of the Newton iteration

The Newton scheme for the material equations preserves reflection symmetry. A lifted reflection acts
on displacement triples by `Lift.body` and on the temperature by composition and the sign `sy m`, so
that symmetric temperatures are odd under the reflection across the wall and even under the
reflection across the vertical axis. Under this action the deformation matrix, the net force, the
flux and the momentum error transform covariantly (`mat_frame`, `vec_net`, `flux`, `error_update`).
If the trial, its two defects and the temperature are invariant, then so are one correction
(`hop_fixed`), all rounds (`rounds_fixed`) and the limiting exact solution (`output_fixed`). The
argument uses uniqueness for the mixed Jacobi problem and pointwise convergence of the rounds.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Mirror.Lift

noncomputable section

open Endpoint Filter Topology Set

open scoped ContDiff

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m : Axis} {ι : Hom Plane P} {π : Hom P Plane}
  {T A K B r s t ξ M e : ℝ} {ht : 0<T} {f θ : Field P T}
  {F G L C : Mat P T} {x y z u E : Vec P T} {X U V W Z : Body P T}
  (l : Lift m ι π)

/-- The action of the lifted reflection on a triple of vector fields, usually displacement, velocity
and acceleration: `Lift.vec` applied to each of the three. -/
def body (X : Body P T) : Body P T := on3 l.vec X

/-- The action on triples of vector fields is additive. -/
lemma body_sum (X W : Body P T) : l.body (X+W) = l.body X + l.body W :=
  Prod.ext (l.vec_add _ _) (Prod.ext (l.vec_add _ _) (l.vec_add _ _))

/-- The action on triples of vector fields respects differences. -/
lemma body_diff (X W : Body P T) : l.body (X-W) = l.body X - l.body W :=
  Prod.ext (l.vec_sub _ _) (Prod.ext (l.vec_sub _ _) (l.vec_sub _ _))

/-- For a smooth scalar field `f`, the derivative of `f ∘ l` in the direction `ι ex` is `sx m` times
the composition of `∂₁ f` with `l`. -/
lemma reflect_x (hf : Reg f) :
    column (ι ex) (l.field f) = sx m • l.field (column (ι ex) f) := by
  rw [field,column_pull hf,l.phys,on_ex,map_smul]
  funext p
  exact map_smul (fderiv ℝ f (l.label p)) _ _

/-- For a smooth scalar field `f`, the derivative of `f ∘ l` in the direction `ι ey` is `sy m` times
the composition of `∂₂ f` with `l`. -/
lemma reflect_y (hf : Reg f) :
    column (ι ey) (l.field f) = sy m • l.field (column (ι ey) f) := by
  rw [field,column_pull hf,l.phys,on_ey,map_smul]
  funext p
  exact map_smul (fderiv ℝ f (l.label p)) _ _

/-- For a smooth vector field `x`, the image of the Jacobian matrix `D ι x` under the action on
matrices is the Jacobian matrix of the image of `x`. -/
lemma mat_grad (h : Good x) : l.mat (D ι x) = D ι (l.vec x) := by
  cases m <;> simp [mat,vec,D,grad,dx,dy,sx,sy,col_neg,
    reflect_x l h.x,reflect_x l h.y,reflect_y l h.x,reflect_y l h.y]

/-- For a smooth displacement `x`, the image of the deformation matrix `1 + D ι x` is the
deformation matrix of the image of `x`. -/
lemma mat_frame (h : Good x) : l.mat (frame ι x) = frame ι (l.vec x) := by
  have e (g : Field P T) : l.field (1+g) = 1+l.field g := rfl
  rw [frame,frame,← l.mat_grad h]
  simp [mat,unit,e]

/-- The image of the net force `net θ X = X_tt - (0, θ)` is the net force of the image of `X` with
the temperature `sy m · θ ∘ l`. -/
lemma vec_net (θ : Field P T) (X : Body P T) :
    l.vec (net θ X) = net (sy m • l.field θ) (l.body X) := by
  have h : l.vec (forcing θ) = forcing (sy m • l.field θ) := by
    have z : l.field (0 : Field P T) = 0 := rfl
    simp only [vec,forcing,z,smul_zero]
  rw [net,net,vec_sub,h]
  rfl

/-- The action on vector fields commutes with negation. -/
lemma vec_neg (x : Vec P T) : l.vec (-x) = -l.vec x := by
  have h (a : Field P T) : l.field (-a) = -l.field a := rfl
  simp [vec,h]

/-- Let `(X, X_t, X_tt)` be a smooth invariant displacement triple. Then the matrices `1 + D X`, `D
X_t` and `D X_tt` are invariant under the action of the lifted reflection on matrices. The slots are
not assumed to be time derivatives of each other. -/
lemma frames_symm (a : Nice X) (i : l.body X = X) :
    l.mat (frame ι X.1) = frame ι X.1 ∧ l.mat (D ι X.2.1) = D ι X.2.1 ∧
      l.mat (D ι X.2.2) = D ι X.2.2 := by
  have c : l.vec X.1 = X.1 := congrArg Prod.fst i
  have d : l.vec X.2.1 = X.2.1 := congrArg (fun b => b.2.1) i
  have g : l.vec X.2.2 = X.2.2 := congrArg (fun b => b.2.2) i
  rw [mat_frame l a.a,mat_grad l a.b,mat_grad l a.c,c,d,g]
  exact ⟨rfl,rfl,rfl⟩

/-- Let `X` be a smooth displacement triple and `θ` a smooth temperature, both invariant under the
lifted reflection, that is `sy m · θ ∘ l = θ` and `l.body X = X`. Then the four coefficient matrices
of the linearized equations are invariant: `1 + D X`, `D X_t`, `D X_tt` and `D (X_tt - (0, θ))`. -/
lemma material_symm (a : Nice X) (h : Reg θ)
    (q : sy m • l.field θ = θ) (i : l.body X = X) :
    l.mat (frame ι X.1) = frame ι X.1 ∧ l.mat (D ι X.2.1) = D ι X.2.1 ∧
    l.mat (D ι X.2.2) = D ι X.2.2 ∧ l.mat (D ι (net θ X)) = D ι (net θ X) := by
  obtain ⟨c,f,g⟩ := l.frames_symm a i
  refine ⟨c,f,g,?_⟩
  rw [mat_grad l (a.net h),vec_net,i,q]

/-- The linear solve of one mixed Newton step preserves reflection symmetry. Assume that the
coefficients of the smooth trial `(θ, X)` satisfy the hypotheses `PreparedMixed` with the cutoff
`cutoff π`, that the defects `U`, `E` have an energy bound at the same radius, and that `θ`, `X`,
`U` and `E` are invariant. Then every `W` produced by `TraceStep` is invariant. -/
theorem trace_fixed (p : PreparedMixed ι (cutoff π) r K B ξ θ X)
    (b : Errors ι r e U E) (a : Nice X) (h : Reg θ) (q : sy m • l.field θ = θ)
    (i : l.body X = X) (j : l.body U = U) (k : l.vec E = E)
    (s : CompactRepair.TraceStep ι (cutoff π) ht θ X U E W) : l.body W = W := by
  obtain ⟨V,rfl,d,_,_,v⟩ := s
  obtain ⟨c,f,g,o⟩ := l.material_symm a h q i
  have e₁ : l.vec U.1 = U.1 := congrArg Prod.fst j
  have e₂ : l.vec U.2.1 = U.2.1 := congrArg (fun b => b.2.1) j
  have e₃ : l.vec U.2.2 = U.2.2 := congrArg (fun b => b.2.2) j
  have w : l.vec (rhs ι θ X U E) = rhs ι θ X U E := by
    simp only [rhs,linear,frames]
    rw [vec_sub,vec_neg,k,vec_jac,c,f,g,o,e₁,e₂,e₃]
  obtain ⟨r,t,y⟩ := l.fixed p (b.rhs p.ready) d v.a v.b v.c c f g o w
  have z : l.body V = V := Prod.ext r (Prod.ext t y)
  rw [body_sum,j,z]

/-- The action sends the zero triple to the zero triple. -/
lemma body_zero : l.body (0 : Body P T) = 0 := by
  have h := l.body_sum (0 : Body P T) 0
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

/-- Let `X` be a smooth invariant displacement triple and `W` an invariant triple. Then the triple
`F W` with its two time derivatives by the Leibniz rule, where `F = 1 + D X`, is invariant. -/
lemma body_act (a : Nice X) (i : l.body X = X) (j : l.body W = W) :
    l.body (actOn (frames ι X) W) = actOn (frames ι X) W := by
  obtain ⟨c,f,g⟩ := l.frames_symm a i
  have e₁ : l.vec W.1 = W.1 := congrArg Prod.fst j
  have e₂ : l.vec W.2.1 = W.2.1 := congrArg (fun b => b.2.1) j
  have e₃ : l.vec W.2.2 = W.2.2 := congrArg (fun b => b.2.2) j
  simp only [body,on3,actOn,frames,vec_acc,vec_add,vec_times,c,f,g,e₁,e₂,e₃]

/-- The composition of each member of a triple of scalar fields with the lifted reflection, without
a sign. -/
def jet (a : Jet P T) : Jet P T := on3 l.field a

/-- For a smooth triple `U` of vector fields, composing the divergences of its three members with
the lifted reflection gives the divergences of the image of `U`. -/
lemma jet_div (h : Nice U) : l.jet (jetDiv ι U) = jetDiv ι (l.body U) := by
  have u {x : Vec P T} (k : Good x) : l.field (Fiber.div ι x) = Fiber.div ι (l.vec x) :=
    congrArg (fun F : Mat P T => F.1.1 + F.2.2) (l.mat_grad k)
  exact Prod.ext (u h.a) (Prod.ext (u h.b) (u h.c))

/-- For a triple `a` of smooth scalar fields, the derivative in the direction `ι ey` of `sy m · a ∘
l` is the composition of `∂₂ a` with `l`. -/
lemma jet_y {a : Jet P T} (h : Three Reg a) :
    jetCol (ι ey) (sy m • l.jet a) = l.jet (jetCol (ι ey) a) := by
  cases m <;> simp [jetCol,jet,on3,sy,col_neg,reflect_y l h.a,reflect_y l h.b,reflect_y l h.c]

/-- For a triple `a` of smooth scalar fields, the derivative in the direction `ι ex` of `sy m · a ∘
l` is minus the composition of `∂₁ a` with `l`, because `sx m · sy m = -1` for both reflections. -/
lemma jet_x {a : Jet P T} (h : Three Reg a) :
    jetCol (ι ex) (sy m • l.jet a) = -(l.jet (jetCol (ι ex) a)) := by
  cases m <;> simp [jetCol,jet,on3,sx,sy,col_neg,reflect_x l h.a,reflect_x l h.b,reflect_x l h.c]

/-- The quadratic flux `(Z₁ ∂₂ Z₂, -Z₁ ∂₁ Z₂)`, taken with its first two time derivatives, commutes
with the action of the lifted reflection on smooth triples `X`: the image of `jetFlux ι X` is
`jetFlux ι` of the image of `X`. -/
lemma flux (h : Nice X) : l.body (jetFlux ι X) = jetFlux ι (l.body X) := by
  have k : Three Reg (acrossRow X) := ⟨h.a.y,h.b.y,h.c.y⟩
  let u := l.jet (parallel X)
  let v := l.jet (jetCol (ι ey) (acrossRow X))
  let w := l.jet (jetCol (ι ex) (acrossRow X))
  change rows (sx m • jetMul u v) (sy m • -(jetMul u w)) =
    rows (jetMul (sx m • u) (jetCol (ι ey) (sy m • l.jet (acrossRow X))))
      (-(jetMul (sx m • u) (jetCol (ι ex) (sy m • l.jet (acrossRow X)))))
  rw [l.jet_y k,l.jet_x k]
  change rows (sx m • jetMul u v) (sy m • -(jetMul u w)) =
    rows (jetMul (sx m • u) v) (-(jetMul (sx m • u) (-w)))
  cases m <;> simp [sx,sy,Parity.mirror_mul_left,Parity.mirror_mul_right]

/-- The action is compatible with the Leibniz product of a scalar triple `a` and a vector triple
`W`: the image of `a W` is the product of `a ∘ l` and the image of `W`. -/
lemma weighted (a : Jet P T) (W : Body P T) :
    l.body (jetBy a W) = jetBy (l.jet a) (l.body W) := by
  let u := l.jet (parallel W)
  let v := l.jet (acrossRow W)
  change rows (sx m • jetMul (l.jet a) u) (sy m • jetMul (l.jet a) v) =
    rows (jetMul (l.jet a) (sx m • u)) (jetMul (l.jet a) (sy m • v))
  cases m <;> simp [sx,sy,Parity.mirror_mul_right]

/-- If the triples `U`, `W` and `Z` are invariant under the lifted reflection, and `U` and `Z` are
smooth, then the flux after a Newton correction, `(div U) W - jetFlux ι Z`, is invariant. -/
lemma flux_update (a : Nice U) (b : Nice Z)
    (i : l.body U = U) (j : l.body W = W) (k : l.body Z = Z) :
    l.body (newFlux ι U W Z) = newFlux ι U W Z := by
  rw [newFlux,body_diff,weighted,jet_div l a,flux l b,i,j,k]

/-- If the triple `Z` is smooth and invariant under the lifted reflection, then the momentum error
after a Newton correction, `(D Z)ᵀ Z_tt`, is invariant. -/
lemma error_update (b : Nice Z) (k : l.body Z = Z) :
    l.vec (newError ι Z) = newError ι Z := by
  have a : l.vec Z.1 = Z.1 := congrArg Prod.fst k
  have c : l.vec Z.2.2 = Z.2.2 := congrArg (fun v => v.2.2) k
  rw [newError,vec_times,mat_turn,mat_grad l b.a,a,c]

/-- One step of the mixed Newton iteration preserves reflection symmetry. Assume that the
coefficients of the smooth trial `(θ, X)` satisfy `PreparedMixed` with the cutoff `cutoff π`, that
`U`, `E` have an energy bound at the same radius, and that `θ`, `X`, `U` and `E` are invariant. If
the step `Hop` gives a smooth correction `Z` and the defects `U'`, `E'`, then `Z`, `U'` and `E'` are
invariant. -/
theorem hop_fixed {U' : Body P T} {E' : Vec P T}
    (p : PreparedMixed ι (cutoff π) r K B ξ θ X)
    (b : Errors ι r e U E) (a : Nice X) (h : Reg θ) (g : Nice Z)
    (q : sy m • l.field θ = θ) (i : l.body X = X)
    (j : l.body U = U) (k : l.vec E = E)
    (s : CompactRepair.Hop ι (cutoff π) ht θ X U E Z U' E') :
    l.body Z = Z ∧ l.body U' = U' ∧ l.vec E' = E' := by
  obtain ⟨W,o,rfl,rfl,rfl⟩ := s
  have w := l.trace_fixed p b a h q i j k o
  have z := l.body_act a i w
  exact ⟨z,l.flux_update b.flux.nice g j w z,l.error_update g z⟩

variable {Γ : Set P} {δ : ℝ} {d : ℕ}

/-- Let `p` be a mixed Newton run with the cutoff `cutoff π`, whose temperature, trial, flux defect
and momentum error are invariant under the lifted reflection. Then for every `n` the partial
correction and the two defects after `n` rounds are invariant. The proof is by induction on `n`. -/
theorem rounds_fixed (p : CompactRepair.Run ι (cutoff π) Γ ht r K M e δ ξ d θ X U E)
    (q : sy m • l.field θ = θ) (i : l.body X = X)
    (j : l.body U = U) (k : l.vec E = E) (n : ℕ) :
    l.body (p.rounds n).z = (p.rounds n).z ∧
    l.body (p.rounds n).u = (p.rounds n).u ∧ l.vec (p.rounds n).err = (p.rounds n).err := by
  induction n with
  | zero =>
    rw [p.rounds_zero,p.rounds_flux,p.rounds_error]
    exact ⟨l.body_zero,j,k⟩
  | succ n ih =>
    obtain ⟨_,en⟩ := p.engine.energy
    obtain ⟨_,th⟩ := p.engine.heat
    have y : l.body (X+(p.rounds n).z) = X+(p.rounds n).z := by rw [body_sum,i,ih.1]
    obtain ⟨w,t⟩ := l.hop_fixed (p.access n (p.rounds n)) (p.rounds n).errors
      (en.nice.add (p.rounds n).gain.energy.nice) th.smooth (p.rounds_step n).nice
      q y ih.2.1 ih.2.2 (p.rounds_hop n)
    rw [body_diff,ih.1] at w
    exact ⟨sub_left_inj.mp w,t⟩

/-- Suppose that the fields `v n` converge to `f` at every label, uniformly in time, and that `a ·
(v n) ∘ l = v n` for every `n`, where `a` is a fixed real number. Then `a · f ∘ l = f`. -/
lemma field_limit {a : ℝ} {v : ℕ → Field P T} (h : Point v f)
    (i : ∀ n, a • l.field (v n) = v n) : a • l.field f = f := by
  funext p
  exact tendsto_nhds_unique_of_eventuallyEq ((h (l.label p)).const_smul a) (h p)
    (Eventually.of_forall fun n => congrFun (i n) p)

/-- If the differences `x - v n` have energy bounds tending to zero at a fixed radius, and every
vector field `v n` is invariant under the lifted reflection, then `x` is invariant. -/
lemma vec_limit {v : ℕ → Vec P T} {a : ℕ → ℝ} (s : Tendsto a atTop (𝓝 0))
    (h : ∀ n, VectorBound ι r (a n) (x-v n)) (i : ∀ n, l.vec (v n) = v n) :
    l.vec x = x :=
  Prod.ext
    (l.field_limit (a:=sx m) (Point.energy (f:=fun n => (v n).1) (x:=x.1) s fun n => (h n).x)
      fun n => congrArg Prod.fst (i n))
    (l.field_limit (a:=sy m) (Point.energy (f:=fun n => (v n).2) (x:=x.2) s fun n => (h n).y)
      fun n => congrArg Prod.snd (i n))

/-- If the differences `X - v n` have energy bounds tending to zero at a fixed radius, and every
triple `v n` is invariant under the lifted reflection, then the triple `X` is invariant. -/
lemma body_limit {v : ℕ → Body P T} {a : ℕ → ℝ} (s : Tendsto a atTop (𝓝 0))
    (h : ∀ n, BodyEnergy ι r (a n) (X-v n)) (i : ∀ n, l.body (v n) = v n) :
    l.body X = X :=
  Prod.ext
    (l.vec_limit (v:=fun n => (v n).1) (x:=X.1) s (fun n => (h n).a)
      fun n => congrArg Prod.fst (i n))
    (Prod.ext
      (l.vec_limit (v:=fun n => (v n).2.1) (x:=X.2.1) s (fun n => (h n).b)
        fun n => congrArg (fun z => z.2.1) (i n))
      (l.vec_limit (v:=fun n => (v n).2.2) (x:=X.2.2) s (fun n => (h n).c)
        fun n => congrArg (fun z => z.2.2) (i n)))

/-- Let a mixed Newton run with the cutoff `cutoff π` start from a temperature, trial, flux defect
and momentum error that are invariant under the lifted reflection. Then every limit `Z` of the run
in the sense of `Output` is invariant, and so is the exact solution `X + Z`. -/
theorem output_fixed {p : CompactRepair.Run ι (cutoff π) Γ ht r K M e δ ξ d θ X U E}
    (q : sy m • l.field θ = θ) (i : l.body X = X)
    (j : l.body U = U) (k : l.vec E = E) (z : p.Output Z) :
    l.body Z = Z ∧ l.body (X+Z) = X+Z := by
  have g := l.body_limit (v:=fun n => (p.rounds n).z) (p.engine.speed_zero _) z.tail
    (fun n => (l.rounds_fixed p q i j k n).1)
  exact ⟨g,by rw [body_sum,i,g]⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Mirror.Lift
