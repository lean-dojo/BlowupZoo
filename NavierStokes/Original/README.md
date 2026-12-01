# The original proofs of two steps of level 7

The Lean proof of [level 7](../README.md) follows OpenAI's paper step by step. At two places, though, it argues differently from the Lean proof that the library started from, the one of OpenAI's repository [NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler). What did the original arguments look like? This folder keeps them, as the separate Lake library `NavierStokesOriginal`.

The two steps are the tilt of the loop of Lemma C.1, which the paper builds from an exponential whose variance is solved for, and the agreement of the charts of a correction state, which the original proof checks for every field of the state. This is not a second proof of the theorem of level 7. It proves these two steps in the original way, and everything else is shared with the default route.

## What we keep

Each step has a theorem under a name in `NavierStokes.Original`. After the theorem name it has the text of the default theorem. Both are the original statements, though: they are about original definitions that differ from the default ones.

- **The tilt of the loop of Lemma C.1.** [`NavierStokes.Original.family_joint_contDiffOn`](Profiles/Cone/TrueLoop.lean#L670) has the text of [`NavierStokes.TrueConeLoop.family_joint_contDiffOn`](../Profiles/Cone/TrueLoop.lean#L671): the loop family is jointly smooth on $a>0$. The definition that differs is `NavierStokes.TrueConeLoop.seedTilt`. Here it is the exponential tilt [`NavierStokes.LoopVariance.solvedTilt`](Profiles/Moments/Loop/Variance.lean#L779), and in the default library it is built from [`NavierStokes.SmoothLoop.poissonTilt`](../Analysis/Smooth/Families/Loop.lean#L315).
- **The agreement of the charts of a correction state.** [`NavierStokes.Original.state_runInvariant`](Actual.lean#L580) has the text of [`NavierStokes.SelectedCyclePreservation.state_runInvariant`](../Actual.lean#L580): every stage $j$ of the correction cycle satisfies the run invariant at $\sigma_j=1/5+j/10$. The original argument compares all seven fields of the state, and proves the run invariant from that. The definitions that differ are [`NavierStokes.PhysicalResidualNaturality.StateOn`](Waves/Physical/ResidualNaturality.lean#L756), with seven fields here and [three in the default library](../Waves/Physical/ResidualNaturality.lean#L760), and `NavierStokes.SelectedCycleCoherence.StateCoherent` and [`Coherent`](Actual/Cycle/Coherence.lean#L90), built on it. `Coherent` has the field `axis` only here.

The original chart comparison also proves facts that the default proof does not state. The oscillatory pressure, the excluded errors and the axis alias of a state agree between the charts, up to their scales, for a general recurrence ([`NavierStokes.CycleStateCoherence.iterate_state_axis`](Iteration/Cycle/State/Coherence.lean#L605)).

## Solving for a variance, and comparing every field

### The tilt of the loop

The leading profile of level 7 is built from outside and from inside, and in the middle only a relaxed form of the cone condition holds. The remedy of Lemma 4.11 is to modulate the profile radially, so that the shear runs around a closed loop of admissible shears, and Lemma C.1 builds this loop. Around the loop the shear ratio is an affine function of a tilted weight, which needs a prescribed mean and a prescribed variance.

The original proof takes the exponential tilt (C.5) of the paper, with the normalizer $M_e$ of (C.4) written with cosine in place of sine. Its variance is a constant multiple of the base variance

$$
\frac{M_e(2s)}{M_e(s)^2}-1
$$

at the scale $s$ of the tilt. The base variance is strictly increasing for $s\ge0$ because $\log M_e$ is strictly convex, as in (C.6), and a Gaussian comparison shows that it is unbounded, so the signed square root of the variance is a smooth bijection of the line with an analytic inverse. The proof then removes the apparent singularity at $p=0$ with divided differences and solves for the tilt scale that gives a prescribed variance $r^2$, smoothly in all parameters, as in (C.10).

Our default proof writes the tilt down instead. It uses the Poisson kernel

$$
K_q(\theta)=\frac{1-q^2}{1-2q\cos\theta+q^2}.
$$

For a margin $d$, a coefficient $p$ and a signed root $r$ of the variance, put $L=\sqrt{2d^2+p^2r^2}$ and $q=pr/L$. The tilt is

$$
m+\frac{2dr}{L}\cdot\frac{\cos\theta-q}{1-2q\cos\theta+q^2},
$$

which for $p\ne0$ equals $m+(d/p)(K_q-1)$. For $d\ne0$ it has mean $m$ and variance $r^2$, and both moments come from the mean value property on the unit disc: the profile $(\cos\theta-q)/(1-2q\cos\theta+q^2)$ is the real part of $z/(1-qz)$ at $z=e^{i\theta}$. Nothing is solved for. The formula is defined for every $p$ and $r$, so $p=0$ and $r=0$ need no separate case, and the dependence on the parameters is read off the formula.

### The charts of a correction state

In the paper a state of the correction cycle is a pair of physical fields with bounds in the normalized variables of each chart (Definition 9.4), and the agreement between charts is argued in §8.7. The Lean run invariant also records that the formulas of neighbouring charts agree where they overlap. Under a change of chart the fields of a state transform with the weights below, and the two routes compare different sets of them:

| Field of the state | Weight | Default route | Original route |
|---|---|---|---|
| Mean velocity | $c$ | compared | compared |
| Mean pressure | $c^2$ | compared | compared |
| Oscillating velocity | $c$ | compared | compared |
| Oscillatory pressure | $c^2$ | | compared |
| Base error | $c^2l$ | | compared |
| Gaussian error | $c^2l$ | | compared |
| Alias error | $c^2l$ | | compared |

The default route compares three fields because they are the only inputs of a later source (Section 8.7) that come from the state. The original route carries all seven through the whole recurrence. Two band charts stay related after the pressure reconstruction, the temporal inverse, the rank repair and the wave stages, and its invariant has one more clause, for the axis alias.

## How the folder is organized

Each module here is a module of an original step that the default proof changed or deleted, or one between such modules, with `Original` added to the names of the modules it imports from this folder. Everything else is imported from the default library.

The modules keep the declaration names of the original proof, and Lean rejects an import that declares a name a second time. So a module here cannot be imported together with the default module of the same path. The two steps cannot be imported together either: `NavierStokes.Original.Actual` imports the default modules of the tilt (`NavierStokes.Analysis.Parametric.Rephase`, `NavierStokes.Analysis.Smooth.Families.Loop`, `NavierStokes.Profiles.Cone.TrueLoop`). So the run of `NavierStokes.Original.state_runInvariant` is built with the default tilt.

## Navigating the formalization

| Folder or file | Contents |
|---|---|
| [`Profiles/Cone/TrueLoop.lean`](Profiles/Cone/TrueLoop.lean) | The loop of Lemma C.1 with the exponential tilt, and `NavierStokes.Original.family_joint_contDiffOn` |
| [`Profiles/Moments/Loop/Variance.lean`](Profiles/Moments/Loop/Variance.lean) | The variance of the exponential tilt, its signed root, and the solved tilt `solvedTilt` |
| [`Analysis/`](Analysis) | The exponential and cosine tilt families and their moments, and the rephasing by positive periodic densities |
| [`Actual.lean`](Actual.lean), [`Actual/`](Actual) | Propositions 9.5 and 9.6 for the selected parameters with the seven-field comparison, and `NavierStokes.Original.state_runInvariant` |
| [`Iteration/`](Iteration), [`Mean/`](Mean), [`Torus/`](Torus), [`Waves/`](Waves) | The original modules of the chart comparison in the correction cycle, the mean corrections, the torus and the waves, among them the comparison through the whole recurrence in [`Iteration/Cycle/State/Coherence.lean`](Iteration/Cycle/State/Coherence.lean) |

To build this part of the library:

`lake build NavierStokesOriginal`

It is not part of plain `lake build`.

## Further reading

- [Our proof of level 7](../README.md)
- [Where the Lean route differs from the paper](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#routes)
- [The two routes of the loop, compared](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#original-1) and [the two routes of the charts, compared](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#original-2)
- [Level 7 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-7.html)
