/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Questions.Answers

/-!
# The questions about elliptic systems and Hilbert's 19th problem

## Motivation

Hilbert's 19th problem asks whether the solutions of regular variational problems are always
analytic. For one unknown function the step that settled it is the theorem of De Giorgi and
Nash: a weak solution of an elliptic equation with bounded measurable coefficients is Hölder
continuous. The library `Elliptic` proves De Giorgi's example of 1968, which shows that this
theorem has no analogue for systems in dimension `n ≥ 3`. A reader asks three things of it:
whether a weak solution of an elliptic system must be continuous, which maps `x |x|^(-γ)` solve
such a system, and whether analytic coefficients help. This module gives these questions the
names that the tags of the theorems use.

## The idea

Each question is declared once, with its sentence. `Elliptic.DeGiorgi.Counterexample` and
`Elliptic.GiustiMiranda` tag theorems with `@[answers "systems-continuity" : example]`,
`@[answers "systems-analytic" : example]`, `@[answers "systems-family" : example]` or
`@[answers "systems-family" : family]`
(`Questions.Answers`): `example` for a theorem about one map in each dimension, `family` for a
theorem about every exponent and every pair of coefficients. `#questions` in a file that imports
them lists the tagged theorems of each question and which of them uses which.

## Main results

This module proves no theorem. It declares three questions:

* `"systems-continuity"`: is every weak solution of a linear elliptic system with bounded
  measurable coefficients continuous, as it is for one equation?
* `"systems-family"`: for which exponents and coefficients does `x |x|^(-γ)` solve such a system,
  and how singular is it?
* `"systems-analytic"`: can a solution of the Euler equations of a regular integral for maps be
  discontinuous when the integrand is analytic in the map and its gradient?

The names have a hyphen, so the commands and the tags write them as strings.

## Relations

Uses `Questions.Answers`. `Elliptic.DeGiorgi.Counterexample` and `Elliptic.GiustiMiranda` tag
the theorems of the library `Elliptic`. The positive side for one equation is in PDEAtlas:
`SobolevSpace.GraphSpace.exists_holder_representative_of_homogeneous_weak_equation`.

## What stays open

The tags say which theorems bear on a question. The first question is answered by one example
in each dimension `n ≥ 3`, De Giorgi's, with coefficients that are discontinuous at one point; his
map also minimizes its integral. The third is answered by the example of Giusti and Miranda, in
each dimension `n ≥ 3`: the map satisfies the Euler equations, and that it minimizes the integral
is not proved. The examples whose integrands depend on the gradient alone (Nečas, Šverák and Yan,
Mooney and Savin) are not formalized. Nothing here is about dimension two for general systems.
-/

register_question "systems-continuity"
  "Is every weak solution of a linear elliptic system with bounded measurable coefficients \
  continuous, as it is for one equation?"

register_question "systems-family"
  "For which exponents and coefficients does the map x |x|^(-γ) solve such a system, and how \
  singular is it?"

register_question "systems-analytic"
  "Can a solution of the Euler equations of a regular integral for maps be discontinuous when \
  the integrand is analytic in the map and its gradient?"
