/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Questions.Answers

/-!
# The questions about the blowup of the Euler equations

## Motivation

Level 6 of the ladder has three Lean proofs that a smooth solution of the three-dimensional Euler
equations blows up in finite time: with a smooth force on `ℝ³` (`euler_smooth_force_blowup`,
library `EulerBlowup`), without a force on `ℝ³` (`Euler.exists_compact_smooth_euler_singularity`,
library `Euler`) and without a force on the torus (`TorusEuler.finiteTimeSingularity`, library
`EulerTorus`). A reader asks three things of each: whether there is a blowup and under which
equations, what happens at the singular time, and whether the blowup time is the lifespan of the
datum. This module gives these questions the names that the tags of the theorems use.

## The idea

Each question is declared once, with its sentence. `Euler.Torus.Outline` tags the theorems of the
torus library with `@[answers "euler-blowup" : construction]` (`Questions.Answers`), and
`scripts/EulerRelations.lean` tags the theorems of the two older libraries from outside, with
`attribute [answers …] T`, and writes the record of all tags and of which tagged theorem uses
which. The page of level 6 shows that record under the comparison of the three proofs.

## Main results

This module proves no theorem. It declares three questions:

* `"euler-blowup"`: is there a smooth solution that blows up in finite time, with or without a
  force?
* `"euler-singular-time"`: what happens at the singular time?
* `"euler-lifespan"`: is the blowup time the lifespan of the datum?

The names have a hyphen, so the commands and the tags write them as strings.

## Relations

Uses `Questions.Answers`. `Questions.NavierStokes` has the question `unforced` about the forced
Navier–Stokes blowup of level 7 (how far it is from a blowup without a force); the questions
here are about the Euler equations, where the blowup without a force is proved.

## What stays open

The tags say which theorems bear on a question, not that the question is settled in every
class: each of the three main theorems is an existence statement for one datum.
-/

register_question "euler-blowup"
  "Is there a smooth solution of the Euler equations that blows up in finite time, and does it \
  need a force?"

register_question "euler-singular-time"
  "What happens at the singular time: what blows up, what stays bounded, and is there a limit \
  away from the singular point?"

register_question "euler-lifespan"
  "Is the blowup time the lifespan of the datum: is the solution unique, and can it be continued?"
