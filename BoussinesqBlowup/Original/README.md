# The original proof of level 5

This folder is the Lake library `BoussinesqBlowupOriginal`. It proves
[`boussinesq_smooth_force_blowup`](../Solution.lean) by the original route, a tower of layers in the plane with
interval certificates on eight cells of the box of stage parameters, under the name
`BoussinesqBlowup.Original.boussinesq_smooth_force_blowup` ([`Solution.lean`](Solution.lean)). The two theorems are
the same proposition: every definition under the statement is in [`../Main.lean`](../Main.lean), which both import.

The default proof derives the theorem from the affine-core theorem ([`../Outline.lean`](../Outline.lean)).

Each module here is a module of the original proof that the default proof changed or deleted, or one that imports
such a module, with `Original` added to the names of the modules it imports from this folder. The other modules of
the original proof are unchanged and are imported from the default library. The modules here keep the declaration
names of the original proof, and Lean rejects an import that declares a name a second time. So a module here cannot
be imported together with the default module of the same path (393 of the 961 modules have one), nor with a module
that imports such a default module: `BoussinesqBlowup.Original.Solution` cannot be imported together with
`BoussinesqBlowup.Solution`, `AffineCore.Solution` or `EulerBlowup.Solution`. The library is not a default target:

```sh
lake build BoussinesqBlowupOriginal
lake env lean scripts/PrintAxiomsOriginal.lean
```
