# JoukowskiDisk

The closed complex unit disk, with each boundary point identified with its complex conjugate, is homeomorphic to the unit sphere in Euclidean three-space. This Lean library constructs the homeomorphism explicitly.

## The map

Use homogeneous coordinates u = z² + 1, v = z, and put D = |u|² + |v|². The image in ℂ × ℝ is

$$
\left( \frac{2u\overline{v}}{D}, \frac{|u|^2-|v|^2}{D} \right).
$$

The denominator never vanishes. The center maps to the north pole. Away from the center, the chart that divides the complex coordinate by one minus the height reads back z + 1/z. The lemma `jouk_chart` assumes z ≠ 0. At zero both sides also evaluate to zero under Lean’s convention for division. Recovering the spherical point from its chart value requires excluding the north pole.

- [Coordinates](JoukowskiDisk/Coordinates.lean) solves the quadratic equation for a prescribed chart value. The two roots have product one, so at least one lies in the closed disk.
- [Fibers](JoukowskiDisk/Fibers.lean) proves continuity, surjectivity and the exact relation. Two disk points have the same image precisely when they are equal or are conjugate points on the boundary. The points 1 and −1 are each fixed.
- [The main module](JoukowskiDisk.lean) defines the boundary relation and proves that the continuous bijection from its compact quotient to the Hausdorff surface is a homeomorphism. The final map `quotientSphere` takes values in the metric sphere in `EuclideanSpace ℝ (Fin 3)`. The homeomorphism statement concerns the quotient. The disk map itself identifies distinct boundary points.

## Why the chart needs an exception

The center and the two points ±i illustrate the distinction. The center goes to the north pole, the pair ±i to the south pole. Lean assigns the chart value zero at both poles because division by zero is total. The proof first tests for the north pole and only then uses the chart. The north pole has one preimage and the south pole has two.

## Example

```lean
import JoukowskiDisk

open JoukowskiDisk

example (z w : Disk) (hw : ‖w.val‖ < 1) (h : diskMap z = diskMap w) : z = w :=
  interior_unique z w hw h
```

## Related work

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumericalAnalysis/Approximation/Joukowsky.lean#L52) uses the half-scaled Joukowsky function. [openai/math](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Probability/SLE/Geometry/ExteriorJoukowski.lean#L102) proves bijectivity from the part of the open upper half-plane outside the closed unit disk to the upper half-plane. [Lean Pool, GraphMinor](https://github.com/LeanPool/lean-pool/blob/29f0f1ef24a2f179d87623622d46b81804752e74/LeanPool/GraphMinor/Surface/Collapse.lean#L61) treats the reciprocal fibers and an exterior root, and uses this geometry in a [collapse of a real segment](https://github.com/LeanPool/lean-pool/blob/29f0f1ef24a2f179d87623622d46b81804752e74/LeanPool/GraphMinor/Surface/Collapse.lean#L281). Here the domain includes zero. The boundary identification and the target Euclidean sphere are part of the conclusion. The result is topological and makes no assertion about a smooth structure on the quotient.

## Build and verification

Use Git, Python 3.9 or later, and elan with the pinned Lean 4.36.0 toolchain. Mathlib is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lake-manifest.json](lake-manifest.json). Run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python3 scripts/audit.py
lake env python3 scripts/audit.py --negative
```

For ordinary development run `lake build`. The audit builds the project itself. Start with no project directory at `.lake/build/lib/lean`. A populated dependency cache is allowed. The Mathlib cache is optional and building from source may take substantially longer.

[The audit](scripts/audit.py) checks the Lean version and commit, compares the sources, build inputs, audit scripts, README, workflow, license, citation and Git metadata files with [reviewed hashes](scripts/reviewed.json), checks dependency revisions and Git status, and requires all three object parts for each module. The hashes detect changes relative to this revision. Review intentional edits and update the corresponding hashes before repeating the checks.

[Inspection](scripts/Inspect.lean.in) loads the package root at the private level. It compares actual module membership with the [inventory](scripts/declarations.json), rejects local axioms and unsafe or partial constants, then visits dependencies of all local constants, including generated and private ones. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also prints explicit types and individual axiom reports for 20 named declarations and compiles the Lean example above.

The pinned toolchain's `replayFromImports` in `$(lean --print-prefix)/src/lean/LeanChecker.lean` runs in a separate process for each project module. It uses Lean's kernel and trusts the imported environments. The underlying replay skips unsafe and partial constants, hence the separate check. The optional `--fresh` requests a larger replay including imports. It can be expensive and is outside the default checks. Neither replay authenticates the compiler or the dependency cache.

The negative tests distinguish several checks. Removing a name from the pinned list triggers a digest mismatch. Requesting a nonexistent declaration separately exercises membership in the compiled project. Disposable source mutations cover unlisted modules, incomplete proofs, extra axioms, compilation errors, native evaluation, partial definitions and failed subprocesses. The source guard includes comments. Separate compiled controls test the object checker on native evaluation, a partial definition and a nonrecursive unsafe definition without the source guard. The two declaration flags have distinct diagnostics. Additional controls delete a private object part, add a stray object and change the citation and workflow files on disposable copies. The review hash file itself must be checked against the intended Git commit.

## Author, license and citation

This library was extracted from earlier Lean proofs and adapted for independent use with Mathlib. The novelty of this formalization has not yet been established.

OpenAI Codex assisted with proof engineering, extraction, documentation and verification. Earlier project records also indicate assistance from Astra. The contribution of each tool to individual proofs has not been determined. Local verification is described above. Human mathematical review and a hosted CI run require separate confirmation.

Copyright (c) 2026 Dingchuan Zheng. [Apache License 2.0](LICENSE). Dependencies retain their respective licenses.

Please cite Dingchuan Zheng, **JoukowskiDisk**, together with the commit and Lean declaration used. See [CITATION.cff](CITATION.cff).
