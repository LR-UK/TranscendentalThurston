# Verifying the formalisation

The Lean toolchain and dependency revisions are pinned in `lean-toolchain`
and `lake-manifest.json`. With [Elan](https://github.com/leanprover/elan)
installed, run:

```sh
lake exe cache get
lake build Challenge Solution
```

To compare the public declarations with the solution and check the proof exports,
run the following on Linux with Python 3 and Bubblewrap installed:

```sh
python3 scripts/verify-comparator.py
```

The comparison is configured in [comparator.json](../comparator.json). The
eight listed theorems are the proof targets. There are no definition holes.
Comparator compares the definitions reached from the theorem statements,
including their bodies.

The configuration allows `propext`, `Classical.choice` and `Quot.sound`. The
script also runs the NanoDa and con-ron kernels distributed with the pinned
Lean toolchain. The GitHub Actions workflow is configured to run the build
and comparison on pushes and pull requests.

The Challenge states the connected case of Theorem 2.2. The meromorphic
declaration presents Theorem 1.1 in oriented parabolic coordinates. The
finite singular-orbit set contains the singular values, and the infinite
regular fibre rules out a removable puncture. The proof uses the
quasiregular representative constructed in the reduction of §11. For the
entire criterion, the omitted point lies in the closure of the image.
An evenly covered neighbourhood with an empty fibre would miss that
image. The omitted point therefore belongs to the singular set and is
already marked. [Meromorphic reduction](../Thurston/Proof/ChallengeMeromorphicEndpoint.lean)
· [Entire reduction](../Thurston/Obstruction/ParabolicEntireCriterion.lean)

The rational declaration uses local power charts. A degree-one chart
gives local injectivity. On a sufficiently small coordinate circle the
image difference therefore avoids zero. It has a continuous logarithm
along the parameter interval by lifting through the exponential covering.
The increment of that logarithm tests orientation. Critical values lie
in the forward-invariant marking. [Orientation proof](../Thurston/Obstruction/TopologicalSphereModelOrientation.lean)
· [Logarithm lift](../Donor/LiZhong/LiZhongQC/Lemmas/Winding.lean)

The matrix for an empty family is zero and has spectral radius zero.
The spectral-radius threshold therefore forces the obstruction family
to be nonempty. For essential simple curves on the punctured orientable
surface, the unoriented free homotopy classes agree with the isotopy
classes used in the manuscript, by the classical surface isotopy theorem.
[Epstein, *Curves on 2-manifolds and isotopies*, §2](https://doi.org/10.1007/BF02392203)
