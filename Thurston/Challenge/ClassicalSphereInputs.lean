module

public import Thurston.Challenge.ClassicalInputs

/-!
# Analytic assumptions on the sphere

These assumptions concern an arbitrary complex structure on a sphere
with a finite set of marked points. A marking identifies the reference
sphere with that Riemann surface. An essential simple closed curve is
considered up to its unoriented homotopy class relative to the marks.

**Realising measured foliations by quadratic differentials.**
In Lean a measured foliation is given by its intersection numbers with
the essential simple closed curves. The space is built by taking the
closure of the vectors for weighted simple closed curves and keeping
the vectors of finite norm. A weight `w` on a curve `α` gives the
vector with coordinate (w,i(alpha,eta)) at the curve (eta).
The `measuredFoliations` field assumes a continuous intersection
pairing on the whole space. Its value against a weighted simple curve
is evaluation at that curve times the weight. Foliations of zero
mutual intersection can be added, and their intersection numbers add.

For each marked conformal sphere, the same field assumes the
Hubbard–Masur homeomorphism between integrable quadratic differentials
and measured foliations. Each foliation has a unique realising
differential. The height formula identifies a curve coordinate with
the infimum of horizontal transverse variation in that differential.
The area identity identifies its flat area with the squared foliation
norm. This norm is the supremum, over essential simple curve classes,
of squared intersection with that curve times its supremal annulus
modulus. The correspondence, height formula, and area identity have
separate references under `measuredFoliations` in `ClassicalInputs.lean`.
The correspondence includes the zero foliation and the limits of
weighted simple curves.

**Moduli of annuli.**
For a curve `α` of weight one, the `annulusModulusLowerBound`
field says that its squared norm times the supremal modulus of an
embedded conformal annulus with core in class `α` is at least
one. Lean proves the other inequality. The classical reciprocal
modulus formula uses the one-cylinder Jenkins–Strebel differential.
See Gardiner–Lakic, §2.3 and §§11.2, 11.4–11.5, and Marden–Strebel,
Lemma 5.2.2, p. 178.

**Simultaneous approximation of transverse variations.**
Fix an integrable quadratic differential and an essential simple
closed curve class. In local coordinates where the flat metric comes
from a square root of the differential, take the absolute variations
of the real and imaginary coordinates of a loop. Take the infimum of
each of these two variations over piecewise smooth representatives in
the prescribed punctured class. Given any positive error, the
`simultaneousVariationApproximation` field supplies one representative
whose two variations are within that error of their respective infima.
Marden–Strebel, §1.4 and §§2.1–2.2, give the common limiting
geodesic and the two height identities by using q and −q.
Duchin–Leininger–Rafi, §2.4, Lemma 7 and Remark 8, describe the
completed covering space at the punctures. The argument given under
`flatGeodesics` in `ClassicalInputs.lean` explains the piecewise
smooth approximation that keeps the prescribed marked class.

The sphere versions of the theorem use the Lean proofs of stable
compactness for marked spheres and of the bound on the number of
distinct pairwise disjoint essential simple closed curve classes.
-/

@[expose] public section

open Set
open scoped Manifold ContDiff

noncomputable section
namespace TranscendentalThurston

attribute [local instance] OnePoint.instChartedSpace
attribute [local instance] OnePoint.instIsManifold
local notation "Sphere" => OnePoint ℂ

/-- The analytic inputs for the Thurston existence criteria on the sphere. -/
structure SphereAnalyticAssumptions (P : SurfacePredicates.{0}) : Prop where
  annulusModulusLowerBound : ∀ (A : Finset Sphere) (X : MarkedSurface P Sphere)
    (α : CurveClass P (A : Set Sphere)),
    1 ≤ foliationNormSq P X (weightedCurve P 1 α) * curveModulus P X α
  simultaneousVariationApproximation : ∀ (A : Finset Sphere) (X : MarkedSurface P Sphere),
    4 ≤ A.card → HasSimultaneousHeightApproximation P (A : Set Sphere) X
  measuredFoliations : ∀ (A : Finset Sphere) (X : MarkedSurface P Sphere), 4 ≤ A.card →
    Nonempty (MeasuredFoliationGeometry P (A : Set Sphere) X)

end TranscendentalThurston
