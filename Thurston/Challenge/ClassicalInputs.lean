module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Circle.Loop

/-!
# Classical inputs for the Thurston theorems

This file states the classical surface geometry used in the existence
criteria. It gives the mathematical statements, their
sources, and the definitions needed to read them. A marking identifies
the underlying reference surface with the surface carrying the complex
structure under consideration. The finite set A records the marked points.

The existence theorems receive `ClassicalGeometry` as an explicit hypothesis.
The challenge supplies the meanings of the four shared predicates.
The reference surface is compact, connected and Hausdorff, with a
Riemann surface atlas. Every marked conformal surface is
homeomorphic to the reference surface.
-/

@[expose] public section

open Set Function Filter Topology MeasureTheory TauCeti
open scoped NNReal ENNReal Manifold ContDiff unitInterval

noncomputable section
namespace TranscendentalThurston

universe u

/-- The four predicates used to state the classical geometry. The
challenge specifies them in its own notation. -/
structure SurfacePredicates where
  dilatationBound : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y], (X ≃ₜ Y) → ℝ → Prop
  isotopicRel : ∀ {S : Type u} [TopologicalSpace S], Set S → (S ≃ₜ S) → Prop
  sameCurveClass : ∀ {S : Type u} [TopologicalSpace S] {A : Set S},
    C(Circle, ↥(Aᶜ : Set S)) → C(Circle, ↥(Aᶜ : Set S)) → Prop
  essentialCurve : ∀ {S : Type u} [TopologicalSpace S] {A : Set S},
    C(Circle, ↥(Aᶜ : Set S)) → Prop


/-!
## Sources for the explicit hypotheses

* [GL] F. P. Gardiner and N. Lakic, *Quasiconformal Teichmüller Theory*,
  AMS, 2000. [Publisher](https://doi.org/10.1090/surv/076).
* [W] S. A. Wolpert, *Families of Riemann Surfaces and Weil-Petersson Geometry*,
  AMS, 2010. [Publisher](https://doi.org/10.1090/cbms/113).
* [MS] A. Marden and K. Strebel, *The heights theorem for quadratic
  differentials on Riemann surfaces*, Acta Math. 153 (1984), 153–211.
  [Article](https://doi.org/10.1007/BF02392377).
* [Mi] H. Miyachi, *Unification of extremal length geometry on
  Teichmüller space via intersection number*.
  [Article, §§2.2–2.4](https://arxiv.org/pdf/1210.3431#page=7).

### Number of distinct pairwise disjoint essential simple closed curves

A finite collection of different essential simple curve classes with
pairwise zero geometric intersection has at most 3g − 3 + n members.
Take their geodesic representatives in the complete hyperbolic metric
and extend the resulting disjoint curves to a pants decomposition.
Counting boundaries of the 2g − 2 + n pairs of pants gives the bound.
See [W], §§3.1 and 4.1, and Wolpert's description of maximal simplices
in *The Weil-Petersson metric geometry*, §2, pp. 2–3, and
Theorem 3 there, which gives the number of Fenchel–Nielsen coordinates. The Lean hypothesis uses this consequence for positive genus.
[Wolpert, Theorem 3](https://arxiv.org/pdf/0801.0175#page=4).

### `extremalLength`

For a simple essential class α, the supremal annulus modulus M(α)
satisfies Ext(α) M(α) = 1. See [GL], §2.3 and §§11.2, 11.4–11.5
(pp. 209, 212 and 214), and [Mi], §2.3, equation (2.4). The
identification of the analytic and annular definitions uses the
single-cylinder Jenkins–Strebel extremal problem. The proof of
Theorem 4 of Kerckhoff, *The asymptotic geometry of Teichmüller
space*, §3, p. 36, uses the reciprocal equality for the extremal
cylinder. The proof of [MS], Lemma 5.2.2, p. 178, states the same
reciprocal relation in the flat cylinder coordinates. [Kerckhoff, Theorem 4](https://people.dm.unipi.it/benedett/Kerchoff.pdf#page=14).

Lean defines the squared foliation norm by
N(F)² = sup over β of i(F, β)² M(β).
Equations (2.4), (2.6) and (2.7) in [Mi] identify this expression with
Ext(F). The upper bound is the intersection inequality. For the lower
bound, take a foliation attaining equality and approximate it by
weighted simple curves, using [Mi], §2.2, equation (2.2) and the
following paragraph. The scale of each weighted test curve cancels in
the quotient. At the zero foliation the expression is zero.
Miyachi treats hyperbolic surfaces. On an unmarked torus the flat
lattice gives the same calculation: cutting along a straight core
with primitive period v gives an annulus of modulus area/|v|².
Straight curves compute the intersection numbers, and primitive
lattice directions approximate any transverse direction in the
supremum. The flat coordinates on the torus are described in [MS], §1.2.

### `stableDegeneration`

[W], §4.1 (p. 33), describes convergence in augmented Teichmüller
space. The lengths of the pinched curves tend to zero and the
coordinates for the surviving curves converge on the normalized
components. The compact quotient gives the subsequence in stable
moduli. See also Wolpert, *The Weil-Petersson metric geometry*, §2,
Theorem 4 and the ensuing description of the compact quotient.
[Wolpert, Theorem 4](https://arxiv.org/pdf/0801.0175#page=4).

[W], §1.7 (p. 9) and §2.4 (p. 20), describe the local families. On the
normalization, choose charts at both branches of a node and glue by
zw = t. A fixed cutoff c gives the annulus |t|/c < |z| < c. The
explicit family is in Wolpert, *Geometry of the Weil-Petersson
completion of Teichmüller space*, §3, pp. 13–16, including
Proposition 1 on plumbing coordinates.
[Wolpert, §3 and Proposition 1](https://arxiv.org/pdf/math/0502528#page=14).

In the plumbing model zw = t, trimming the neck at depth T leaves its
middle where both |z| and |w| are less than c exp(−T). Outside this
middle at least one branch coordinate stays away from zero. This is
the local estimate behind `compact_cover`. To obtain that field one
must also identify fixed compact subsets of the normalized components
whose placements cover the remaining surface outside the marked discs.
The punctured marked discs lie in the complement of all the marks.
The cusp-coordinate-preserving deformations in [Wolpert, §3, p. 13]
allow one to use a fixed radius for these discs along the subsequence.

The hypothesis `stableDegeneration` supplies all these data along one
subsequence. Deriving it from the cited families still requires compatible
placements on the components, agreement with the prescribed end charts,
and convergence of the transition maps on compact sets. The Lean
hypothesis supplies the compact-cover and chart-convergence data used
in the proof. Its neck data specify an embedded annulus and its radii.

### `flatGeodesics`

[MS], §1.4, gives the flat geodesic in the prescribed class, with
limiting representatives allowed at punctures. Section 2.1 (p. 159)
defines height, and §2.2 (p. 160), final paragraph, identifies it with
the transverse variation of the geodesic. Lemma 2.9 and its following
remark allow nonsimple competitors in the infimum. The flat metrics
of q and −q agree. Replacing q by −q therefore exchanges the two
variations on the same geodesic. In a flat cylinder all parallel core
geodesics give the same two variations.
[Marden–Strebel, §§1.4 and 2.1–2.2](https://doi.org/10.1007/BF02392377).

Duchin, Leininger and Rafi, *Length spectra and degeneration of flat
metrics*, §2.4, Lemma 7 and Remark 8, describe the limiting geodesic in
the completed cover and its angles at punctures.
To obtain the exact Lean premise, approximate one period by a
piecewise smooth loop in the marked class, keeping the lifted angles
at every puncture. For a puncture of order m ≥ −1, the flat length
of a radius-r detour through a fixed lifted angle is
O(r^(1 + m/2)). This controls both variations at once. Subdivide the
remaining straight segments in surface charts. The zero differential
gives zero variation for any piecewise smooth representative.
Lean checks the detour estimate and the finite path assembly. The
hypothesis includes the existence of the requisite marked geodesic
and approximation. [Duchin–Leininger–Rafi, §2.4](https://arxiv.org/pdf/0907.2082#page=6).

### `measuredFoliations`

* **Intersection and weighted curves.** [GL], §12.4 (p. 230), and
  [Mi], §2.2, equation (2.2) and the paragraphs immediately following
  it. The latter gives the intersection coordinates, density of
  weighted curves, and continuous intersection pairing. Symmetry and
  the formula for one weighted curve follow by continuity from
  weighted simple curves.
* **Compatible sum.** In the geodesic lamination model, zero
  intersection means there are no transverse crossings of the two
  supports. Their union carries the sum of their transverse measures.
  Additivity of intersection is then integration against that sum.
  See [GL], §12.4, and the geometric-intersection construction for
  currents in Duchin, Leininger and Rafi, §2.5.
* **Realising a foliation.** [GL], §§12.6–12.7 (pp. 234 and 236).
  Hubbard and Masur, *Quadratic differentials and foliations*, Chapter I,
  §2, Main Theorem, proved in Chapter IV, §8, give the correspondence
  on a closed surface. For the finitely punctured surface see
  Antonakoudis, *Teichmüller spaces and bounded symmetric domains do
  not mix isometrically*, Theorem 2.1, with the zero differential
  corresponding to the zero foliation.
  [Hubbard–Masur, Main Theorem](https://pi.math.cornell.edu/~hubbard/HubbardMasurFol.pdf#page=4).
  [Antonakoudis, Theorem 2.1](https://doi.org/10.1007/s00039-017-0404-0).
* **Curve coordinates.** [MS], §§2.1–2.2, identifies each coordinate
  with the infimum of transverse variation in the marked curve class.
  The Lean field uses the piecewise smooth coordinate formula
  `HasFlatVariations`.
* **Area and the squared norm.** The area equals the extremal length
  of the realised foliation. See [GL], §§12.2–12.3 (pp. 228–229)
  and Antonakoudis, Theorem 2.1. The duality formulas cited under
  `extremalLength` express it by the norm used here. The field also
  identifies the chart-partition integral and the intersection
  coordinate topology with the corresponding classical data.
* **Intersection bound.** [Mi], §2.3, equation (2.6). The norm formula
  above identifies the two squared norms with extremal lengths.
* **Ray norm.** See [GL], §§4.1–4.3 and 7.2, and [MS], §7.1 (p. 200),
  equation (1).
  In unit-area natural coordinates, the transverse measure defining
  the initial vertical foliation rescales by exp(−t), so its
  squared norm is exp(−2t).

-/

/-! ### Definitions for the classical inputs -/

/-- A Riemann surface with its complex atlas. -/
structure ConformalSurface where
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [charts : ChartedSpace ℂ carrier]
  [complexManifold : IsManifold 𝓘(ℂ) ω carrier]

attribute [instance] ConformalSurface.topology ConformalSurface.charts
  ConformalSurface.complexManifold

/-- The reference surface equipped with a marked conformal structure. -/
structure MarkedSurface (P : SurfacePredicates.{u}) (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] where
  surface : ConformalSurface.{u}
  marking : S ≃ₜ surface.carrier
  quasiconformal : ∃ k ∈ Ico (0 : ℝ) 1, P.dilatationBound marking k

section SurfaceGeometry

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  (P : SurfacePredicates.{u})

/-- Unoriented essential simple free homotopy classes off the marks. -/
def CurveClass (A : Set S) :=
  Quot (fun a b : {γ : C(Circle, ↥(Aᶜ : Set S)) // P.essentialCurve γ} =>
    P.sameCurveClass a.1 b.1)

/-- The class of an essential simple closed loop. -/
def curveClass {A : Set S} (γ : C(Circle, ↥(Aᶜ : Set S))) (hγ : P.essentialCurve γ) :
    CurveClass P A :=
  Quot.mk _ ⟨γ, hγ⟩

/-- The least intersection count over representatives of the two free classes. -/
def geometricIntersection {A : Set S} (α β : CurveClass P A) : ℕ∞ :=
  sInf {k | ∃ (γ δ : C(Circle, ↥(Aᶜ : Set S))) (hγ : P.essentialCurve γ)
    (hδ : P.essentialCurve δ), curveClass P γ hγ = α ∧ curveClass P δ hδ = β ∧
    ∃ γ' δ' : C(Circle, ↥(Aᶜ : Set S)), P.sameCurveClass γ' γ ∧ P.sameCurveClass δ' δ ∧
      k = {p : Circle × Circle | γ' p.1 = δ' p.2}.encard}

/-- A conformal configuration of a round annulus in the surface. -/
structure ConformalAnnulus (X : ConformalSurface.{u}) where
  innerRadius : ℝ
  outerRadius : ℝ
  inner_pos : 0 < innerRadius
  radii_lt : innerRadius < outerRadius
  embedding : ℂ → X.carrier
  injective : InjOn embedding {z | innerRadius < ‖z‖ ∧ ‖z‖ < outerRadius}
  holomorphic : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) embedding
    {z | innerRadius < ‖z‖ ∧ ‖z‖ < outerRadius}

def ConformalAnnulus.domain {X : ConformalSurface.{u}} (B : ConformalAnnulus X) : Set ℂ :=
  {z | B.innerRadius < ‖z‖ ∧ ‖z‖ < B.outerRadius}

/-- The modulus of the round coordinate annulus. -/
def ConformalAnnulus.modulus {X : ConformalSurface.{u}} (B : ConformalAnnulus X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (B.outerRadius / B.innerRadius) / (2 * Real.pi))

/-- The middle circle, pulled back through the marking, represents α. -/
def ConformalAnnulus.represents (X : MarkedSurface P S) {A : Set S} (α : CurveClass P A)
    (B : ConformalAnnulus X.surface) : Prop :=
  B.embedding '' B.domain ⊆ (X.marking '' A)ᶜ ∧
    ∃ (γ : C(Circle, ↥(Aᶜ : Set S))) (hγ : P.essentialCurve γ), curveClass P γ hγ = α ∧
      ∀ t : Circle, X.marking (γ t) =
        B.embedding ((((B.innerRadius + B.outerRadius) / 2 : ℝ) : ℂ) * (t : ℂ))

/-- The supremal annular modulus in a marked curve class. -/
def curveModulus (X : MarkedSurface P S) {A : Set S} (α : CurveClass P A) : ℝ≥0∞ :=
  sSup {m | ∃ B : ConformalAnnulus X.surface, B.represents P X α ∧ m = B.modulus}

/-- The coordinates of a weighted simple curve in intersection space. -/
def weightedCurve {A : Set S} (w : ℝ≥0) (α : CurveClass P A) (β : CurveClass P A) : ℝ≥0∞ :=
  (w : ℝ≥0∞) * (geometricIntersection P α β : ℝ≥0∞)

/-- The square of the extremal-length norm in a marked conformal structure. -/
def foliationNormSq (X : MarkedSurface P S) {A : Set S} (F : CurveClass P A → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ γ : CurveClass P A, (F γ) ^ 2 * curveModulus P X γ

/-- Measured foliations in their simple-curve intersection coordinates. -/
abbrev MeasuredFoliation (X : MarkedSurface P S) (A : Set S) :=
  {F : CurveClass P A → ℝ≥0∞ //
    (F ∈ closure {G | ∃ (w : ℝ≥0) (α : CurveClass P A), G = weightedCurve P w α} ∨ F = 0) ∧
      foliationNormSq P X F ≠ ⊤}

/-- The local coefficients of a holomorphic k-differential. The zero
values off each chart domain fix the convention for total functions. -/
def IsHolomorphicDifferential (k : ℕ) (U : Set S) (q : S → ℂ → ℂ) : Prop :=
  (∀ a : S,
    DifferentiableOn ℂ (q a) ((chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' U) ∧
      EqOn (q a) 0 ((chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' U)ᶜ) ∧
  ∀ a b x : S, x ∈ U → x ∈ (chartAt ℂ a).source → x ∈ (chartAt ℂ b).source →
    q a (chartAt ℂ a x) = q b (chartAt ℂ b x) *
      (deriv (chartAt ℂ b ∘ (chartAt ℂ a).symm) (chartAt ℂ a x)) ^ k

/-- The genus of a compact connected Riemann surface is the complex
dimension of its holomorphic one-forms. -/
def genus (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {q : S → ℂ → ℂ | IsHolomorphicDifferential 1 univ q})

/-- A chart-partition expression for the Euclidean area of a quadratic differential. -/
def HasQuadraticArea (U : Set S) (q : S → ℂ → ℂ) (area : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace S := borel S
  ∃ (n : ℕ) (a : Fin n → S) (E : Fin n → Set S),
    (∀ i, MeasurableSet (E i) ∧ E i ⊆ (chartAt ℂ (a i)).source) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧ (⋃ i, E i) = U ∧
    area = ∑ i, ∫⁻ z in (chartAt ℂ (a i)) '' E i, ENNReal.ofReal ‖q (a i) z‖

end SurfaceGeometry

section StableGeometry

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  (P : SurfacePredicates.{u})

/-- Charts and placements on one component of the normalized limit. -/
structure StableComponent (A : Set S) (X : ℕ → MarkedSurface P S) where
  limit : ConformalSurface.{u}
  compact : CompactSpace limit.carrier
  hausdorff : T2Space limit.carrier
  connected : ConnectedSpace limit.carrier
  ends : Finset limit.carrier
  core : ℕ → Set limit.carrier
  core_avoids_ends : ∀ n, core n ⊆ (ends : Set limit.carrier)ᶜ
  exhausts : ∀ K ⊆ (ends : Set limit.carrier)ᶜ, IsCompact K →
    ∀ᶠ n in atTop, K ⊆ core n
  place : ∀ n, C(core n, (X n).surface.carrier)
  injective : ∀ᶠ n in atTop, Injective (place n)
  place_avoids_marks : ∀ n z, place n z ∉ (X n).marking '' A
  endChart : ends → OpenPartialHomeomorph ℂ limit.carrier
  endChart_source : ∀ a, Metric.ball (0 : ℂ) 1 ⊆ (endChart a).source
  endChart_center : ∀ a, endChart a 0 = a
  endChart_holomorphic : ∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (endChart a)
    (Metric.ball (0 : ℂ) 1)
  endChart_disjoint : Pairwise fun a b =>
    Disjoint (endChart a '' Metric.ball (0 : ℂ) 1) (endChart b '' Metric.ball (0 : ℂ) 1)
  movingEndCharts : ∀ (a : ends) (K : Set ℂ), IsCompact K →
    K ⊆ Metric.ball (0 : ℂ) 1 \ {0} → ∀ᶠ n in atTop,
      ∃ (f : ℂ → (X n).surface.carrier) (h : MapsTo (endChart a) K (core n)),
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (interior K) ∧
        ∀ z (hz : z ∈ K), f z = place n ⟨endChart a z, h hz⟩
  radius : limit.carrier → ℝ
  radius_pos : ∀ a ∉ ends, 0 < radius a
  radius_chart : ∀ a ∉ ends,
    Metric.closedBall (chartAt ℂ a a) (radius a) ⊆ (chartAt ℂ a).target
  movingChart : ∀ n, limit.carrier → ℂ → (X n).surface.carrier
  movingChart_holomorphic : ∀ a ∉ ends, ∀ᶠ n in atTop,
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (movingChart n a)
      (Metric.ball (chartAt ℂ a a) (radius a)) ∧
    InjOn (movingChart n a) (Metric.ball (chartAt ℂ a a) (radius a))
  coordinate : ℕ → limit.carrier → ℂ → limit.carrier
  coordinate_agreement : ∀ (a : limit.carrier), a ∉ ends → ∀ K : Set ℂ, IsCompact K →
    K ⊆ Metric.ball (chartAt ℂ a a) (radius a) → ∀ᶠ n in atTop,
      ∃ h : MapsTo (coordinate n a) K (core n),
        ContinuousOn (coordinate n a) K ∧
          (∀ z ∈ K, coordinate n a z ∈ (chartAt ℂ a).source) ∧
          ∀ z (hz : z ∈ K), place n ⟨coordinate n a z, h hz⟩ = movingChart n a z
  coordinate_center : ∀ a ∉ ends, ∀ᶠ n in atTop, coordinate n a (chartAt ℂ a a) = a
  coordinate_limit : ∀ a ∉ ends, TendstoLocallyUniformlyOn
    (fun n z => chartAt ℂ a (coordinate n a z)) id atTop
      (Metric.ball (chartAt ℂ a a) (radius a))
  transition_limit : ∀ a b x : limit.carrier, a ∉ ends → b ∉ ends →
    x ∈ (chartAt ℂ a).source → x ∈ (chartAt ℂ b).source →
    chartAt ℂ a x ∈ Metric.ball (chartAt ℂ a a) (radius a) →
    chartAt ℂ b x ∈ Metric.ball (chartAt ℂ b b) (radius b) →
    ∃ (U : Set ℂ) (v : ℕ → ℂ → ℂ), IsOpen U ∧ chartAt ℂ b x ∈ U ∧
      U ⊆ Metric.ball (chartAt ℂ b b) (radius b) ∧
      TendstoLocallyUniformlyOn v (chartAt ℂ a ∘ (chartAt ℂ b).symm) atTop U ∧
      ∀ᶠ n in atTop, DifferentiableOn ℂ (v n) U ∧
        MapsTo (v n) U (Metric.ball (chartAt ℂ a a) (radius a)) ∧
        EqOn (movingChart n b) (movingChart n a ∘ v n) U

/-- The annulus in a local plumbing family in the coordinate z.
The other end has coordinate t/z. -/
structure PlumbingNeck (X : ℕ → MarkedSurface P S) where
  cutoff : ℝ
  cutoff_pos : 0 < cutoff
  parameter : ℕ → ℂ
  pinches : Tendsto parameter atTop (𝓝 0)
  annulus : ∀ n, ConformalAnnulus (X n).surface
  inner_radius : ∀ n, (annulus n).innerRadius = ‖parameter n‖ / cutoff
  outer_radius : ∀ n, (annulus n).outerRadius = cutoff

/-- Pinching yields the normalized components, their marked placements,
and the thin regions omitted from compact parts of the smooth locus. -/
structure StableLimit (A : Set S) (X : ℕ → MarkedSurface P S) where
  componentCount : ℕ
  component : Fin componentCount → StableComponent P A X
  neckCount : ℕ
  neck : Fin neckCount → PlumbingNeck P X
  neck_avoids_marks : ∀ i n,
    ((neck i).annulus n).embedding '' ((neck i).annulus n).domain ⊆ ((X n).marking '' A)ᶜ
  cuspRadius : ℝ
  cuspRadius_pos : 0 < cuspRadius
  cusp : ∀ n, A → OpenPartialHomeomorph ℂ (X n).surface.carrier
  cusp_source : ∀ n a, Metric.ball (0 : ℂ) cuspRadius ⊆ (cusp n a).source
  cusp_center : ∀ n a, cusp n a 0 = (X n).marking a
  cusp_holomorphic : ∀ n a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (cusp n a)
    (Metric.ball (0 : ℂ) cuspRadius)
  compact_cover : ∀ (T : ℝ), 1 ≤ T → ∀ s : ℝ, 0 < s → s ≤ cuspRadius / 4 →
    ∃ K : ∀ j, Set (component j).limit.carrier,
      (∀ j, IsCompact (K j) ∧ K j ⊆ ((component j).ends : Set (component j).limit.carrier)ᶜ) ∧
      ∀ᶠ n in atTop,
        ((X n).marking '' A)ᶜ ⊆
          (⋃ j, (component j).place n '' (Subtype.val ⁻¹' K j)) ∪
          (⋃ i, ((neck i).annulus n).embedding ''
            {z | Real.exp T * ((neck i).annulus n).innerRadius < ‖z‖ ∧
              ‖z‖ < ((neck i).annulus n).outerRadius / Real.exp T}) ∪
          (⋃ a : A, cusp n a '' Metric.ball (0 : ℂ) s)

/-- Sequential compactness in marked plumbing coordinates. -/
def HasStableDegeneration (A : Set S) : Prop :=
  ∀ X : ℕ → MarkedSurface P S, ∃ s : ℕ → ℕ, StrictMono s ∧
    ∃ G : StableLimit P A (X ∘ s), ∀ n (a : A),
      G.cusp n a '' (Metric.ball (0 : ℂ) G.cuspRadius \ {0}) ⊆ ((X (s n)).marking '' A)ᶜ

end StableGeometry

section ClassicalSurfaceTheory

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  (P : SurfacePredicates.{u})

/-- The punctured surface has negative Euler characteristic. -/
def HyperbolicMarkedType (A : Finset S) : Prop :=
  2 < 2 * genus S + A.card

/-- The Teichmüller distance is the infimum of half the logarithm
of the maximal dilatation in the relative marking class. -/
def teichDistance (A : Set S) (X Y : MarkedSurface P S) : ℝ≥0∞ :=
  sInf {d | ∃ (k : ℝ) (_ : k ∈ Ico (0 : ℝ) 1) (h : X.surface.carrier ≃ₜ Y.surface.carrier),
    P.dilatationBound h k ∧
    P.isotopicRel A ((X.marking.trans h).trans Y.marking.symm) ∧
    d = ENNReal.ofReal (Real.log ((1+k)/(1-k)) / 2)}

/-- Integrable quadratic differentials on the complement of a finite set. -/
abbrev IntegrableQuadraticDifferential (X : ConformalSurface.{u}) (P : Set X.carrier) :=
  {q : X.carrier → ℂ → ℂ //
    IsHolomorphicDifferential 2 Pᶜ q ∧ ∃ a ≠ (⊤ : ℝ≥0∞), HasQuadraticArea Pᶜ q a}


/-- The horizontal and vertical variations of a piecewise smooth loop
in quadratic-differential coordinates. The square root can be chosen
with either sign on a piece. -/
def HasFlatVariations (X : MarkedSurface P S) (A : Set S) (q : X.surface.carrier → ℂ → ℂ)
    (α : CurveClass P A) (horizontal vertical : ℝ) : Prop :=
  ∃ (γ δ : C(Circle, ↥(Aᶜ : Set S))) (hγ : P.essentialCurve γ),
    curveClass P γ hγ = α ∧ P.sameCurveClass δ γ ∧
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (a : Fin n → X.surface.carrier)
      (p b : Fin n → ℝ → ℂ),
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      (∀ i, let J := Icc (t i.castSucc) (t i.succ)
            ContDiffOn ℝ 1 (p i) J ∧ ContinuousOn (b i) J ∧
            ∀ s ∈ J, ∃ z : Circle, (z : ℂ) = Complex.exp (2 * Real.pi * Complex.I * s) ∧
              X.marking (δ z) ∈ (chartAt ℂ (a i)).source ∧
              p i s = chartAt ℂ (a i) (X.marking (δ z)) ∧ b i s ^ 2 = q (a i) (p i s)) ∧
      horizontal = (∑ i, ∫ s in t i.castSucc..t i.succ,
        |(b i s * deriv (p i) s).re|) ∧
      vertical = ∑ i, ∫ s in t i.castSucc..t i.succ,
        |(b i s * deriv (p i) s).im|

/-- Marden–Strebel height minimisation with marked detours. The two
infima of variation can be approached along the same representatives. -/
def HasSimultaneousHeightApproximation (A : Set S) (X : MarkedSurface P S) : Prop :=
  ∀ (q : IntegrableQuadraticDifferential X.surface (X.marking '' A)) (α : CurveClass P A),
    let H := sInf {h : ℝ | ∃ v, HasFlatVariations P X A q.1 α h v}
    let V := sInf {v : ℝ | ∃ h, HasFlatVariations P X A q.1 α h v}
    ∀ ε > 0, ∃ h v, HasFlatVariations P X A q.1 α h v ∧ h < H + ε ∧ v < V + ε


/-- Geometry of measured foliations in intersection coordinates. -/
structure MeasuredFoliationGeometry (A : Set S) (O : MarkedSurface P S) where
  intersection : MeasuredFoliation P O A → MeasuredFoliation P O A → ℝ≥0∞
  continuous_intersection : Continuous (fun p : MeasuredFoliation P O A × MeasuredFoliation P O A =>
    intersection p.1 p.2)
  weighted : ∀ w α, ∃ G : MeasuredFoliation P O A, G.1 = weightedCurve P w α ∧
    ∀ F, intersection F G = (w : ℝ≥0∞) * F.1 α
  compatible_sum : ∀ F G, intersection F G = 0 →
    ∃ H, ∀ J, intersection H J = intersection F J + intersection G J
  hubbardMasur : ∀ X : MarkedSurface P S,
    ∃ e : IntegrableQuadraticDifferential X.surface (X.marking '' A) ≃ₜ MeasuredFoliation P O A,
      ∀ q, HasQuadraticArea (X.marking '' A)ᶜ q.1 (foliationNormSq P X (e q).1) ∧
        (∀ α : CurveClass P A, (e q).1 α = ENNReal.ofReal
          (sInf {h : ℝ | ∃ v, HasFlatVariations P X A q.1 α h v}))

/-- Compact convergence and plumbing [W], the annulus and
foliation inputs [GL], and flat-geodesic heights [MS]. -/
structure ClassicalGeometry (S : Type u) [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] : Prop where
  disjointEssentialCurveBound : ∀ A : Finset S, HyperbolicMarkedType A → genus S ≠ 0 →
    ∀ (n : ℕ) (α : Fin n → CurveClass P (A : Set S)), Injective α →
      (∀ i j, i ≠ j → geometricIntersection P (α i) (α j) = 0) →
      n ≤ 3 * genus S + A.card - 3
  extremalLength : ∀ (A : Finset S) (X : MarkedSurface P S) (α : CurveClass P (A : Set S)),
    foliationNormSq P X (weightedCurve P 1 α) * curveModulus P X α = 1
  stableDegeneration : ∀ A : Finset S, HyperbolicMarkedType A → HasStableDegeneration P (A : Set S)
  flatGeodesics : ∀ (A : Finset S) (X : MarkedSurface P S), HyperbolicMarkedType A →
    HasSimultaneousHeightApproximation P (A : Set S) X
  measuredFoliations : ∀ (A : Finset S) (O : MarkedSurface P S), HyperbolicMarkedType A →
    3 < 3 * genus S + A.card → Nonempty (MeasuredFoliationGeometry P (A : Set S) O)

end ClassicalSurfaceTheory

end TranscendentalThurston
