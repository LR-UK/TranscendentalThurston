module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Topology.Covering.LocalPower
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import Thurston.Challenge.ClassicalSphereInputs

/-!
# The transcendental Thurston theorem

This project formalises the connected transcendental Thurston theorem
of Bogdanov, Drach, Prochorov and Rempe (Theorem 2.2), the topological
meromorphic and entire criteria (with the entire case due to van Strien),
and the classical rational criterion. The manuscript is available at
https://hexagonmath.org/2612.00110v1.

The existence criteria are currently conditional on classical results that
are well-established, but not yet formalised. These classical results are stated in
`Thurston.Challenge.ClassicalInputs`.
The main existence theorem is also stated separately for the Riemann sphere.
Lean proves stable compactness for spheres with finitely many marks and the
bound on the number of distinct pairwise disjoint essential curve classes.
The sphere existence statements and the meromorphic, entire and rational
criteria then use just the analytic assumptions in
`Thurston.Challenge.ClassicalSphereInputs`.
The rigidity statement (which was already well-known prior to this work) has no classical
surface hypotheses.

As is standard in typical Lean usage, a map on a subset Ω of a surface is
represented by a function on the ambient surface. Its values
outside Ω play no role. Relative isotopies fix each marked point after
the two targets are identified.

This draft gives the Challenge statements. The `sorry` placeholders
mark the theorem statements under review. The proof adapter for
this interface is in progress.
-/

@[expose] public section

open Set Function Filter Topology MeasureTheory Matrix TauCeti
open scoped NNReal ENNReal Manifold ContDiff unitInterval

noncomputable section
namespace TranscendentalThurston

/-- A homeomorphism isotopic to the identity relative to each point of A. -/
def IsotopicRel {S : Type*} [TopologicalSpace S] (A : Set S) (h : S ≃ₜ S) : Prop :=
  ∃ H : AmbientIsotopy S, (∀ t : I, ∀ a ∈ A, H.toContinuousMap (t, a) = a) ∧
    ∀ x, H.final x = h x

section Quasiconformal

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
  [ChartedSpace ℂ S] [ChartedSpace ℂ T]

/-- The expression of f near x in complex coordinates. The inverse source
chart sends a complex coordinate to a point of the source surface. -/
def chartExpression (f : S → T) (x : S) : ℂ → ℂ :=
  chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm

/-- The part of the source chart contained in Ω and mapped into the
target chart. The coordinate formula is used only on this set. -/
def chartDomain (Ω : Set S) (f : S → T) (x : S) : Set ℂ :=
  (chartAt ℂ x) '' ((chartAt ℂ x).source ∩ Ω ∩ f ⁻¹' (chartAt ℂ (f x)).source)

/-- The coordinate weak derivative has Beltrami bound k. -/
def HasBeltramiBound (Ω : Set S) (f : S → T) (k : ℝ) : Prop :=
  ContinuousOn f Ω ∧ ∀ x ∈ Ω,
    ∃ h : IsOpen (chartDomain Ω f x), ∃ D : ℂ → ℂ →L[ℝ] ℂ,
      HasWeakFDerivOn volume ⟨chartDomain Ω f x, h⟩ (chartExpression f x) D ∧
      LocallyIntegrableOn (fun z => ‖D z‖ ^ 2) (chartDomain Ω f x) volume ∧
      ∀ᵐ z ∂volume.restrict (chartDomain Ω f x),
        ‖(D z).complexAntilinearPart‖ ≤ k * ‖(D z).complexLinearPart‖

/-- Analytic quasiregularity with a uniform bound on the Beltrami coefficient. -/
def AnalyticallyQuasiregularOn (Ω : Set S) (f : S → T) : Prop :=
  ∃ k ∈ Ico (0 : ℝ) 1, HasBeltramiBound Ω f k

/-- The weak derivative of a marking is complex linear almost
everywhere on E. -/
def ConformalAEOn (E : Set S) (f : S → T) : Prop :=
  ∀ x : S, ∃ h : IsOpen (chartDomain univ f x), ∃ D : ℂ → ℂ →L[ℝ] ℂ,
    HasWeakFDerivOn volume ⟨chartDomain univ f x, h⟩ (chartExpression f x) D ∧
    ∀ᵐ z ∂volume.restrict (chartDomain E f x),
      (D z).complexAntilinearPart = 0

end Quasiconformal

universe u

section Curves

variable {S : Type*} [TopologicalSpace S] {A : Set S}

/-- The free homotopy classes agree after possibly reversing a loop. -/
def SameCurveClass (γ δ : C(Circle, ↥(Aᶜ : Set S))) : Prop :=
  γ.Homotopic δ ∨ γ.Homotopic (δ.comp ⟨fun z : Circle => z⁻¹, continuous_inv⟩)

/-- An essential simple closed curve in the punctured surface.
The excluded classes are those bounding discs with zero or one mark. -/
def EssentialCurve (γ : C(Circle, ↥(Aᶜ : Set S))) : Prop :=
  Injective γ ∧ (∀ z : ↥(Aᶜ : Set S), ¬ γ.Homotopic (ContinuousMap.const Circle z)) ∧
    ¬ ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ δ : C(Circle, ↥(Aᶜ : Set S)),
      δ.Homotopic γ ∧ ∀ t, (δ t : S) ∈ U

end Curves


/-- The predicates used in the classical hypotheses, in the notation
of this file. -/
def surfacePredicates : SurfacePredicates.{u} where
  dilatationBound h k := HasBeltramiBound univ h k
  isotopicRel := IsotopicRel
  sameCurveClass := SameCurveClass
  essentialCurve := EssentialCurve

/-- The explicit existence hypotheses in ClassicalInputs.lean. -/
abbrev ClassicalSurfaceTheory (S : Type u) [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] :=
  ClassicalGeometry surfacePredicates S

/-- A Riemann surface with its complex atlas. -/
structure RiemannSurface where
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [charts : ChartedSpace ℂ carrier]
  [complexManifold : IsManifold 𝓘(ℂ) ω carrier]

attribute [instance] RiemannSurface.topology RiemannSurface.charts
  RiemannSurface.complexManifold

/-- A value is singular if no neighbourhood of it is evenly covered
by the restriction of f to Ω. In `IsCoveringMapOn g U`, Lean tests even
covering at the points of the target set `U`. An empty covering is allowed. -/
def singularValues {S : Type*} [TopologicalSpace S] (Ω : Set S) (f : S → S) : Set S :=
  {y | ¬ ∃ U : Set S, IsOpen U ∧ y ∈ U ∧ IsCoveringMapOn (fun x : Ω => f x) U}

/-- The union of the singular orbits. An orbit includes its first point
outside Ω and stops there. On a Hausdorff surface a finite singular orbit
set equals its closure. -/
def singularOrbitSet {S : Type*} [TopologicalSpace S] (Ω : Set S) (f : S → S) : Set S :=
  {y | ∃ s ∈ singularValues Ω f, ∃ n : ℕ,
    (∀ j < n, f^[j] s ∈ Ω) ∧ f^[n] s = y}

/-- A quasiregular map on Ω is a holomorphic map after a quasiconformal
change of coordinates on its source. -/
def QuasiregularOn {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    (Ω : TopologicalSpace.Opens S) (f : S → S) : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace ℂ W) (_ : IsManifold 𝓘(ℂ) ω W)
    (ψ : Ω ≃ₜ W) (h : W → S),
    AnalyticallyQuasiregularOn univ ψ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧
    ∀ z : Ω, h (ψ z) = f z

/-- A finite-type quasiregular map is open, has finitely many singular
values, and has no removable isolated point of the source complement. -/
def FiniteType {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    (Ω : TopologicalSpace.Opens S) (f : S → S) : Prop :=
  QuasiregularOn Ω f ∧ IsOpenMap (fun x : Ω => f x) ∧ (singularValues Ω f).Finite ∧
    ∀ a ∉ (Ω : Set S), (∀ᶠ x in 𝓝[≠] a, x ∈ (Ω : Set S)) →
      ¬ ∃ y, Tendsto f (𝓝[(Ω : Set S)] a) (𝓝 y)

/-! ## Realisations -/

section ConnectedSurfaces

variable {S X : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The holomorphic map g on V realises f on Ω relative to A.
The source marking is conformal almost everywhere off Ω. -/
def IsRealisationOf (g : X → X) (V : TopologicalSpace.Opens X)
    (f : S → S) (Ω A : Set S) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g V ∧
    ∃ φ ψ : S ≃ₜ X,
      AnalyticallyQuasiregularOn univ φ ∧ AnalyticallyQuasiregularOn univ ψ ∧
      ConformalAEOn Ωᶜ ψ ∧ IsotopicRel A (ψ.trans φ.symm) ∧
      (V : Set X) = ψ '' Ω ∧ ∀ x ∈ Ω, g (ψ x) = φ (f x)

/-- The map has a holomorphic realisation relative to A. The markings
carry compactness and connectedness of the source to the realised surface. -/
def IsRealised (f : S → S) (Ω A : Set S) : Prop :=
  ∃ (Y : RiemannSurface.{u}) (V : TopologicalSpace.Opens Y.carrier) (g : Y.carrier → Y.carrier),
    IsRealisationOf g V f Ω A

end ConnectedSurfaces

/-! ## Obstructions -/

section Curves

variable {S : Type*} [TopologicalSpace S] {A : Set S}

/-- γ is a simple closed lift of β in Ω of degree d, with the indicated parametrisation. -/
def ClosedLift (Ω : Set S) (f : S → S) (γ β : C(Circle, S)) (d : ℕ) : Prop :=
  0 < d ∧ Injective γ ∧ ∀ z : Circle, γ z ∈ Ω ∧ f (γ z) = β (z ^ d)

/-- The set of essential closed lifts of β isotopic to γ relative to A,
considered as subsets of the ambient surface S. -/
def liftImages (Ω A : Set S) (f : S → S) (γ β : C(Circle, ↥(Aᶜ : Set S))) : Set (Set S) :=
  {L | ∃ (δ : C(Circle, ↥(Aᶜ : Set S))) (d : ℕ),
    ClosedLift Ω f ((ContinuousMap.subtypeVal (Aᶜ : Set S)).comp δ) ((ContinuousMap.subtypeVal (Aᶜ : Set S)).comp β) d ∧
    EssentialCurve δ ∧ SameCurveClass δ γ ∧ L = range (fun z => (δ z : S))}

/-- The transition entry from β to γ is the sum of reciprocal degrees
of essential closed lifts of β in the class of γ. The degree is the
number of points of the lifted curve above β(1). -/
def transitionEntry (Ω : Set S) (f : S → S) (γ β : C(Circle, ↥(Aᶜ : Set S))) : ℝ≥0∞ :=
  ∑' L : liftImages Ω A f γ β, ((Nat.card {x : S // x ∈ (L : Set S) ∧ f x = (β 1 : S)} : ℕ) :
    ℝ≥0∞)⁻¹

/-- A stable multicurve whose transition matrix has spectral radius
at least one. All matrix entries are finite. -/
def HasThurstonObstruction (Ω A : Set S) (f : S → S) : Prop :=
  ∃ (n : ℕ) (Γ : Fin n → C(Circle, ↥(Aᶜ : Set S))),
    (∀ i, EssentialCurve (Γ i)) ∧
    (∀ i j, i ≠ j → Disjoint (range (Γ i)) (range (Γ j)) ∧ ¬ SameCurveClass (Γ i) (Γ j)) ∧
    (∀ j (γ : C(Circle, ↥(Aᶜ : Set S))) d,
      ClosedLift Ω f ((ContinuousMap.subtypeVal (Aᶜ : Set S)).comp γ) ((ContinuousMap.subtypeVal (Aᶜ : Set S)).comp (Γ j)) d →
      EssentialCurve γ → ∃ i, SameCurveClass γ (Γ i)) ∧
    (∀ i j, transitionEntry Ω f (Γ i) (Γ j) ≠ ⊤) ∧
    1 ≤ spectralRadius ℂ (A := Matrix (Fin n) (Fin n) ℂ)
      (fun i j => ((transitionEntry Ω f (Γ i) (Γ j)).toReal : ℂ))

end Curves

/-! ## The connected theorem -/

section ConnectedSurfaces

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Theorem 2.2, existence. Realisability relative to A is equivalent
to absence of a Thurston obstruction relative to A. -/
theorem marked_thurston_exists [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [SecondCountableTopology S] [IsManifold 𝓘(ℂ) ω S]
    (Ω : TopologicalSpace.Opens S) (A : Set S) (f : S → S)
    (hΩ : (Ω : Set S).Nonempty) (hProper : (Ω : Set S) ≠ univ)
    (hf : FiniteType Ω f) (hA : A.Finite) (hSing : singularValues Ω f ⊆ A) (hForward : MapsTo f (A ∩ Ω) A)
    (hClassical : ClassicalSurfaceTheory S) :
    IsRealised f Ω A ↔ ¬ HasThurstonObstruction Ω A f := by
  sorry

/-- Theorem 2.2, rigidity. Any two realisations are conformally
conjugate on their full domains. -/
theorem marked_thurston_rigidity [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [SecondCountableTopology S] [IsManifold 𝓘(ℂ) ω S]
    (Ω : TopologicalSpace.Opens S) (A : Set S) (f : S → S)
    (hΩ : (Ω : Set S).Nonempty) (hProper : (Ω : Set S) ≠ univ)
    (hf : FiniteType Ω f) (hA : A.Finite)
    (hSing : singularValues Ω f ⊆ A) (hForward : MapsTo f (A ∩ Ω) A)
    {Y₁ Y₂ : RiemannSurface.{u}}
    {V₁ : TopologicalSpace.Opens Y₁.carrier} {V₂ : TopologicalSpace.Opens Y₂.carrier}
    {g₁ : Y₁.carrier → Y₁.carrier} {g₂ : Y₂.carrier → Y₂.carrier}
    (h₁ : IsRealisationOf g₁ V₁ f Ω A) (h₂ : IsRealisationOf g₂ V₂ f Ω A) :
    ∃ c : Y₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y₂.carrier,
      c '' (V₁ : Set Y₁.carrier) = V₂ ∧ ∀ z ∈ V₁, g₂ (c z) = c (g₁ z) := by
  sorry

/-- The main existence theorem with the singular orbit set as marking. -/
theorem transcendental_thurston_exists [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [SecondCountableTopology S] [IsManifold 𝓘(ℂ) ω S]
    (Ω : TopologicalSpace.Opens S) (f : S → S)
    (hΩ : (Ω : Set S).Nonempty) (hProper : (Ω : Set S) ≠ univ)
    (hf : FiniteType Ω f) (hFinite : (singularOrbitSet Ω f).Finite)
    (hClassical : ClassicalSurfaceTheory S) :
    let A := singularOrbitSet Ω f
    IsRealised f Ω A ↔ ¬ HasThurstonObstruction Ω A f := by
  sorry

end ConnectedSurfaces


/-! ## The main theorem on the sphere -/

section SphereExistence

attribute [local instance] OnePoint.instChartedSpace
attribute [local instance] OnePoint.instIsManifold
local notation "Sphere" => OnePoint ℂ

/-- The existence part of Theorem 2.2 on the Riemann sphere, for any
finite forward marking that contains the singular values. The only
classical assumptions are the analytic ones in ClassicalSphereInputs. -/
theorem marked_thurston_exists_on_sphere
    (Ω : TopologicalSpace.Opens Sphere) (A : Set Sphere) (f : Sphere → Sphere)
    (hΩ : (Ω : Set Sphere).Nonempty) (hProper : (Ω : Set Sphere) ≠ univ)
    (hf : FiniteType Ω f) (hA : A.Finite) (hSing : singularValues Ω f ⊆ A)
    (hForward : MapsTo f (A ∩ Ω) A)
    (hAnalytic : SphereAnalyticAssumptions surfacePredicates) :
    IsRealised f Ω A ↔ ¬ HasThurstonObstruction Ω A f := by
  sorry

/-- The main theorem on the sphere with the singular orbit set as
marking. The rigidity statement above also applies to sphere maps. -/
theorem transcendental_thurston_exists_on_sphere
    (Ω : TopologicalSpace.Opens Sphere) (f : Sphere → Sphere)
    (hΩ : (Ω : Set Sphere).Nonempty) (hProper : (Ω : Set Sphere) ≠ univ)
    (hf : FiniteType Ω f) (hFinite : (singularOrbitSet Ω f).Finite)
    (hAnalytic : SphereAnalyticAssumptions surfacePredicates) :
    let A := singularOrbitSet Ω f
    IsRealised f Ω A ↔ ¬ HasThurstonObstruction Ω A f := by
  sorry

end SphereExistence

/-! ## Meromorphic and entire maps -/

section Meromorphic

attribute [local instance] OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

/-- An orientation-preserving homeomorphism of the sphere. Its degree
is +1, equivalently it is homotopic to the identity. -/
def PositiveSphereHomeomorph (h : Sphere ≃ₜ Sphere) : Prop :=
  (h : C(Sphere, Sphere)).Homotopic (ContinuousMap.id Sphere)

/-- Parabolic type means that independent oriented sphere coordinates
give a meromorphic expression on ℂ. The source puncture goes to ∞. -/
def ParabolicType (e : Sphere) (f : Sphere → Sphere) : Prop :=
  ∃ (α β : Sphere ≃ₜ Sphere) (H : ℂ → Sphere),
    PositiveSphereHomeomorph α ∧ PositiveSphereHomeomorph β ∧ β e = OnePoint.infty ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H ∧ ∀ z : ℂ, H z = α (f (β.symm z))

/-- The same type of factorisation, with the two coordinates isotopic
relative to the postsingular points. -/
def MeromorphicRealisation (e : Sphere) (A : Set Sphere) (f : Sphere → Sphere)
    (H : ℂ → Sphere) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H ∧ ∃ α β : Sphere ≃ₜ Sphere,
    PositiveSphereHomeomorph α ∧ PositiveSphereHomeomorph β ∧
    IsotopicRel A (β.trans α.symm) ∧ β e = OnePoint.infty ∧
    ∀ z : ℂ, H z = α (f (β.symm z))

/-- An affine map of ℂ extended to fix the point at infinity. -/
def affineExtension (a b : ℂ) (z : Sphere) : Sphere :=
  z.elim OnePoint.infty (fun w => ((a * w + b : ℂ) : Sphere))

/-- Theorem 1.1 of the manuscript, expressed using an oriented parabolic
factorisation and an infinite regular fibre. A post-singularly finite map
satisfying these conditions has a meromorphic realisation exactly when
it has no obstruction. The realisation is unique up to affine conjugacy. -/
theorem meromorphic_thurston (e : Sphere) (f : Sphere → Sphere)
    (hOpen : IsOpenMap (fun x : ({e}ᶜ : Set Sphere) => f x))
    (hParabolic : ParabolicType e f)
    (hInfiniteDegree : ∃ y ∉ singularValues ({e}ᶜ : Set Sphere) f,
      {x : Sphere | x ≠ e ∧ f x = y}.Infinite)
    (hFinite : (singularOrbitSet ({e}ᶜ : Set Sphere) f).Finite)
    (hAnalytic : SphereAnalyticAssumptions surfacePredicates) :
    let A := singularOrbitSet ({e}ᶜ : Set Sphere) f
    ((∃ H, MeromorphicRealisation e A f H) ↔ ¬ HasThurstonObstruction ({e}ᶜ : Set Sphere) A f) ∧
      ∀ H₁ H₂, MeromorphicRealisation e A f H₁ → MeromorphicRealisation e A f H₂ →
        ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, H₂ (a * z + b) = affineExtension a b (H₁ z) := by
  sorry

/-- A cyclic family of distinct disjoint essential classes with a
degree-one lift of the next curve in the class of each curve. -/
def HasLevyCycle {S : Type*} [TopologicalSpace S] (Ω A : Set S) (f : S → S) : Prop :=
  ∃ (n : ℕ) (hn : 0 < n) (γ : Fin n → C(Circle, ↥(Aᶜ : Set S))),
    (∀ i, EssentialCurve (γ i)) ∧
    (∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j)) ∧ ¬ SameCurveClass (γ i) (γ j)) ∧
    ∀ i, ∃ δ : C(Circle, ↥(Aᶜ : Set S)),
      ClosedLift Ω f ((ContinuousMap.subtypeVal (Aᶜ : Set S)).comp δ)
        ((ContinuousMap.subtypeVal (Aᶜ : Set S)).comp (γ ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)) 1 ∧ SameCurveClass δ (γ i)

/-- A meromorphic realisation whose values lie in the plane. -/
def EntireRealisation (e : Sphere) (A : Set Sphere) (f : Sphere → Sphere) (H : ℂ → ℂ) : Prop :=
  Differentiable ℂ H ∧ MeromorphicRealisation e A f (fun z => ((H z : ℂ) : Sphere))

/-- The transcendental entire criterion of Sebastian van Strien,
Theorems A and B of [*The Thurston algorithm for general entire maps on
the complex plane: Existence and uniqueness*](https://arxiv.org/abs/2611.27925v1).
This follows from Theorem 1.1 and the Lévy-cycle equivalence in
Lemma 10.1 of the transcendental Thurston manuscript. -/
theorem entire_thurston (e : Sphere) (f : Sphere → Sphere)
    (hOpen : IsOpenMap (fun x : ({e}ᶜ : Set Sphere) => f x))
    (hOmits : e ∉ f '' ({e}ᶜ : Set Sphere))
    (hParabolic : ParabolicType e f)
    (hInfiniteDegree : ∃ y ∉ singularValues ({e}ᶜ : Set Sphere) f,
      {x : Sphere | x ≠ e ∧ f x = y}.Infinite)
    (hFinite : (singularOrbitSet ({e}ᶜ : Set Sphere) f).Finite)
    (hAnalytic : SphereAnalyticAssumptions surfacePredicates) :
    let A := singularOrbitSet ({e}ᶜ : Set Sphere) f
    ((∃ H, EntireRealisation e A f H) ↔ ¬ HasLevyCycle ({e}ᶜ : Set Sphere) A f) ∧
      ∀ H₁ H₂, EntireRealisation e A f H₁ → EntireRealisation e A f H₂ →
        ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, H₂ (a * z + b) = a * H₁ z + b := by
  sorry

end Meromorphic



/-! ## The rational theorem -/

section Rational

attribute [local instance] OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ
open scoped MatrixGroups
open TauCeti.RiemannSurface

/-- The local orientation test at a regular point. A positively traversed
small coordinate circle has winding number one about the image of its centre. -/
def HasPositiveLocalWinding (f : Sphere → Sphere) (x : Sphere) : Prop :=
  ∃ r > 0, ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (L t) =
        chartExpression f x (chartAt ℂ x x + ρ * Complex.exp (2 * Real.pi * Complex.I * t)) -
          chartExpression f x (chartAt ℂ x x)) →
    L 1 - L 0 = 2 * Real.pi * Complex.I

/-- The exceptional parabolic orbifold of signature (2,2,2,2). -/
def HasOrbifoldSignature2222 (f : Sphere → Sphere) (localDegree : Sphere → ℕ) : Prop :=
  ∃ P : Finset Sphere, P.card = 4 ∧
    (∀ x, x ∈ P ↔ ∃ y : Sphere, 1 < localDegree y ∧ ∃ n : ℕ, 0 < n ∧ f^[n] y = x) ∧
    (∀ x, 1 < localDegree x → localDegree x = 2) ∧ ∀ x ∈ P, localDegree x = 1

/-- The sphere map of a rational function realises the marked branched cover. -/
def IsRationalRealisation (F : RatFunc ℂ) (f : Sphere → Sphere) (A : Set Sphere) : Prop :=
  ∃ φ ψ : Sphere ≃ₜ Sphere,
    PositiveSphereHomeomorph φ ∧ PositiveSphereHomeomorph ψ ∧ IsotopicRel A (ψ.trans φ.symm) ∧
    ∀ x, MeromorphicFunction.ratFuncEquiv F (ψ x) = φ (f x)

/-- The marked rational Thurston criterion from §12 of the manuscript.
Local power charts and positive winding at a regular point express the
orientation-preserving branched-cover conditions. The map has degree at
least two, and the orbifold signature (2,2,2,2) is excluded. The realisation
is unique up to Möbius conjugacy. -/
theorem rational_thurston (f : Sphere → Sphere) (A : Finset Sphere)
    (hForward : MapsTo f (A : Set Sphere) A) (hDegree : ¬ Injective f)
    (localDegree : Sphere → ℕ) (hLocal : ∀ x, TauCeti.IsLocalPowerAt f x (localDegree x))
    (hBranch : ∀ x, 1 < localDegree x → f x ∈ A)
    (hPositive : ∃ x, localDegree x = 1 ∧ HasPositiveLocalWinding f x)
    (hOrbifold : ¬ HasOrbifoldSignature2222 f localDegree)
    (hAnalytic : SphereAnalyticAssumptions surfacePredicates) :
    ((∃ F : RatFunc ℂ, IsRationalRealisation F f A) ↔ ¬ HasThurstonObstruction univ A f) ∧
      ∀ F G : RatFunc ℂ, IsRationalRealisation F f A → IsRationalRealisation G f A →
        ∃ C : GL (Fin 2) ℂ, ∀ z : Sphere,
          MeromorphicFunction.ratFuncEquiv G (C • z) = C • MeromorphicFunction.ratFuncEquiv F z := by
  sorry

end Rational

end TranscendentalThurston
