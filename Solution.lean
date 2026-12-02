module

public import Thurston.Proof.PublicEndpoints
public import Thurston.Proof.ChallengeClassicalGenusZeroGeometry

@[expose] public section

open Set Function Filter Topology MeasureTheory Matrix TauCeti
open scoped NNReal ENNReal Manifold ContDiff unitInterval

noncomputable section

-- Use the same complex normed structures as in the Challenge statements.
attribute [local instance 10000] NormedField.toNormedCommRing
  Complex.instNormedField InnerProductSpace.toNormedSpace

namespace TranscendentalThurston

universe u

section Connected

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]

theorem marked_thurston_exists [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [SecondCountableTopology S] [IsManifold 𝓘(ℂ) ω S]
    (Ω : TopologicalSpace.Opens S) (A : Set S) (f : S → S)
    (hΩ : (Ω : Set S).Nonempty) (hProper : (Ω : Set S) ≠ univ)
    (hf : FiniteType Ω f) (hA : A.Finite) (hSing : singularValues Ω f ⊆ A) (hForward : MapsTo f (A ∩ Ω) A)
    (hClassical : ClassicalSurfaceTheory S) :
    IsRealised f Ω A ↔ ¬ HasThurstonObstruction Ω A f := by
  exact marked_thurston_exists_of_nativeGeometry Ω A f hΩ hProper hf hA hSing hForward
    (fun B g hg hex => hClassical.nativeMarked_of_ray_length hg hex
      (fun G q hq hf hS => hasRegularRayLengthBound_hubbardMasur _ G q hq hf hS))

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
  exact marked_thurston_rigidity_verified Ω A f hΩ hProper hf hA hSing hForward h₁ h₂

theorem transcendental_thurston_exists [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [SecondCountableTopology S] [IsManifold 𝓘(ℂ) ω S]
    (Ω : TopologicalSpace.Opens S) (f : S → S)
    (hΩ : (Ω : Set S).Nonempty) (hProper : (Ω : Set S) ≠ univ)
    (hf : FiniteType Ω f) (hFinite : (singularOrbitSet Ω f).Finite)
    (hClassical : ClassicalSurfaceTheory S) :
    let A := singularOrbitSet Ω f
    IsRealised f Ω A ↔ ¬ HasThurstonObstruction Ω A f := by
  exact transcendental_thurston_exists_of_nativeGeometry Ω f hΩ hProper hf hFinite
    (fun B g hg hex => hClassical.nativeMarked_of_ray_length hg hex
      (fun G q hq hf hS => hasRegularRayLengthBound_hubbardMasur _ G q hq hf hS))


end Connected

section SphereEndpoints

attribute [local instance] OnePoint.instChartedSpace
attribute [local instance] OnePoint.instIsManifold
local notation "Sphere" => OnePoint ℂ

open scoped MatrixGroups
open TauCeti.RiemannSurface

private theorem sphereGenusZero : LiZhongQC.HasGenus Sphere 0 :=
  Thurston.hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)

theorem marked_thurston_exists_on_sphere
    (Ω : TopologicalSpace.Opens Sphere) (A : Set Sphere) (f : Sphere → Sphere)
    (hΩ : (Ω : Set Sphere).Nonempty) (hProper : (Ω : Set Sphere) ≠ univ)
    (hf : @FiniteType Sphere OnePoint.instTopologicalSpace
      OnePoint.instChartedSpace OnePoint.instIsManifold Ω f)
    (hA : A.Finite) (hSing : singularValues Ω f ⊆ A)
    (hForward : MapsTo f (A ∩ Ω) A)
    (hAnalytic : SphereAnalyticAssumptions surfacePredicates) :
    @IsRealised Sphere OnePoint.instTopologicalSpace
      OnePoint.instChartedSpace f Ω A ↔ ¬ HasThurstonObstruction Ω A f := by
  letI : ChartedSpace ℂ Sphere := OnePoint.instChartedSpace
  letI : IsManifold 𝓘(ℂ) ω Sphere := OnePoint.instIsManifold
  exact marked_thurston_exists Ω A f hΩ hProper hf hA hSing hForward hAnalytic.toClassicalGeometry

theorem transcendental_thurston_exists_on_sphere
    (Ω : TopologicalSpace.Opens Sphere) (f : Sphere → Sphere)
    (hΩ : (Ω : Set Sphere).Nonempty) (hProper : (Ω : Set Sphere) ≠ univ)
    (hf : @FiniteType Sphere OnePoint.instTopologicalSpace
      OnePoint.instChartedSpace OnePoint.instIsManifold Ω f)
    (hFinite : (singularOrbitSet Ω f).Finite)
    (hAnalytic : SphereAnalyticAssumptions surfacePredicates) :
    let A := singularOrbitSet Ω f
    @IsRealised Sphere OnePoint.instTopologicalSpace
      OnePoint.instChartedSpace f Ω A ↔ ¬ HasThurstonObstruction Ω A f := by
  letI : ChartedSpace ℂ Sphere := OnePoint.instChartedSpace
  letI : IsManifold 𝓘(ℂ) ω Sphere := OnePoint.instIsManifold
  exact transcendental_thurston_exists Ω f hΩ hProper hf hFinite hAnalytic.toClassicalGeometry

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
  letI : ChartedSpace ℂ Sphere := OnePoint.instChartedSpace
  letI : IsManifold 𝓘(ℂ) ω Sphere := OnePoint.instIsManifold
  exact meromorphic_thurston_of_nativeGeometry e f hOpen hParabolic hInfiniteDegree hFinite
    (fun B hex => hAnalytic.toClassicalGeometry.nativeMarked_of_ray_length
        sphereGenusZero hex
      (fun G q hq hf hS => hasRegularRayLengthBound_hubbardMasur _ G q hq hf hS))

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
  letI : ChartedSpace ℂ Sphere := OnePoint.instChartedSpace
  letI : IsManifold 𝓘(ℂ) ω Sphere := OnePoint.instIsManifold
  exact entire_thurston_of_nativeGeometry e f hOpen hOmits hParabolic hInfiniteDegree hFinite
    (fun B hex => hAnalytic.toClassicalGeometry.nativeMarked_of_ray_length
        sphereGenusZero hex
      (fun G q hq hf hS => hasRegularRayLengthBound_hubbardMasur _ G q hq hf hS))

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
  letI : ChartedSpace ℂ Sphere := OnePoint.instChartedSpace
  letI : IsManifold 𝓘(ℂ) ω Sphere := OnePoint.instIsManifold
  exact rational_thurston_of_nativeGeometry f A hForward hDegree localDegree hLocal
    hBranch hPositive hOrbifold
    (fun B hex => hAnalytic.toClassicalGeometry.nativeMarked_of_ray_length
        sphereGenusZero hex
      (fun G q hq hf hS => hasRegularRayLengthBound_hubbardMasur _ G q hq hf hS))

end SphereEndpoints

end TranscendentalThurston
