module

public import Thurston.Cylinder.CaseERay
public import Thurston.Cylinder.RayAssembly
public import Thurston.MS.LocalInverse

@[expose] public section

/-! # Holomorphic stretching of finite-degree cylinder lifts on the ray -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {f : SurfaceDynamics.LocalMap S}

/-- A lifted cylinder stretches holomorphically in the marked pullback. The downstairs
stretch is holomorphic, and the upstairs stretch is its lift by a local holomorphic inverse. -/
theorem mdifferentiableAt_stretched_cylinder_lift_ray {A : Set S} (hf : Continuous f.map)
    (hAc : IsClosed A) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₁ : IsPullbackChain f M₁ k)
    {U₀ : TopologicalSpace.Opens (M₀ 0).carrier} {U₁ : TopologicalSpace.Opens (M₁ 0).carrier}
    {TU : U₀ ≃ₜ U₁} (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hT : IsTeichmullerMap TU q q' kk)
    (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    (p₀ : U₀) {F : ℂ → U₀} {Ft : ℂ → (M₀ k).carrier} {w : ℝ}
    (hF : IsVerticalCylinderChart q F w)
    (hFt : ∀ z ∈ flatStrip w, ContinuousAt Ft z)
    (hD : MapsTo Ft (flatStrip w) (compDomain f A M₀ k))
    (hproj : ∀ z ∈ flatStrip w, compMapU f M₀ k U₀ p₀ (Ft z) = F z)
    {z : ℂ} (hz : z ∈ flatStrip (Real.exp t * w)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (((M₀ k).marking.symm.trans (M₁ k).marking) ∘ Ft ∘ unstretch t) z := by
  let R := (M₀ k).marking.symm.trans (M₁ k).marking
  let H := R ∘ Ft ∘ unstretch t
  have hz' : unstretch t z ∈ flatStrip w := unstretch_mem hz
  have hy : H z ∈ compDomain f A M₁ k := relMarking_mem_compDomain (hD hz')
  have hHc : ContinuousAt H z :=
    R.continuous.continuousAt.comp ((hFt _ hz').comp (continuous_unstretch t).continuousAt)
  have hloc (y : (M₁ k).carrier) (hy : y ∈ compDomain f A M₁ k) :
      ∃ N ∈ 𝓝 y, InjOn (compMap f M₁ k) N :=
    let ⟨N, hN, hi, _⟩ := exists_nhds_injOn_compMap hf hAc hsing hA hc₁ hy
    ⟨N, hN, hi⟩
  obtain ⟨J, hJ, hJI⟩ := MS.exists_localInverse_of_isOpen (isOpen_compDomain hf hAc M₁ k)
    (fun y hy => mdifferentiableAt_compMap hc₁ y hy.1) hloc _ hy
  let B : ℂ → (M₁ 0).carrier := (Subtype.val : U₁ → (M₁ 0).carrier) ∘ TU ∘ F ∘ unstretch t
  have hB : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) B z := by
    obtain ⟨hFc, hFa, hFn⟩ := hF _ hz'
    exact ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).comp z
      (mdifferentiableAt_teich_stretch hT hK hFc hFa hFn)
  have hcomp : compMap f M₁ k ∘ H =ᶠ[𝓝 z] B := by
    filter_upwards [(continuous_unstretch t).continuousAt.preimage_mem_nhds
      ((show IsOpen (flatStrip w) from isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz')] with z' hz'
    change compMap f M₁ k (R (Ft (unstretch t z'))) = ((TU (F (unstretch t z')) : U₁) : _)
    rw [compMap_relMarking, ← hproj _ hz', hTU, compMapU_val (hU₀ _ (hD hz'))]
  have hdiff := (hJ.comp z (hB.congr_of_eventuallyEq hcomp))
  refine hdiff.congr_of_eventuallyEq ?_
  exact (hHc.eventually hJI).mono fun z' hz' => hz'.symm

end Thurston
