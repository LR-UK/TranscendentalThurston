module

public import Thurston.Proof.ChallengeMeromorphicEndpoint
public import Thurston.Proof.ChallengeLevyAdapter

@[expose] public section

open Set Function Topology Thurston SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section
namespace TranscendentalThurston

local instance challengeEntireEndpointSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

theorem entireRealisation_iff_native
    (e : Sphere) (A : Set Sphere) (f : Sphere → Sphere) (H : ℂ → ℂ) :
    EntireRealisation e A f H ↔
      IsOrientedMarkedEntireRealisation (asLocalMap (puncturedSphereOpens e) f) A e H := by
  have hDiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => (H z : Sphere)) ↔ Differentiable ℂ H :=
    forall_congr' fun z =>
      OnePoint.mdifferentiableAt_coe_comp_iff.trans mdifferentiableAt_iff_differentiableAt
  simp only [EntireRealisation, meromorphicRealisation_iff_native, IsOrientedMarkedMeromorphicRealisation,
    IsOrientedMarkedEntireRealisation, hDiff, ← and_assoc, and_self]

/-- Entire realisation and affine uniqueness in the public coordinates,
with the native marked sphere geometry supplied. -/
theorem entire_thurston_of_nativeGeometry (e : Sphere) (f : Sphere → Sphere)
    (hOpen : IsOpenMap (fun x : ({e}ᶜ : Set Sphere) => f x))
    (hOmits : e ∉ f '' ({e}ᶜ : Set Sphere))
    (hParabolic : ParabolicType e f)
    (hInfiniteDegree : ∃ y ∉ singularValues ({e}ᶜ : Set Sphere) f,
      {x : Sphere | x ≠ e ∧ f x = y}.Infinite)
    (hFinite : (singularOrbitSet ({e}ᶜ : Set Sphere) f).Finite)
    (hGeometry : HasSphereThurstonGeometry) :
    let A := singularOrbitSet ({e}ᶜ : Set Sphere) f
    ((∃ H, EntireRealisation e A f H) ↔ ¬ HasLevyCycle ({e}ᶜ : Set Sphere) A f) ∧
      ∀ H₁ H₂, EntireRealisation e A f H₁ → EntireRealisation e A f H₂ →
        ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, H₂ (a * z + b) = a * H₁ z + b := by

  dsimp only
  classical
  let Ω := puncturedSphereOpens e
  let F := asLocalMap Ω f
  have hCont := continuous_map_of_parabolicType e f hParabolic
  have hPost : F.postsingularSet = singularOrbitSet ({e}ᶜ : Set Sphere) f :=
    asLocalMap_postsingularSet Ω f
  have hF : F.postsingularSet.Finite := hPost.symm ▸ hFinite
  let A := hF.toFinset
  have hA : (A : Set Sphere) = singularOrbitSet ({e}ᶜ : Set Sphere) f :=
    hF.coe_toFinset.trans hPost
  obtain ⟨y, hy, hinf⟩ := hInfiniteDegree
  have hReg : y ∈ F.regularValues := by
    change y ∉ F.singularValues at hy
    exact not_not.1 hy
  have hI : ((F.source : Set Sphere) ∩ F.totalize ⁻¹' {y}).Infinite := by
    apply hinf.mono
    rintro x ⟨hx, he⟩
    exact ⟨hx, (F.totalize_eq hx).trans he⟩
  obtain ⟨φ, ψ, H, hp, hψp, hψ, hH, hEq⟩ := hParabolic
  have hE (z : ℂ) : H z = φ (F.totalize (ψ.symm z)) := by
    have heval := F.totalize_eq (sphere_symm_coe_mem_punctured hψ z)
    exact (hEq z).trans (congrArg φ heval.symm)
  have hCard : 3 ≤ A.card := postsingular_card_ge_three_of_parabolic_factorisation
    hF hOpen rfl hReg hI φ ψ hψ hH hE
  have hex : ¬ IsExceptionalType 0 A.card 0 :=
    (not_isExceptionalType_iff_positive_euler_defect 0 A.card).2 (by omega)
  have hOmit : e ∉ range F.map := fun ⟨x, hx⟩ => hOmits ⟨x, x.2, hx⟩
  have hNative := oriented_entire_thurston_of_classical_surface_geometry
    hF hCont hOpen rfl hOmit hReg hI φ ψ ((positiveSphereHomeomorph_iff φ).1 hp)
    ((positiveSphereHomeomorph_iff ψ).1 hψp) hψ hH hE
    hasRelativeSphereQuasiconformalRealisation hGeometry
  have hForward (x : F.source) (hx : (x : Sphere) ∈ A) : F.map x ∈ A :=
    hF.mem_toFinset.2 (F.map_mem_postsingularSet x (hF.mem_toFinset.1 hx))
  have hSing : F.singularValues ⊆ (A : Set Sphere) := by
    rw [hF.coe_toFinset]
    exact F.singularValues_subset_postsingularSet
  let hg := hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)
  obtain ⟨p, hp⟩ := exists_isHoloDiscCover_punctured (X := LZBridge.closedRS Sphere) A hg rfl hex
  have hCycle := hasLevyCycle_iff_native hForward hCont hSing hp
  rw [← hA]
  exact ⟨(exists_congr fun H => entireRealisation_iff_native e A f H).trans
      (hNative.1.trans (not_congr hCycle.symm)),
    fun H₁ H₂ h₁ h₂ => hNative.2 _ _
      ((entireRealisation_iff_native e A f _).1 h₁)
      ((entireRealisation_iff_native e A f _).1 h₂)⟩

end TranscendentalThurston

