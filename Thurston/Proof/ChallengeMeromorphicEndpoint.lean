module

public import Thurston.Proof.ChallengeObstructionAdapter
public import Thurston.Proof.ChallengeOrbitAndLiftBridge
public import Thurston.Obstruction.ParabolicThurstonWithClassicalInputs
public import Thurston.Obstruction.RelativeSphereQuasiconformalRealisation

@[expose] public section

open Set Function Topology TopologicalSpace Thurston SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section
namespace TranscendentalThurston

local instance challengeMeromorphicEndpointSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

/-- The punctured sphere with the indicated point deleted. -/
def puncturedSphereOpens (e : Sphere) : Opens Sphere := ⟨{e}ᶜ, isOpen_compl_singleton⟩

theorem sphere_symm_coe_mem_punctured
    {e : Sphere} {ψ : Sphere ≃ₜ Sphere} (hψ : ψ e = OnePoint.infty) (z : ℂ) :
    ψ.symm (z : Sphere) ∈ puncturedSphereOpens e := by
  change ψ.symm (z : Sphere) ≠ e
  intro h
  apply OnePoint.coe_ne_infty z
  rw [← hψ, ← h, ψ.apply_symm_apply]

/-- The realisation predicates agree for the actual punctured domain. -/
theorem meromorphicRealisation_iff_native
    (e : Sphere) (A : Set Sphere) (f : Sphere → Sphere) (H : ℂ → Sphere) :
    MeromorphicRealisation e A f H ↔
      IsOrientedMarkedMeromorphicRealisation (asLocalMap (puncturedSphereOpens e) f) A e H := by
  have hEval (ψ : Sphere ≃ₜ Sphere) (hψ : ψ e = OnePoint.infty) (z : ℂ) :
      (asLocalMap (puncturedSphereOpens e) f).totalize (ψ.symm (z : Sphere)) = f (ψ.symm z) :=
    (asLocalMap (puncturedSphereOpens e) f).totalize_eq (sphere_symm_coe_mem_punctured hψ z)
  constructor
  · rintro ⟨hH, φ, ψ, hφ, hP, hIso, hψ, hEq⟩
    exact ⟨hH, φ, ψ, (positiveSphereHomeomorph_iff φ).1 hφ, (positiveSphereHomeomorph_iff ψ).1 hP,
      (isotopicRel_iff A _).1 hIso, hψ, fun z => by rw [hEval ψ hψ z, hEq z]⟩
  · rintro ⟨hH, φ, ψ, hφ, hP, hIso, hψ, hEq⟩
    exact ⟨hH, φ, ψ, (positiveSphereHomeomorph_iff φ).2 hφ, (positiveSphereHomeomorph_iff ψ).2 hP,
      (isotopicRel_iff A _).2 hIso, hψ, fun z => by simpa only [hEval ψ hψ z] using hEq z⟩

/-- The given parabolic expression is continuous on the punctured sphere. -/
theorem continuous_map_of_parabolicType (e : Sphere) (f : Sphere → Sphere)
    (h : ParabolicType e f) : Continuous (asLocalMap (puncturedSphereOpens e) f).map := by
  obtain ⟨φ, ψ, H, -, -, hψ, hH, hEq⟩ := h
  let Ω := puncturedSphereOpens e
  let k : Ω → ({(OnePoint.infty : Sphere)}ᶜ : Set Sphere) :=
    fun x => ⟨ψ (x : Sphere), fun h => x.2 (ψ.injective (h.trans hψ.symm))⟩
  let hCoord : Ω → ℂ := sphereAffineHomeomorph.symm ∘ k
  have hK : Continuous k := (ψ.continuous.comp continuous_subtype_val).subtype_mk _
  have hc : Continuous hCoord := sphereAffineHomeomorph.symm.continuous.comp hK
  have hRead (x : Ω) : (hCoord x : Sphere) = ψ (x : Sphere) := by
    have he := congrArg Subtype.val (sphereAffineHomeomorph.apply_symm_apply (k x))
    rw [coe_sphereAffineHomeomorph] at he
    exact he
  have hF : (asLocalMap Ω f).map = φ.symm ∘ H ∘ hCoord := by
    funext x
    let x' : Ω := ⟨x, x.property⟩
    change f (x' : Sphere) = φ.symm (H (hCoord x'))
    exact ((congrArg φ.symm (hEq _)).trans (by rw [hRead, ψ.symm_apply_apply, φ.symm_apply_apply])).symm
  rw [hF]
  exact φ.symm.continuous.comp (hH.continuous.comp hc)

/-- Meromorphic existence and affine uniqueness in the public
coordinates, with the native marked geometry supplied. -/
theorem meromorphic_thurston_of_nativeGeometry (e : Sphere) (f : Sphere → Sphere)
    (hOpen : IsOpenMap (fun x : ({e}ᶜ : Set Sphere) => f x))
    (hParabolic : ParabolicType e f)
    (hInfiniteDegree : ∃ y ∉ singularValues ({e}ᶜ : Set Sphere) f,
      {x : Sphere | x ≠ e ∧ f x = y}.Infinite)
    (hFinite : (singularOrbitSet ({e}ᶜ : Set Sphere) f).Finite)
    (hGeometry : HasSphereThurstonGeometry) :
    let A := singularOrbitSet ({e}ᶜ : Set Sphere) f
    ((∃ H, MeromorphicRealisation e A f H) ↔ ¬ HasThurstonObstruction ({e}ᶜ : Set Sphere) A f) ∧
      ∀ H₁ H₂, MeromorphicRealisation e A f H₁ → MeromorphicRealisation e A f H₂ →
        ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, H₂ (a * z + b) = affineExtension a b (H₁ z) := by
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
  have hNative := oriented_meromorphic_thurston_of_classical_surface_geometry
    hF hCont hOpen rfl hReg hI φ ψ ((positiveSphereHomeomorph_iff φ).1 hp)
    ((positiveSphereHomeomorph_iff ψ).1 hψp) hψ hH hE
    hasRelativeSphereQuasiconformalRealisation hGeometry
  have hForward (x : F.source) (hx : (x : Sphere) ∈ A) : F.map x ∈ A :=
    hF.mem_toFinset.2 (F.map_mem_postsingularSet x (hF.mem_toFinset.1 hx))
  have hSing : F.singularValues ⊆ (A : Set Sphere) := by
    rw [hF.coe_toFinset]
    exact F.singularValues_subset_postsingularSet
  let hg := hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)
  obtain ⟨p, hp⟩ := exists_isHoloDiscCover_punctured (X := LZBridge.closedRS Sphere) A hg rfl hex
  have hObs := hasThurstonObstruction_iff_native hForward hCont hSing hp
  rw [← hA]
  refine ⟨?_, ?_⟩
  · exact (exists_congr fun H => meromorphicRealisation_iff_native e A f H).trans
      (hNative.1.trans (not_congr hObs.symm))
  · intro H₁ H₂ h₁ h₂
    obtain ⟨J, a, b, ha, hInf, hFin, he⟩ := hNative.2 _ _
      ((meromorphicRealisation_iff_native e A f _).1 h₁)
      ((meromorphicRealisation_iff_native e A f _).1 h₂)
    have hJ (z : Sphere) : J z = affineExtension a b z := by
      induction z using OnePoint.rec with
      | infty => exact hInf
      | coe z => exact hFin z
    exact ⟨a, b, ha, fun z => (he z).trans (hJ (H₁ z))⟩

end TranscendentalThurston

