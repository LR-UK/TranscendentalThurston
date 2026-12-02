module

public import Thurston.Obstruction.MarkedRationalAllMarkings
public import Thurston.Obstruction.MarkedObstructionTransport
public import Thurston.Obstruction.RationalOrbifoldTransport
public import Thurston.Obstruction.TopologicalRationalMarkings
public import Thurston.Obstruction.TopologicalSphereQRRepresentative

@[expose] public section

/-! # Transport of the rational criterion to topological sphere coordinates -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff Matrix MatrixGroups Classical
noncomputable section
namespace Thurston

local instance topologicalRationalTransportSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

local notation "Sphere" => OnePoint ℂ

/-- Rational realisation with positive topological markings is invariant
under an isotopic change of the two sphere coordinates. -/
theorem isTopologicalRationalRealisation_iff_of_coordinates
    {f g : LocalMap Sphere} {A B : Set Sphere} {F : RatFunc ℂ}
    (a β : Sphere ≃ₜ Sphere) (ha : PositiveSphereHomeomorph a)
    (hβ : PositiveSphereHomeomorph β)
    (hBA : B = a '' A) (hBB : B = β '' A)
    (hIso : IsotopicToIdRel A (a.trans β.symm))
    (hMap : ∀ x, g.totalize (β x) = a (f.totalize x)) :
    IsTopologicalRationalRealisation f A F ↔ IsTopologicalRationalRealisation g B F := by
  constructor
  · rintro ⟨u, v, hu, hv, hi, he⟩
    refine ⟨a.symm.trans u, β.symm.trans v, ha.symm.trans hu, hβ.symm.trans hv, ?_, ?_⟩
    · rw [hBA]
      exact ((hIso.conj a).trans (hi.conj a)).congr fun x => by
        change a (u.symm (v (a.symm (a (β.symm (a (a.symm x))))))) =
          a (u.symm (v (β.symm x)))
        rw [a.apply_symm_apply, a.symm_apply_apply]
    · intro z
      obtain ⟨x, rfl⟩ := β.surjective z
      change MeromorphicFunction.ratFuncEquiv F (v (β.symm (β x))) =
        u (a.symm (g.totalize (β x)))
      rw [β.symm_apply_apply, hMap, a.symm_apply_apply, he]
  · rintro ⟨u, v, hu, hv, hi, he⟩
    refine ⟨a.trans u, β.trans v, ha.trans hu, hβ.trans hv, ?_, ?_⟩
    · have hj := hi.conj β.symm
      rw [hBB, image_image] at hj
      simp only [β.symm_apply_apply, image_id'] at hj
      exact (hj.trans hIso.symm).congr fun x => by
        change a.symm (β (β.symm (u.symm (v (β.symm.symm x))))) =
          a.symm (u.symm (v (β x)))
        rw [β.apply_symm_apply, Homeomorph.symm_symm]
    · intro x
      change MeromorphicFunction.ratFuncEquiv F (v (β x)) = u (a (f.totalize x))
      rw [he, hMap]

/-- The orientable rational Thurston criterion for a topological sphere map
equipped with an independent positive holomorphic sphere model. Relative
quasiconformal approximation lets the same criterion and uniqueness apply
to arbitrary positive topological markings. -/
theorem topological_rational_thurston_of_positive_sphere_model
    {f : LocalMap Sphere} {A : Finset Sphere}
    (hFull : (f.source : Set Sphere) = univ)
    (hForward : ∀ x : f.source, (x : Sphere) ∈ (A : Set Sphere) → f.map x ∈ A)
    (hNi : ¬ Injective f.totalize)
    (d : Sphere → ℕ) (hLocal : ∀ x, IsLocalPowerAt f.totalize x (d x))
    (hBranch : ∀ x, 1 < d x → f.totalize x ∈ A)
    (hOrb : ¬ HasOrbifoldSignature2222 f.totalize d)
    (β : Sphere ≃ₜ Sphere) (hβ : PositiveSphereHomeomorph β)
    (G : FiniteHolomorphicMap Sphere Sphere) (hEq : ∀ x, G (β x) = f.totalize x)
    (hApprox : HasRelativeSphereQuasiconformalApproximation)
    (hGeom : ∀ (B : Finset Sphere) (hex : ¬ IsExceptionalType 0 B.card 0),
      TeichM.MarkedThurstonGeometry (A := B)
        (hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)) hex) :
    ((∃ F : RatFunc ℂ, IsTopologicalRationalRealisation f (A : Set Sphere) F) ↔
      ¬ HasThurstonObstruction hForward) ∧
    ∀ {F₁ F₂ : RatFunc ℂ},
      IsTopologicalRationalRealisation f (A : Set Sphere) F₁ →
      IsTopologicalRationalRealisation f (A : Set Sphere) F₂ →
      ∃ C : GL (Fin 2) ℂ, ∀ z : Sphere,
        MeromorphicFunction.ratFuncEquiv F₂ (C • z) =
          C • MeromorphicFunction.ratFuncEquiv F₁ z := by
  obtain ⟨a, ha, haIso⟩ := hApprox A β hβ
  have haPos := positiveSphereHomeomorph_of_isQuasiconformal a ha
  obtain ⟨K, hK⟩ := ha
  let g := f.coordinateRepresentative a β
  let B := A.image a
  obtain ⟨hSing, hGFull, hg, hOpen, hGSing, hQC, hDisc, hGLocal⟩ :=
    total_quasiregular_representative_of_sphere_model hFull A β a G hEq d hLocal hBranch hK
  have hAgree (x : Sphere) (hx : x ∈ A) : a x = β x := by
    exact β.symm_apply_eq.1 (haIso.apply_eq (show x ∈ (A : Set Sphere) from hx))
  have hβImage : B = A.image β := Finset.image_congr hAgree
  have hAll (x : Sphere) : x ∈ (f.source : Set Sphere) := hFull.symm ▸ mem_univ x
  have hAllG (x : Sphere) : x ∈ (g.source : Set Sphere) := hGFull.symm ▸ mem_univ x
  have hDom (x : Sphere) : β x ∈ g.source ↔ x ∈ f.source :=
    iff_of_true (hAllG (β x)) (hAll x)
  have hRead (x : Sphere) : g.totalize (β x) = a (f.totalize x) :=
    f.coordinateRepresentative_totalize_apply a β (hAll x)
  have hMap (x : f.source) : g.map ⟨β (x : Sphere), (hDom x).2 x.2⟩ = a (f.map x) := by
    simpa only [g.totalize_eq ((hDom x).2 x.2), f.totalize_eq x.2] using hRead x
  have hf : Continuous f.map := by
    have hfEq : f.map = (G : Sphere → Sphere) ∘ β ∘ Subtype.val := by
      funext x
      exact (f.totalize_eq x.2).symm.trans (hEq x).symm
    rw [hfEq]
    exact G.holomorphic.continuous.comp (β.continuous.comp continuous_subtype_val)
  have hForwardTot (x : Sphere) (hx : x ∈ A) : f.totalize x ∈ A := by
    rw [f.totalize_eq (hAll x)]
    exact hForward ⟨x, hAll x⟩ hx
  have hGForward (x : g.source) (hx : (x : Sphere) ∈ (B : Set Sphere)) : g.map x ∈ B := by
    rw [← g.totalize_eq x.2]
    obtain ⟨y, hy⟩ := β.surjective (x : Sphere)
    rw [← hy] at hx ⊢
    rw [hβImage] at hx
    obtain ⟨z, hz, he⟩ := Finset.mem_image.1 hx
    rw [hRead]
    exact Finset.mem_image.2 ⟨f.totalize y, hForwardTot y (β.injective he ▸ hz), rfl⟩
  have hGNi : ¬ Injective g.totalize := by
    intro h
    apply hNi
    intro x y hxy
    apply β.injective
    apply h
    rw [hRead, hRead, hxy]
  have hGVal : ∃ x y, g.totalize x ≠ g.totalize y := by
    obtain ⟨u, hu⟩ := G.surjective ((0 : ℂ) : Sphere)
    obtain ⟨v, hv⟩ := G.surjective OnePoint.infty
    obtain ⟨x, hx⟩ := β.surjective u
    obtain ⟨y, hy⟩ := β.surjective v
    refine ⟨β x, β y, ?_⟩
    rw [hRead, hRead, ← hEq x, ← hEq y, hx, hy, hu, hv]
    exact a.injective.ne (OnePoint.coe_ne_infty _)
  let e (z : Sphere) := d (β.symm z)
  have hGBranch (z : Sphere) (hz : 1 < e z) : g.totalize z ∈ B := by
    obtain ⟨x, rfl⟩ := β.surjective z
    rw [hRead]
    exact Finset.mem_image.2 ⟨_, hBranch x (by simpa only [e, β.symm_apply_apply] using hz), rfl⟩
  have hGOrb : ¬ HasOrbifoldSignature2222 g.totalize e := by
    exact fun h => hOrb ((hasOrbifoldSignature2222_iff_of_marked_coordinates
      (f := f.totalize) (g := g.totalize) (d := d) (e := e) a.toEquiv β.toEquiv hAgree hRead (fun x => congrArg d (β.symm_apply_apply x))
      hBranch hForwardTot).2 h)
  have hOcc := hasThurstonObstruction_iff_of_isotopic_coordinate_change a β rfl hβImage haIso
    hDom hMap hForward hGForward
    (f.isCoveringMap_regularIterateMap A.finite_toSet hf hSing hForward 1)
    (g.isCoveringMap_regularIterateMap B.finite_toSet hg hGSing hGForward 1)
  have hEqRealisations (F : RatFunc ℂ) :
      IsTopologicalRationalRealisation f (A : Set Sphere) F ↔
        IsMarkedRationalRealisation g (B : Set Sphere) F := by
    have hMarkB : (B : Set Sphere) = Set.image β (A : Set Sphere) := by
      rw [hβImage, Finset.coe_image]
    have hT := isTopologicalRationalRealisation_iff_of_coordinates (F := F) a β haPos hβ
      Finset.coe_image hMarkB haIso hRead
    refine hT.trans ⟨fun h => ?_, fun h => h.toTopologicalRationalRealisation⟩
    exact h.toMarkedRationalRealisation hApprox hg hOpen hGFull hGSing hGForward hK.1 hQC hDisc
  obtain ⟨hExist, hUnique⟩ := TeichM.marked_rational_thurston_of_classical_geometry
    (hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)) hg hOpen
    hGFull hGVal hGNi hGSing hGForward hK.1 hQC hDisc e hGLocal hGBranch hGOrb (hGeom B)
  exact ⟨(exists_congr hEqRealisations).trans (hExist.trans (not_congr hOcc.symm)),
    fun h₁ h₂ => hUnique ((hEqRealisations _).1 h₁) ((hEqRealisations _).1 h₂)⟩

end Thurston
