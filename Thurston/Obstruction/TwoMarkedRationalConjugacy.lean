module

public import Thurston.Obstruction.RationalSphereCoordinates
public import Thurston.Obstruction.TwoMarkedRationalRealisation

@[expose] public section

/-! # Möbius uniqueness for the twice-marked rational criterion -/

open Set Function Topology SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff Matrix MatrixGroups
noncomputable section
namespace Thurston

local instance instChartedSpaceComplexOnePointTwoMarkedRationalConjugacy :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S}

private structure NormalisedTwoMarkedSphereModel (f : LocalMap S) (A : Finset S)
    (a b : S) (F : RatFunc ℂ) where
  coord : GL (Fin 2) ℂ
  map : FiniteHolomorphicMap Sphere Sphere
  target : S ≃ₜ Sphere
  source : S ≃ₜ Sphere
  target_zero : target a = (0 : ℂ)
  target_inf : target b = OnePoint.infty
  same_marks : EqOn source target (A : Set S)
  model : ∀ x, map (source x) = target (f.totalize x)
  expression : ∀ z, map z = coord⁻¹ • MeromorphicFunction.ratFuncEquiv F (coord • z)

private theorem exists_normalised_twoMarked_rational_model
    {A : Finset S} {a b : S} (hab : a ≠ b)
    (hVal : ∃ x y, f.totalize x ≠ f.totalize y)
    {F : RatFunc ℂ} (h : IsMarkedRationalRealisation f (A : Set S) F) :
    Nonempty (NormalisedTwoMarkedSphereModel f A a b F) := by
  obtain ⟨α, β, -, -, ⟨Φ, hFix, hFinal⟩, hMap⟩ := h
  obtain ⟨M, -, hM₀, hMInf⟩ := OnePoint.exists_smul_zero_infty_eq (α.injective.ne hab)
  let C : Sphere ≃ₜ Sphere := Homeomorph.smul M⁻¹
  let α' := α.trans C
  let β' := β.trans C
  let Q := MeromorphicFunction.ratFuncEquiv F
  let H (z : Sphere) : Sphere := M⁻¹ • Q (M • z)
  have hM : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : Sphere => M • z) := contMDiff_const_smul M
  have hMi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : Sphere => M⁻¹ • z) := contMDiff_const_smul M⁻¹
  have hMD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H :=
    (hMi.mdifferentiable (by simp)).comp (Q.mdifferentiable'.comp (hM.mdifferentiable (by simp)))
  have hRead (x : S) : H (β' x) = α' (f.totalize x) := by
    change M⁻¹ • Q (M • (M⁻¹ • β x)) = M⁻¹ • α (f.totalize x)
    rw [smul_inv_smul, hMap]
  obtain ⟨x, y, hxy⟩ := hVal
  have hN : ∃ z w, H z ≠ H w := ⟨β' x, β' y, by rw [hRead, hRead]; exact α'.injective.ne hxy⟩
  let G := FiniteHolomorphicMap.ofMDifferentiable hMD hN
  have hG (z : Sphere) : G z = H z := by
    change (FiniteHolomorphicMap.ofMDifferentiable hMD hN) z = H z
    rw [FiniteHolomorphicMap.coe_ofMDifferentiable]
  refine ⟨⟨M, G, α', β', ?_, ?_, ?_, fun x => (hG (β' x)).trans (hRead x), hG⟩⟩
  · change M⁻¹ • α a = ((0 : ℂ) : Sphere)
    rw [← hM₀, inv_smul_smul]
  · change M⁻¹ • α b = OnePoint.infty
    rw [← hMInf, inv_smul_smul]
  · intro x hx
    change C (β x) = C (α x)
    apply congrArg C
    apply α.symm.injective
    rw [α.symm_apply_apply]
    exact (hFinal x).symm.trans ((Φ.final_apply x).trans (hFix 1 x hx))

/-- On a sphere with two forward-invariant marks containing the branch
values, marked rational realisations are Möbius conjugate. The two
normalised maps have the same degree and the same end permutation. -/
theorem exists_moebius_conjugacy_of_two_marked_rational_realisations
    {A : Finset S} (hA : A.card = 2)
    (hFull : (f.source : Set S) = univ)
    (hFwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hVal : ∃ x y, f.totalize x ≠ f.totalize y) (hNi : ¬ Injective f.totalize)
    {d : S → ℕ} (hLocal : ∀ x, IsLocalPowerAt f.totalize x (d x))
    (hBranch : ∀ x, 1 < d x → f.totalize x ∈ A)
    {F₁ F₂ : RatFunc ℂ} (h₁ : IsMarkedRationalRealisation f (A : Set S) F₁)
    (h₂ : IsMarkedRationalRealisation f (A : Set S) F₂) :
    ∃ C : GL (Fin 2) ℂ, ∀ z : Sphere,
      MeromorphicFunction.ratFuncEquiv F₂ (C • z) =
        C • MeromorphicFunction.ratFuncEquiv F₁ z := by
  classical
  obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hA
  obtain ⟨Q₁⟩ := exists_normalised_twoMarked_rational_model (a := a) (b := b) hab hVal h₁
  obtain ⟨Q₂⟩ := exists_normalised_twoMarked_rational_model (a := a) (b := b) hab hVal h₂
  have hA' : (A : Set S) = {a, b} := by simp [hAB]
  have hImage {F} (Q : NormalisedTwoMarkedSphereModel f A a b F) :
      Q.target '' (A : Set S) = sphereEnds := by
    rw [hA', Set.image_insert_eq, Set.image_singleton, Q.target_zero, Q.target_inf]
    rfl
  have hMaps (x : S) (hx : x ∈ A) : f.totalize x ∈ A := by
    have hd : x ∈ (f.source : Set S) := hFull.symm ▸ mem_univ _
    rw [f.totalize_eq hd]
    exact hFwd ⟨x, hd⟩ hx
  have hEqualMarks (x : S) (hx : x ∈ A) : Q₁.target x = Q₂.target x := by
    rcases (show x = a ∨ x = b by simpa only [hAB, Finset.mem_insert, Finset.mem_singleton] using hx)
      with rfl | rfl
    · rw [Q₁.target_zero, Q₂.target_zero]
    · rw [Q₁.target_inf, Q₂.target_inf]
  have hF {F} (Q : NormalisedTwoMarkedSphereModel f A a b F) :
      MapsTo Q.map sphereEnds sphereEnds := by
    intro z hz
    rw [← hImage Q] at hz ⊢
    obtain ⟨x, hx, rfl⟩ := hz
    rw [← Q.same_marks hx, Q.model]
    exact mem_image_of_mem _ (hMaps x hx)
  have hBranch' {F} (Q : NormalisedTwoMarkedSphereModel f A a b F) :
      Q.map.branchValues ⊆ sphereEnds :=
    (hImage Q) ▸ branchValues_subset_of_marked_sphere_coordinates hLocal hBranch Q.model
  have : Infinite S := Infinite.of_injective Q₁.target.symm Q₁.target.symm.injective
  obtain ⟨y, hy⟩ := A.finite_toSet.infinite_compl.nonempty
  have hDeg : degree Q₁.map = degree Q₂.map :=
    (degree_eq_ncard_preimage_of_marked_sphere_coordinates hLocal hBranch Q₁.model hy).trans
      (degree_eq_ncard_preimage_of_marked_sphere_coordinates hLocal hBranch Q₂.model hy).symm
  have hDeg₁ : 2 ≤ degree Q₁.map := by
    by_contra! hh
    have h1 : degree Q₁.map = 1 := by have := degree_pos Q₁.map; omega
    let E := biholomorphOfDegreeEqOne Q₁.map h1
    apply hNi
    intro x z hxz
    apply Q₁.source.injective
    apply E.injective
    change biholomorphOfDegreeEqOne Q₁.map h1 (Q₁.source x) =
      biholomorphOfDegreeEqOne Q₁.map h1 (Q₁.source z)
    simp only [biholomorphOfDegreeEqOne_toFun, Q₁.model, hxz]
  have hEnds : EqOn Q₁.map Q₂.map sphereEnds := by
    intro z hz
    rw [← hImage Q₁] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hOne := Q₁.same_marks hx
    have hTwo := Q₂.same_marks hx
    have hEq := hEqualMarks x hx
    calc
      Q₁.map (Q₁.target x) = Q₁.target (f.totalize x) := by rw [← hOne, Q₁.model]
      _ = Q₂.target (f.totalize x) := hEqualMarks _ (hMaps x hx)
      _ = Q₂.map (Q₁.target x) := by rw [hEq, ← hTwo, Q₂.model]
  obtain ⟨E, -, hE⟩ := exists_conjugacy_of_twoMarked_finiteHolomorphicMaps Q₁.map Q₂.map
    (hF Q₁) (hF Q₂) (hBranch' Q₁) (hBranch' Q₂) hDeg hDeg₁ hEnds
  obtain ⟨D, hD⟩ := E.exists_coe_eq_smul (by simp)
  refine ⟨Q₂.coord * D * Q₁.coord⁻¹, fun z => ?_⟩
  have hc := congrFun hE (Q₁.coord⁻¹ • z)
  change E (Q₁.map (Q₁.coord⁻¹ • z)) = Q₂.map (E (Q₁.coord⁻¹ • z)) at hc
  have hRead (x : Sphere) : E x = D • x := congrFun hD x
  rw [Q₁.expression, smul_inv_smul, hRead, hRead, Q₂.expression] at hc
  have hp := congrArg (Q₂.coord • ·) hc.symm
  simpa only [smul_inv_smul, mul_smul] using hp

end Thurston

