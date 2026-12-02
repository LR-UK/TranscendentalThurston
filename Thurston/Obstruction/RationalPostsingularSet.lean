module

public import Thurston.Obstruction.MarkedRationalRealisation
public import Thurston.PartialMap.SingularCoordinateChange
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values

@[expose] public section

/-! # Transport of the complete postsingular marking on the sphere -/

open Set Function SurfaceDynamics TauCeti.RiemannSurface
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

local instance rationalPostsingularSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

local notation "Sphere" => OnePoint ℂ

/-- A rational map acts on the entire Riemann sphere, including its
poles and the point at infinity. -/
def rationalSphereMap (F : RatFunc ℂ) : LocalMap Sphere :=
  ⟨⊤, fun z => TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv F (z : Sphere)⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Set S} {F : RatFunc ℂ}

/-- The postsingular set of a marked rational realisation is the
transported postsingular set of the original total map. -/
theorem IsMarkedRationalRealisation.exists_postsingularSet_eq_image
    (h : IsMarkedRationalRealisation f A F) (hFull : (f.source : Set S) = univ)
    (hA : f.postsingularSet ⊆ A) :
    ∃ α : S ≃ₜ Sphere, (rationalSphereMap F).postsingularSet = α '' f.postsingularSet := by
  obtain ⟨α, β, -, -, ⟨I, hI, hEnd⟩, hEval⟩ := h
  have hSame (x : S) (hx : x ∈ f.postsingularSet) : α x = β x := by
    have hFix : (β.trans α.symm) x = x := by
      rw [← hEnd, I.final_apply]
      exact hI 1 x (hA hx)
    exact (α.symm_apply_eq.1 hFix).symm
  have hDom (x : S) : β x ∈ (rationalSphereMap F).source ↔ x ∈ f.source := by
    change β x ∈ (univ : Set Sphere) ↔ x ∈ (f.source : Set S)
    rw [hFull]
    simp
  have hMap (x : f.source) :
      (rationalSphereMap F).map ⟨β (x : S), (hDom x).2 x.2⟩ = α (f.map x) := by
    exact (hEval x).trans (congrArg α (f.totalize_eq x.2))
  exact ⟨α, f.postsingularSet_eq_image_of_coordinate_change _ α β hDom hMap hSame⟩

/-- In particular the realised rational map is postsingularly finite
when the invariant marking is finite. -/
theorem IsMarkedRationalRealisation.postsingularSet_finite
    (h : IsMarkedRationalRealisation f A F) (hFull : (f.source : Set S) = univ)
    (hA : f.postsingularSet ⊆ A) (hFin : A.Finite) : (rationalSphereMap F).postsingularSet.Finite := by
  obtain ⟨α, hα⟩ := h.exists_postsingularSet_eq_image hFull hA
  rw [hα]
  exact (hFin.subset hA).image α

/-- On the compact source, the singular values of a nonconstant rational
function are exactly its branch values. -/
theorem rational_singularValues_eq_branchValues
    (g : FiniteHolomorphicMap Sphere Sphere)
    (hEq : ∀ z, g z = MeromorphicFunction.ratFuncEquiv F z) :
    (rationalSphereMap F).singularValues = g.branchValues := by
  let G := rationalSphereMap F
  let E : G.source ≃ₜ Sphere := Homeomorph.Set.univ Sphere
  have hMap : G.map = (g : Sphere → Sphere) ∘ E := funext fun z => (hEq z).symm
  have hReg : G.regularValues = g.branchValuesᶜ := by
    ext y
    constructor
    · rintro ⟨U, _, hyU, hCov⟩
      rw [hMap] at hCov
      exact (g.isCoveringMapOn_iff U).1 ((IsCoveringMapOn.comp_homeomorph_iff E).1 hCov) hyU
    · intro hy
      refine ⟨g.branchValuesᶜ, g.finite_branchValues.isClosed.isOpen_compl, hy, ?_⟩
      rw [hMap]
      exact ((g.isCoveringMapOn_iff _).2 subset_rfl).comp_homeomorph E
  change G.regularValuesᶜ = g.branchValues
  rw [hReg, compl_compl]

/-- The postsingular set of a nonconstant rational function is the
union of the forward images of its branch values. -/
theorem rational_postsingularSet_eq_postcritical
    (g : FiniteHolomorphicMap Sphere Sphere)
    (hEq : ∀ z, g z = MeromorphicFunction.ratFuncEquiv F z) :
    (rationalSphereMap F).postsingularSet = ⋃ n : ℕ, (g : Sphere → Sphere)^[n] '' g.branchValues := by
  let G := rationalSphereMap F
  have hB : G.singularValues = g.branchValues := rational_singularValues_eq_branchValues g hEq
  have hIt (n : ℕ) (x : Sphere) : G.iterate n x = some ((g : Sphere → Sphere)^[n] x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [G.iterate_succ n x (mem_univ x), Function.iterate_succ_apply]
      have hx : G.map ⟨x, mem_univ x⟩ = g x := (hEq x).symm
      rw [hx]
      exact ih (g x)
  ext y
  change (∃ x ∈ G.singularValues, ∃ n, G.iterate n x = some y) ↔ _
  rw [hB]
  constructor
  · rintro ⟨x, hx, n, hn⟩
    exact mem_iUnion.2 ⟨n, x, hx, Option.some.inj ((hIt n x).symm.trans hn)⟩
  · intro hy
    obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.1 hy
    exact ⟨x, hx, n, hIt n x⟩

end Thurston