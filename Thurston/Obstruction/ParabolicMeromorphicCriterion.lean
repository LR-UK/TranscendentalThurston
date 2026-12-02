module

public import Thurston.Obstruction.ParabolicNonexceptional
public import Thurston.Obstruction.OrientedMeromorphicCriterion
public import Thurston.Teichmuller.DiscreteMarkedPullbackHyp

@[expose] public section

/-! # The meromorphic deduction in the parabolic coordinates -/

open Set Filter Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff Classical
noncomputable section

namespace Thurston

local instance instChartedSpaceComplexOnePointParabolicCriterion :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

/-- The oriented meromorphic criterion follows from the connected
criterion on the actual quasiregular representative. Its marking size,
nonremovable puncture and infinite regular covering degree follow
from the original parabolic data. -/
theorem oriented_meromorphic_thurston_of_nonexceptional_connected_criterion
    {f : LocalMap Sphere} {e : Sphere} (hfinite : f.postsingularSet.Finite)
    (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hsource : (f.source : Set Sphere) = {e}ᶜ)
    {y : Sphere} (hy : y ∈ f.regularValues)
    (hinf : ((f.source : Set Sphere) ∩ f.totalize ⁻¹' {y}).Infinite)
    (φ ψ : Sphere ≃ₜ Sphere) (hφ : PositiveSphereHomeomorph φ) (hψpos : PositiveSphereHomeomorph ψ)
    (hψ : ψ e = OnePoint.infty) {H : ℂ → Sphere}
    (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H) (hEq : ∀ z : ℂ, H z = φ (f.totalize (ψ.symm z)))
    (hApprox : ∀ (P : Finset Sphere) (a : Sphere ≃ₜ Sphere), PositiveSphereHomeomorph a →
      ∃ u : Sphere ≃ₜ Sphere, IsQuasiconformal u ∧ IsotopicToIdRel (P : Set Sphere) (u.trans a.symm))
    (hPosQC : ∀ u : Sphere ≃ₜ Sphere, IsQuasiconformal u → PositiveSphereHomeomorph u)
    (hMain : ∀ {g : LocalMap Sphere} {B : Finset Sphere} (h : PullbackHyp (B : Set Sphere) g),
      ¬ IsExceptionalType 0 B.card 0 →
      (g.source : Set Sphere) = {OnePoint.infty}ᶜ →
      (¬ ∃ L : Sphere, Tendsto g.totalize (𝓝[(g.source : Set Sphere)] OnePoint.infty) (𝓝 L)) →
      (∃ x₀ y : Sphere, y ∉ (B : Set Sphere) ∧
        {x | x ∈ connectedComponentIn (regDomain g (B : Set Sphere)) x₀ ∧ g.totalize x = y}.Infinite) →
      (Nonempty (HolomorphicRealisation g (B : Set Sphere)) ↔ ¬ HasThurstonObstruction h.forward)) :
    let A := hfinite.toFinset
    let hA : ∀ x : f.source, (x : Sphere) ∈ A → f.map x ∈ A := fun x hx => by
      exact hfinite.mem_toFinset.2 (f.map_mem_postsingularSet x (hfinite.mem_toFinset.1 hx))
    ((∃ F, IsOrientedMarkedMeromorphicRealisation f (A : Set Sphere) e F) ↔ ¬ HasThurstonObstruction hA) ∧
      ∀ F₁ F₂, IsOrientedMarkedMeromorphicRealisation f (A : Set Sphere) e F₁ →
        IsOrientedMarkedMeromorphicRealisation f (A : Set Sphere) e F₂ →
        ∃ (J : Sphere ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Sphere) (u v : ℂ),
          u ≠ 0 ∧ J OnePoint.infty = OnePoint.infty ∧
          (∀ z : ℂ, J z = ((u * z + v : ℂ) : Sphere)) ∧
          ∀ z : ℂ, F₂ (u * z + v) = J (F₁ z) := by
  intro A hA
  have hThree := postsingular_card_ge_three_of_parabolic_factorisation hfinite ho hsource
    hy hinf φ ψ hψ hH hEq
  obtain ⟨a, ⟨K, hK⟩, ha⟩ := hApprox (A.image φ) (φ.symm.trans ψ) (hφ.symm.trans hψpos)
  have hAφ : (↑(A.image φ) : Set Sphere) = φ '' f.postsingularSet := by
    rw [Finset.coe_image]
    simp [A]
  rw [hAφ] at ha
  let α := φ.trans a
  let g := f.coordinateRepresentative α ψ
  let B := A.image α
  have hBset : (B : Set Sphere) = α '' f.postsingularSet := by
    rw [Finset.coe_image]
    simp [A]
  obtain ⟨hIso, hSame, hPost, -, hgc, hgo, hqc, hdisc, hSrc, hNoLimit, x₀, y', hy', hy'Inf⟩ :=
    parabolic_representative_marked_dynamics hfinite ho hsource hy hinf φ ψ hψ hH hEq a hK ha
  rw [← hBset] at hSame hPost hqc hy' hy'Inf
  have hAset : (A : Set Sphere) = f.postsingularSet := hfinite.coe_toFinset
  have hBψ : B = A.image ψ := by
    apply Finset.coe_injective
    calc (B : Set Sphere) = Set.image ψ f.postsingularSet := hSame
      _ = (↑(A.image ψ) : Set Sphere) := by rw [Finset.coe_image, hAset]
  have hIso' : IsotopicToIdRel (A : Set Sphere) (α.trans ψ.symm) := hAset.symm ▸ hIso
  have hBC : B.card = A.card := Finset.card_image_of_injective A α.injective
  have hGenus := hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)
  have hHex : ¬ IsExceptionalType 0 B.card 0 := by
    have hB3 : 3 ≤ B.card := hBC.symm ▸ hThree
    simp only [IsExceptionalType, Prod.mk.injEq, Nat.zero_ne_one, and_false, false_or,
      true_and, and_true]
    omega
  have hPullback := PullbackHyp.of_discrete_postsingular_marking hGenus hHex hPost hgc hgo hK.1 hqc hdisc
  have hDom (x : Sphere) : ψ x ∈ g.source ↔ x ∈ f.source := by
    change ψ.symm (ψ x) ∈ f.source ↔ x ∈ f.source
    rw [ψ.symm_apply_apply]
  have hCov := f.isCoveringMap_regularIterateMap A.finite_toSet hf
    (show f.singularValues ⊆ (A : Set Sphere) by simpa [A] using f.singularValues_subset_postsingularSet) hA 1
  have hSrc' : (g.source : Set Sphere) = {ψ e}ᶜ := hψ.symm ▸ hSrc
  exact oriented_meromorphic_thurston_of_connected_criterion hsource α ψ
    (positiveSphereHomeomorph_of_relative_replacement hψpos hIso) hψpos hSrc'
    rfl hBψ hIso' hDom (fun _ hx => f.coordinateRepresentative_totalize_apply α ψ hx) hA hCov
    hGenus hHex hPullback hy' hy'Inf (fun x => eventually_map_ne_of_totalize_ne x (hdisc x x.2))
    (hApprox B) hPosQC (hMain hPullback hHex hSrc hNoLimit ⟨x₀, y', hy', hy'Inf⟩)

/-- The oriented meromorphic criterion follows from the connected
criterion on the actual quasiregular representative. Its marking size,
nonremovable puncture and infinite regular covering degree follow
from the original parabolic data. -/
theorem oriented_meromorphic_thurston_of_parabolic_factorisation
    {f : LocalMap Sphere} {e : Sphere} (hfinite : f.postsingularSet.Finite)
    (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hsource : (f.source : Set Sphere) = {e}ᶜ)
    {y : Sphere} (hy : y ∈ f.regularValues)
    (hinf : ((f.source : Set Sphere) ∩ f.totalize ⁻¹' {y}).Infinite)
    (φ ψ : Sphere ≃ₜ Sphere) (hφ : PositiveSphereHomeomorph φ) (hψpos : PositiveSphereHomeomorph ψ)
    (hψ : ψ e = OnePoint.infty) {H : ℂ → Sphere}
    (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H) (hEq : ∀ z : ℂ, H z = φ (f.totalize (ψ.symm z)))
    (hApprox : ∀ (P : Finset Sphere) (a : Sphere ≃ₜ Sphere), PositiveSphereHomeomorph a →
      ∃ u : Sphere ≃ₜ Sphere, IsQuasiconformal u ∧ IsotopicToIdRel (P : Set Sphere) (u.trans a.symm))
    (hPosQC : ∀ u : Sphere ≃ₜ Sphere, IsQuasiconformal u → PositiveSphereHomeomorph u)
    (hMain : ∀ {g : LocalMap Sphere} {B : Finset Sphere} (h : PullbackHyp (B : Set Sphere) g),
      (g.source : Set Sphere) = {OnePoint.infty}ᶜ →
      (¬ ∃ L : Sphere, Tendsto g.totalize (𝓝[(g.source : Set Sphere)] OnePoint.infty) (𝓝 L)) →
      (∃ x₀ y : Sphere, y ∉ (B : Set Sphere) ∧
        {x | x ∈ connectedComponentIn (regDomain g (B : Set Sphere)) x₀ ∧ g.totalize x = y}.Infinite) →
      (Nonempty (HolomorphicRealisation g (B : Set Sphere)) ↔ ¬ HasThurstonObstruction h.forward)) :
    let A := hfinite.toFinset
    let hA : ∀ x : f.source, (x : Sphere) ∈ A → f.map x ∈ A := fun x hx => by
      exact hfinite.mem_toFinset.2 (f.map_mem_postsingularSet x (hfinite.mem_toFinset.1 hx))
    ((∃ F, IsOrientedMarkedMeromorphicRealisation f (A : Set Sphere) e F) ↔ ¬ HasThurstonObstruction hA) ∧
      ∀ F₁ F₂, IsOrientedMarkedMeromorphicRealisation f (A : Set Sphere) e F₁ →
        IsOrientedMarkedMeromorphicRealisation f (A : Set Sphere) e F₂ →
        ∃ (J : Sphere ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Sphere) (u v : ℂ),
          u ≠ 0 ∧ J OnePoint.infty = OnePoint.infty ∧
          (∀ z : ℂ, J z = ((u * z + v : ℂ) : Sphere)) ∧
          ∀ z : ℂ, F₂ (u * z + v) = J (F₁ z) := by
  exact oriented_meromorphic_thurston_of_nonexceptional_connected_criterion
    hfinite hf ho hsource hy hinf φ ψ hφ hψpos hψ hH hEq hApprox hPosQC
    (fun h _ => hMain h)

end Thurston

