module

public import Thurston.Obstruction.EntireSphereCriterion
public import Thurston.Obstruction.ParabolicMeromorphicCriterion
public import Thurston.Obstruction.SmallMarkedSphereCover

@[expose] public section

/-! # The entire deduction from the parabolic meromorphic theorem -/

open Set Filter Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff Classical

noncomputable section

namespace Thurston

local instance : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

/-- A marked entire realisation uses positive sphere coordinates that are
isotopic relative to the marked set, with the source puncture at infinity. -/
def IsOrientedMarkedEntireRealisation (f : LocalMap Sphere) (A : Set Sphere) (e : Sphere)
    (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∃ α β : Sphere ≃ₜ Sphere,
    PositiveSphereHomeomorph α ∧ PositiveSphereHomeomorph β ∧
    IsotopicToIdRel A (β.trans α.symm) ∧ β e = OnePoint.infty ∧
    ∀ z : ℂ, (F z : Sphere) = α (f.totalize (β.symm z))

private theorem mdifferentiable_coe_iff {F : ℂ → ℂ} :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => (F z : Sphere)) ↔ Differentiable ℂ F := by
  exact forall_congr' fun z =>
    OnePoint.mdifferentiableAt_coe_comp_iff.trans mdifferentiableAt_iff_differentiableAt

/-- Viewing an entire function as a meromorphic function preserves its
marked realisation. -/
theorem isOrientedMarkedMeromorphicRealisation_coe_iff
    {f : LocalMap Sphere} {A : Set Sphere} {e : Sphere} {F : ℂ → ℂ} :
    IsOrientedMarkedMeromorphicRealisation f A e (fun z => (F z : Sphere)) ↔
      IsOrientedMarkedEntireRealisation f A e F :=
  and_congr_left fun _ => mdifferentiable_coe_iff

private theorem source_mem_of_coe {f : LocalMap Sphere} {e : Sphere}
    (hsource : (f.source : Set Sphere) = {e}ᶜ) (β : Sphere ≃ₜ Sphere)
    (hβ : β e = OnePoint.infty) (z : ℂ) : β.symm (z : Sphere) ∈ f.source := by
  rw [← SetLike.mem_coe, hsource, mem_compl_iff, mem_singleton_iff]
  intro h
  exact OnePoint.coe_ne_infty z ((β.apply_symm_apply _).symm.trans ((congrArg β h).trans hβ))

private theorem exists_entire_of_omitting_infty {H : ℂ → Sphere}
    (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H) (hmiss : ∀ z, H z ≠ OnePoint.infty) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z, (F z : Sphere) = H z := by
  let F := OnePoint.affineChart ∘ H
  have he (z : ℂ) : (F z : Sphere) = H z := by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hmiss z)
    simp [F, ← hw]
  have hm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => (F z : Sphere)) := fun z =>
    (hH z).congr_of_eventuallyEq (Eventually.of_forall he)
  exact ⟨F, mdifferentiable_coe_iff.1 hm, he⟩

/-- An omitted marked puncture rules out poles in every marked
meromorphic realisation. -/
theorem IsOrientedMarkedMeromorphicRealisation.exists_entire_of_omitted_mark
    {f : LocalMap Sphere} {A : Set Sphere} {e : Sphere} {H : ℂ → Sphere}
    (h : IsOrientedMarkedMeromorphicRealisation f A e H)
    (hsource : (f.source : Set Sphere) = {e}ᶜ) (he : e ∈ A)
    (homit : e ∉ range f.map) :
    ∃ F, IsOrientedMarkedEntireRealisation f A e F ∧ ∀ z, (F z : Sphere) = H z := by
  obtain ⟨hH, α, β, hαp, hβp, hIso, hβ, hEq⟩ := h
  have hα : α e = OnePoint.infty := by
    obtain ⟨I, hI, hEnd⟩ := hIso
    have hfix : (β.trans α.symm) e = e := by
      rw [← hEnd, I.final_apply]
      exact hI 1 e he
    change α.symm (β e) = e at hfix
    rw [← hfix, α.apply_symm_apply]
    exact hβ
  have hmiss (z : ℂ) : H z ≠ OnePoint.infty := by
    intro hz
    have hs := source_mem_of_coe hsource β hβ z
    apply homit
    refine ⟨⟨β.symm (z : Sphere), hs⟩, α.injective ?_⟩
    rw [← f.totalize_eq hs, ← hEq, hz, hα]
  obtain ⟨F, hF, hEq'⟩ := exists_entire_of_omitting_infty hH hmiss
  exact ⟨F, ⟨hF, α, β, hαp, hβp, hIso, hβ, fun z => (hEq' z).trans (hEq z)⟩, hEq'⟩

private theorem entire_coordinates_of_parabolic_omission
    {f : LocalMap Sphere} {e : Sphere}
    (hsource : (f.source : Set Sphere) = {e}ᶜ) (ho : IsOpenMap f.map)
    (homit : e ∉ range f.map)
    (φ ψ : Sphere ≃ₜ Sphere) (hψ : ψ e = OnePoint.infty) {H : ℂ → Sphere}
    (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H) (hEq : ∀ z : ℂ, H z = φ (f.totalize (ψ.symm z))) :
    ∃ (α : Sphere ≃ₜ Sphere) (β : f.source ≃ₜ ℂ) (F : ℂ → ℂ),
      α e = OnePoint.infty ∧ Differentiable ℂ F ∧ (∃ x y, F x ≠ F y) ∧
      ∀ x : f.source, α (f.map x) = (F (β x) : Sphere) := by
  obtain ⟨a, ha⟩ := exists_ne (φ e)
  obtain ⟨M, -, hM⟩ := exists_sphere_coords_zero_infty ha
  let α := φ.trans M.toHomeomorph
  let ψ' : f.source ≃ₜ ↥({(OnePoint.infty : Sphere)}ᶜ : Set Sphere) :=
    ψ.subtype fun x => by
      rw [← SetLike.mem_coe, hsource, mem_compl_iff, mem_singleton_iff, mem_compl_iff, mem_singleton_iff, ← hψ]
      exact ψ.injective.ne_iff.symm
  let β := ψ'.trans sphereAffineHomeomorph.symm
  have hcoe (x : f.source) : (β x : Sphere) = ψ x := by
    rw [← coe_sphereAffineHomeomorph]
    exact congrArg Subtype.val (sphereAffineHomeomorph.apply_symm_apply (ψ' x))
  have hmiss (z : ℂ) : M (H z) ≠ OnePoint.infty := by
    intro hz
    have hs := source_mem_of_coe hsource ψ hψ z
    apply homit
    refine ⟨⟨ψ.symm (z : Sphere), hs⟩, φ.injective (M.injective ?_)⟩
    rw [← f.totalize_eq hs, ← hEq]
    change M (H z) = M (φ e)
    rw [hz, hM]
  have hMH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => M (H z)) :=
    (M.contMDiff.mdifferentiable (by simp)).comp hH
  obtain ⟨F, hF, hF'⟩ := exists_entire_of_omitting_infty hMH hmiss
  have hexpr (x : f.source) : α (f.map x) = (F (β x) : Sphere) := by
    rw [hF', hEq, hcoe, ψ.symm_apply_apply, f.totalize_eq x.2]
    rfl
  refine ⟨α, β, F, hM, hF, ?_, hexpr⟩
  by_contra! hc
  have hconst (x : f.source) : f.map x = f.map (β.symm 0) :=
    α.injective ((hexpr x).trans (by rw [hc (β x) (β (β.symm 0)), ← hexpr]))
  have hrange : range f.map = {f.map (β.symm 0)} :=
    Subset.antisymm (range_subset_iff.2 hconst) (singleton_subset_iff.2 (mem_range_self _))
  have hopen : IsOpen (range f.map) := by
    rw [← image_univ]
    exact ho _ isOpen_univ
  have := perfectSpace_iff_forall_not_isolated.1 (inferInstance : PerfectSpace Sphere) (f.map (β.symm 0))
  exact not_isOpen_singleton _ (hrange ▸ hopen)

/-- In the omitted-puncture case of a parabolic sphere map, the
postsingular marking contains the puncture, and ordinary obstructions
are equivalent to Levy cycles. -/
theorem postsingular_mem_and_obstruction_iff_levy_of_parabolic_omission
    {f : LocalMap Sphere} {e : Sphere} (hfinite : f.postsingularSet.Finite)
    (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hsource : (f.source : Set Sphere) = {e}ᶜ) (homit : e ∉ range f.map)
    (φ ψ : Sphere ≃ₜ Sphere) (hψ : ψ e = OnePoint.infty) {H : ℂ → Sphere}
    (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H) (hEq : ∀ z : ℂ, H z = φ (f.totalize (ψ.symm z))) :
    let A := hfinite.toFinset
    let hA : ∀ x : f.source, (x : Sphere) ∈ A → f.map x ∈ A := fun x hx => by
      exact hfinite.mem_toFinset.2 (f.map_mem_postsingularSet x (hfinite.mem_toFinset.1 hx))
    e ∈ f.postsingularSet ∧ (HasThurstonObstruction hA ↔ HasLevyCycle hA) := by
  intro A hA
  obtain ⟨α, β, F, hα, hF, hn, hExpr⟩ :=
    entire_coordinates_of_parabolic_omission hsource ho homit φ ψ hψ hH hEq
  have hlimit := marked_omittedPoint_mem_closure_of_entire_factorisation α β hα hF hn hExpr
  have he := f.singularValues_subset_postsingularSet
    (omitted_value_mem_singularValues_of_mem_closure hlimit homit)
  have heA : e ∈ A := hfinite.mem_toFinset.2 he
  have hsing : f.singularValues ⊆ (A : Set Sphere) := by
    rw [hfinite.coe_toFinset]
    exact f.singularValues_subset_postsingularSet
  have hinto (x : f.source) : f.map x ∈ f.source := by
    rw [← SetLike.mem_coe, hsource, mem_compl_iff, mem_singleton_iff]
    exact fun h => homit ⟨x, h⟩
  exact ⟨he, hasLevyCycle_of_ordinary_entire_obstruction heA hsource β hf ho hinto hA hsing,
    hasThurstonObstruction_of_entire_levyCycle heA hsource β hf ho hinto hA hsing
      (sphere_curveClassPackingBound_of_marked_homeomorph α heA hα)⟩

/-- The entire case of the parabolic meromorphic theorem, stated with
the postsingular marking and affine conjugacy of complex-valued functions. -/
theorem oriented_entire_thurston_of_nonexceptional_connected_criterion
    {f : LocalMap Sphere} {e : Sphere} (hfinite : f.postsingularSet.Finite)
    (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hsource : (f.source : Set Sphere) = {e}ᶜ) (homit : e ∉ range f.map)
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
    ((∃ F, IsOrientedMarkedEntireRealisation f (A : Set Sphere) e F) ↔ ¬ HasLevyCycle hA) ∧
      ∀ F₁ F₂, IsOrientedMarkedEntireRealisation f (A : Set Sphere) e F₁ →
        IsOrientedMarkedEntireRealisation f (A : Set Sphere) e F₂ →
        ∃ u v : ℂ, u ≠ 0 ∧ ∀ z : ℂ, F₂ (u * z + v) = u * F₁ z + v := by
  intro A hA
  obtain ⟨he, hOb⟩ :=
    postsingular_mem_and_obstruction_iff_levy_of_parabolic_omission hfinite hf ho hsource homit φ ψ hψ hH hEq
  obtain ⟨hExist, hUnique⟩ := oriented_meromorphic_thurston_of_nonexceptional_connected_criterion
    hfinite hf ho hsource hy hinf φ ψ hφ hψpos hψ hH hEq hApprox hPosQC hMain
  have hNoLevy := hExist.trans (not_congr hOb)
  refine ⟨⟨?_, ?_⟩, fun F₁ F₂ hF₁ hF₂ => ?_⟩
  · rintro ⟨F, hF⟩
    exact hNoLevy.1 ⟨_, isOrientedMarkedMeromorphicRealisation_coe_iff.2 hF⟩
  · intro hNo
    obtain ⟨H, hH⟩ := hNoLevy.2 hNo
    obtain ⟨F, hF, -⟩ := hH.exists_entire_of_omitted_mark hsource (hfinite.mem_toFinset.2 he) homit
    exact ⟨F, hF⟩
  · obtain ⟨J, u, v, hu, -, hJ, hConj⟩ := hUnique _ _
      (isOrientedMarkedMeromorphicRealisation_coe_iff.2 hF₁)
      (isOrientedMarkedMeromorphicRealisation_coe_iff.2 hF₂)
    exact ⟨u, v, hu, fun z => OnePoint.coe_injective ((hConj z).trans (hJ (F₁ z)))⟩

/-- The entire case of the parabolic meromorphic theorem, stated with
the postsingular marking and affine conjugacy of complex-valued functions. -/
theorem oriented_entire_thurston_of_parabolic_factorisation
    {f : LocalMap Sphere} {e : Sphere} (hfinite : f.postsingularSet.Finite)
    (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hsource : (f.source : Set Sphere) = {e}ᶜ) (homit : e ∉ range f.map)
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
    ((∃ F, IsOrientedMarkedEntireRealisation f (A : Set Sphere) e F) ↔ ¬ HasLevyCycle hA) ∧
      ∀ F₁ F₂, IsOrientedMarkedEntireRealisation f (A : Set Sphere) e F₁ →
        IsOrientedMarkedEntireRealisation f (A : Set Sphere) e F₂ →
        ∃ u v : ℂ, u ≠ 0 ∧ ∀ z : ℂ, F₂ (u * z + v) = u * F₁ z + v := by
  exact oriented_entire_thurston_of_nonexceptional_connected_criterion
    hfinite hf ho hsource homit hy hinf φ ψ hφ hψpos hψ hH hEq hApprox hPosQC
    (fun h _ => hMain h)

end Thurston
