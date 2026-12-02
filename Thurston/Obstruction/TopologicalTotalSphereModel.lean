module

public import Thurston.Obstruction.TotalSphereModel
public import Thurston.Teichmuller.TopologicalBranchedAtlas
public import Thurston.Topology.GenusOfSphereFilling

@[expose] public section

/-! # A holomorphic model of a topological sphere branched cover -/

open Function Topology Metric LiZhongQC TauCeti.RiemannSurface
open scoped Manifold ContDiff

noncomputable section
namespace Thurston

local instance topologicalTotalSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

/-- The pullback atlas of a topological sphere covering uniformises
to a holomorphic sphere map in independent source and target coordinates. -/
theorem exists_topological_totalSphere_model
    {X : Type*} [TopologicalSpace X] (s : X ≃ₜ OnePoint ℂ)
    {f : X → OnePoint ℂ} (d : X → ℕ) (hlocal : ∀ x, TauCeti.IsLocalPowerAt f x (d x))
    (hni : ¬ Injective f) :
    ∃ (β : X ≃ₜ OnePoint ℂ) (G : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)),
      (∀ x, G (β x) = f x) ∧ 2 ≤ degree G := by
  have hg := hasGenus_zero_of_homeomorph_onePoint_complex s
  let _ : T2Space X := s.symm.t2Space
  let _ : CompactSpace X := s.symm.compactSpace
  let _ : ConnectedSpace X := s.symm.surjective.connectedSpace s.symm.continuous
  obtain ⟨A⟩ := nonempty_branchedPullbackAtlas_of_localPower d hlocal
  let _ := A.chartedSpace
  let _ := A.isManifold
  obtain ⟨D⟩ := exists_biholomorphic_sphere_of_hasGenus_zero hg
  let β := D.toHomeomorph
  let F := f ∘ D.symm
  have hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F :=
    A.mdifferentiable.comp (D.symm.contMDiff.mdifferentiable (by simp))
  have hEq (x : X) : F (β x) = f x := by
    change f (D.symm (D x)) = f x
    rw [D.symm_apply_apply]
  obtain ⟨x, y, hxy⟩ : ∃ x y, f x ≠ f y := by
    by_contra! hc
    obtain ⟨φ, ψ, hx, _, hφ, hψ, hp⟩ := TauCeti.isLocalPowerAt_iff.1 (hlocal (s.symm OnePoint.infty))
    have hφ₀ : (0 : ℂ) ∈ φ.target := hφ ▸ φ.map_source hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (φ.open_target.mem_nhds hφ₀)
    let w : ℂ := (r / 2 : ℝ)
    have hw : w ∈ φ.target := hball (mem_ball_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]; exact half_lt_self hr))
    have hne : w ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hr).ne'
    have hpow := hp w hw
    rw [hc (φ.symm w) (s.symm OnePoint.infty), hψ] at hpow
    exact pow_ne_zero _ hne hpow.symm
  let G := FiniteHolomorphicMap.ofMDifferentiable hF ⟨β x, β y, by rwa [hEq, hEq]⟩
  have heG (x : X) : G (β x) = f x := by
    unfold G
    rw [FiniteHolomorphicMap.coe_ofMDifferentiable]
    exact hEq x
  refine ⟨β, G, heG, ?_⟩
  by_contra! h
  have h₁ : degree G = 1 := by have := degree_pos G; omega
  let E := biholomorphOfDegreeEqOne G h₁
  apply hni
  intro x y he
  apply β.injective
  apply E.injective
  change biholomorphOfDegreeEqOne G h₁ (β x) = biholomorphOfDegreeEqOne G h₁ (β y)
  simpa only [biholomorphOfDegreeEqOne_toFun, heG] using he

end Thurston
