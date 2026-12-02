module

public import Thurston.Levy.EndAtlasTowerOverBase
public import Thurston.Levy.PowerCircleInjectivity

@[expose] public section

/-! # The aligned cap atlases over a common stable component -/

open Set Function Topology TauCeti
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

universe u

/-- Choose compatible cap atlases through the finite limiting covers.
The untreated base level is an isomorphic copy of the stable component
and hence has degree one in the base end coordinates. -/
theorem exists_compatible_end_atlases_over_stable_base
    {N : ℕ} {B : Type u} {X : Fin (N + 1) → Type u}
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [∀ j, TopologicalSpace (X j)] [∀ j, T2Space (X j)] [∀ j, ChartedSpace ℂ (X j)]
    [∀ j, IsManifold 𝓘(ℂ) ω (X j)]
    (D : PuncturedEndAtlas B)
    (G : ∀ j, X j → B) (hG : ∀ j, IsCoveringMap (G j))
    (hGhol : ∀ j x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G j) x)
    (hFin : ∀ j x, (G j ⁻¹' {x}).Finite) (hRaw : Injective (G 0))
    (p : ∀ j : Fin N, X j.succ → X j.castSucc) (hp : ∀ j, IsCoveringMap (p j))
    (hHol : ∀ j x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p j) x)
    (hGP : ∀ j : Fin N, G j.castSucc ∘ p j = G j.succ) :
    ∃ (A : ∀ j, PuncturedEndAtlas (X j))
      (κ : ∀ j : Fin N, (A j.succ).Index → (A j.castSucc).Index)
      (d : ∀ j : Fin N, (A j.succ).Index → ℕ) (hd : ∀ j i, 0 < d j i)
      (ι : ∀ j, (A j).Index → D.Index) (e : ∀ j, (A j).Index → ℕ) (he : ∀ j i, 0 < e j i),
      (∀ (j : Fin N) i z, p j ((A j.succ).cap i z) =
        (A j.castSucc).cap (κ j i) (puncturedDiscPow (hd j i).ne' z)) ∧
      (∀ (j : Fin N) x, p j x ∈ ⋃ l, range ((A j.castSucc).cap l) →
        ∃ i, x ∈ range ((A j.succ).cap i)) ∧
      (∀ i, e 0 i = 1) ∧
      (∀ (j : Fin N) i, ι j.succ i = ι j.castSucc (κ j i) ∧
        e j.succ i = d j i * e j.castSucc (κ j i)) ∧
      (∀ j i z, G j ((A j).cap i z) = D.cap (ι j i) (puncturedDiscPow (he j i).ne' z)) ∧
      ∀ j x, G j x ∈ ⋃ i, range (D.cap i) → ∃ i, x ∈ range ((A j).cap i) := by
  obtain ⟨A₀, κ₀, d₀, hd₀, hPow₀, hComp₀⟩ :=
    exists_puncturedEndAtlas_of_finite_cover D (hG 0) (hFin 0) (hGhol 0)
  have hFin' (j : Fin N) (x : X j.castSucc) : (p j ⁻¹' {x}).Finite :=
    finite_fibres_of_comp_finite (π := G j.castSucc) (hGP j ▸ hFin j.succ) x
  obtain ⟨A, hA, hStep⟩ := exists_compatible_puncturedEndAtlas_tower A₀ p hp hFin' hHol
  choose κ d hd hPow hComp using hStep
  have hStart : ∃ (ι₀ : (A 0).Index → D.Index) (e₀ : (A 0).Index → ℕ) (he₀ : ∀ i, 0 < e₀ i),
      (∀ i z, G 0 ((A 0).cap i z) = D.cap (ι₀ i) (puncturedDiscPow (he₀ i).ne' z)) ∧
      (∀ x, G 0 x ∈ ⋃ j, range (D.cap j) → ∃ i, x ∈ range ((A 0).cap i)) ∧
      ∀ i, e₀ i = 1 := by
    rw [hA]
    exact ⟨κ₀, d₀, hd₀, hPow₀, hComp₀, fun i =>
      degree_eq_one_of_injective_puncturedEnd_projection hRaw _ (A₀.embedding i).injective _ (hd₀ i) (hPow₀ i)⟩
  obtain ⟨ι₀, e₀, he₀, hP₀, hC₀, hOne⟩ := hStart
  obtain ⟨ι, e, he, hE₀, hE, hP, hC⟩ := exists_power_projection_of_end_tower_to_base
    D A G p hGP ι₀ e₀ he₀ hP₀ hC₀ κ d hd hPow hComp
  exact ⟨A, κ, d, hd, ι, e, he, hPow, hComp, fun i => (hE₀ i).2.trans (hOne i), hE, hP, hC⟩

end Thurston
