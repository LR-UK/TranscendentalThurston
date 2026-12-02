module

public import Thurston.Levy.PuncturedEndAtlas

@[expose] public section

/-! # Compatible end atlases throughout a finite covering tower -/

open Set Function Metric Topology TauCeti
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

universe u

/-- The finite end atlas of the next level and its cap powers
relative to the preceding level. -/
structure PuncturedEndAtlasStep
    {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (D : PuncturedEndAtlas X) (p : Y → X) where
  upper : PuncturedEndAtlas Y
  indexProjection : upper.Index → D.Index
  degree : upper.Index → ℕ
  degree_pos : ∀ i, 0 < degree i
  power : ∀ i z, p (upper.cap i z) = D.cap (indexProjection i)
    (puncturedDiscPow (degree_pos i).ne' z)
  complete : ∀ x, p x ∈ ⋃ j, range (D.cap j) → ∃ i, x ∈ range (upper.cap i)

/-- An intermediate projection has finite fibres when its
composition to the common base has finite fibres. -/
theorem finite_fibres_of_comp_finite
    {X Y B : Type*} {p : Y → X} {π : X → B}
    (h : ∀ b, ((π ∘ p) ⁻¹' {b}).Finite) (x : X) :
    (p ⁻¹' {x}).Finite := (h (π x)).subset fun y hy => congrArg π (show p y = x from hy)

/-- A finite tower of holomorphic finite covers has compatible end
atlases, with exact local power laws at every adjacent level. -/
theorem exists_compatible_puncturedEndAtlas_tower
    {n : ℕ} {X : Fin (n + 1) → Type u} [∀ j, TopologicalSpace (X j)]
    [∀ j, T2Space (X j)] [∀ j, ChartedSpace ℂ (X j)] [∀ j, IsManifold 𝓘(ℂ) ω (X j)]
    (D : PuncturedEndAtlas (X 0))
    (p : (j : Fin n) → X j.succ → X j.castSucc) (hp : ∀ j, IsCoveringMap (p j))
    (hFin : ∀ j x, (p j ⁻¹' {x}).Finite)
    (hHol : ∀ j x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p j) x) :
    ∃ A : (j : Fin (n + 1)) → PuncturedEndAtlas (X j), A 0 = D ∧
      ∀ j : Fin n, ∃ (κ : (A j.succ).Index → (A j.castSucc).Index)
        (d : (A j.succ).Index → ℕ) (hd : ∀ i, 0 < d i),
        (∀ i z, p j ((A j.succ).cap i z) =
          (A j.castSucc).cap (κ i) (puncturedDiscPow (hd i).ne' z)) ∧
        (∀ x, p j x ∈ ⋃ k, range ((A j.castSucc).cap k) → ∃ i, x ∈ range ((A j.succ).cap i)) := by
  classical
  have hStep (j : Fin n) (L : PuncturedEndAtlas (X j.castSucc)) :
      Nonempty (PuncturedEndAtlasStep L (p j)) := by
    obtain ⟨C, κ, d, hd, hpow, hc⟩ := exists_puncturedEndAtlas_of_finite_cover L (hp j) (hFin j) (hHol j)
    exact ⟨⟨C, κ, d, hd, hpow, hc⟩⟩
  let step (j : Fin n) (L : PuncturedEndAtlas (X j.castSucc)) : PuncturedEndAtlasStep L (p j) :=
    Classical.choice (hStep j L)
  let A : (j : Fin (n + 1)) → PuncturedEndAtlas (X j) :=
    Fin.induction D (fun j L => (step j L).upper)
  refine ⟨A, by simp [A], ?_⟩
  intro j
  let h := step j (A j.castSucc)
  have he : A j.succ = h.upper := by simp [A, h]
  rw [he]
  exact ⟨h.indexProjection, h.degree, h.degree_pos, h.power, h.complete⟩

end Thurston
