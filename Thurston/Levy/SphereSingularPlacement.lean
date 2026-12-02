module

public import Thurston.Levy.CollapsingChartPlacement
public import Thurston.Levy.SphereProjectiveDegeneration
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
public import TauCeti.Topology.Compactification.OnePoint.Nhds
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

/-! # Collapsing transitions on the Riemann sphere -/

open Set Filter Topology
open scoped Matrix MatrixGroups LinearAlgebra.Projectivization

namespace Thurston

/-- A singular projective limit separates the compact cores of two
sphere charts, with one attachment point in each chart. -/
theorem exists_disjoint_sphere_chart_cores_of_singular_limit
    (C : ℕ → SL(2, ℂ)) (c : ℕ → ℂ) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B ≠ 0) (hdet : B.det = 0)
    (hlim : Tendsto (fun n => c n • (C n : Matrix (Fin 2) (Fin 2) ℂ)) atTop (𝓝 B)) :
    ∃ a b : OnePoint ℂ,
      (∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (x : ℕ → OnePoint ℂ) {x₀ : OnePoint ℂ},
        Tendsto x atTop (𝓝 x₀) → x₀ ≠ a →
          Tendsto (fun n => (C (σ n) : GL (Fin 2) ℂ) • x n) atTop (𝓝 b)) ∧
      (∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (x : ℕ → OnePoint ℂ) {x₀ : OnePoint ℂ},
        Tendsto x atTop (𝓝 x₀) → x₀ ≠ b →
          Tendsto (fun n => ((C (σ n))⁻¹ : GL (Fin 2) ℂ) • x n) atTop (𝓝 a)) ∧
      ∀ {K L : Set (OnePoint ℂ)}, IsCompact K → IsCompact L → a ∉ K → b ∉ L →
        ∀ᶠ n in atTop, Disjoint ((fun x => (C n : GL (Fin 2) ℂ) • x) '' K) L := by
  obtain ⟨a, b, h⟩ := exists_reciprocal_projective_points_of_singular_sphere_limit C c hB hdet hlim
  let e := OnePoint.equivProjectivization ℂ
  have he : Continuous e := OnePoint.contMDiff_equivProjectivization.continuous
  have hes : Continuous e.symm := OnePoint.contMDiff_equivProjectivization_symm.continuous
  have hmove (G : GL (Fin 2) ℂ) (p : OnePoint ℂ) :
      e.symm (G • e p) = G • p := by
    rw [Equiv.smul_def (OnePoint.equivProjectivization ℂ)]
  have hf (σ : ℕ → ℕ) (hσ : StrictMono σ) (x : ℕ → OnePoint ℂ) {x₀ : OnePoint ℂ}
      (hx : Tendsto x atTop (𝓝 x₀)) (hn : x₀ ≠ e.symm a) :
      Tendsto (fun n => (C (σ n) : GL (Fin 2) ℂ) • x n) atTop (𝓝 (e.symm b)) := by
    have hn' : e x₀ ≠ a := fun ha => hn (by simpa only [Equiv.symm_apply_apply] using congrArg e.symm ha)
    have h' := (h σ hσ).1 (e ∘ x) ((he.tendsto x₀).comp hx) hn'
    simpa only [Function.comp_def, hmove] using (hes.tendsto b).comp h'
  have hr (σ : ℕ → ℕ) (hσ : StrictMono σ) (x : ℕ → OnePoint ℂ) {x₀ : OnePoint ℂ}
      (hx : Tendsto x atTop (𝓝 x₀)) (hn : x₀ ≠ e.symm b) :
      Tendsto (fun n => ((C (σ n))⁻¹ : GL (Fin 2) ℂ) • x n) atTop (𝓝 (e.symm a)) := by
    have hn' : e x₀ ≠ b := fun hb => hn (by simpa only [Equiv.symm_apply_apply] using congrArg e.symm hb)
    have h' := (h σ hσ).2 (e ∘ x) ((he.tendsto x₀).comp hx) hn'
    simpa only [Function.comp_def, hmove] using (hes.tendsto a).comp h'
  refine ⟨e.symm a, e.symm b, hf, hr, fun hK hL ha hb => ?_⟩
  exact eventually_disjoint_image_of_collapse_off_exceptional
    (fun n x => (C n : GL (Fin 2) ℂ) • x) hf hK hL ha hb

end Thurston
