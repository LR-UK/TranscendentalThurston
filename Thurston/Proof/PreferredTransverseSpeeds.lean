module

public import Thurston.Proof.TeichRayTransverseSpeed

@[expose] public section

/-! # Read flat variations in the preferred surface charts -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- A smooth chart expression of a path determines the two preferred
transverse speeds at every interior parameter of the piece. -/
theorem preferredSpeeds_of_covariant_chart
    {q : X → ℂ → ℂ} {Γ : ℝ → X} {d : OpenPartialHomeomorph X ℂ}
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (qD : ℂ → ℂ)
    (hCov : ∀ y z, z ∈ d.target → d.symm z ∈ (chartAt ℂ y).source →
      qD z = q y (chartAt ℂ y (d.symm z)) * deriv (chartAt ℂ y ∘ d.symm) z ^ 2)
    (p : ℝ → ℂ) {u : ℝ} (hp : DifferentiableAt ℝ p u)
    (hSrc : ∀ᶠ s in 𝓝 u, Γ s ∈ d.source)
    (hExpr : p =ᶠ[𝓝 u] d ∘ Γ) (B : ℂ) (hB : B ^ 2 = qD (p u)) :
    DifferentiableAt ℝ (chartAt ℂ (Γ u) ∘ Γ) u ∧
    (let x := Γ u
     let v := deriv (chartAt ℂ x ∘ Γ) u
     let Q := q x (chartAt ℂ x x)
     transverseSpeed Q v = |(B * deriv p u).re| ∧
       transverseSpeed (-Q) v = |(B * deriv p u).im|) := by
  let y := Γ u
  let e := chartAt ℂ y
  let T := e ∘ d.symm
  have hy : d.symm (p u) = y := by
    rw [hExpr.self_of_nhds]
    exact d.left_inv hSrc.self_of_nhds
  have ht : p u ∈ d.target ∩ d.symm ⁻¹' e.source := by
    refine ⟨?_, ?_⟩
    · rw [hExpr.self_of_nhds]
      exact d.map_source hSrc.self_of_nhds
    · change d.symm (p u) ∈ e.source
      rw [hy]
      exact mem_chart_source ℂ y
  have hT : ContDiffOn ℂ ω T (d.target ∩ d.symm ⁻¹' e.source) := by
    have h := (IsManifold.compatible_of_mem_maximalAtlas hd (IsManifold.chart_mem_maximalAtlas y)).1
    simpa only [T, e, contDiffPregroupoid, mfld_simps] using h
  have hTd := ((hT.differentiableOn (by simp)).differentiableAt
    ((d.symm.isOpen_inter_preimage e.open_source).mem_nhds ht))
  have hV : e ∘ Γ =ᶠ[𝓝 u] T ∘ p := by
    filter_upwards [hExpr, hSrc] with s hs hS
    change e (Γ s) = e (d.symm (p s))
    rw [hs]
    exact congrArg e (d.left_inv hS).symm
  have hD := (hTd.hasDerivAt.comp u hp.hasDerivAt).congr_of_eventuallyEq hV
  refine ⟨hD.differentiableAt, ?_⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (q y (e y)) zero_lt_two
  have hLaw := hCov y (p u) ht.1 ht.2
  rw [hy] at hLaw
  have hEq := flat_speeds_eq_of_chart_transition (hB.trans (hLaw.trans
    (congrArg (fun c => c * deriv T (p u) ^ 2) hb.symm))) hD.deriv
  have hNeg : (Complex.I * b) ^ 2 = -q y (e y) := by
    rw [mul_pow, Complex.I_sq, hb, neg_one_mul]
  dsimp only
  change transverseSpeed (q y (e y)) (deriv (e ∘ Γ) u) = _ ∧
    transverseSpeed (-q y (e y)) (deriv (e ∘ Γ) u) = _
  constructor
  · rw [← hb, transverseSpeed_of_sq]
    exact hEq.1.symm
  · rw [← hNeg, transverseSpeed_of_sq, mul_assoc, Complex.I_mul_re, abs_neg]
    exact hEq.2.symm

end Thurston