module

public import Thurston.Obstruction.CylinderDescendants
public import Thurston.Cylinder.CylinderObstruction

@[expose] public section

/-! # Comparing an original cylinder core with any essential descendant -/

open Set Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Finset S}

/-- Component dominance and modulus duality give the uniform ray-modulus
lower bound for an original cylinder core. -/
theorem eventually_ray_mod_ge_of_cylinder_weight
    (M : ℝ → MarkedStructure S) (γ : SimpleClass A) (G : SimpleClass A → ℝ≥0∞)
    (w : ℝ≥0) (hG : ∀ β, (w : ℝ≥0∞) * weightedCurve A 1 γ β ≤ G β)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCt : C ≠ ⊤)
    (hdual : ∀ᶠ t in atTop, normSq (M t) (weightedCurve A 1 γ) * γ.mod (M t) = 1)
    (hray : ∀ᶠ t in atTop, normSq (M t) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t)))) :
    ∀ᶠ t in atTop, (w : ℝ≥0∞) ^ 2 / C ≤
      ENNReal.ofReal (Real.exp (-(2 * t))) * γ.mod (M t) := by
  filter_upwards [hdual, hray] with t ht htr
  have h := sq_le_mul_mod_of_ray_bound (M t) γ G w hG ht htr
  rw [ENNReal.div_le_iff hC0 hCt, mul_comm, ← mul_assoc]
  exact h

/-- The core class and the given descendant have positive normalised lower
bounds at the depth of that descendant. -/
theorem baseCore_loopInt_eq_zero_of_geometric_limits
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {τ : Type*} (b : τ → CurveRep A) (M : ℕ → ℝ → MarkedStructure S)
    (m : τ → ℝ) (hm : ∀ j, 0 < m j)
    (hdual : ∀ k γ, ∀ᶠ t in atTop, normSq (M k t) (weightedCurve A 1 γ) * γ.mod (M k t) = 1)
    (hcore : ∀ k j, ∃ a : ℝ≥0∞, a ≠ 0 ∧ ∀ᶠ t in atTop, a ≤
      ENNReal.ofReal (Real.exp (-(2 * t))) * SimpleClass.mod (M k t) (Quotient.mk _ (b j)))
    (hlim : ∀ k (α : CurveRep A), Tendsto (fun t => ENNReal.ofReal (Real.exp (-(2 * t))) *
      SimpleClass.mod (M k t) (Quotient.mk _ α)) atTop
      (𝓝 (∑' L : Σ j : τ, GeometricLiftsInClass hA k α (b j),
        ENNReal.ofReal (m L.1 / L.2.1.choose.degree)))) :
    ∀ j α, IsCylinderDescendant hA b α → loopInt (b j).loop α.loop = 0 := by
  intro j α hα
  let γ : SimpleClass A := Quotient.mk _ (b j)
  let δ : SimpleClass A := Quotient.mk _ α
  change γ.int δ = 0
  rcases hα with ⟨i, hi⟩ | ⟨k, i, ⟨L⟩⟩
  · have hδ : δ = (Quotient.mk _ (b i) : SimpleClass A) := Quotient.sound hi
    rw [hδ]
    obtain ⟨a, ha, hlo⟩ := hcore 0 j
    obtain ⟨c, hc, hclo⟩ := hcore 0 i
    exact γ.int_eq_zero_of_ray_mod_bounds (M 0) _ (hdual 0 γ) ha hc hlo hclo
  · obtain ⟨a, ha, hlo⟩ := hcore k j
    have hd : 0 < (L.1.choose.degree : ℝ) := by exact_mod_cast L.1.choose.degree_pos
    let w := m i / L.1.choose.degree
    have hw : 0 < w := div_pos (hm i) hd
    let c := ENNReal.ofReal (w / 2)
    have hc : c ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hw)).ne'
    let B := ∑' C : Σ j : τ, GeometricLiftsInClass hA k α (b j),
      ENNReal.ofReal (m C.1 / C.2.1.choose.degree)
    have hB : ENNReal.ofReal w ≤ B :=
      le_tsum (fun C : Σ j, GeometricLiftsInClass hA k α (b j) =>
        ENNReal.ofReal (m C.1 / C.2.1.choose.degree)) ⟨i, L⟩
    have hcr : c < ENNReal.ofReal w :=
      (ENNReal.ofReal_lt_ofReal_iff hw).2 (half_lt_self hw)
    have hclo : ∀ᶠ t in atTop, c ≤ ENNReal.ofReal (Real.exp (-(2 * t))) * δ.mod (M k t) :=
      ((hlim k α).eventually (Ioi_mem_nhds (hcr.trans_le hB))).mono fun _ ht => le_of_lt ht
    exact γ.int_eq_zero_of_ray_mod_bounds (M k) δ (hdual k γ) ha hc hlo hclo

end Thurston
