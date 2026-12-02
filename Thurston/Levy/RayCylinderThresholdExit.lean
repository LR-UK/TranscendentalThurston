module

public import Thurston.Levy.RayCylinderTrajectory
public import Thurston.Levy.MaximalCollarCylinder

@[expose] public section

/-! # The same cylinder leaves the long-cylinder region at its threshold time -/

open Set Topology Complex LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [Nonempty X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {Y : ℝ≥0 → Type*} [∀ t, TopologicalSpace (Y t)] [∀ t, T2Space (Y t)]
  [∀ t, ConnectedSpace (Y t)] [∀ t, Nonempty (Y t)]
  [∀ t, ChartedSpace ℂ (Y t)] [∀ t, IsManifold 𝓘(ℂ) ω (Y t)]

/-- The same cylinder avoids the long region whenever its modulus
has fallen to the threshold. -/
theorem exists_ray_cylinder_threshold_separation
    {q : X → ℂ → ℂ} (hNo : IsEmpty (FlatCylChart q))
    (T : ∀ t, X ≃ₜ Y t) (r : ∀ t, Y t → ℂ → ℂ) (k : ℝ≥0 → ℝ)
    (hT : ∀ t, IsTeichmullerMap (T t) q (r t) (k t))
    (hK : ∀ t, (1 + k t) / (1 - k t) = Real.exp (2 * (t : ℝ)))
    (b : ℝ≥0 → ℂ) (hb : ∀ t, b t ≠ 0) {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hSep : ∀ t : ℝ≥0, ∀ {v w : ℂ}, ‖v‖ = 1 → ‖w‖ = 1 →
      ∀ (D : FlatCylChart (v • (b t • r t))) (E : FlatCylChart (w • (b t • r t))),
      D.IsMaximal → E.IsMaximal → D.annulus.mod = ENNReal.ofReal K₀ →
      ENNReal.ofReal K₀ < E.annulus.mod → Disjoint D.annulus.image E.annulus.image)
    {t : ℝ≥0} {v : ℂ} (hv : ‖v‖ = 1) (D : FlatCylChart (v • (b t • r t)))
    (hD : D.IsMaximal) (hmod : ENNReal.ofReal K₀ < D.annulus.mod) :
    ∃ A a d : ℝ, 0 < A ∧ a ≠ 0 ∧ K₀ < tiltedMod A a d t ∧
      ∀ u : ℝ≥0, tiltedMod A a d u = K₀ →
        Disjoint ((T t).symm '' D.annulus.image)
          ((T u).symm '' longMaximalFlatCylinderRegion (b u • r u) (ENNReal.ofReal K₀)) := by
  obtain ⟨A, a, d, hA, ha, he, hTrack⟩ :=
    exists_ray_cylinder_trajectory hNo T r k hT hK b hb hv D hD
  rw [he] at hmod
  have htpos : 0 < tiltedMod A a d t := div_pos hA (tiltedMod_denom_pos ha d t)
  have ht : K₀ < tiltedMod A a d t := (ENNReal.ofReal_lt_ofReal_iff htpos).1 hmod
  refine ⟨A, a, d, hA, ha, ht, fun u hu => ?_⟩
  obtain ⟨w, hw, F, hF, hImg, hM⟩ := hTrack u
  have hM' : F.annulus.mod = ENNReal.ofReal K₀ := hM.trans (congrArg ENNReal.ofReal hu)
  rw [← hImg, Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxy : y = x := (T u).symm.injective hyx
  subst y
  obtain ⟨v', hv', E, hE, hmodE, hxE⟩ := hy
  exact Set.disjoint_left.1 (hSep u hw hv' F E hF hE hM' hmodE) hx hxE


/-- At a later scalar threshold, same-surface separation
places the original cylinder entirely outside the long-cylinder region. -/
theorem exists_ray_cylinder_exit_of_same_surface_separation
    {q : X → ℂ → ℂ} (hNo : IsEmpty (FlatCylChart q))
    (T : ∀ t, X ≃ₜ Y t) (r : ∀ t, Y t → ℂ → ℂ) (k : ℝ≥0 → ℝ)
    (hT : ∀ t, IsTeichmullerMap (T t) q (r t) (k t))
    (hK : ∀ t, (1 + k t) / (1 - k t) = Real.exp (2 * (t : ℝ)))
    (b : ℝ≥0 → ℂ) (hb : ∀ t, b t ≠ 0) {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hSep : ∀ t : ℝ≥0, ∀ {v w : ℂ}, ‖v‖ = 1 → ‖w‖ = 1 →
      ∀ (D : FlatCylChart (v • (b t • r t))) (E : FlatCylChart (w • (b t • r t))),
      D.IsMaximal → E.IsMaximal → D.annulus.mod = ENNReal.ofReal K₀ →
      ENNReal.ofReal K₀ < E.annulus.mod → Disjoint D.annulus.image E.annulus.image)
    {t : ℝ≥0} {v : ℂ} (hv : ‖v‖ = 1) (D : FlatCylChart (v • (b t • r t)))
    (hD : D.IsMaximal) (hmod : ENNReal.ofReal K₀ < D.annulus.mod) :
    ∃ u : ℝ≥0, t < u ∧ Disjoint ((T t).symm '' D.annulus.image)
      ((T u).symm '' longMaximalFlatCylinderRegion (b u • r u) (ENNReal.ofReal K₀)) := by
  obtain ⟨A, a, d, hA, ha, ht, hSep'⟩ :=
    exists_ray_cylinder_threshold_separation hNo T r k hT hK b hb hK₀ hSep hv D hD hmod
  obtain ⟨u, htu, hu⟩ := exists_tiltedMod_eq hA ha hK₀ ht
  let U : ℝ≥0 := ⟨u, (show 0 ≤ (t : ℝ) from t.2).trans htu.le⟩
  exact ⟨U, htu, hSep' U hu⟩


end Thurston
