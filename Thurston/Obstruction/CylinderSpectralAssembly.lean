module

public import Thurston.Obstruction.StableDescendantFamily
public import Thurston.Obstruction.BaseCoreRayIntersection
public import Thurston.Obstruction.CylinderMatrixWeight

@[expose] public section

/-! # The cylinder obstruction in the actual stable descendant family -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Finset S}

/-- The ray limit and the actual reciprocal-degree counts give a finite stable
obstruction. The matrix entry finiteness and the finite-type packing bound are
explicit inputs to this assembly. -/
theorem exists_geometric_cylinder_obstruction
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (hrel : PreservesInessentialOrPeripheralLifts hA)
    {r : ℕ} (hpack : CurveClassPackingBound A r)
    {τ : Type*} (b : τ → CurveRep A) (j₀ : τ)
    (hbinj : Injective (fun j => (Quotient.mk _ (b j) : SimpleClass A)))
    (m : τ → ℝ) (hm : ∀ j, 0 < m j) (w : τ → ℝ≥0) (hw : ∀ j, 0 < w j)
    (G : SimpleClass A → ℝ≥0∞)
    (hG : ∀ j β, (w j : ℝ≥0∞) * weightedCurve A 1 (Quotient.mk _ (b j)) β ≤ G β)
    (M : ℕ → ℝ → MarkedStructure S) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCt : C ≠ ⊤)
    (hdual : ∀ k t γ, normSq (M k t) (weightedCurve A 1 γ) * γ.mod (M k t) = 1)
    (hray : ∀ k (t : ℝ), 0 ≤ t → normSq (M k t) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t))))
    (hfin : ∀ k t (γ : SimpleClass A), SimpleClass.mod (M k t) γ ≠ ⊤)
    (hentry : ∀ (α β : CurveRep A), IsCylinderDescendant hA b α → IsCylinderDescendant hA b β →
      (∑' L : GeometricLiftsInClass hA 1 α β, ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤)
    (hlim : ∀ k (α : CurveRep A), Tendsto (fun t => ENNReal.ofReal (Real.exp (-(2 * t))) *
      SimpleClass.mod (M k t) (Quotient.mk _ α)) atTop
      (𝓝 (∑' L : Σ j : τ, GeometricLiftsInClass hA k α (b j),
        ENNReal.ofReal (m L.1 / L.2.1.choose.degree)))) :
    let Γ := cylinderDescendantClasses hA b
    let c := cylinderDescendantRep hA b
    ∃ F : Fintype Γ,
      letI : Fintype Γ := F
      letI : DecidableEq Γ := Classical.decEq Γ
      Fintype.card Γ ≤ r ∧ IsStableCurveFamily hA c ∧
        1 ≤ spectralRadius ℂ ((thurstonMatrix hA c).map (↑) : Matrix Γ Γ ℂ) := by
  classical
  intro Γ c
  have hdual' k γ : ∀ᶠ t in atTop, normSq (M k t) (weightedCurve A 1 γ) * γ.mod (M k t) = 1 :=
    Eventually.of_forall fun t => hdual k t γ
  have hcore k j : ∃ a : ℝ≥0∞, a ≠ 0 ∧ ∀ᶠ t in atTop, a ≤
      ENNReal.ofReal (Real.exp (-(2 * t))) * SimpleClass.mod (M k t) (Quotient.mk _ (b j)) := by
    refine ⟨(w j : ℝ≥0∞) ^ 2 / C, ?_, ?_⟩
    · exact (ENNReal.div_pos (pow_ne_zero _ (by exact_mod_cast (hw j).ne')) hCt).ne'
    · exact eventually_ray_mod_ge_of_cylinder_weight (M k) _ G (w j) (hG j) hC0 hCt
        (hdual' k _) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hray k t ht)
  have hbase := baseCore_loopInt_eq_zero_of_geometric_limits hA b M m hm hdual' hcore hlim
  have hdisj := cylinderDescendantClasses_pairwiseDisjoint_of_base hA b hf hsing hrel hbase
  have hΓ : Γ.Finite := finite_of_pairwise_simpleClass_int_eq_zero hpack hdisj
  letI F : Fintype Γ := hΓ.fintype
  have hstable := isStableCurveFamily_cylinderDescendantRep hA b hf hsing hdisj
  refine ⟨F, card_cylinderDescendantClasses_le hA b hpack hdisj, hstable, ?_⟩
  have hmid := representsIntermediateLifts_cylinderDescendantRep hA b hf hsing hrel
  let e : τ ↪ Γ :=
    ⟨fun j => ⟨Quotient.mk _ (b j), b j, rfl, Or.inl ⟨j, UnorientedHomotopic.refl _⟩⟩,
      fun _ _ he => hbinj (congrArg Subtype.val he)⟩
  letI : Finite τ := Finite.of_injective e e.injective
  letI : Fintype τ := Fintype.ofFinite τ
  let i₀ := e j₀
  let γ : SimpleClass A := Quotient.mk _ (b j₀)
  have hγ : (Quotient.mk _ (c i₀) : SimpleClass A) = γ :=
    class_cylinderDescendantRep hA b i₀
  have he j : UnorientedHomotopic (b j).loop (c (e j)).loop :=
    Quotient.exact (class_cylinderDescendantRep hA b (e j)).symm
  let T := thurstonMatrixExtended hA c
  let v := cylinderModulusVector e (fun j => ENNReal.ofReal (m j))
  have hT i j : T i j ≠ ⊤ := hentry (c i) (c j) i.2.choose_spec.2 j.2.choose_spec.2
  have hv j : v j ≠ ⊤ := ENNReal.sum_ne_top.2 fun a _ => by split <;> simp
  have hlim' k (hk : 1 ≤ k) : Tendsto
      (fun t => (ENNReal.ofReal (Real.exp (-(2 * t))) * γ.mod (M k t)).toReal) atTop
      (𝓝 (((thurstonMatrix hA c ^ k).mulVec (fun j => (v j).toReal)) i₀)) := by
    let B := ∑' L : Σ j : τ, GeometricLiftsInClass hA k (c i₀) (b j),
      ENNReal.ofReal (m L.1 / L.2.1.choose.degree)
    have hB : B ≠ ⊤ := by
      change (∑' L : Σ j : τ, GeometricLiftsInClass hA k (c i₀) (b j),
        ENNReal.ofReal (m L.1 / L.2.1.choose.degree)) ≠ ⊤
      rw [tsum_geometric_cylinder_weights_eq_mulVec hA hf hsing c b hstable.1 hmid e he m k hk i₀]
      apply ENNReal.sum_ne_top.2
      exact fun j _ => ENNReal.mul_ne_top ((ennreal_matrix_pow_toReal T hT k).1 i₀ j) (hv j)
    have hh := (ENNReal.continuousAt_toReal hB).tendsto.comp (hlim k (c i₀))
    have hvol : Tendsto (fun t => (ENNReal.ofReal (Real.exp (-(2 * t))) *
        SimpleClass.mod (M k t) (Quotient.mk _ (c i₀))).toReal) atTop (𝓝 B.toReal) := hh
    rw [hγ] at hvol
    have hB' : B.toReal =
        ((thurstonMatrix hA c ^ k).mulVec (fun j => (v j).toReal)) i₀ :=
      toReal_geometric_cylinder_weights_eq_mulVec hA hf hsing c b hstable.1 hmid hT e he m k hk i₀
    rwa [hB'] at hvol
  exact one_le_spectralRadius_of_cylinders (thurstonMatrix hA c) (fun j => (v j).toReal)
    i₀ M γ G (w j₀) (hw j₀) (hG j₀) hC0 hCt (fun k t => hdual k t γ)
    (fun k _ t ht => hray k t ht) (fun k t => hfin k t γ) hlim'

end Thurston
