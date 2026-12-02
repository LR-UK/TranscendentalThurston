module

public import Thurston.Cylinder.FlowTransfer
public import Thurston.Cylinder.FlowDensity
public import Thurston.Cylinder.LiftWeight

@[expose] public section

/-! # Dyadic flow densities of the lifted differential on `Y` (ANSWER Q0010, route (B))

The flow maps are constructed on the regular locus `V` (where the lifted differential
`liftQDHol q (G ∘ val)` is holomorphic, `isHolQuadDiff_liftQDHol`); their swept sets, pushed into
`Y`, are open subsets of `V` and support ambient flat densities of `liftQD q G`. Measurability and
exactness: `isDensityFamily_flatDensity_liftQD`; areas: `densityArea_flatDensity_image_le_of_family`
with the ambient unit identity `natural_val_of_natAt`.

* `mdifferentiableAt_val_of_natAt`, `exists_dyadic_density_lift`, `exists_flowDensity_lift`,
  `isExactDensityFamily_flow_liftQD`.
-/

open Set Filter Topology MeasureTheory LiZhongQC Complex
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u v

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- A natural map into an open subsurface is holomorphic into the ambient surface. -/
theorem mdifferentiableAt_val_of_natAt {V : TopologicalSpace.Opens Y} {r : V → ℂ → ℂ}
    {g : ℂ → V} {u : ℂ} (hnat : s26v_a_IsNatAt r g u) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => (g w : Y)) u := by
  obtain ⟨hc, v, hv, -⟩ := hnat
  rw [mdifferentiableAt_iff_target]
  refine ⟨continuous_subtype_val.continuousAt.comp hc, ?_⟩
  have e : (extChartAt 𝓘(ℂ) ((g u : Y)) ∘ fun w => (g w : Y)) =
      fun w => chartAt ℂ (g u) (g w) := by
    funext w; simp only [Function.comp_apply, extChartAt_coe, modelWithCornersSelf_coe, id]; rfl
  rw [e]
  exact hv.differentiableAt.mdifferentiableAt

variable [T2Space Y]

/-- **Dyadic flow density of the lifted differential on `Y`** (route (B)): from a natural transversal
on `V`, open sets `W_j ⊆ V` of `Y` carrying the swept trajectories, with the ambient dyadic density of
`liftQD q G` a density family of area `≤ 16 ρ₀`. -/
theorem exists_dyadic_density_lift {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X}
    {V : TopologicalSpace.Opens Y} (hG : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    {G₀ : ℂ → V} {δ ρ₀ : ℝ} (hδ : 0 < δ)
    (hG₀ : ∀ u ∈ rect (-δ) δ (-ρ₀) ρ₀, s26v_a_IsNatAt (liftQDHol q (fun p : V => G p)) G₀ u)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) :
    ∃ W : ℕ → Set Y, (∀ j, IsOpen (W j)) ∧ (∀ j, W j ⊆ V) ∧
      IsDensityFamily (dyadicDensity (liftQD q G) W) ∧
      densityArea (dyadicDensity (liftQD q G) W) ≤ ENNReal.ofReal (16 * ρ₀) ∧
      ∀ j : ℕ, ∀ y : ℝ, |y| < ρ₀ → G₀ (y * I) ∉ s26v_E (liftQDHol q (fun p : V => G p)) →
        ∀ c : C(ℝ, V), s26v_IsTraj (liftQDHol q (fun p : V => G p)) c → c 0 = G₀ (y * I) →
        ∀ t ∈ Ioo (-(2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1)), (c t : Y) ∈ W j := by
  have hGV : ∀ p : V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun p : V => G p) p := fun p =>
    (hG p p.2).comp p ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have hqV := isHolQuadDiff_liftQDHol hq hGV
  have hflow := fun j : ℕ => exists_flowMap hqV hδ hG₀ (T := (2 : ℝ) ^ (j + 1)) (by positivity)
  choose F O hO hOsub hnat hcov using hflow
  set W : ℕ → Set Y := fun j => (fun w : V => (w : Y)) '' (F j '' O j) with hW
  have hWo : ∀ j, IsOpen (W j) := fun j =>
    V.isOpen.isOpenMap_subtype_val _ (isOpen_image_natAt hqV (hO j) (hnat j))
  have hWV : ∀ j, W j ⊆ V := fun j => by rintro _ ⟨w, -, rfl⟩; exact w.2
  have hWimg : ∀ j, W j = (fun u => (F j u : Y)) '' O j := fun j => by
    simp only [hW, image_image]
  have hGW : ∀ j, ∀ p ∈ W j, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p := fun j p hp => hG p (hWV j hp)
  have hρjd : ∀ j, IsDensityFamily (flatDensity (liftQD q G) (W j)) := fun j =>
    isDensityFamily_flatDensity_liftQD hq (hWo j) (hGW j)
  refine ⟨W, hWo, hWV, isDensityFamily_iSup fun j => (hρjd j).const_mul _, ?_, fun j => ?_⟩
  · have hFd : ∀ j, ∀ u ∈ O j, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => (F j w : Y)) u :=
      fun j u hu => mdifferentiableAt_val_of_natAt (hnat j u hu)
    have hnatY : ∀ j, ∀ u ∈ O j, ∀ y : Y, (F j u : Y) ∈ (chartAt ℂ y).source →
        ‖liftQD q G y (chartComp (fun w => (F j w : Y)) y u)‖ *
          ‖deriv (chartComp (fun w => (F j w : Y)) y) u‖ ^ 2 = 1 :=
      fun j u hu y hy => natural_val_of_natAt hG (hnat j u hu) y hy
    have harea : ∀ j, densityArea (flatDensity (liftQD q G) (W j)) ≤ volume (O j) := fun j => by
      have h := hρjd j
      rw [hWimg j] at h ⊢
      refine densityArea_flatDensity_image_le_of_family hP (hO j) subset_rfl (hO j).measurableSet
        (hFd j) (hnatY j) (measurableSet_chartTrace_image (hO j) subset_rfl (hO j).measurableSet
          (hFd j) fun u hu y hy h0 => ?_) h
      have := hnatY j u hu y hy
      rw [h0, norm_zero] at this
      norm_num at this
    calc densityArea (fun y z => ⨆ j, ((2 : ℝ≥0∞) ^ j)⁻¹ * flatDensity (liftQD q G) (W j) y z)
        ≤ ∑' j, densityArea (fun y z => ((2 : ℝ≥0∞) ^ j)⁻¹ * flatDensity (liftQD q G) (W j) y z) :=
          densityArea_iSup_le fun j => (hρjd j).const_mul _
      _ = ∑' j, (((2 : ℝ≥0∞) ^ j)⁻¹) ^ 2 * densityArea (flatDensity (liftQD q G) (W j)) :=
          tsum_congr fun j => densityArea_const_mul_le (hρjd j) _ ⟨x, P, hP⟩
      _ ≤ ∑' j : ℕ, (((2 : ℝ≥0∞) ^ j)⁻¹) ^ 2 *
            volume (rect (-(2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1)) (-ρ₀) ρ₀) := by
          refine tsum_le_tsum fun j => ?_
          gcongr
          exact (harea j).trans (measure_mono (hOsub j))
      _ = ∑' j : ℕ, ENNReal.ofReal (8 * ρ₀) * (2⁻¹) ^ j :=
          tsum_congr fun j => by rw [volume_rect, dyadic_term]
      _ = ENNReal.ofReal (16 * ρ₀) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
          by_cases hρ : 0 ≤ ρ₀
          · rw [show (16 : ℝ) * ρ₀ = 8 * ρ₀ * 2 by ring,
              ENNReal.ofReal_mul (p := 8 * ρ₀) (q := 2) (by positivity), ENNReal.ofReal_ofNat]
          · push Not at hρ
            rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_of_nonpos (by linarith),
              zero_mul]
  · intro y hy hyE c hc hc0 t ht
    obtain ⟨σ, -, hσ⟩ := hcov j y hy hyE c hc hc0
    obtain ⟨hmem, hct⟩ := hσ t ht
    exact ⟨_, ⟨_, hmem, hct.symm⟩, rfl⟩


/-- **The 3c auxiliary density of the lifted differential on `Y`** (route (B)): countably many
transversals of the regular locus `V` (where `liftQDHol q (G ∘ val)` is holomorphic), their swept
sets in `Y` (open, inside `V`), weights `c_n ≤ 1` with total area `≤ η`, and the dyadic weight on `Y`
(lower semicontinuous, dominated by the density, `≥ c_n 2^{-j}|q|^{1/2}/σ` on the swept sets). -/
theorem exists_flowDensity_lift [SecondCountableTopology Y] {ψ : PartitionOfUnity Y Y}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {G : Y → X} {V : TopologicalSpace.Opens Y} (hG : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    (hq0 : ∃ p : V, liftQDHol q (fun p : V => G p) p (chartAt ℂ p p) ≠ 0)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ (F : ℕ → ℂ → V) (r : ℕ → ℝ) (W : ℕ → ℕ → Set Y) (c : ℕ → ℝ≥0∞)
      (ρ : Y → ℂ → ℝ≥0∞) (w : Y → ℝ≥0∞),
      (∀ n, 0 < r n ∧ ∀ u ∈ rect (-r n) (r n) (-r n) (r n),
        s26v_a_IsNatAt (liftQDHol q (fun p : V => G p)) (F n) u) ∧
      (∀ p : V, liftQDHol q (fun p : V => G p) p (chartAt ℂ p p) ≠ 0 →
        ∃ n, p ∈ F n '' rect (-r n) (r n) (-r n) (r n)) ∧
      (∀ n j, IsOpen (W n j) ∧ W n j ⊆ V) ∧
      IsDensityFamily ρ ∧ densityArea ρ ≤ η ∧ LowerSemicontinuous w ∧
      (∀ (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
        w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z) ∧
      (∀ n, c n ≠ 0 ∧ c n ≤ 1) ∧
      (∀ n j, ∀ p ∈ W n j, c n * ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ * qRatio ψ (liftQD q G) p) ≤ w p) ∧
      (∀ n j, ∀ y : ℝ, |y| < r n → F n (y * I) ∉ s26v_E (liftQDHol q (fun p : V => G p)) →
        ∀ γ : C(ℝ, V), s26v_IsTraj (liftQDHol q (fun p : V => G p)) γ →
        γ 0 = F n (y * I) → ∀ t ∈ Ioo (-(2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1)), (γ t : Y) ∈ W n j) ∧
      ρ = (fun y z => ⨆ n, c n * dyadicDensity (liftQD q G) (W n) y z) := by
  classical
  have hGV : ∀ p : V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun p : V => G p) p := fun p =>
    (hG p p.2).comp p ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have hqV := isHolQuadDiff_liftQDHol hq hGV
  obtain ⟨p₀, hp₀⟩ := hq0
  have : Nonempty V := ⟨p₀⟩
  obtain ⟨T, F, r, hTc, hTnat, hTcov⟩ := exists_countable_transversals hqV
  have hTne : T.Nonempty := by
    obtain ⟨k, hk, -⟩ := hTcov p₀ hp₀
    exact ⟨k, hk⟩
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  have heT : ∀ n, e n ∈ T := fun n => by rw [he]; exact mem_range_self n
  choose W hWo hWV hWd hWa hWtraj using fun n =>
    exists_dyadic_density_lift hq hG (hTnat _ (heT n)).1 (hTnat _ (heT n)).2 hP
  obtain ⟨c, hc0, hc1, hd, ha⟩ := exists_weights_iSup_area_le hWd
    (fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hWa n)) ⟨x, P, hP⟩ hη
  have hct : ∀ n, c n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (hc1 n)
  have hGW : ∀ n j, ∀ p ∈ W n j, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p := fun n j p hp =>
    hG p (hWV n j hp)
  refine ⟨fun n => F (e n), fun n => r (e n), W, c,
    fun y z => ⨆ n, c n * dyadicDensity (liftQD q G) (W n) y z,
    fun p => ⨆ n, c n * dyadicWeight ψ (liftQD q G) (W n) p,
    fun n => hTnat _ (heT n), ?_, fun n j => ⟨hWo n j, hWV n j⟩, hd, ha, ?_, ?_,
    fun n => ⟨hc0 n, hc1 n⟩, ?_, fun n => hWtraj n, rfl⟩
  · intro p hp
    obtain ⟨k, hk, hpk⟩ := hTcov p hp
    rw [he] at hk
    obtain ⟨n, rfl⟩ := hk
    exact ⟨n, hpk⟩
  · exact lowerSemicontinuous_iSup fun n =>
      (ENNReal.continuous_const_mul (hct n)).comp_lowerSemicontinuous
        (lowerSemicontinuous_dyadicWeight_liftQD hψ hq (hWo n) (hGW n)) fun a b h =>
          mul_le_mul' le_rfl h
  · intro y z hz
    have hσ : bgDensity ψ y z = ENNReal.ofReal (bgCoeff ψ y z) := indicator_of_mem hz _
    rw [ENNReal.iSup_mul, hσ]
    refine iSup_mono fun n => ?_
    rw [mul_assoc]
    gcongr
    exact dyadicWeight_mul_le_liftQD hψ (W n) (hGW n) hz
  · intro n j p hp
    refine le_trans ?_ (le_iSup (fun n => c n * dyadicWeight ψ (liftQD q G) (W n) p) n)
    gcongr
    exact le_dyadicWeight (liftQD q G) (W n) hp

omit [T2Space Y] in
/-- **The lifted flow density is exact** (supports inside the holomorphy locus). -/
theorem isExactDensityFamily_flow_liftQD {q : X → ℂ → ℂ} {G : Y → X} {W : ℕ → ℕ → Set Y}
    (hG : ∀ n j, ∀ p ∈ W n j, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) (c : ℕ → ℝ≥0∞) :
    IsExactDensityFamily (fun y z => ⨆ n, c n * dyadicDensity (liftQD q G) (W n) y z) :=
  isExactDensityFamily_iSup fun n => IsExactDensityFamily.const_mul
    (isExactDensityFamily_iSup fun j => IsExactDensityFamily.const_mul
      (isExactDensityFamily_flatDensity_liftQD (hG n j)) _) _
end Thurston
