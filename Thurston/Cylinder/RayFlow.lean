module

public import Thurston.Cylinder.RayAssembly
public import Thurston.Cylinder.LeafLimit
public import Thurston.Cylinder.CompMapU
public import Thurston.Cylinder.PenaltyCoeff
public import Thurston.Cylinder.CylinderCircle
public import Thurston.Analysis.ShortCompact

@[expose] public section

/-! # The ray's local stretch form in a downstairs flow box (L6(e), downstairs route)

At a regular point of an inverse-marked testing annulus, the ray's local stretch form
(`exists_local_stretch_form_marked_deriv`, natural downstairs parameter from `exists_stretch_param`)
read through a fixed downstairs flow box `(B, Z)` of `-q` containing the base point is affine:
`Z (compMapU (R_k⁻¹ (e z'))) = σ · unstretch t (g z') + κ` near `z` (`unit_of_naturals`,
`flowBox_deriv_chart`, `flowCoord_eq_stretch_down`). This is the local identity of
`transverse_le_lintegral` for the projected circles.

* `exists_local_stretch_form_ray_flow` (also the unit identity `|liftQD| |N'|² = 1`), `ray_point_data`
  (the pointwise data of `transverse_le_lintegral` on the ray), `transverse_ray` (the transverse
  displacement of a projected circle piece), `transverse_circle_ray` (sub-arcs of a testing circle in an
  open regular region `W`).
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {f : SurfaceDynamics.LocalMap S}

/-- **The ray's local stretch form in a downstairs flow box.** -/
theorem exists_local_stretch_form_ray_flow {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier} {TU : U₀ ≃ₜ U₁}
    (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hq : LiZhongQC.IsHolQuadDiff q)
    (hT : LiZhongQC.IsTeichmullerMap TU q q' kk) (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    {e : ℂ → (M₁ k).carrier} {z : ℂ} (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hy : ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z) ∈ compDomain f A M₀ k)
    (p₀ : U₀) {p : U₀} (hpy : (p : (M₀ 0).carrier) =
      compMap f M₀ k (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)))
    (hreg : q p (chartAt ℂ p p) ≠ 0) {B : Set U₀} {Z : U₀ → ℂ} (hB : s26v_IsFlowBox (-q) B Z)
    (hpB : p ∈ B) :
    ∃ (N g : ℂ → ℂ) (n σ κ : ℂ),
      (fun z' => chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z'))) =ᶠ[nhds z]
        N ∘ unstretch t ∘ g ∧ HasDerivAt N n (unstretch t (g z)) ∧ DifferentiableAt ℂ g z ∧
      ‖liftQD q (compMapU f M₀ k U₀ p₀) (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
            (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)))‖ * ‖n‖ ^ 2 = 1 ∧
      (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ z' in nhds z, Z (compMapU f M₀ k U₀ p₀
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z'))) =
        σ * unstretch t (g z') + κ := by
  set R := (M₀ k).marking.symm.trans (M₁ k).marking with hR
  set y := R.symm (e z) with hydef
  obtain ⟨FU, hF0, -, hnatE, U, hU, hinj, hhol, U', hU', hGhol⟩ :=
    exists_stretch_param hq hT hK hreg
  have hval₀ : ∀ x : U₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U₀ → (M₀ 0).carrier) x :=
    fun _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hval₁ : ∀ x : U₁, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U₁ → (M₁ 0).carrier) x :=
    fun _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hus0 : unstretch t 0 = 0 := Complex.ext (by simp) (by simp)
  -- the derivative of the chart expression of `FU` at `0`
  obtain ⟨hs0, w, hw, hqw0⟩ := hnatE.self_of_nhds
  have hFw : HasDerivAt (fun v => chartAt ℂ ((FU 0 : U₀) : (M₀ 0).carrier) (FU v : (M₀ 0).carrier))
      w 0 := by
    rw [hF0]; exact hw
  obtain ⟨N, g, h1, h2, h3, hPΦ, hgz⟩ := exists_local_stretch_form_marked_deriv hf hAc hsing hA hc₀ hc₁
    he hy (F := fun v => (FU v : _)) (v₀ := 0) (u₀ := 0) hus0 (by rw [hF0]; exact hpy) hU
    (fun a ha b hb hab => hinj ha hb (Subtype.ext hab)) (fun v hv => (hval₀ _).comp v (hhol v hv))
    hU' (fun u hu => by
      have hcomp : (((M₀ 0).marking.symm.trans (M₁ 0).marking) ∘ (fun v => (FU v : _)) ∘
          unstretch t) = (Subtype.val : U₁ → (M₁ 0).carrier) ∘ (TU ∘ FU ∘ unstretch t) := by
        funext v; simp only [Function.comp]; exact (hTU _).symm
      rw [hcomp]
      exact (hval₁ _).comp u (hGhol u hu)) hFw
  -- the unit coordinate `ζ = Z ∘ φ_p⁻¹ ∘ F_p`
  set Zp : ℂ → ℂ := fun w' => Z ((chartAt ℂ p).symm w') with hZp
  set Fp : ℂ → ℂ := fun v => chartAt ℂ p (FU v) with hFp
  have hqneg : LiZhongQC.IsHolQuadDiff (-q) := Submodule.neg_mem _ hq
  have hFUc : ContinuousAt FU 0 := (hhol 0 (mem_of_mem_nhds hU)).continuousAt
  have hBo : IsOpen B := hB.1
  have hζ := unit_of_naturals (Z := Zp) (F := Fp) (φ := (-q) p) (v₀ := 0)
    (by
      filter_upwards [hnatE] with v ⟨_, w', hw', hq'⟩
      refine ⟨w', hw', ?_⟩
      show -(q p (Fp v)) * w' ^ 2 = 1
      linear_combination -hq')
    (by
      filter_upwards [hnatE, hFUc.eventually (hBo.mem_nhds (by rw [hF0]; exact hpB))] with v
        ⟨hs, _hrest⟩ hvB
      exact flowBox_deriv_chart hqneg hB p ((chartAt ℂ p).map_source hs)
        (by rw [(chartAt ℂ p).left_inv hs]; exact hvB))
  obtain ⟨hζa, hζd⟩ := hζ
  have hu0 : unstretch t (g z) = 0 := by rw [hgz, hus0]
  -- the projected flow coordinate equals `ζ ∘ unstretch t ∘ g` near `z`
  have hRc : ContinuousAt (fun z' => R.symm (e z')) z := R.symm.continuous.continuousAt.comp he.continuousAt
  have hRt : Tendsto (fun z' => R.symm (e z')) (𝓝 z) (𝓝 y) := hRc.tendsto
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hU0y : compMap f M₀ k y ∈ U₀ := hU₀ y hy
  have hGy : compMapU f M₀ k U₀ p₀ y = p := Subtype.ext (by rw [compMapU_val hU0y]; exact hpy.symm)
  have hGc : ContinuousAt (compMapU f M₀ k U₀ p₀) y :=
    (mdifferentiableAt_compMapU hc₀ p₀ hy.1 hU0y).continuousAt
  have hGsrc : ∀ᶠ y' in 𝓝 y, compMapU f M₀ k U₀ p₀ y' ∈ (chartAt ℂ p).source :=
    hGc.eventually ((chartAt ℂ p).open_source.mem_nhds (by rw [hGy]; exact mem_chart_source ℂ p))
  have hQ : (fun z' => Z (compMapU f M₀ k U₀ p₀ (R.symm (e z')))) =ᶠ[𝓝 z]
      (Zp ∘ Fp) ∘ unstretch t ∘ g := by
    filter_upwards [hPΦ, hRt.eventually ((chartAt ℂ y).open_source.mem_nhds hyy),
      hRt.eventually (compMapU_eventuallyEq hc₀ p₀ hy.1 hU0y), hRt.eventually hGsrc] with
      z' hP' hsrc hval hsrcp
    have hP'' : chartAt ℂ (compMap f M₀ k y)
        (compMap f M₀ k ((chartAt ℂ y).symm (chartAt ℂ y (R.symm (e z'))))) =
        chartAt ℂ (compMap f M₀ k y) ((FU (unstretch t (g z')) : U₀) : (M₀ 0).carrier) := hP'
    rw [(chartAt ℂ y).left_inv hsrc, ← hpy] at hP''
    show Z (compMapU f M₀ k U₀ p₀ (R.symm (e z'))) =
      Z ((chartAt ℂ p).symm (chartAt ℂ p (FU (unstretch t (g z')))))
    have hval' : ((compMapU f M₀ k U₀ p₀ (R.symm (e z')) : U₀) : (M₀ 0).carrier) =
        compMap f M₀ k (R.symm (e z')) := hval
    have hch : chartAt ℂ p (compMapU f M₀ k U₀ p₀ (R.symm (e z'))) =
        chartAt ℂ p (FU (unstretch t (g z'))) := by
      show chartAt ℂ (p : (M₀ 0).carrier)
          ((compMapU f M₀ k U₀ p₀ (R.symm (e z')) : U₀) : (M₀ 0).carrier) =
        chartAt ℂ (p : (M₀ 0).carrier) ((FU (unstretch t (g z')) : U₀) : (M₀ 0).carrier)
      rw [hval']; exact hP''
    rw [← hch, (chartAt ℂ p).left_inv hsrcp]
  obtain ⟨σ, κ, hσ, hid⟩ := flowCoord_eq_stretch_down hQ h3.continuousAt
    (by rw [hu0]; exact hζa) (by rw [hu0]; exact hζd)
  -- the unit identity `|liftQD| |N'|² = 1`
  obtain ⟨Nb, hNb, hinjC, hholC⟩ := exists_nhds_injOn_compMap hf hAc hsing hA hc₀ hy
  have hP' := (chartExpr_hasStrictDerivAt (h := compMap f M₀ k) hNb hholC hinjC).2
  have hpeq : (⟨compMap f M₀ k y, hU0y⟩ : U₀) = p := Subtype.ext hpy.symm
  have hL := liftQD_compMapU hc₀ p₀ (q := q) hy.1 hU0y
  rw [hpeq] at hL
  have hqw : ‖q p (chartAt ℂ p p)‖ * ‖w‖ ^ 2 = 1 := by
    rw [hF0] at hqw0
    rw [← norm_pow, ← norm_mul, hqw0, norm_neg, norm_one]
  have hn := liftQD_unit_of_ray (Q := liftQD q (compMapU f M₀ k U₀ p₀) y (chartAt ℂ y y))
    (by rw [hL, norm_mul, norm_pow]) hqw hP'
  exact ⟨N, g, _, σ, κ, h1, h2, h3, hn, hσ, hid⟩


/-- **The pointwise data of `transverse_le_lintegral` on the ray** (L6(e)): at a regular point of
an inverse-marked testing annulus, given `ρ ≥ ε ds₀` there and `qRatio ≤ C` for the lifted differential. -/
theorem ray_point_data {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier} {TU : U₀ ≃ₜ U₁}
    (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hq : LiZhongQC.IsHolQuadDiff q)
    (hT : LiZhongQC.IsTeichmullerMap TU q q' kk) (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    {e : ℂ → (M₁ k).carrier} {z : ℂ} (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hy : ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z) ∈ compDomain f A M₀ k)
    (p₀ : U₀) {p : U₀} (hpy : (p : (M₀ 0).carrier) =
      compMap f M₀ k (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)))
    (hreg : q p (chartAt ℂ p p) ≠ 0) {B : Set U₀} {Z : U₀ → ℂ} (hB : s26v_IsFlowBox (-q) B Z)
    (hpB : p ∈ B) {ψ : PartitionOfUnity (M₀ k).carrier (M₀ k).carrier}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {ρ : (M₀ k).carrier → ℂ → ℝ≥0∞}
    {ε C : ℝ}
    (hρ : ENNReal.ofReal ε *
        bgDensity ψ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
            (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))) ≤
      ρ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
        (chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))))
    (hC : qRatio ψ (liftQD q (compMapU f M₀ k U₀ p₀))
      (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)) ≤ C) :
    ∃ (N g : ℂ → ℂ) (n g' σ κ : ℂ),
      (fun z' => chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z'))) =ᶠ[nhds z]
        N ∘ unstretch t ∘ g ∧
      HasDerivAt N n (unstretch t (g z)) ∧ HasDerivAt g g' z ∧
      ENNReal.ofReal ε *
        bgDensity ψ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
            (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))) ≤
        ρ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
            (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))) ∧
      C⁻¹ ≤ bgCoeff ψ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
            (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))) * ‖n‖ ∧
      (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ z' in nhds z, Z (compMapU f M₀ k U₀ p₀
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z'))) =
        σ * unstretch t (g z') + κ := by
  obtain ⟨N, g, n, σ, κ, h1, h2, h3, hn, hσ, hid⟩ := exists_local_stretch_form_ray_flow hf hAc hsing
    hA hc₀ hc₁ hTU hq hT hK hU₀ he hy p₀ hpy hreg hB hpB
  exact ⟨N, g, n, deriv g z, σ, κ, h1, h2, h3.hasDerivAt, hρ, le_bgCoeff_mul_norm hψ hn hC, hσ, hid⟩

/-- **The transverse displacement of a projected circle piece on the ray** (L6(e), `δ_n`):
`ε C⁻¹ e^{2t} |Δ Im Z(compMapU(R_k⁻¹ ∘ e ∘ c))| ≤ ∫ ρ_A(c) |c'|` from the pointwise ray data. -/
theorem transverse_ray {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier} {TU : U₀ ≃ₜ U₁}
    (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hq : LiZhongQC.IsHolQuadDiff q)
    (hT : LiZhongQC.IsTeichmullerMap TU q q' kk) (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    {e : ℂ → (M₁ k).carrier} (p₀ : U₀)
    {B : Set U₀} {Z : U₀ → ℂ} (hB : s26v_IsFlowBox (-q) B Z)
    {ψ : PartitionOfUnity (M₀ k).carrier (M₀ k).carrier}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {ρ : (M₀ k).carrier → ℂ → ℝ≥0∞}
    {ε C : ℝ} (hε : 0 ≤ ε) (hC0 : 0 < C) (ht : 0 ≤ t)
    {c : ℝ → ℂ} (hc : ∀ r, HasDerivAt c (deriv c r) r) {a b a₀ b₀ : ℝ} (hab : a ≤ b)
    (ha₀ : a₀ < a) (hb₀ : b < b₀)
    (hloc : ∀ θ ∈ Icc a b, ∃ c₁ d₁ : ℝ, c₁ < θ ∧ θ < d₁ ∧ AbsolutelyContinuousOnInterval
      ((fun z' => Z (compMapU f M₀ k U₀ p₀
        (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z')))) ∘ c) c₁ d₁)
    (hpt : ∀ᵐ r : ℝ, r ∈ Ioc a₀ b₀ → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (c r) ∧
      ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c r)) ∈ compDomain f A M₀ k ∧
      ∃ p : U₀, (p : (M₀ 0).carrier) =
          compMap f M₀ k (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c r))) ∧
        q p (chartAt ℂ p p) ≠ 0 ∧ p ∈ B ∧
        ENNReal.ofReal ε *
          bgDensity ψ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c r)))
            (chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c r)))
              (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c r)))) ≤
          ρ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c r)))
            (chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c r)))
              (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c r)))) ∧
        qRatio ψ (liftQD q (compMapU f M₀ k U₀ p₀))
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c r))) ≤ C) :
    ENNReal.ofReal (ε * C⁻¹ * Real.exp (2 * t)) *
        ENNReal.ofReal |(Z (compMapU f M₀ k U₀ p₀
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c b))))).im -
          (Z (compMapU f M₀ k U₀ p₀
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c a))))).im| ≤
      ∫⁻ r in Ioc a b, annulusCoeff ρ
        (fun z' => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z')) (c r) *
          ‖deriv c r‖ₑ := by
  refine transverse_le_lintegral hψ hc ht hε (inv_nonneg.2 hC0.le) hab ha₀ hb₀ hloc ?_
  filter_upwards [hpt] with r hr hrI
  obtain ⟨he, hy, p, hpy, hreg, hpB, hρ, hCr⟩ := hr hrI
  exact ray_point_data hf hAc hsing hA hc₀ hc₁ hTU hq hT hK hU₀ he hy p₀ hpy hreg hB hpB hψ hρ hCr

/-- **The transverse bound for a sub-arc of a testing circle** (L6(e), the hypothesis of
`transverse_le_of_comp` on the ray): a sub-arc mapped into an open `W` on which the composite is
regular, lies over the flow box and has `qRatio ≤ C`. -/
theorem transverse_circle_ray {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier} {TU : U₀ ≃ₜ U₁}
    (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hq : LiZhongQC.IsHolQuadDiff q)
    (hT : LiZhongQC.IsTeichmullerMap TU q q' kk) (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    {e : ℂ → (M₁ k).carrier} (p₀ : U₀)
    {B : Set U₀} {Z : U₀ → ℂ} (hB : s26v_IsFlowBox (-q) B Z)
    {ψ : PartitionOfUnity (M₀ k).carrier (M₀ k).carrier}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {ρ : (M₀ k).carrier → ℂ → ℝ≥0∞}
    {ε C : ℝ} (hε : 0 ≤ ε) (hC0 : 0 < C) (ht : 0 ≤ t)
    (hρall : ∀ y : (M₀ k).carrier,
      ENNReal.ofReal ε * bgDensity ψ y (chartAt ℂ y y) ≤ ρ y (chartAt ℂ y y))
    {W : Set (M₀ k).carrier} (hWo : IsOpen W)
    (hW : ∀ y ∈ W, y ∈ compDomain f A M₀ k ∧ compMapU f M₀ k U₀ p₀ y ∈ B ∧
      qRatio ψ (liftQD q (compMapU f M₀ k U₀ p₀)) y ≤ C)
    {c : ℝ → ℂ} (hc : ∀ r, HasDerivAt c (deriv c r) r)
    (he : ∀ r, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (c r))
    (hFc : Continuous fun r => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c r)))
    (hlocAC : ∀ θ₀ : ℝ, ∃ (x : (M₀ k).carrier) (c₀ d₀ : ℝ), c₀ < θ₀ ∧ θ₀ < d₀ ∧
      (∀ θ ∈ Icc c₀ d₀,
        ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c θ)) ∈ (chartAt ℂ x).source) ∧
      AbsolutelyContinuousOnInterval
        (fun θ => chartAt ℂ x (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c θ)))) c₀ d₀)
    {θa θb : ℝ} (hθ : θa ≤ θb)
    (hin : ∀ θ ∈ Icc θa θb, ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c θ)) ∈ W) :
    ENNReal.ofReal (ε * C⁻¹ * Real.exp (2 * t)) *
        ENNReal.ofReal |(Z (compMapU f M₀ k U₀ p₀
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c θb))))).im -
          (Z (compMapU f M₀ k U₀ p₀
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e (c θa))))).im| ≤
      ∫⁻ r in Ioc θa θb, annulusCoeff ρ
        (fun z' => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z')) (c r) *
          ‖deriv c r‖ₑ := by
  set F : ℂ → (M₀ k).carrier := fun z' => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z')
    with hF
  have hqneg : LiZhongQC.IsHolQuadDiff (-q) := Submodule.neg_mem _ hq
  obtain ⟨a₀, b₀, ha₀, hb₀, hmaps⟩ := exists_slack_mapsTo hFc hWo hθ (fun θ hθ' => hin θ hθ')
  have hGhol : ∀ y ∈ W, ∀ᶠ y' in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (compMapU f M₀ k U₀ p₀) y' :=
    fun y hy => by
      filter_upwards [hWo.mem_nhds hy] with y' hy'
      exact mdifferentiableAt_compMapU hc₀ p₀ (hW y' hy').1.1 (hU₀ y' (hW y' hy').1)
  refine transverse_ray hf hAc hsing hA hc₀ hc₁ hTU hq hT hK hU₀ p₀ hB hψ hε hC0 ht hc hθ ha₀ hb₀
    (fun θ hθ' => ?_) (Filter.Eventually.of_forall fun r hr => ?_)
  · obtain ⟨x, c₀, d₀, h1, h2, hsrc, hAC⟩ := hlocAC θ
    exact exists_locAC_flowCoord hqneg hB (G := compMapU f M₀ k U₀ p₀) (F := F) h1 h2 hsrc hAC
      (hGhol _ (hin θ hθ')) (hW _ (hin θ hθ')).2.1
  · have hrW : F (c r) ∈ W := hmaps ⟨hr.1.le, hr.2⟩
    obtain ⟨hy, hpB, hCr⟩ := hW _ hrW
    have hU : compMap f M₀ k (F (c r)) ∈ U₀ := hU₀ _ hy
    refine ⟨he r, hy, compMapU f M₀ k U₀ p₀ (F (c r)), compMapU_val hU, ?_, hpB, hρall _, hCr⟩
    obtain ⟨D, -, hD0, hD2⟩ := hB.2.2.2.2 _ hpB
    intro h0
    apply hD0
    have : D ^ 2 = 0 := by rw [hD2]; simp [h0]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
end Thurston
