module

public import Thurston.Levy.ComplementaryRegionAnalyticCaps
public import Thurston.Levy.AnalyticCollarCapping
public import Thurston.Levy.AnalyticCapRoundCoordinate
public import Thurston.Levy.CappedReferenceQuadratic
public import Thurston.Levy.CappedReferenceWinding
public import Thurston.Levy.CappedQuotientStokes
public import Thurston.Levy.HolomorphicOpenEmbeddingInverse
public import Thurston.Levy.ShiftedQuadraticCollar
public import Thurston.Levy.ShiftedCollarQuotientEvaluation
public import Thurston.Levy.OriginalBoundaryCapCut
public import Thurston.Levy.OriginalDiscCapGenus
public import Thurston.Levy.ComplementaryDiscComponent

@[expose] public section

/-! # The bordered quadratic index by analytic capping and Stokes -/

open Set Metric Filter Function Topology LiZhongQC TauCeti
open scoped Manifold ContDiff BigOperators Classical

noncomputable section

namespace Thurston

universe u

local instance {I X : Type u} [Fintype I] [TopologicalSpace X] [T2Space X]
    {A : Finset X} {K : Set X} (C : CollaredBorderedCore (I := I) A K) (x : X) :
    Fintype (ComplementaryBoundaryIndex C x) := by
  classical
  unfold ComplementaryBoundaryIndex
  infer_instance

private theorem norm_circle_mul_real {a : ℝ} (ha : 0 < a) (t : Circle) :
    ‖((a : ℂ) * (t : ℂ))‖ = a := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]

private theorem reciprocal_circle_point {a r : ℝ} (hr : 0 < r) (t : Circle) :
    ((a : ℂ) / ((r : ℂ) * (t : ℂ))) =
      ((a / r : ℝ) : ℂ) * ((t⁻¹ : Circle) : ℂ) := by
  rw [Complex.ofReal_div, Circle.coe_inv]
  field_simp [Complex.ofReal_ne_zero.2 hr.ne', Circle.coe_ne_zero t]

set_option maxHeartbeats 1500000 in
/-- For a single complementary component, capping its original
boundary fixes a genus for the quadratic winding formula. -/
theorem complementary_component_winding_of_analytic_capping
    {X I : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [Fintype I] {A : Finset X} {K : Set X}
    (C : CollaredBorderedCore (I := I) A K)
    (P : ∀ i, HolomorphicCapBoundary (K := K) (C.boundary i))
    (a : puncturedOpens A) {q : puncturedOpens A → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (D : Divisor X)
    (hD : ∀ x, (D x : WithTop ℤ) =
      meromorphicOrderAt (extendPuncturedQD a q x) (chartAt ℂ x x))
    (hMer : ∀ x, MeromorphicAt (extendPuncturedQD a q x) (chartAt ℂ x x))
    (u : I → C(Circle, {z : ℂ // z ≠ 0}))
    (hu : ∀ i t, (u i t : ℂ) = (P i).tangentValue q t)
    (x : X) (hx : x ∈ Kᶜ) [Nonempty (ComplementaryBoundaryIndex C x)] :
    let B := connectedComponentIn Kᶜ x
    let J := ComplementaryBoundaryIndex C x
    ∃ g : ℕ,
      (∑ i : J, nonzeroLoopDegree (u i.1)) =
        2 * (2 - 2 * (g : ℤ) - (Fintype.card J : ℤ)) +
          ∑ y ∈ D.support.filter (fun y => y ∈ B), D y ∧
      (∀ i : J, (∀ j : J, j = i) → ∀ d : ℂ → X,
        ContinuousOn d (closedBall 0 1) → InjOn d (closedBall 0 1) →
        d '' closedBall 0 1 = closure B →
        d '' sphere 0 1 = range (fun t => (C.boundary i.1 t : X)) → g = 0) := by
  classical
  let B := connectedComponentIn Kᶜ x
  let J := ComplementaryBoundaryIndex C x
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hB : IsOpen B := C.closed.isOpen_compl.connectedComponentIn
  have hxB : x ∈ B := mem_connectedComponentIn hx
  have hConn : IsConnected B := isConnected_connectedComponentIn_iff.2 hx
  obtain ⟨L, hMatch, hShell, hCover, hSep, hHol⟩ := C.exists_annular_capping_collars P x
  let c (j : J) := ((L j).mid + (L j).high) / 2
  have hc (j : J) : (L j).mid < c j := by dsimp [c]; linarith [(L j).mid_lt_high]
  have hc' (j : J) : c j < (L j).high := by dsimp [c]; linarith [(L j).mid_lt_high]
  let F := annularCappingOpen L hB
  obtain ⟨φ, V, atlas, hT2, hComp, hConnY, hY, hClosure, hGlue, hOld, hOverlap, hYcover,
    hCapSep, hGemb, hGhol, hCaps⟩ :=
      exists_analytic_capping_of_annular_collars L hB hConn isClosed_closure.isCompact
        hCover hSep hHol hc hc'
  let Y := PunctureFilling φ
  letI : ChartedSpace ℂ Y := atlas
  letI : T2Space Y := hT2
  letI : CompactSpace Y := hComp
  letI : ConnectedSpace Y := hConnY
  letI : IsManifold 𝓘(ℂ) ω Y := hY
  let src (v : V) : X := (v.1 : F)
  let G : V → Y := PunctureFilling.incl φ ∘ (Subtype.val : V → F)
  let cap := PunctureFilling.disc φ
  have hSrc : IsOpenEmbedding src :=
    F.isOpen.isOpenEmbedding_subtypeVal.comp V.isOpen.isOpenEmbedding_subtypeVal
  have hSrcHol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) src :=
    ((contMDiff_subtype_val (n := 1) (U := F)).mdifferentiable one_ne_zero).comp
      ((contMDiff_subtype_val (n := 1) (U := V)).mdifferentiable one_ne_zero)
  have hGM : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := hGhol.mdifferentiable (by simp)
  obtain ⟨v₀, hv₀⟩ := hClosure x (subset_closure hxB)
  let : Nonempty V := ⟨v₀⟩
  obtain ⟨inv, hInv, hInvHol⟩ := exists_holomorphic_open_embedding_inverse hGM hGemb
  obtain ⟨pre, hPre, hPreHol⟩ := exists_holomorphic_open_embedding_inverse hSrcHol hSrc
  have hPreRight {z : X} (hz : z ∈ range src) : src (pre z) = z := by
    obtain ⟨v, rfl⟩ := hz
    rw [hPre v]
  obtain ⟨p, E, hp, hpM, hE, hDeg⟩ := exists_capped_reference_quadratic (X := Y)
  have hChart (j : J) :
      ∃ E : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ Y ω,
        E.source = ball 0 1 ∧ ∀ z (hz : z ∈ ball (0 : ℂ) 1), E z = cap j ⟨z, hz⟩ :=
    exists_cap_round_coordinate (hCaps j).2 (hCaps j).1
  choose e heS heVal using hChart
  have hShift (j : J) := exists_shifted_quadratic_collar (P j.1) a hq D hD (u j.1) (hu j.1)
    (L j).low_pos (by rw [← (hMatch j).1]; exact (L j).low_lt_mid)
    (fun z hz => hShell j ⟨hz.1, hz.2.trans (by rw [← (hMatch j).1]; exact (L j).mid_lt_high.le)⟩)
    (e j).toPartialEquiv.injOn E
  choose r hr₀ hr₁ hStrip hNoRef u' hu' huVal using hShift
  have hr₁' (j : J) : r j < (L j).mid := (hMatch j).1.symm ▸ hr₁ j
  have hr (j : J) : 0 < r j := (L j).low_pos.trans (hr₀ j)
  let b (j : J) := (L j).low / r j
  have hb (j : J) : 0 < b j := div_pos (L j).low_pos (hr j)
  have hb' (j : J) : b j < 1 := (div_lt_one (hr j)).2 (hr₀ j)
  have hCapSource (j : J) : closedBall 0 (b j) ⊆ (e j).source := by
    rw [heS j]
    exact closedBall_subset_ball (hb' j)
  have hDiscSep : Pairwise fun i j => Disjoint (e i '' closedBall 0 (b i)) (e j '' closedBall 0 (b j)) := by
    intro i j hij
    apply (hCapSep hij).mono
    · rw [image_cap_round_coordinate (heVal i) (closedBall_subset_ball (hb' i))]
      exact image_subset_range _ _
    · rw [image_cap_round_coordinate (heVal j) (closedBall_subset_ball (hb' j))]
      exact image_subset_range _ _
  let R := (⋃ j : J, e j '' ball 0 (b j))ᶜ
  have hR : R = (⋃ j : J, cap j '' {w | ‖(w : ℂ)‖ < (L j).low / r j})ᶜ := by
    dsimp [R]
    congr 1
    apply iUnion_congr
    intro j
    exact image_cap_round_coordinate_ball (heVal j) (hb' j).le
  obtain ⟨hRng₀, hRB₀, hLost₀⟩ := old_region_after_round_cap_cut L hr₀ hr₁' hc src G cap
    hSrc.injective hOld hYcover hGlue hOverlap hc'
  have hRng : R ⊆ range G := hR.symm ▸ hRng₀
  have hRB : ∀ v, G v ∈ R → src v ∈ B := hR.symm ▸ hRB₀
  have hLost : ∀ v, src v ∈ B → G v ∉ R →
      ∃ j z, z ∈ annulus (r j) (L j).mid ∧ (L j).chart z = src v :=
    hR.symm ▸ hLost₀
  let qA := extendPuncturedQD a q
  let qV := pullbackMeromorphicQD qA src
  let pV := pullbackMeromorphicQD p G
  let DV := D.comapDomain src hSrc.injective.injOn
  let EV := E.comapDomain G hGemb.injective.injOn
  have hqA : IsDiffFamily 2 0 qA := extendPuncturedQD_isDiffFamily a q
  have hqV (v : V) := pullbackMeromorphicQD_meromorphicAt_and_order hqA isOpen_univ
    (fun v _ => hSrcHol v) hSrc.injective.injOn (mem_univ v) (hMer (src v))
  have hpV (v : V) := pullbackMeromorphicQD_meromorphicAt_and_order hp isOpen_univ
    (fun v _ => hGM v) hGemb.injective.injOn (mem_univ v) (hpM (G v))
  obtain ⟨Q, hQVal, hQOrder⟩ := exists_meromorphicFunction_quadratic_quotient
    (isDiffFamily_pullbackMeromorphicQD qA hSrcHol) (isDiffFamily_pullbackMeromorphicQD p hGM)
    (fun v => (hqV v).1) (fun v => (hpV v).1) DV EV
    (fun v => (hqV v).2.trans (hD (src v)).symm) (fun v => (hpV v).2.trans (hE (G v)).symm)
  let U (j : J) := annulus (L j).low (c j)
  let f (j : J) (z : ℂ) := pre ((L j).chart z)
  have hChartCore (j : J) (z : ℂ) (hz : z ∈ U j) : src (f j z) = (L j).chart z := by
    obtain ⟨v, w, hv, hw, he⟩ := hGlue j z hz
    exact hPreRight ⟨v, hv⟩
  have hChartHol (j : J) (z : ℂ) (hz : z ∈ U j) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f j) z := by
    exact (hPreHol _ ⟨_, hChartCore j z hz⟩).comp z
      (hHol j z (annulus_subset_annulus le_rfl (hc' j).le hz))
  have hChartInj (j : J) : InjOn (f j) (U j) := by
    intro z hz w hw he
    exact (L j).injOn ⟨hz.1.le, hz.2.le.trans (hc' j).le⟩
      ⟨hw.1.le, hw.2.le.trans (hc' j).le⟩
      ((hChartCore j z hz).symm.trans ((congrArg src he).trans (hChartCore j w hw)))
  have hRec (j : J) (z : ℂ) (hz : z ∈ U j) :
      (((L j).low : ℂ) / z) ∈ (e j).source ∧
        e j (((L j).low : ℂ) / z) = G (f j z) := by
    obtain ⟨v, w, hv, hw, he⟩ := hGlue j z hz
    have hv' : v = f j z := hSrc.injective (hv.trans (hChartCore j z hz).symm)
    have hW : (((L j).low : ℂ) / z) ∈ ball (0 : ℂ) 1 := hw ▸ w.2
    exact ⟨(heS j).symm ▸ hW, (heVal j _ hW).trans
      ((congrArg (cap j) (Subtype.ext hw.symm)).trans (he.symm.trans (congrArg G hv')))⟩
  have hNo (j : J) (z : ℂ) (hz : z ∈ sphere 0 (b j)) :
      DV (inv (e j z)) = 0 ∧ EV (inv (e j z)) = 0 := by
    let w := ((L j).low : ℂ) / z
    have hZ := mem_sphere_zero_iff_norm.1 hz
    have hz₀ : z ≠ 0 := norm_pos_iff.1 (hZ.symm ▸ hb j)
    have hW : ‖w‖ = r j := by
      dsimp [w]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (L j).low_pos, hZ]
      change (L j).low / ((L j).low / r j) = r j
      field_simp [(L j).low_pos.ne', (hr j).ne']
    have hw : w ∈ U j := ⟨hW.symm ▸ hr₀ j, hW.symm ▸ (hr₁' j).trans (hc j)⟩
    have hRec' := hRec j w hw
    have he : ((L j).low : ℂ) / w = z := by
      dsimp [w]
      field_simp [hz₀, Complex.ofReal_ne_zero.2 (L j).low_pos.ne']
    rw [he] at hRec'
    have hVal : inv (e j z) = f j w := by rw [hRec'.2, hInv]
    constructor
    · dsimp [DV]
      rw [hVal, hChartCore j w hw, (hMatch j).2]
      exact hStrip j w (hW.symm ▸ le_rfl) (hW.symm ▸ (hr₁ j).le)
    · dsimp [EV]
      rw [hVal, ← hRec'.2]
      exact hNoRef j z hRec'.1 hZ
  obtain ⟨qLoop, hQWind, hQEval⟩ := exists_quotient_windings_of_cap_excision
    hInv hGemb hInvHol Q DV EV hQOrder e b hb hCapSource hDiscSep R rfl hRng hNo
  let Ecap (j : J) :=
    ∑ y ∈ E.support.filter (fun y => y ∈ e j '' ball 0 (b j)), E y
  let Ep := ∑ y ∈ E.support.filter (fun y => y ∈ R), E y
  let Dp := ∑ y ∈ D.support.filter (fun y => y ∈ B), D y
  have hRefCoords (j : J) :
      ∃ U : Set ℂ, IsOpen U ∧ closedBall 0 (b j) ⊆ U ∧ U ⊆ (e j).source ∧
        ∃ v w : C(Circle, {z : ℂ // z ≠ 0}),
          nonzeroLoopDegree w = 2 + Ecap j ∧
          (∀ t : Circle, (v t : ℂ) =
            toMeromorphicNFOn (fun z => pbQD p (e j) z z) U ((b j : ℂ) * (t : ℂ))) ∧
          ∀ t : Circle, (w t : ℂ) = (v t : ℂ) * (Complex.I * ((b j : ℂ) * (t : ℂ))) ^ 2 := by
    let hHol (z : ℂ) (hz : z ∈ (e j).source) :=
      ((e j).contMDiffOn_toFun.contMDiffAt ((e j).open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    have h (z : ℂ) (hz : z ∈ (e j).source) := pbQD_diagonal_meromorphicAt_and_order hp (e j).open_source
      hHol (e j).toPartialEquiv.injOn hz (hpM (e j z))
    obtain ⟨W, hW, hW', hWU, v, w, -, hDeg, hV, hV'⟩ := exists_round_windings_of_coordinate_divisor
      (e j).open_source (e j).contMDiffOn_toFun.continuousOn (e j).toPartialEquiv.injOn
      (fun z hz => (h z hz).1) E (fun z hz => (h z hz).2.trans (hE (e j z)).symm)
      (hb j) (hCapSource j) (fun z hz => hNoRef j z (hCapSource j (sphere_subset_closedBall hz))
        (mem_sphere_zero_iff_norm.1 hz))
    exact ⟨W, hW, hW', hWU, v, w, hDeg, hV, hV'⟩
  choose W hW hWBall hWSource v refLoop hRefWind hvEval hRefEval using hRefCoords
  have hOldSum : (∑ v ∈ DV.support.filter (fun v => G v ∈ R), DV v) = Dp := by
    have hTransport :
        (∑ v ∈ DV.support.filter (fun v => G v ∈ R), DV v) =
          ∑ y ∈ D.support.filter (fun y => y ∈ src '' (G ⁻¹' R)), D y := by
      simpa only [DV, mem_preimage] using
        sum_finsupp_comapDomain_on_region D src hSrc.injective (G ⁻¹' R)
    have hSubsets :
        D.support.filter (fun y => y ∈ src '' (G ⁻¹' R)) ⊆ D.support.filter (fun y => y ∈ B) := by
      intro y hy
      obtain ⟨hDy, v, hv, rfl⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨hDy, hRB v hv⟩
    refine hTransport.trans (Finset.sum_subset hSubsets ?_)
    intro y hy hNot
    obtain ⟨hD, hyB⟩ := Finset.mem_filter.1 hy
    obtain ⟨v, hv⟩ := hClosure y (subset_closure hyB)
    change src v = y at hv
    have hvB : src v ∈ B := by rwa [hv]
    have hLost' : G v ∉ R := fun h => hNot (Finset.mem_filter.2 ⟨hD, v, h, hv⟩)
    obtain ⟨j, z, hz, hV⟩ := hLost v hvB hLost'
    calc
      D y = D (src v) := congrArg (fun y : X => D y) hv.symm
      _ = D ((L j).chart z) := congrArg (fun y : X => D y) hV.symm
      _ = 0 := by
        rw [(hMatch j).2]
        exact hStrip j z hz.1.le (hz.2.trans_eq (hMatch j).1).le
  have hRefSum : (∑ v ∈ EV.support.filter (fun v => G v ∈ R), EV v) = Ep := by
    have hEq : G '' (G ⁻¹' R) = R := image_preimage_eq_of_subset hRng
    simpa only [EV, Ep, mem_preimage, hEq] using
      sum_finsupp_comapDomain_on_region E G hGemb.injective (G ⁻¹' R)
  have hTotal : Ep + ∑ j, Ecap j = 4 * (genus Y : ℤ) - 4 := by
    rw [← hDeg]
    exact (sum_finite_compl_and_disjoint_parts E.support E (fun j => e j '' ball 0 (b j))
      (fun i j hij => (hDiscSep hij).mono (image_mono ball_subset_closedBall)
        (image_mono ball_subset_closedBall))).symm
  let rev : C(Circle, Circle) := ⟨Inv.inv, continuous_inv⟩
  let rLoop (j : J) := (refLoop j).comp rev
  let gLoop (j : J) := (qLoop j).comp rev
  have hRevRef (j : J) : nonzeroLoopDegree (rLoop j) = -(2 + Ecap j) := by
    rw [← hRefWind j]
    exact nonzeroLoopDegree_eq_neg_of_comp_inv (fun _ => rfl)
  have hRevQuotient : (∑ j, nonzeroLoopDegree (gLoop j)) = Dp - Ep := by
    have hE (j : J) : nonzeroLoopDegree (gLoop j) = -nonzeroLoopDegree (qLoop j) :=
      nonzeroLoopDegree_eq_neg_of_comp_inv (fun _ => rfl)
    calc
      _ = ∑ j, -nonzeroLoopDegree (qLoop j) := Finset.sum_congr rfl fun j _ => hE j
      _ = -(∑ j, nonzeroLoopDegree (qLoop j)) := by simp only [Finset.sum_neg_distrib]
      _ = _ := by
        rw [hQWind, neg_neg]
        apply congrArg₂ (fun m n : ℤ => m - n)
        · refine Eq.trans ?_ hOldSum
          apply Finset.sum_congr
          · apply Finset.ext
            intro v
            simp only [Finset.mem_filter]
          · intro v hv
            rfl
        · refine Eq.trans ?_ hRefSum
          apply Finset.sum_congr
          · apply Finset.ext
            intro v
            simp only [Finset.mem_filter]
          · intro v hv
            rfl
  have hCoe (j : J) (t : Circle) : (u' j t : ℂ) = (rLoop j t : ℂ) * (gLoop j t : ℂ) := by
    let z := (r j : ℂ) * (t : ℂ)
    let w := (b j : ℂ) * ((t⁻¹ : Circle) : ℂ)
    have hZ : ‖z‖ = r j := norm_circle_mul_real (hr j) t
    have hZ' : z ∈ U j := ⟨hZ.symm ▸ hr₀ j, hZ.symm ▸ (hr₁' j).trans (hc j)⟩
    have hW' : w ∈ sphere 0 (b j) := mem_sphere_zero_iff_norm.2 (norm_circle_mul_real (hb j) t⁻¹)
    have hW'W : w ∈ W j := hWBall j (sphere_subset_closedBall hW')
    have hZW : ((L j).low : ℂ) / z = w := reciprocal_circle_point (hr j) t
    have hCore : G (f j z) = e j w := by rw [← hZW]; exact (hRec j z hZ').2.symm
    have hInv' : inv (e j w) = f j z := by rw [← hCore, hInv]
    have hQz : Q.orderW (f j z) = 0 := by
      have h := hNo j w hW'
      rw [hInv'] at h
      simp [hQOrder, h.1, h.2]
    have hRefOrd : meromorphicOrderAt (fun z => pbQD p (e j) z z) w = 0 := by
      have hHol (w : ℂ) (hw : w ∈ (e j).source) := ((e j).contMDiffOn_toFun.contMDiffAt
        ((e j).open_source.mem_nhds hw)).mdifferentiableAt (by simp)
      rw [(pbQD_diagonal_meromorphicAt_and_order hp (e j).open_source hHol
        (e j).toPartialEquiv.injOn (hWSource j hW'W) (hpM (e j w))).2, ← hE,
        hNoRef j w (hWSource j hW'W) (mem_sphere_zero_iff_norm.1 hW'), WithTop.coe_zero]
    have hRefM : MeromorphicOn (fun z => pbQD p (e j) z z) (W j) := by
      intro v hv
      have hHol (w : ℂ) (hw : w ∈ (e j).source) := ((e j).contMDiffOn_toFun.contMDiffAt
        ((e j).open_source.mem_nhds hw)).mdifferentiableAt (by simp)
      exact (pbQD_diagonal_meromorphicAt_and_order hp (e j).open_source hHol
        (e j).toPartialEquiv.injOn (hWSource j hv) (hpM (e j v))).1
    have hSrcEq (y : ℂ) (hy : y ∈ U j) : src (f j y) = ((P j.1).chart y : X) := by
      rw [hChartCore j y hy, (hMatch j).2]
    have hIn (y : ℂ) (hy : y ∈ U j) : y ∈ (P j.1).dom :=
      hShell j ⟨hy.1.le, hy.2.le.trans (hc' j).le⟩
    have hVq (y : ℂ) (hy : y ∈ U j) : pbQD q (P j.1).chart y y = pbQD qV (f j) y y := by
      rw [pbQD_diagonal_pullbackMeromorphicQD qA (hSrcHol _) (hChartHol j y hy)]
      have hEq : src ∘ f j =ᶠ[𝓝 y] fun w => ((P j.1).chart w : X) :=
        by
          filter_upwards [(isOpen_annulus _ _).mem_nhds hy] with w hw
          exact hSrcEq w hw
      rw [pbQD_diagonal_congr_of_eventuallyEq hEq,
        pbQD_diagonal_extendPuncturedQD a hq ((P j.1).holomorphic _ (hIn y hy))]
    have hVp (y : ℂ) (hy : y ∈ U j) :
        pbQD pV (f j) y y =
          pbQD p (e j) (((L j).low : ℂ) / y) (((L j).low : ℂ) / y) *
            deriv (fun v : ℂ => ((L j).low : ℂ) / v) y ^ 2 := by
      rw [pbQD_diagonal_pullbackMeromorphicQD p (hGM _) (hChartHol j y hy)]
      have he : G ∘ f j =ᶠ[𝓝 y] e j ∘ (fun v : ℂ => ((L j).low : ℂ) / v) := by
        filter_upwards [(isOpen_annulus _ _).mem_nhds hy] with v hv
        exact (hRec j v hv).2.symm
      rw [pbQD_diagonal_congr_of_eventuallyEq he,
        pbQD_diagonal_comp_complex_meromorphic p
          (((e j).contMDiffOn_toFun.contMDiffAt
            ((e j).open_source.mem_nhds (hRec j y hy).1)).mdifferentiableAt (by simp))
          (((hasDerivAt_const y ((L j).low : ℂ)).div (hasDerivAt_id y)
            (norm_pos_iff.1 ((L j).low_pos.trans hy.1))).differentiableAt)]
    have hf : ContinuousAt (fun z => pbQD q (P j.1).chart z z) z :=
      ((differentiableOn_pbQD_diagonal hq (P j.1).open_dom (P j.1).holomorphic).analyticAt
        ((P j.1).open_dom.mem_nhds (hIn z hZ'))).continuousAt
    have he := shifted_collar_tangent_eq_reference_mul_quotient hQVal (isOpen_annulus _ _)
      (hChartHol j) (hChartInj j) (L j).low_pos (hr j) t (hW j) hRefM hZ' hW'W hQz hRefOrd hf hVq hVp
    rw [huVal j t, show (rLoop j t : ℂ) = (refLoop j t⁻¹ : ℂ) from rfl,
      show (gLoop j t : ℂ) = (qLoop j t⁻¹ : ℂ) from rfl,
      hQEval, hRefEval, hvEval, hInv']
    simpa only [mul_comm, z, w, b] using he
  obtain ⟨-, hFormula⟩ := sum_boundary_windings_eq_of_capped_reference (genus Y) u' rLoop gLoop
    Dp Ep Ecap hCoe hRevQuotient hRevRef hTotal
  refine ⟨genus Y, (Finset.sum_congr rfl fun j _ => (hu' j).symm).trans hFormula, ?_⟩
  intro j hAll d hd hdInj hdB hdFront
  have hImage (i : J) :
      (L i).chart '' sphere 0 (L i).mid = range (fun t => (C.boundary i.1 t : X)) := by
    rw [(hMatch i).1, (hMatch i).2, ← range_complex_mul_circle (P i.1).radius_pos]
    ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, congrArg Subtype.val ((P i.1).boundary t)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, mem_range_self t, (congrArg Subtype.val ((P i.1).boundary t)).symm⟩
  have hLC (i : J) (z : ℂ) (hz : ‖z‖ = (L i).mid) : (L i).chart z ∈ frontier B :=
    i.2 (hImage i ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz))
  obtain ⟨hCut, hCutFront⟩ := old_closure_after_original_round_cap_cut L hc hc' src G cap
    hSrc.injective hOld hYcover hGlue hOverlap hLC
  let ρ := (L j).low / (L j).mid
  have hρ : 0 < ρ := div_pos (L j).low_pos ((L j).low_pos.trans (L j).low_lt_mid)
  have hρ' : ρ < 1 := (div_lt_one ((L j).low_pos.trans (L j).low_lt_mid)).2 (L j).low_lt_mid
  have hCover' : (⋃ i : J, cap i '' {w | ‖(w : ℂ)‖ < (L i).low / (L i).mid}) =
      cap j '' {w | ‖(w : ℂ)‖ < ρ} := by
    ext p
    constructor
    · rintro hp
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain rfl := hAll i
      exact hi
    · exact fun h => mem_iUnion.2 ⟨j, h⟩
  have hCut' : G '' (src ⁻¹' closure B) = (e j '' ball 0 ρ)ᶜ := by
    exact hCut.trans (congrArg (fun U : Set Y => Uᶜ)
      (hCover'.trans (image_cap_round_coordinate_ball (heVal j) hρ'.le).symm))
  have hFront' : e j '' sphere 0 ρ = G '' (src ⁻¹' (d '' sphere 0 1)) := by
    rw [image_cap_round_coordinate_sphere (heVal j) hρ', hCutFront j, hImage j, hdFront]
  exact analytic_genus_zero_of_original_disc_cap hGemb hPre hClosure
    (fun x hx => (hPreHol x (hClosure x hx)).continuousAt) hρ
    (by rw [heS j]; exact closedBall_subset_ball hρ') d hd hdInj hdB hCut' hFront'

/-- Argument principle with tangent turning on the complementary components
of an analytically collared core in a compact complex surface. -/
theorem hasBorderedQuadraticIndex_of_compactSurface
    {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] : HasBorderedQuadraticIndex X := by
  classical
  intro I _ A K C P a q hq D hD hMer u hu
  refine ⟨?_, ?_⟩
  · intro i
    have hiK : range (fun t => (C.boundary i t : X)) ⊆ K := by
      calc
        _ ⊆ ⋃ j, range (fun t => (C.boundary j t : X)) := subset_iUnion _ i
        _ = frontier K := C.frontier_eq.symm
        _ ⊆ K := frontier_subset_closure.trans C.closed.closure_eq.subset
    obtain ⟨x, hx, hFront, -⟩ := (P i).exists_complementary_component hiK
    let B := connectedComponentIn Kᶜ x
    let J := ComplementaryBoundaryIndex C x
    let S := Finset.univ.filter (fun j => range (fun t => (C.boundary j t : X)) ⊆ frontier B)
    letI : Nonempty J := ⟨⟨i, hFront⟩⟩
    obtain ⟨g, hFormula, -⟩ :=
      complementary_component_winding_of_analytic_capping C P a hq D hD hMer u hu x hx
    let χ : ℤ := 2 - 2 * (g : ℤ) - (Fintype.card J : ℤ)
    have hχ : χ ≤ 1 := by
      have hc : (0 : ℤ) < (Fintype.card J : ℤ) := by exact_mod_cast Fintype.card_pos
      dsimp [χ]
      omega
    let e : J ≃ ↥S := Equiv.subtypeEquivRight fun j =>
      ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
    have hs : (∑ j : J, nonzeroLoopDegree (u j.1)) = ∑ j ∈ S, nonzeroLoopDegree (u j) := calc
      _ = ∑ j : ↥S, nonzeroLoopDegree (u j.1) := Fintype.sum_equiv e _ _ fun _ => rfl
      _ = _ := Finset.sum_coe_sort S (fun j => nonzeroLoopDegree (u j))
    refine ⟨B, S, χ, ⟨x, hx, rfl⟩, rfl, Finset.mem_filter.2 ⟨Finset.mem_univ i, hFront⟩, hχ, ?_⟩
    exact hs.symm.trans hFormula
  · intro i d hd hdi hdO hdK hdS
    obtain ⟨hB, hi⟩ := C.disc_eq_connectedComponentIn i d hd hdi hdO hdK hdS
    have hx : d 0 ∈ Kᶜ := fun h =>
      Set.disjoint_left.1 hdK (mem_image_of_mem _ (mem_ball_self one_pos)) h
    let J := ComplementaryBoundaryIndex C (d 0)
    let j₀ : J := ⟨i, (hi i).2 rfl⟩
    let uniqueJ : Unique J := { default := j₀, uniq := fun j => Subtype.ext ((hi j.1).1 j.2) }
    letI := uniqueJ
    obtain ⟨g, hW, hGenus⟩ :=
      complementary_component_winding_of_analytic_capping C P a hq D hD hMer u hu (d 0) hx
    have hC := (closure_frontier_embedded_disc_of_continuousOn hd hdi hdO).1
    have hG : g = 0 := hGenus j₀ (fun j => uniqueJ.uniq j) d hd hdi
      (hC.symm.trans (congrArg closure hB)) hdS
    rw [hG, Fintype.card_unique] at hW
    conv at hW =>
      rhs
      rw [← hB]
    have hSum : (∑ j : J, nonzeroLoopDegree (u j.1)) = nonzeroLoopDegree (u i) := by
      change _ = nonzeroLoopDegree (u j₀.1)
      apply Fintype.sum_eq_single j₀
      exact fun j hj => (hj (uniqueJ.uniq j)).elim
    change (∑ j : J, nonzeroLoopDegree (u j.1)) = _ at hW
    rw [hSum] at hW
    simpa using hW

end Thurston
