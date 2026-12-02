module

public import Thurston.Levy.LimitingCoverChartProjection
public import Thurston.PartialMap.SurfaceIterateCovering

@[expose] public section

/-! # Coordinate discs and based sections on the limiting covering -/

open Set Filter Function Metric Topology TauCeti TauCeti.UniversalCover
noncomputable section
namespace Thurston

/-- A small preferred coordinate disc in the limiting cover projects
biholomorphically to the corresponding coordinate disc in the
base. The closure of a smaller disc is available for placements. -/
theorem exists_limitingCover_coordinate_discs
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B] {b : B}
    {H : Subgroup (FundamentalGroup B b)} (a : SubgroupQuotient b H)
    {R : ℝ} (hR : 0 < R) :
    let G := subgroupQuotientProj b H
    let e := chartAt ℂ a
    let d := chartAt ℂ (G a)
    ∃ r s : ℝ, 0 < r ∧ r < s ∧ s < R ∧
      closedBall (e a) s ⊆ e.target ∧ closedBall (d (G a)) s ⊆ d.target ∧
      let U := d.symm '' ball (d (G a)) s
      let W := e.symm '' ball (e a) r
      IsOpen U ∧ IsCompact (closure U) ∧ IsSimplyConnected U ∧
      G a ∈ U ∧ IsOpen W ∧ a ∈ W ∧ W ⊆ e.source ∧ e '' W = ball (e a) r ∧
      ∃ S : C(U, SubgroupQuotient b H),
        (∀ x : U, G (S x) = x) ∧
        (∀ x (hx : x ∈ W), ∃ h : G x ∈ U, S ⟨G x, h⟩ = x) := by
  intro G e d
  have hEq : e a = d (G a) := chartAt_limitingCover_apply a a
  have hT : IsOpen (e.target ∩ d.target) := e.open_target.inter d.open_target
  have ha : e a ∈ e.target := e.map_source (mem_chart_source ℂ a)
  have hd : d (G a) ∈ d.target := d.map_source (mem_chart_source ℂ (G a))
  obtain ⟨ρ, hρ, hρT⟩ := Metric.isOpen_iff.mp hT (e a) ⟨ha, hEq.symm ▸ hd⟩
  let s := min ρ R / 2
  let r := s / 2
  have hs : 0 < s := half_pos (lt_min hρ hR)
  have hr : 0 < r := half_pos hs
  have hrs : r < s := by dsimp [r]; linarith
  have hsρ : s < ρ := by dsimp [s]; linarith [min_le_left ρ R]
  have hsR : s < R := by dsimp [s]; linarith [min_le_right ρ R]
  have hsT : closedBall (e a) s ⊆ e.target ∩ d.target := (closedBall_subset_ball hsρ).trans hρT
  have hsE : closedBall (e a) s ⊆ e.target := hsT.trans inter_subset_left
  have hsD : closedBall (d (G a)) s ⊆ d.target := by rw [← hEq]; exact hsT.trans inter_subset_right
  let U := d.symm '' ball (d (G a)) s
  let W := e.symm '' ball (e a) r
  have hDe : ball (e a) s ⊆ e.target := ball_subset_closedBall.trans hsE
  have hDd : ball (d (G a)) s ⊆ d.target := ball_subset_closedBall.trans hsD
  have heW : ball (e a) r ⊆ e.target := (ball_subset_ball hrs.le).trans hDe
  have hUo : IsOpen U := d.isOpen_image_symm_of_subset_target isOpen_ball hDd
  have hUc : IsCompact (closure U) := by
    have h := (isCompact_closedBall (d (G a)) s).image_of_continuousOn (d.continuousOn_symm.mono hsD)
    exact h.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono ball_subset_closedBall) h.isClosed)
  have hUs : U ⊆ d.source := (image_mono hDd).trans d.symm_image_target_eq_source.subset
  have hU' : d '' U = ball (d (G a)) s := d.image_symm_image_of_subset_target hDd
  have hUh := d.homeomorphOfImageSubsetSource hUs hU'
  have hUsc : IsSimplyConnected U := by
    have : ContractibleSpace (ball (d (G a)) s) :=
      (convex_ball (d (G a)) s).contractibleSpace ⟨d (G a), mem_ball_self hs⟩
    exact hUh.toHomotopyEquiv.simplyConnectedSpace
  have hUa : G a ∈ U := ⟨d (G a), mem_ball_self hs, d.left_inv (mem_chart_source ℂ (G a))⟩
  have hWo : IsOpen W := e.isOpen_image_symm_of_subset_target isOpen_ball heW
  have hWa : a ∈ W := ⟨e a, mem_ball_self hr, e.left_inv (mem_chart_source ℂ a)⟩
  have hWs : W ⊆ e.source := (image_mono heW).trans e.symm_image_target_eq_source.subset
  have hWe : e '' W = ball (e a) r := e.image_symm_image_of_subset_target heW
  have hdz (x : U) : d x ∈ ball (d (G a)) s := by
    rw [← hU']
    exact mem_image_of_mem _ x.2
  have hdz' (x : U) : d x ∈ e.target := hDe (by rw [hEq]; exact hdz x)
  let S : C(U, SubgroupQuotient b H) := ⟨fun x => e.symm (d x), by
    apply e.continuousOn_symm.comp_continuous (d.continuousOn.comp_continuous continuous_subtype_val (fun x : U => hUs x.2))
    exact hdz'⟩
  have hS (x : U) : G (S x) = x := by
    change G (e.symm (d x)) = x
    have hproj : G (e.symm (d x)) = d.symm (d x) :=
      chartAt_limitingCover_symm_project a (hdz' x)
    exact hproj.trans (d.left_inv (hUs x.2))
  refine ⟨r, s, hr, hrs, hsR, hsE, hsD, hUo, hUc, hUsc, hUa, hWo, hWa, hWs, hWe, S, hS, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hG : G (e.symm z) = d.symm z := chartAt_limitingCover_symm_project a (heW hz)
  have hzD : z ∈ ball (d (G a)) s := by rw [← hEq]; exact ball_subset_ball hrs.le hz
  refine ⟨hG.symm ▸ mem_image_of_mem d.symm hzD, ?_⟩
  change e.symm (d (G (e.symm z))) = e.symm z
  rw [hG, d.right_inv (hDd hzD)]

end Thurston
