module

public import Thurston.Modulus.AnnulusHolomorphicCoordinate
public import Thurston.Teichmuller.LocalHolomorphicQC

@[expose] public section

/-! # Simultaneous quasiconformal stretching in disjoint annuli -/

open Set Function Filter Topology Metric LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

private theorem exists_disjoint_annulus_stretch_coordinates
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {ι : Type*} (D : ι → ConfAnnulus X) (hR : ∀ i, (D i).r₂ ≤ 1)
    (hDisj : Pairwise fun i j => Disjoint ((D i).e '' (D i).dom) ((D j).e '' (D j).dom))
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ G : X → ℂ,
      ContinuousOn G (⋃ i, (D i).e '' (D i).dom) ∧
      IsLocallyKQCOn K G (⋃ i, (D i).e '' (D i).dom) ∧
      ∀ i, EqOn (G ∘ (D i).e) (radialAnnulusStretch K) (D i).dom := by
  classical
  let U (i : ι) : Set X := (D i).e '' (D i).dom
  let V := ⋃ i, U i
  let G₀ (i : ι) := radialAnnulusStretch K ∘ invFunOn (D i).e (D i).dom
  let G (x : X) : ℂ := if hx : x ∈ V then G₀ (Classical.choose (mem_iUnion.1 hx)) x else 0
  have hEq (i : ι) : EqOn (G₀ i) G (U i) := by
    intro x hx
    have hxV : x ∈ V := mem_iUnion.2 ⟨i, hx⟩
    have hi : (Classical.choose (mem_iUnion.1 hxV)) = i := by
      by_contra h
      exact Set.disjoint_left.1 (hDisj h) (Classical.choose_spec (mem_iUnion.1 hxV)) hx
    simp only [G, dite_eq_left hxV, hi]
  have hQC (i : ι) : IsLocallyKQCOn K G (U i) :=
    ((D i).locallyKQC_radial_coordinate (hR i) hK).congrOn (hEq i)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
    have hξ := (D i).mdifferentiableAt_invFunOn hxi
    have hmem : invFunOn (D i).e (D i).dom x ∈ (D i).dom := invFunOn_mem hxi
    have hb : invFunOn (D i).e (D i).dom x ∈ unitDisc := by
      simpa only [unitDisc, Metric.mem_ball, dist_zero_right] using hmem.2.trans_le (hR i)
    have hRad := (radialAnnulusStretch_isKQC hK).2.2.1.1
    have hAt := (hRad.continuousAt (isOpen_ball.mem_nhds hb)).comp hξ.continuousAt
    have hN : ∀ᶠ y in 𝓝 x, y ∈ U i := (D i).isOpen_image_dom.mem_nhds hxi
    have hEqN : G₀ i =ᶠ[𝓝 x] G := hN.mono (fun _ h => hEq i h)
    exact (hAt.congr hEqN).continuousWithinAt
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
    obtain ⟨O, ho, hxo, hD, hU, h⟩ := hQC i x hxi
    exact ⟨O, ho, hxo, hD, hU.trans (subset_iUnion U i), h⟩
  · intro i z hz
    rw [comp_apply, ← hEq i (mem_image_of_mem _ hz)]
    exact congrArg (radialAnnulusStretch K) ((D i).inj.leftInvOn_invFunOn hz)

/-- A single Beltrami deformation simultaneously multiplies the moduli
of finitely or infinitely many disjoint conformal annuli by the same factor. -/
theorem exists_marked_stretch_disjoint_annuli
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {ι : Type*} (D : ι → ConfAnnulus X) (hR : ∀ i, (D i).r₂ ≤ 1)
    (hDisj : Pairwise fun i j => Disjoint ((D i).e '' (D i).dom) ((D j).e '' (D j).dom))
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ (m : MarkedStructure X) (E : ι → ConfAnnulus m.carrier),
      (∀ i, (E i).r₁ = (D i).r₁ ^ K ∧ (E i).r₂ = (D i).r₂ ^ K) ∧
      (∀ i, (E i).e '' (E i).dom = m.marking '' ((D i).e '' (D i).dom)) ∧
      ∀ i, EqOn ((E i).e ∘ radialAnnulusStretch K) (m.marking ∘ (D i).e) (D i).dom := by
  obtain ⟨G, hGc, hGqc, hG⟩ := exists_disjoint_annulus_stretch_coordinates D hR hDisj hK
  let U (i : ι) : Set X := (D i).e '' (D i).dom
  let V := ⋃ i, U i
  have hVo : IsOpen V := isOpen_iUnion fun i => (D i).isOpen_image_dom
  let data := pbData hK hVo hGc hGqc
  let m := data.toMarkedStructure
  let F := G ∘ m.marking.symm
  let P (i : ι) : ℂ → m.carrier := m.marking ∘ (D i).e ∘ radialAnnulusUnstretch K
  let W (i : ι) := annulus ((D i).r₁ ^ K) ((D i).r₂ ^ K)
  have hUn (i : ι) {w : ℂ} (hw : w ∈ W i) : radialAnnulusUnstretch K w ∈ (D i).dom :=
    radialAnnulusUnstretch_mem_annulus hK (D i).pos.le ((D i).pos.trans (D i).lt).le hw
  have hP (i : ι) : EqOn (F ∘ P i) id (W i) := by
    intro w hw
    change G (m.marking.symm (m.marking ((D i).e (radialAnnulusUnstretch K w)))) = w
    rw [m.marking.symm_apply_apply]
    exact (hG i (hUn i hw)).trans (radialAnnulusStretch_leftInverse hK w)
  have hPI (i : ι) : InjOn (P i) (W i) :=
    (show LeftInvOn F (P i) (W i) from hP i).injOn
  have hImg (i : ι) : P i '' W i = m.marking '' U i := by
    ext y
    constructor
    · rintro ⟨z, hz, hy⟩
      exact ⟨(D i).e (radialAnnulusUnstretch K z), mem_image_of_mem _ (hUn i hz), hy⟩
    · rintro ⟨x, ⟨z, hz, rfl⟩, hy⟩
      have hh : radialAnnulusStretch K z ∈ radialAnnulusStretch K ''
          annulus (D i).r₁ (D i).r₂ :=
        mem_image_of_mem (radialAnnulusStretch K) hz
      rw [radialAnnulusStretch_image hK (D i).pos.le ((D i).pos.trans (D i).lt).le] at hh
      refine ⟨radialAnnulusStretch K z, hh, ?_⟩
      change m.marking ((D i).e (radialAnnulusUnstretch K (radialAnnulusStretch K z))) = y
      rw [radialAnnulusStretch_rightInverse hK]
      exact hy
  have hFI (i : ι) : InjOn F (m.marking '' U i) := by
    rw [← hImg]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact congrArg (P i) ((hP i hz).symm.trans (h.trans (hP i hw)))
  have hFH (i : ι) (y : m.carrier) (hy : y ∈ m.marking '' U i) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y := by
    obtain ⟨x, hx, he⟩ := hy
    rw [← he]
    exact mdifferentiableAt_pbData hK hVo hGc hGqc (mem_iUnion.2 ⟨i, hx⟩)
  have hPH (i : ι) (w : ℂ) (hw : w ∈ W i) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (P i) w := by
    have hI : P i w ∈ m.marking '' U i := by rw [← hImg]; exact mem_image_of_mem _ hw
    have hO := m.marking.isOpenMap _ (D i).isOpen_image_dom
    have hN : ∀ᶠ y in 𝓝 (P i w), y ∈ m.marking '' U i := hO.mem_nhds hI
    obtain ⟨S, hS, hLeft, hRight⟩ := MS.exists_holomorphic_localInverse
      (g := F) (u := P i w)
      (hN.mono (fun y hy => hFH i y hy))
      ⟨_, hO.mem_nhds hI, hFI i⟩
    have hW : F (P i w) = w := hP i hw
    rw [hW] at hS hRight
    have hSI : S w ∈ m.marking '' U i := by
      have h := hLeft.self_of_nhds
      rw [hW] at h
      rw [h]
      exact hI
    have hSIn : ∀ᶠ z in 𝓝 w, S z ∈ m.marking '' U i :=
      hS.self_of_nhds.continuousAt.eventually (hO.mem_nhds hSI)
    refine hS.self_of_nhds.congr_of_eventuallyEq ?_
    filter_upwards [hSIn, hRight, (isOpen_annulus _ _).mem_nhds hw] with z hzS hzRight hz
    have hzP : P i z ∈ m.marking '' U i := by rw [← hImg]; exact mem_image_of_mem _ hz
    exact (hFI i hzS hzP (hzRight.trans (hP i hz).symm)).symm
  let E (i : ι) : ConfAnnulus m.carrier :=
    { r₁ := (D i).r₁ ^ K
      r₂ := (D i).r₂ ^ K
      pos := Real.rpow_pos_of_pos (D i).pos _
      lt := Real.rpow_lt_rpow (D i).pos.le (D i).lt (zero_lt_one.trans_le hK)
      e := P i
      inj := hPI i
      holo := hPH i }
  refine ⟨m, E, fun i => ⟨rfl, rfl⟩, hImg, ?_⟩
  intro i z _
  change m.marking ((D i).e (radialAnnulusUnstretch K (radialAnnulusStretch K z))) = m.marking ((D i).e z)
  rw [radialAnnulusStretch_rightInverse hK]

end Thurston

