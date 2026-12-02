module

public import Thurston.Challenge.ClassicalInputs
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : SurfacePredicates.{u}} {X : ℕ → MarkedSurface P S} {A : Set S}

/-- Conformal identifications with a fixed compact surface supply all the
moving charts and transition maps on a stable component. The core omits
the ends and the moving marks, whose only accumulation points are ends. -/
def StableComponent.ofConformalPlacements
    (Y : ConformalSurface.{u}) [CompactSpace Y.carrier] [T2Space Y.carrier]
    [ConnectedSpace Y.carrier] (ends : Finset Y.carrier)
    (e : ∀ n, Y.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (X n).surface.carrier)
    (hAvoid : ∀ K ⊆ (ends : Set Y.carrier)ᶜ, IsCompact K →
      ∀ᶠ n in atTop, MapsTo (e n) K ((X n).marking '' A)ᶜ)
    (endChart : ends → OpenPartialHomeomorph ℂ Y.carrier)
    (endChart_source : ∀ a, ball (0 : ℂ) 1 ⊆ (endChart a).source)
    (endChart_center : ∀ a, endChart a 0 = a)
    (endChart_holo : ∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (endChart a) (ball (0 : ℂ) 1))
    (endChart_disj : Pairwise fun a b => Disjoint (endChart a '' ball (0 : ℂ) 1)
      (endChart b '' ball (0 : ℂ) 1))
    (endChart_punctured : ∀ a, MapsTo (endChart a) (ball (0 : ℂ) 1 \ {0})
      (ends : Set Y.carrier)ᶜ) :
    StableComponent P A X := by
  classical
  let core (n : ℕ) := (ends : Set Y.carrier)ᶜ ∩ (e n) ⁻¹' ((X n).marking '' A)ᶜ
  have hCore (K : Set Y.carrier) (hK : K ⊆ (ends : Set Y.carrier)ᶜ) (hc : IsCompact K) :
      ∀ᶠ n in atTop, K ⊆ core n := by
    filter_upwards [hAvoid K hK hc] with n hn z hz
    exact ⟨hK hz, hn hz⟩
  have hRadius (a : Y.carrier) :
      ∃ r : ℝ, a ∉ ends → 0 < r ∧
        closedBall (chartAt ℂ a a) r ⊆
          (chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' (ends : Set Y.carrier)ᶜ := by
    by_cases ha : a ∈ ends
    · exact ⟨0, fun h => (h ha).elim⟩
    let c := chartAt ℂ a
    have hOpen : IsOpen (c.target ∩ c.symm ⁻¹' (ends : Set Y.carrier)ᶜ) :=
      c.symm.isOpen_inter_preimage (Finset.finite_toSet _).isClosed.isOpen_compl
    have hca : c a ∈ c.target := c.map_source (mem_chart_source ℂ a)
    have hmem : c a ∈ c.target ∩ c.symm ⁻¹' (ends : Set Y.carrier)ᶜ :=
      ⟨hca, by simpa only [mem_preimage, c.left_inv (mem_chart_source ℂ a), mem_compl_iff, Finset.mem_coe] using ha⟩
    obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hOpen _ hmem
    exact ⟨r / 2, fun _ => ⟨half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hB⟩⟩
  choose r hr using hRadius
  let W (a : Y.carrier) := ball (chartAt ℂ a a) (r a)
  have hW {a : Y.carrier} (ha : a ∉ ends) : W a ⊆
      (chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' (ends : Set Y.carrier)ᶜ :=
    ball_subset_closedBall.trans (hr a ha).2
  have hHolo (n : ℕ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e n) :=
    (e n).contMDiff.mdifferentiable (by simp)
  have hSymm (a : Y.carrier) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ a).symm
      (chartAt ℂ a).target :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := a)).mdifferentiableOn (by simp)
  refine
    { limit := Y, compact := inferInstance, hausdorff := inferInstance, connected := inferInstance
      ends := ends, core := core, core_avoids_ends := fun _ => inter_subset_left
      exhausts := hCore
      place := fun n => ⟨e n ∘ Subtype.val, (e n).continuous.comp continuous_subtype_val⟩
      injective := Filter.Eventually.of_forall fun n => (e n).injective.comp Subtype.val_injective
      place_avoids_marks := fun n z => z.2.2
      endChart := endChart, endChart_source := endChart_source, endChart_center := endChart_center
      endChart_holomorphic := endChart_holo, endChart_disjoint := endChart_disj
      movingEndCharts := ?_
      radius := r, radius_pos := fun a ha => (hr a ha).1
      radius_chart := fun a ha => (hr a ha).2.trans inter_subset_left
      movingChart := fun n a => e n ∘ (chartAt ℂ a).symm
      movingChart_holomorphic := ?_
      coordinate := fun _ a => (chartAt ℂ a).symm
      coordinate_agreement := ?_
      coordinate_center := ?_
      coordinate_limit := ?_
      transition_limit := ?_ }
  · intro a K hK hV
    have hTar : K ⊆ (endChart a).source := fun _ hz => endChart_source a (hV hz).1
    filter_upwards [hCore (endChart a '' K) (image_subset_iff.mpr (fun _ hz => endChart_punctured a (hV hz)))
      (hK.image_of_continuousOn ((endChart a).continuousOn.mono hTar))] with n hn
    refine ⟨e n ∘ endChart a, fun _ hz => hn (mem_image_of_mem _ hz), ?_, fun _ _ => rfl⟩
    exact ((hHolo n).mdifferentiableOn (s := univ)).comp
      ((endChart_holo a).mono ((interior_subset.trans hV).trans sdiff_subset)) (fun _ _ => mem_univ _)
  · intro a ha
    exact Filter.Eventually.of_forall fun n =>
      ⟨(((hHolo n).mdifferentiableOn (s := univ)).comp (hSymm a) (fun _ _ => mem_univ _)).mono ((hW ha).trans inter_subset_left),
        fun z hz w hw hzw => (chartAt ℂ a).symm.injOn ((hW ha) hz).1 ((hW ha) hw).1
          ((e n).injective hzw)⟩
  · intro a ha K hK hK'
    have hTar : K ⊆ (chartAt ℂ a).target := (hK'.trans (hW ha)).trans inter_subset_left
    filter_upwards [hCore ((chartAt ℂ a).symm '' K)
      (image_subset_iff.mpr (hK'.trans ((hW ha).trans inter_subset_right)))
      (hK.image_of_continuousOn ((chartAt ℂ a).continuousOn_symm.mono hTar))] with n hn
    exact ⟨fun _ hz => hn (mem_image_of_mem _ hz),
      (chartAt ℂ a).continuousOn_symm.mono hTar, fun _ hz => (chartAt ℂ a).map_target (hTar hz),
      fun _ _ => rfl⟩
  · intro a _
    exact Filter.Eventually.of_forall fun _ => (chartAt ℂ a).left_inv (mem_chart_source ℂ a)
  · intro a ha
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    intro U hU
    exact Filter.Eventually.of_forall fun n z hz => by
      have h := (chartAt ℂ a).right_inv ((hW ha) hz).1
      change (z, chartAt ℂ a ((chartAt ℂ a).symm z)) ∈ U
      rw [h]
      exact refl_mem_uniformity hU
  · intro a b x ha hb hxa hxb hza hzb
    let v := chartAt ℂ a ∘ (chartAt ℂ b).symm
    let U := W b ∩ (chartAt ℂ b).symm ⁻¹' ((chartAt ℂ a).source ∩ (chartAt ℂ a) ⁻¹' W a)
    have hbTar : W b ⊆ (chartAt ℂ b).target := (hW hb).trans inter_subset_left
    have hOpen : IsOpen U := by
      have hO := (chartAt ℂ b).symm.isOpen_inter_preimage
        ((chartAt ℂ a).isOpen_inter_preimage (show IsOpen (W a) from isOpen_ball))
      have he : U = W b ∩ ((chartAt ℂ b).target ∩
          (chartAt ℂ b).symm ⁻¹' ((chartAt ℂ a).source ∩ (chartAt ℂ a) ⁻¹' W a)) := by
        ext z
        exact ⟨fun hz => ⟨hz.1, hbTar hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
      rw [he]
      exact isOpen_ball.inter hO
    have hMapB : MapsTo (chartAt ℂ b).symm U (chartAt ℂ a).source := fun _ hz => hz.2.1
    have hMapV : MapsTo v U (W a) := fun _ hz => hz.2.2
    have hx : chartAt ℂ b x ∈ U := by
      refine ⟨hzb, ?_⟩
      change (chartAt ℂ b).symm (chartAt ℂ b x) ∈
        (chartAt ℂ a).source ∩ (chartAt ℂ a) ⁻¹' W a
      rw [(chartAt ℂ b).left_inv hxb]
      exact ⟨hxa, hza⟩
    refine ⟨U, fun _ => v, hOpen, hx, inter_subset_left, ?_, ?_⟩
    · apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
      intro W' hW'
      exact Filter.Eventually.of_forall fun n z hz => refl_mem_uniformity hW'
    · have hd : DifferentiableOn ℂ v U := by
        apply (mdifferentiableOn_iff_differentiableOn).1
        exact ((contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := a)).mdifferentiableOn (by simp)).comp
          ((hSymm b).mono (inter_subset_left.trans hbTar)) hMapB
      refine Filter.Eventually.of_forall fun n => ⟨hd, hMapV, fun z hz => ?_⟩
      change e n ((chartAt ℂ b).symm z) =
        e n ((chartAt ℂ a).symm (chartAt ℂ a ((chartAt ℂ b).symm z)))
      rw [(chartAt ℂ a).left_inv (hMapB hz)]

end TranscendentalThurston
