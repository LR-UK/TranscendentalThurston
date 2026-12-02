module

public import Thurston.Levy.StableConformalPlacements
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

@[expose] public section

/-! # Moving normalized coordinates cover smaller reference discs -/

open Set Filter Function Metric Topology
noncomputable section
namespace Thurston

/-- A continuous map uniformly close to the identity on a closed
disc covers the smaller concentric disc. -/
theorem closedBall_subset_image_of_uniform_near_identity
    {a : ℂ} {r R : ℝ} (hR : 0 ≤ R)
    {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall a R))
    (hclose : ∀ z ∈ closedBall a R, dist z (f z) ≤ R - r) :
    closedBall a r ⊆ f '' closedBall a R := by
  intro x hx
  let g (z : ℂ) := x + (z - f z)
  have hg : ContinuousOn g (closedBall a R) := continuousOn_const.add (continuousOn_id.sub hf)
  have hMap : MapsTo g (closedBall a R) (closedBall a R) := by
    intro z hz
    have hx' := mem_closedBall.1 hx
    have hh := hclose z hz
    rw [dist_eq_norm] at hx' hh
    apply mem_closedBall.2
    rw [dist_eq_norm]
    calc ‖g z - a‖ = ‖(x - a) + (z - f z)‖ := congrArg norm (by dsimp [g]; ring)
      _ ≤ ‖x - a‖ + ‖z - f z‖ := norm_add_le _ _
      _ ≤ R := by linarith
  let G : C(closedBall a R, closedBall a R) :=
    ⟨fun z => ⟨g z, hMap z.2⟩, (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩
  obtain ⟨z, hFix⟩ := TauCeti.brouwerFixedPoint_closedBall a hR G
  have hVal : g z = (z : ℂ) := congrArg Subtype.val hFix
  refine ⟨z, z.2, ?_⟩
  change x + ((z : ℂ) - f z) = (z : ℂ) at hVal
  linear_combination -hVal

/-- The moving chart covers the common marking placement of every
smaller compact reference disc. -/
theorem StableConformalPlacements.eventually_chart_covers_reference_disc
    {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    {b : B} (E : StableConformalPlacements (X := X) b) (a : B)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < E.radius a) :
    ∀ᶠ n in atTop,
      ∃ h : MapsTo (chartAt ℂ a).symm (closedBall (chartAt ℂ a a) r) (E.core n),
        ∀ z (hz : z ∈ closedBall (chartAt ℂ a a) r),
          E.place n ⟨(chartAt ℂ a).symm z, h hz⟩ ∈ E.chart n a '' closedBall (chartAt ℂ a a) R := by
  classical
  let e := chartAt ℂ a
  let K := closedBall (e a) R
  let L := closedBall (e a) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKE : K ⊆ ball (e a) (E.radius a) := closedBall_subset_ball hR
  have hLt : L ⊆ e.target :=
    (closedBall_subset_closedBall (hrR.trans hR).le).trans (E.radius_chart a)
  have hUnif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (E.coordinate_limit a) K hKE hK
  filter_upwards [E.coordinate_mem a K hK hKE, E.coordinate_eq a K hK hKE,
    E.coordinate_continuous a K hK hKE,
    Metric.tendstoUniformlyOn_iff.1 hUnif (R - r) (sub_pos.2 hrR)]
    with n hm he hc hu
  obtain ⟨hCoord, hEq⟩ := he
  let f (z : ℂ) := e (E.coordinate n a z)
  have hf : ContinuousOn f K :=
    e.continuousOn.comp hc (fun z hz => (hm z hz).2)
  have hClose (z : ℂ) (hz : z ∈ K) : dist z (f z) ≤ R - r := (hu z hz).le
  have hCover := closedBall_subset_image_of_uniform_near_identity (hr.trans hrR.le) hf hClose
  have hLift (z : ℂ) (hz : z ∈ L) : ∃ w ∈ K, E.coordinate n a w = e.symm z := by
    obtain ⟨w, hw, he⟩ := hCover hz
    have h := e.left_inv (hm w hw).2
    change e (E.coordinate n a w) = z at he
    rw [he] at h
    exact ⟨w, hw, h.symm⟩
  have h : MapsTo e.symm L (E.core n) := by
    intro z hz
    obtain ⟨w, hw, hw'⟩ := hLift z hz
    exact hw' ▸ hCoord hw
  refine ⟨h, fun z hz => ?_⟩
  obtain ⟨w, hw, hEqW⟩ := hLift z hz
  exact ⟨w, hw, (hEq w hw).symm.trans (congrArg (E.place n) (Subtype.ext hEqW))⟩

end Thurston
