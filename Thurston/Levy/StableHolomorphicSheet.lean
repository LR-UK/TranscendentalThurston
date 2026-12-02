module

public import Thurston.Levy.StableConformalPlacements
public import Thurston.Topology.HolomorphicCoverLift
public import Thurston.Cylinder.CompMapU

@[expose] public section

/-! # Placing a stabilized local covering section in moving conformal coordinates -/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- A topologically placed section becomes an actual holomorphic sheet
when it is parametrised by the moving conformal coordinates. Its
sheet label is the same throughout the smaller coordinate disc. -/
theorem StableConformalPlacements.eventually_holomorphic_sheet_of_placed_section
    {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
    {X Y : ℕ → Type*}
    [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    {b : B} (E : StableConformalPlacements (X := X) b)
    (p : (n : ℕ) → Y n → X n) (hp : ∀ n, IsCoveringMap (p n))
    (hpd : ∀ n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p n) y)
    (a : B) {r : ℝ} (hr : 0 < r) (hrE : r < E.radius a)
    {U : Set B} (hU : IsOpen U)
    (hKU : (chartAt ℂ a).symm '' closedBall (chartAt ℂ a a) r ⊆ U)
    (s : (n : ℕ) → C(U, Y n))
    (hs : ∀ᶠ n in atTop, ∃ h : U ⊆ E.core n,
      ∀ z : U, p n (s n z) = E.place n ⟨z, h z.2⟩) :
    ∀ᶠ n in atTop,
      ∃ (h : MapsTo (E.coordinate n a) (ball (chartAt ℂ a a) r) U) (F : ℂ → Y n),
        (∀ z (hz : z ∈ ball (chartAt ℂ a a) r), F z = s n ⟨E.coordinate n a z, h hz⟩) ∧
        (∀ z ∈ ball (chartAt ℂ a a) r, p n (F z) = E.chart n a z) ∧
        (∀ z ∈ ball (chartAt ℂ a a) r, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z) ∧
        InjOn F (ball (chartAt ℂ a a) r) := by
  classical
  let c := chartAt ℂ a a
  let K := closedBall c r
  let D := ball c r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKr : K ⊆ ball c (E.radius a) := closedBall_subset_ball hrE
  have hDK : D ⊆ K := ball_subset_closedBall
  have hDr : D ⊆ ball c (E.radius a) := hDK.trans hKr
  have hcD : c ∈ D := mem_ball_self hr
  filter_upwards [E.eventually_coordinate_mem_open a hK hKr hU hKU,
    E.coordinate_eq a K hK hKr, E.coordinate_continuous a K hK hKr,
    E.holomorphic a, E.chart_injective a, hs] with n hn hEq hcont hh hi hs'
  obtain ⟨hKcore, hEq⟩ := hEq
  obtain ⟨hcore, hproj⟩ := hs'
  have h : MapsTo (E.coordinate n a) D U := fun _ hz => (hn (hDK hz)).1
  let u₀ : U := ⟨E.coordinate n a c, h hcD⟩
  let f (z : ℂ) : U := if hz : z ∈ D then ⟨E.coordinate n a z, h hz⟩ else u₀
  let F := s n ∘ f
  have hF (z : ℂ) (hz : z ∈ D) : F z = s n ⟨E.coordinate n a z, h hz⟩ := by
    simp [F, f, hz]
  have hπ (z : ℂ) (hz : z ∈ D) : p n (F z) = E.chart n a z := by
    rw [hF z hz, hproj]
    exact hEq z (hDK hz)
  refine ⟨h, F, hF, hπ, ?_, ?_⟩
  · intro z hz
    refine mdifferentiableAt_of_covering_lift (hp n) (hpd n) ?_ (hh z (hDr hz)) ?_
    · apply (s n).continuous.continuousAt.comp
      apply Topology.IsEmbedding.subtypeVal.continuousAt_iff.2
      have he : (fun w => (f w : B)) =ᶠ[𝓝 z] E.coordinate n a := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        simp [f, show w ∈ D from hw]
      exact ((hcont.mono hDK).continuousAt (isOpen_ball.mem_nhds hz)).congr he.symm
    · filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hπ w hw
  · intro z hz w hw he
    exact hi (hDr hz) (hDr hw) ((hπ z hz).symm.trans ((congrArg (p n) he).trans (hπ w hw)))

end Thurston
