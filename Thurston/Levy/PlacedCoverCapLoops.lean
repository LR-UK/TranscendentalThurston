module

public import Thurston.Levy.PlacedCoverCapSystem
public import Thurston.Levy.StablePlacedCapModulus
public import Thurston.Levy.PlacedCapCrossingLength
public import Thurston.Levy.CompactRoundBand

@[expose] public section

/-! # The actual loops, lifts and crossing inequalities of a placed cap system -/

open Set Filter Function Metric Topology LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston.PlacedCoverCapSystem

universe u v

variable {N : ℕ} {B : Type u} [TopologicalSpace B] [LocallyPathConnectedSpace B]
  [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
  {X : ℕ → Type v} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
  [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
  {Y : Fin (N + 1) → ℕ → Type v} [∀ j n, TopologicalSpace (Y j n)]
  [∀ j n, ChartedSpace ℂ (Y j n)] [∀ j n, IsManifold 𝓘(ℂ) ω (Y j n)]
  {b : B} {P : StableConformalPlacements (X := X) b} {D : PuncturedEndAtlas B}
  {H : Fin (N + 1) → Subgroup (FundamentalGroup B b)}
  {p : ∀ j : Fin N, SubgroupQuotient b (H j.succ) → SubgroupQuotient b (H j.castSucc)}
  {Q : ∀ j, SubgroupQuotient b (H j) → ℂ → ℂ}
  {C : StableCoverCapSystem b D (fun j => subgroupQuotientProj b (H j)) p Q}
  {π : ∀ j n, Y j n → X n}
  {p' : ∀ n (j : Fin N), Y j.succ n → Y j.castSucc n}
  {q : ∀ j n, Y j n → ℂ → ℂ}
  (E : PlacedCoverCapSystem P D H p Q C π p' q)

/-- The placed cap circle in the actual level of the regular cover. -/
def loop (j : Fin (N + 1)) (i : (C.atlas j).Index) (n : ℕ) : C(Circle, Y j n) :=
  (E.placement j n).comp (placedEndCircle (C.atlas j) (C.buffer j) (C.radius j)
    (fun l => (C.radii j l).1) (fun l => (C.radii j l).2.1) (fun l => (C.radii j l).2.2) i)

theorem eventually_loop_simple : ∀ᶠ n in atTop, ∀ j i, Injective (E.loop j i n) :=
  E.placed_embedding.mono fun n hn j i => (hn j).injective.comp
    (placedEndCircle_injective (C.atlas j) (C.buffer j) (C.radius j)
      (fun l => (C.radii j l).1) (fun l => (C.radii j l).2.1) (fun l => (C.radii j l).2.2) i)

/-- The holomorphic boundary parametrization is exactly the cap loop
from the common closed-core placement. -/
theorem loop_eq (j : Fin (N + 1)) (i : (C.atlas j).Index) (n : ℕ) :
    (∀ z : Circle, (E.loop j i n) z = E.chart j i n ((C.radius j i : ℂ) * (z : ℂ))) ∧
      range (E.loop j i n) = E.chart j i n '' sphere (0 : ℂ) (C.radius j i) := by
  have h := placedEndCircle_chart_eq (C.atlas j) (C.buffer j) (C.radius j)
    (fun l => (C.radii j l).1) (fun l => (C.radii j l).2.1) (fun l => (C.radii j l).2.2) i
    (E.placement j n) (E.chart j i n) (E.U_sphere j i)
    ((E.inside j i).mono subset_rfl interior_subset) (E.chart_eq j i n)
  exact ⟨h.1, h.2.1⟩

/-- Every adjacent limiting power becomes the same power relation
between the actual cap loops. -/
theorem eventually_step_power :
    ∀ᶠ n in atTop, ∀ (j : Fin N) i (z : Circle),
      p' n j ((E.loop j.succ i n) z) =
        (E.loop j.castSucc (C.parent j i) n) (circlePower (C.degree j i : ℤ) z) := by
  filter_upwards [E.step_placement] with n hn j i z
  let L := puncturedEndCut (C.atlas j.succ) (C.buffer j.succ)
  let K := puncturedEndCut (C.atlas j.castSucc) (C.buffer j.castSucc)
  let P₀ (x : L) : K := ⟨p j x, (hn j x).choose⟩
  exact placedEndCircle_power (C.atlas j.castSucc) (C.atlas j.succ)
    (C.buffer j.castSucc) (C.radius j.castSucc) (fun l => (C.radii j.castSucc l).1)
    (fun l => (C.radii j.castSucc l).2.1) (fun l => (C.radii j.castSucc l).2.2)
    (C.buffer j.succ) (C.radius j.succ) (fun l => (C.radii j.succ l).1)
    (fun l => (C.radii j.succ l).2.1) (fun l => (C.radii j.succ l).2.2)
    (C.parent j i) i (p j) (C.degree_pos j i) (C.radius_power j i) (C.power j i)
    P₀ (fun _ => rfl) (E.placement j.castSucc n) (E.placement j.succ n) (p' n j)
    (fun x => (hn j x).choose_spec) z

/-- Each cap loop covers the base end circle with its cumulative
degree, using the same marked placement of that base circle. -/
theorem eventually_endpoint_power (j : Fin (N + 1)) (i : (C.atlas j).Index) :
    ∀ᶠ n in atTop,
      ∃ h : ∀ z, D.cap (C.root j i) (puncturedCapCircle C.baseRadius_pos C.baseRadius_lt z) ∈ P.core n,
        ∀ z, π j n (E.loop j i n z) = P.place n
          ⟨D.cap (C.root j i) (puncturedCapCircle C.baseRadius_pos C.baseRadius_lt
            (circlePower (C.totalDegree j i : ℤ) z)), h _⟩ := by
  filter_upwards [E.base_placement] with n ⟨h, hn⟩
  let K := puncturedEndCut D (fun _ => C.baseRadius / 2)
  let L := puncturedEndCut (C.atlas j) (C.buffer j)
  let R := placedEndCircle D (fun _ => C.baseRadius / 2) (fun _ => C.baseRadius)
    (fun _ => half_pos C.baseRadius_pos) (fun _ => half_lt_self C.baseRadius_pos) (fun _ => C.baseRadius_lt) (C.root j i)
  have hR (z : Circle) :
      D.cap (C.root j i) (puncturedCapCircle C.baseRadius_pos C.baseRadius_lt z) ∈ P.core n := h (R z).2
  let J (x : L) : K :=
    ⟨subgroupQuotientProj b (H j) x, by
      change (x : SubgroupQuotient b (H j)) ∈ subgroupQuotientProj b (H j) ⁻¹' K
      rw [C.base_preimage_buffer j]
      exact x.2⟩
  let F : C(K, X n) := (P.place n).comp ⟨inclusion h, continuous_inclusion h⟩
  refine ⟨hR, fun z => ?_⟩
  exact placedEndCircle_power D (C.atlas j)
    (fun _ => C.baseRadius / 2) (fun _ => C.baseRadius)
    (fun _ => half_pos C.baseRadius_pos) (fun _ => half_lt_self C.baseRadius_pos) (fun _ => C.baseRadius_lt)
    (C.buffer j) (C.radius j) (fun l => (C.radii j l).1) (fun l => (C.radii j l).2.1) (fun l => (C.radii j l).2.2)
    (C.root j i) i (subgroupQuotientProj b (H j)) (C.totalDegree_pos j i) (C.radius_totalPower j i) (C.totalPower j i)
    J (fun _ => rfl) F (E.placement j n) (π j n) (hn j) z

variable [∀ n, T2Space (X n)]

/-- The modulus of each placed cap diverges in its own marked
complex structure. -/
theorem loop_modulus_tendsto
    (Dends : StableComponentEnds P D) (hp : ∀ j n, IsCoveringMap (π j n))
    (hpHol : ∀ j n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (π j n) y)
    (j : Fin (N + 1)) (i : (C.atlas j).Index)
    {Z : ℕ → Type*} [∀ n, TopologicalSpace (Z n)] [∀ n, ChartedSpace ℂ (Z n)]
    (J : ∀ n, C(Y j n, Z n)) (hJ : ∀ n, Injective (J n))
    (hJHol : ∀ n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (J n) y) :
    Tendsto (fun n => curveMod ((J n).comp (E.loop j i n))) atTop (𝓝 ⊤) :=
  tendsto_curveMod_top_of_stable_end_power_cap Dends (C.root j i) C.baseRadius_pos C.baseRadius_lt
    (π j) (hp j) (hpHol j) J hJ hJHol (E.loop j i) (C.totalDegree_pos j i)
    ((E.eventually_loop_simple.mono fun _ hn => hn j i).and (E.eventually_endpoint_power j i))

variable [∀ j n, T2Space (Y j n)]

/-- On a compact annulus about a placed end, each crossing has a
uniformly positive flat length on the actual surfaces. -/
theorem eventually_loop_crossing_bound
    (j : Fin (N + 1)) (i : (C.atlas j).Index)
    (hq : ∀ n, IsHolQuadDiff (q j n)) (hQ : IsHolQuadDiff (Q j)) :
    ∃ a d : ℝ, ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop,
      ∃ e : OpenPartialHomeomorph (Y j n) ℂ,
        e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Y j n) ∧ closedBall (0 : ℂ) d \ ball 0 a ⊆ e.target ∧
        ∀ β : C(Circle, Y j n), IsRegularOnCapCollar e a d β → loopInt β (E.loop j i n) ≠ 0 →
          δ ≤ phiLengthPath (q j n) β.toBasedLoop := by
  obtain ⟨V, hV, hSphereV, hVU, hLim⟩ := E.coeff_limit j i
  let f := (puncturedEndChart (C.atlas j).cap (C.atlas j).embedding i).symm
  let φ (z : ℂ) := pbQD (Q j) f z z
  have hFS (z : ℂ) (hz : z ∈ E.U j i) : z ∈ f.source := by
    change z ∈ (puncturedEndChart (C.atlas j).cap (C.atlas j).embedding i).target
    rw [puncturedEndChart_target]
    exact E.U_disc j i hz
  have hFH (z : ℂ) (hz : z ∈ V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z :=
    mdifferentiableAt_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le (by simp) ((C.atlas j).holomorphic i)) (hFS z (hVU hz))
  have hφ : ContinuousOn φ V := (differentiableOn_pbQD_diagonal hQ hV hFH).continuousOn
  let W := V ∩ φ ⁻¹' ({0}ᶜ : Set ℂ)
  have hW : IsOpen W := hφ.isOpen_inter_preimage hV isOpen_compl_singleton
  have hr : 0 < C.radius j i := ((C.radii j i).1).trans (C.radii j i).2.1
  have hSphereW : sphere (0 : ℂ) (C.radius j i) ⊆ W := by
    rw [← range_complex_mul_circle hr]
    rintro _ ⟨z, rfl⟩
    have hS : (C.radius j i : ℂ) * (z : ℂ) ∈ sphere (0 : ℂ) (C.radius j i) := by
      rw [← range_complex_mul_circle hr]
      exact mem_range_self z
    refine ⟨hSphereV hS, ?_⟩
    intro hn
    have hw := C.turning_coeff j i z
    change _ = φ ((C.radius j i : ℂ) * (z : ℂ)) * _ at hw
    change φ ((C.radius j i : ℂ) * (z : ℂ)) = 0 at hn
    rw [hn, zero_mul] at hw
    exact (C.turning j i z).2 hw
  obtain ⟨a, d, ha, har, hrd, hK⟩ := exists_closed_annulus_inside_circle_neighbourhood hW hr hSphereW
  have hWV : W ⊆ V := inter_subset_left
  have hWU : W ⊆ E.U j i := hWV.trans hVU
  have hG : ∀ᶠ n in atTop, (∀ z ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (E.chart j i n) z) ∧
      InjOn (E.chart j i n) W := by
    filter_upwards [E.chart_hol, E.placed_embedding] with n hn he
    refine ⟨fun z hz => hn j i z (hWU hz), ?_⟩
    intro z hz w hw hzW
    rw [E.chart_eq j i n z (hWU hz), E.chart_eq j i n w (hWU hw)] at hzW
    have hEq := congrArg Subtype.val ((he j).injective hzW)
    exact f.injOn (hFS z (hWU hz)) (hFS w (hWU hw)) hEq
  obtain ⟨δ, hδ, H⟩ := eventually_crossing_length_bound_of_placed_cap hq (E.chart j i) (E.loop j i) hW
    ha.le har hrd hK hG (Eventually.of_forall fun n => (E.loop_eq j i n).2) (hφ.mono hWV)
    (fun z hz => (hK hz).2) (hLim.mono hWV)
  exact ⟨a, d, δ, hδ, H.mono fun _ ⟨e, heW, he, _, hB⟩ => ⟨e, he, heW.symm ▸ hK, hB⟩⟩

end Thurston.PlacedCoverCapSystem
