module

public import Thurston.Levy.StableBaseCapCuts
public import Thurston.Levy.AlignedCapTowerCuts

@[expose] public section

/-! # The common cut surfaces for the finite aligned covering tower -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC TauCeti
open scoped ContDiff Manifold ENNReal Classical
noncomputable section
namespace Thurston

universe u

/-- The closed part of a punctured component left after deleting the
open inner portions of its end charts. -/
def puncturedEndCut {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (D : PuncturedEndAtlas X) (r : D.Index → ℝ) : Set X :=
  (⋃ i, D.cap i '' {z | ‖(z : ℂ)‖ < r i})ᶜ

/-- End atlases, orders and two synchronized cuts for the aligned
finite covers of a stable component. -/
structure StableCoverCapSystem
    {N : ℕ} {B : Type u} {X : Fin (N + 1) → Type u}
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [∀ j, TopologicalSpace (X j)] [∀ j, ChartedSpace ℂ (X j)]
    [∀ j, IsManifold 𝓘(ℂ) ω (X j)]
    (b : B) (D : PuncturedEndAtlas B) (G : ∀ j, X j → B)
    (p : ∀ j : Fin N, X j.succ → X j.castSucc)
    (q : ∀ j, X j → ℂ → ℂ) where
  atlas : ∀ j, PuncturedEndAtlas (X j)
  parent : ∀ j : Fin N, (atlas j.succ).Index → (atlas j.castSucc).Index
  degree : ∀ j : Fin N, (atlas j.succ).Index → ℕ
  degree_pos : ∀ j i, 0 < degree j i
  power : ∀ (j : Fin N) i z, p j ((atlas j.succ).cap i z) =
    (atlas j.castSucc).cap (parent j i) (puncturedDiscPow (degree_pos j i).ne' z)
  root : ∀ j, (atlas j).Index → D.Index
  totalDegree : ∀ j, (atlas j).Index → ℕ
  totalDegree_pos : ∀ j i, 0 < totalDegree j i
  totalPower : ∀ j i z, G j ((atlas j).cap i z) =
    D.cap (root j i) (puncturedDiscPow (totalDegree_pos j i).ne' z)
  baseRadius : ℝ
  baseRadius_pos : 0 < baseRadius
  baseRadius_lt : baseRadius < 1
  radius : ∀ j, (atlas j).Index → ℝ
  buffer : ∀ j, (atlas j).Index → ℝ
  radii : ∀ j i, 0 < buffer j i ∧ buffer j i < radius j i ∧ radius j i < 1
  radius_power : ∀ (j : Fin N) i,
    radius j.succ i ^ degree j i = radius j.castSucc (parent j i)
  radius_totalPower : ∀ j i, radius j i ^ totalDegree j i = baseRadius
  order : ∀ j, (atlas j).Index → ℤ
  order_ge : ∀ j i, -1 ≤ order j i
  order_power : ∀ (j : Fin N) i,
    order j.succ i + 2 = (degree j i : ℤ) * (order j.castSucc (parent j i) + 2)
  four_poles : ∀ j, HasGenus (PunctureFilling (atlas j).cap) 0 →
    letI : Finite (atlas j).Index := (atlas j).index_finite
    letI := Fintype.ofFinite (atlas j).Index
    4 ≤ (Finset.univ.filter fun i => order j i = -1).card
  turning : ∀ j, (atlas j).Index → C(Circle, {z : ℂ // z ≠ 0})
  turning_order : ∀ j i, nonzeroLoopDegree (turning j i) = order j i + 2
  turning_coeff : ∀ j i (z : Circle), (turning j i z : ℂ) =
    pbQD (q j) (puncturedEndChart (atlas j).cap (atlas j).embedding i).symm
      ((radius j i : ℂ) * (z : ℂ)) ((radius j i : ℂ) * (z : ℂ)) *
      (Complex.I * ((radius j i : ℂ) * (z : ℂ))) ^ 2
  base_compact : IsCompact (puncturedEndCut D (fun _ => baseRadius / 2))
  base_mem : b ∈ interior (puncturedEndCut D (fun _ => baseRadius))
  base_buffer_mem : b ∈ interior (puncturedEndCut D (fun _ => baseRadius / 2))
  buffer_pathConnected : ∀ j, IsPathConnected (puncturedEndCut (atlas j) (buffer j))
  base_preimage_radius : ∀ j, G j ⁻¹' puncturedEndCut D (fun _ => baseRadius) =
    puncturedEndCut (atlas j) (radius j)
  base_preimage_buffer : ∀ j, G j ⁻¹' puncturedEndCut D (fun _ => baseRadius / 2) =
    puncturedEndCut (atlas j) (buffer j)
  step_preimage_radius : ∀ j : Fin N,
    (p j) ⁻¹' interior (puncturedEndCut (atlas j.castSucc) (radius j.castSucc)) =
      interior (puncturedEndCut (atlas j.succ) (radius j.succ))

/-- Construct a single family of synchronized cuts from the finite
aligned covers and their nonzero finite-area limit differentials. -/
theorem exists_stableCoverCapSystem
    {N : ℕ} {B : Type u} {X : Fin (N + 1) → Type u}
    [TopologicalSpace B] [PathConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [∀ j, TopologicalSpace (X j)] [∀ j, T2Space (X j)] [∀ j, PathConnectedSpace (X j)]
    [∀ j, SecondCountableTopology (X j)] [∀ j, ChartedSpace ℂ (X j)]
    [∀ j, IsManifold 𝓘(ℂ) ω (X j)] [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    (b : B) (D : PuncturedEndAtlas B)
    (G : ∀ j, X j → B) (hG : ∀ j, IsCoveringMap (G j))
    (hGhol : ∀ j x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G j) x)
    (hFin : ∀ j x, (G j ⁻¹' {x}).Finite) (hRaw : Injective (G 0))
    (p : ∀ j : Fin N, X j.succ → X j.castSucc) (hp : ∀ j, IsCoveringMap (p j))
    (hHol : ∀ j x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p j) x)
    (hGP : ∀ j : Fin N, G j.castSucc ∘ p j = G j.succ)
    (x : ∀ j, X j) {Q : B → ℂ → ℂ} (hQ : IsHolQuadDiff Q)
    (q : ∀ j, X j → ℂ → ℂ) (hq : ∀ j, IsHolQuadDiff (q j))
    (hQfin : ∀ j, quadDiffNorm (q j) ≠ ⊤) (hQne : ∀ j, q j ≠ 0)
    (c : Fin (N + 1) → ℝ) (hc : ∀ j, 0 < c j)
    (hAlign : ∀ j y, ∀ z ∈ pbDom (G j) univ y, q j y z = (c j : ℂ) * pbQD Q (G j) y z) :
    Nonempty (StableCoverCapSystem b D G p q) := by
  let : Finite D.Index := D.index_finite
  let : T2Space (PunctureFilling D.cap) := D.hausdorff_filling
  let : CompactSpace (PunctureFilling D.cap) := D.compact_filling
  obtain ⟨ε, hε, hε₁, hb⟩ := eventually_mem_interior_of_common_cap_cut D.cap D.embedding D.disjoint b
  obtain ⟨A, κ, d, hd, ι, e, he, hPow, hComplete, hE₀, hE, hP, hC⟩ :=
    exists_compatible_end_atlases_over_stable_base D G hG hGhol hFin hRaw p hp hHol hGP
  let (j : Fin (N + 1)) : ConnectedSpace (X j) := inferInstance
  obtain ⟨ε₀, m, hε₀, hε₀ε, -, hOrder, hFour, hRec, r, hr, ρ, t, α, hBase, hRadii, hStep, hTurn, hEval⟩ :=
    exists_cap_cuts_of_aligned_end_tower A x p κ d hd hPow hComplete G hGhol hGP hQ q hq hQfin hQne c hc hAlign hε hε₁
  have hr₁ : r < 1 := hr.2.trans_le (hε₀ε.trans hε₁)
  have htpos j i := (hRadii j i).1
  have htlt j i := (hRadii j i).2.1
  have hρpos j i := (htpos j i).trans (htlt j i)
  have hρlt j i := (hRadii j i).2.2
  have hρtot := pow_of_compatible_tower_radii κ d e hE₀ (fun j i => (hE j i).2)
    ρ (fun i => (hBase i).1) (fun j i => (hStep j i).1)
  have httot := pow_of_compatible_tower_radii κ d e hE₀ (fun j i => (hE j i).2)
    t (fun i => (hBase i).2) (fun j i => (hStep j i).2)
  have hsmall : r ∈ Ioo 0 ε := ⟨hr.1, hr.2.trans_le hε₀ε⟩
  have hhalf : r / 2 ∈ Ioo 0 ε := ⟨half_pos hr.1, (half_lt_self hr.1).trans hsmall.2⟩
  have hK := isCompact_isPathConnected_core_of_punctured_caps D.cap D.embedding D.disjoint
    (fun _ => r / 2) (fun _ => half_pos hr.1) (fun _ => (half_lt_self hr.1).trans hr₁)
    (half_pos hr.1) (fun _ => le_rfl)
  have hT := punctured_cap_tower_core_geometry A p hp κ d hd hPow hComplete t htpos
    (fun j i => (htlt j i).trans (hρlt j i)) (fun j i => (hStep j i).2)
  have hR := punctured_cap_tower_core_geometry A p hp κ d hd hPow hComplete ρ hρpos hρlt
    (fun j i => (hStep j i).1)
  exact ⟨{
    atlas := A
    parent := κ
    degree := d
    degree_pos := hd
    power := hPow
    root := ι
    totalDegree := e
    totalDegree_pos := he
    totalPower := hP
    baseRadius := r
    baseRadius_pos := hr.1
    baseRadius_lt := hr₁
    radius := ρ
    buffer := t
    radii := hRadii
    radius_power := fun j i => (hStep j i).1
    radius_totalPower := hρtot
    order := m
    order_ge := fun j i => (hOrder j i).2.2
    order_power := hRec
    four_poles := hFour
    turning := α
    turning_order := hTurn
    turning_coeff := hEval
    base_compact := hK.1
    base_mem := hb r hsmall
    base_buffer_mem := hb (r / 2) hhalf
    buffer_pathConnected := fun j => (hT.1 j).2
    base_preimage_radius := stable_base_preimage_eq_tower_cut D A G ι e he hP hC ρ (fun j i => (hρpos j i).le) hρtot
    base_preimage_buffer := stable_base_preimage_eq_tower_cut D A G ι e he hP hC t (fun j i => (htpos j i).le) httot
    step_preimage_radius := fun j => (hR.2 j).2 }⟩

end Thurston
