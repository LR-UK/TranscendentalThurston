module

public import Thurston.Obstruction.ConnectedThurstonCriterion
public import Thurston.Teichmuller.StrictIterateDichotomy

@[expose] public section

/-! # The finite-degree criterion with the strict iterate and ray extractions -/

open Set Filter Topology Function Metric SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.TeichM

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- In the finite-degree setting, strict contraction of an iterate
is sufficient for the marked realisation criterion from the same two
geometric extraction results and the weighted converse. -/
theorem nonempty_holomorphicRealisation_iff_no_thurstonObstruction_of_strict_iterate
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f) {m : ℕ}
    (hstrict : StrictlyDecreasesDist ((pullbackM hg hex h)^[m]))
    {M Q : Type*} [TopologicalSpace M] [FirstCountableTopology M]
    [TopologicalSpace Q] [CompactSpace Q] [FirstCountableTopology Q] {o : TeichM S A hg hex}
    (F : FoliationData (TeichM S A hg hex) M Q o)
    (HasCylinder : Q → Prop)
    (hCylinder : ∀ q B, 0 ≤ B → F.IsObstruction (pullbackM hg hex h) q B →
      HasCylinder q → HasThurstonObstruction h.forward)
    (hNoCylinder : ∀ q B, 0 ≤ B → F.IsObstruction (pullbackM hg hex h) q B →
      ¬ HasCylinder q → HasThurstonObstruction h.forward)
    (hConverse : HasThurstonObstruction h.forward →
      ∃ q B, 0 ≤ B ∧ F.IsObstruction (pullbackM hg hex h) q B) :
    Nonempty (HolomorphicRealisation f (A : Set S)) ↔ ¬ HasThurstonObstruction h.forward := by
  have hle (x y : TeichM S A hg hex) :
      dist (pullbackM hg hex h x) (pullbackM hg hex h y) ≤ dist x y := by
    change Teich.dist (A : Set S) (Teich.pullback h x) (Teich.pullback h y) ≤
      Teich.dist (A : Set S) x y
    exact Teich.dist_pullback_le h x y
  have hLip : LipschitzWith 1 (pullbackM hg hex h) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa using hle x y
  rcases fixedPoint_or_forall_unbounded_of_strict_iterate hLip hstrict with ⟨p, hp, -, hc⟩ | hb
  · have hR := (Teich.exists_fixed_iff h).1 ⟨p, hp⟩
    refine ⟨fun _ ho => ?_, fun _ => hR⟩
    obtain ⟨q, B, -, hq⟩ := hConverse ho
    exact F.not_fixed_and_obstruction hc hq
  · obtain ⟨q, B, hB, hq⟩ := F.exists_obstruction hle (hb o)
    have hO : HasThurstonObstruction h.forward := by
      by_cases hC : HasCylinder q
      · exact hCylinder q B hB hq hC
      · exact hNoCylinder q B hB hq hC
    refine ⟨fun hR => ?_, fun hno => (hno hO).elim⟩
    obtain ⟨p, hp⟩ := (Teich.exists_fixed_iff h).2 hR
    let p' : TeichM S A hg hex := p
    have hp' : pullbackM hg hex h p' = p' := hp
    have hfix (n : ℕ) : (pullbackM hg hex h)^[n] p' = p' := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hp']
    exfalso
    apply hb p'
    exact Metric.isBounded_range_of_tendsto _ (by
      simpa only [hfix] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => p') atTop (𝓝 p')))

end Thurston.TeichM
