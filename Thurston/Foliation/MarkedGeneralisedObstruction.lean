module

public import Thurston.Foliation.MarkedRayAssembly
public import Thurston.Foliation.ClassCountabilityByCover

@[expose] public section

/-! # Generalised obstructions on the concrete marked rays -/

open Set Filter Function Topology Metric LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace Thurston.TeichM

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}
  (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)

open LZBridge

local notation "D" => admissibleQDInterior (baseStructure S A hg)
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ D))
local notation "Q" => {v : V // v ∈ sphere (0 : V) 1}
local notation "T" => TeichM S A hg hex

/-- An unbounded orbit of a nonexpanding map gives a generalised
obstruction represented by an actual marked Teichmüller ray and an
initial differential of unit area. -/
theorem exists_marked_generalised_obstruction_of_unbounded_orbit
    (hthree : ¬ (g = 0 ∧ A.card = 3))
    (P : ∀ (e : D ≃ₗ[ℝ] V) (o : T), MeasuredFoliationGeometry hg hex e o → Prop)
    (hMF : ∀ (e : D ≃ₗ[ℝ] V) (o : T), toLZTeich hg o = finiteTypeBaseClass hg A →
      ∃ M : MeasuredFoliationGeometry hg hex e o, P e o M)
    {σ : T → T} (hσ : LipschitzWith 1 σ) {x : T}
    (horb : ¬ Bornology.IsBounded (range fun n => σ^[n] x)) :
    ∃ (e : D ≃ₗ[ℝ] V) (o : T) (F : FoliationData T (FiniteMF o) Q o)
      (v : V) (q : Q) (B : ℝ) (M : MeasuredFoliationGeometry hg hex e o),
      P e o M ∧ F.vert q = M.vertical v ∧
      quadDiffNorm (e.symm v).1 = 1 ∧ 0 ≤ B ∧ F.IsObstruction σ q B ∧
      toLZTeich hg (F.ray q 0) = finiteTypeBaseClass hg A ∧
      (∀ x L, F.N x L = foliationNorm hg hex x L) ∧
      ∀ t, 0 < t →
        ∃ (M : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0)
          (f : puncturedOpens A ≃ₜ M.X.carrier) (r : M.X.carrier → ℂ → ℂ),
          Quot.mk _ M = toLZTeich hg (F.ray q t) ∧
          (M.marking : C(puncturedOpens A, M.X.carrier)).Homotopic f ∧
          IsTeichmullerMap f (e.symm v).1 r (teichRayParameter t) := by
  obtain ⟨e, o, F, init, M, hP, hVert, -, hUnit, hBase, hN, hRep⟩ := exists_markedFoliationData_with_unitArea_rays hg hex hthree P hMF
  let _ : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let _ : FirstCountableTopology (FiniteMF o) := firstCountableTopology_finiteMF_of_nonexceptional hg hex
  have hOrbO : ¬ Bornology.IsBounded (range fun n => σ^[n] o) := by
    intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall o
    apply horb
    refine (Metric.isBounded_iff_subset_closedBall o).2 ⟨dist x o + R, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply mem_closedBall.2
    have hi : dist (σ^[n] x) (σ^[n] o) ≤ dist x o := by
      simpa using (hσ.iterate n).dist_le_mul x o
    exact (dist_triangle _ (σ^[n] o) _).trans (add_le_add hi (mem_closedBall.1 (hR (mem_range_self n))))
  obtain ⟨q, B, hB, hOb⟩ := F.exists_obstruction
    (fun u v => by simpa using hσ.dist_le_mul u v) hOrbO
  exact ⟨e, o, F, init q, q, B, M, hP, hVert q, hUnit q, hB, hOb,
    (congrArg (toLZTeich hg) (F.ray_zero q)).trans hBase, hN, hRep q⟩

end Thurston.TeichM
