module

public import Thurston.Obstruction.MarkedLevyToOrdinary
public import Thurston.Obstruction.LevyCycle
public import Thurston.Analysis.CalibratedPullbackIterates
public import Thurston.Modulus.MarkedModulusPositivity

@[expose] public section

/-! # The ordinary obstruction from any marked Lévy cycle -/

open Set Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

/-- The marked pullback turns an actual Lévy cycle into an ordinary
Thurston obstruction, independently of the geometry producing it. -/
theorem hasThurstonObstruction_of_marked_levyCycle
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S} {g r : ℕ}
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f) (hPack : CurveClassPackingBound A r)
    (hLevy : HasLevyCycle h.forward) : HasThurstonObstruction h.forward := by
  let M (n : ℕ) : MarkedStructure S := h.pb^[n] (MarkedStructure.base S)
  have hM : IsPullbackChain f M 1 := isPullbackChain_iterate_pb h (MarkedStructure.base S) 1
  obtain ⟨π₀, hπ₀⟩ := exists_isHoloDiscCover_marked (M 0) hg hex
  obtain ⟨π₁, hπ₁⟩ := exists_isHoloDiscCover_marked (M 1) hg hex
  let p₀ : puncturedOpens ((M 0).markImage A) :=
    ⟨π₀ 0, (LZBridge.mem_puncturedOpens_iff _ _).2 (hπ₀.not_mem 0 (by simp))⟩
  have hPos (β : CurveRep A) : markedMod A (M 0) β.loop ≠ 0 :=
    (markedMod_mem_Ioo_of_curveRep hg hex (M 0) β).1.ne'
  obtain ⟨n, hn, c, -, hc⟩ := hLevy
  exact hasThurstonObstruction_of_levyFamily_of_markedChain h.continuous h.singularValues h.forward
    hM p₀ hπ₁ hPos hPack c cyclicPredecessor ⟨0, hn⟩ hc

end Thurston
