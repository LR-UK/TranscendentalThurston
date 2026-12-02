module

public import Thurston.Obstruction.CapChainToOrdinary
public import Thurston.Modulus.MarkedModulusPositivity

@[expose] public section

/-! # The finite marked cap data needed for the cylinder-free obstruction -/

open Set Filter SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff Topology

noncomputable section
namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Finset S}

/-- The cap geometry and pole-order bounds supplied by the cylinder-free
limiting cover argument. It suffices to supply the finite segment
bounded by the number of classes and the degree bound. -/
structure MeromorphicCapChain
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S)) where
  curve : ℕ → CurveRep A
  coefficient : ℕ → ℂ → ℂ
  degree : ℕ → ℕ
  order : ℕ → ℤ
  packingBound : ℕ
  degreeBound : ℕ
  packing : CurveClassPackingBound A packingBound
  baseDisjoint : ∀ j ≤ packingBound * (1 + Nat.log 2 degreeBound),
    loopInt (curve j).loop (curve 0).loop = 0
  lift : ∀ j < packingBound * (1 + Nat.log 2 degreeBound),
    ∃ L : GeometricLiftsInClass hA 1 (curve (j + 1)) (curve j), L.1.choose.degree = degree j
  degree_pos : ∀ j < packingBound * (1 + Nat.log 2 degreeBound), 0 < degree j
  meromorphic : ∀ j < packingBound * (1 + Nat.log 2 degreeBound), MeromorphicAt (coefficient j) 0
  order_eq : ∀ j ≤ packingBound * (1 + Nat.log 2 degreeBound),
    meromorphicOrderAt (coefficient j) 0 = (order j : WithTop ℤ)
  order_ge : ∀ j ≤ packingBound * (1 + Nat.log 2 degreeBound), -1 ≤ order j
  model : ∀ j < packingBound * (1 + Nat.log 2 degreeBound), ∃ c : ℂ, c ≠ 0 ∧
    coefficient (j + 1) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z => c * (coefficient j (z ^ degree j) * deriv (fun w : ℂ => w ^ degree j) z ^ 2)
  Boundary : Type u
  boundary : Finset Boundary
  turning : Boundary → ℤ
  eulerCharacteristic : ℤ
  divisorSum : ℤ
  euler_le : eulerCharacteristic ≤ 1
  divisor_le : divisorSum ≤ (degreeBound : ℤ) - 2
  turning_pos : ∀ j ∈ boundary, 1 ≤ turning j
  turning_sum : ∑ j ∈ boundary, turning j = 2 * eulerCharacteristic + divisorSum
  terminal : Boundary
  terminal_mem : terminal ∈ boundary
  terminal_turning : turning terminal = order (packingBound * (1 + Nat.log 2 degreeBound)) + 2

/-- A finite meromorphic cap chain gives a Lévy cycle. -/
theorem MeromorphicCapChain.hasLevyCycle
    {hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S)}
    (C : MeromorphicCapChain hA) (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S)) : HasLevyCycle hA :=
  hasLevyCycle_of_meromorphic_cap_chain hf hsing hA C.curve C.coefficient C.degree C.order
    C.packing C.baseDisjoint C.lift C.degree_pos C.meromorphic C.order_eq C.order_ge C.model
    C.boundary C.turning C.euler_le C.divisor_le C.turning_pos C.turning_sum C.terminal_mem
    C.terminal_turning

/-- The same cap chain gives an ordinary obstruction for the actual
marked pullback. Uniformisation and positive modulus supply the
geometric inputs for extending the Lévy cycle to a stable multicurve. -/
theorem MeromorphicCapChain.hasThurstonObstruction
    [SecondCountableTopology S] {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f) (C : MeromorphicCapChain h.forward) :
    HasThurstonObstruction h.forward := by
  let M (n : ℕ) : MarkedStructure S := h.pb^[n] (MarkedStructure.base S)
  have hc : IsPullbackChain f M 1 := by
    intro j hj
    change IsMarkedPullback f (M j) (M (j + 1))
    have e : M (j + 1) = h.pb (M j) := by simp [M, Function.iterate_succ_apply']
    rw [e]
    exact h.isMarkedPullback_pb _
  obtain ⟨π₀, hπ₀⟩ := exists_isHoloDiscCover_marked (M 0) hg hex
  obtain ⟨π₁, hπ₁⟩ := exists_isHoloDiscCover_marked (M 1) hg hex
  let p₀ : puncturedOpens ((M 0).markImage A) :=
    ⟨π₀ 0, (LZBridge.mem_puncturedOpens_iff _ _).2 (hπ₀.not_mem 0 (by simp))⟩
  have hpos (β : CurveRep A) : markedMod A (M 0) β.loop ≠ 0 :=
    (markedMod_mem_Ioo_of_curveRep hg hex (M 0) β).1.ne'
  exact hasThurstonObstruction_of_meromorphic_cap_chain h.continuous h.singularValues h.forward
    hc p₀ hπ₁ hpos C.curve C.coefficient C.degree C.order C.packing C.baseDisjoint C.lift
    C.degree_pos C.meromorphic C.order_eq C.order_ge C.model C.boundary C.turning C.euler_le
    C.divisor_le C.turning_pos C.turning_sum C.terminal_mem C.terminal_turning

end Thurston
