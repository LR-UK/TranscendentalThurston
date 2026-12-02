module

public import Thurston.Teichmuller.Nonexpansion
public import Thurston.Teichmuller.Realisation

@[expose] public section

/-! # The pullback map on `Teich(S, A)` (stage 2 exit criterion)

`PullbackHyp A f` collects the standing hypotheses on the marked map `f`:
- `A` finite;
- `f` continuous and open;
- singular values in `A`, forward invariance;
- `f` locally `K`-quasiconformal on `W_reg`, with `W ∩ f⁻¹(A)` isolated;
- the hyperbolicity inputs of descent (`DescentHyp`).

Under these hypotheses:

* `Teich.pullback h : Teich S A → Teich S A` is a genuine function. It sends `[m]` to `[m']` for
  any marked pullback `m'` (`Teich.pullback_mk`), and is well defined by the descent theorem.
* `Teich.dist`: the Teichmüller (pseudo)distance on classes. `Teich.dist_pullback_le`: `σ` is
  nonexpanding.
* `Teich.exists_fixed_iff`: `σ` has a fixed point iff `f` has a holomorphic realisation.
-/

universe u

open Set Function Filter SurfaceDynamics
open scoped Manifold ContDiff Topology

noncomputable section

namespace Thurston

variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S]

/-- The standing hypotheses on the marked map `f` (STATUS, open points 5–7). -/
structure PullbackHyp (A : Set S) (f : LocalMap S) : Prop where
  finite : A.Finite
  continuous : Continuous f.map
  isOpenMap : IsOpenMap f.map
  singularValues : f.singularValues ⊆ A
  forward : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A
  qc : ∃ K, 1 ≤ K ∧ IsLocallyKQCOn K f.totalize (regDomain f A)
  isolated : ∀ x ∈ (f.source : Set S), f.totalize x ∈ A → ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f A
  descent : DescentHyp A f

namespace PullbackHyp

variable {A : Set S} {f : LocalMap S}

theorem exists_isMarkedPullback (h : PullbackHyp A f) (m : MarkedStructure S) :
    ∃ m', IsMarkedPullback f m m' := by
  obtain ⟨K, hK, hqc⟩ := h.qc
  exact Thurston.exists_isMarkedPullback h.finite.isClosed f h.continuous hK hqc h.isolated m

/-- A chosen marked pullback. -/
def pb (h : PullbackHyp A f) (m : MarkedStructure S) : MarkedStructure S :=
  Classical.choose (h.exists_isMarkedPullback m)

theorem isMarkedPullback_pb (h : PullbackHyp A f) (m : MarkedStructure S) :
    IsMarkedPullback f m (h.pb m) :=
  Classical.choose_spec (h.exists_isMarkedPullback m)

/-- Descent under the standing hypotheses. -/
theorem equiv_of_isMarkedPullback (h : PullbackHyp A f) {a b a' b' : MarkedStructure S}
    (hab : MarkedStructure.Equiv A a b) (ha : IsMarkedPullback f a a')
    (hb : IsMarkedPullback f b b') : MarkedStructure.Equiv A a' b' :=
  MarkedStructure.Equiv.of_isMarkedPullback_of_isOpenMap_disc h.finite f h.continuous
    h.singularValues h.forward h.isOpenMap hab ha hb (h.descent _ _ ha).1 (h.descent _ _ ha).2

theorem teichDist_le (h : PullbackHyp A f) {m₁ m₂ n₁ n₂ : MarkedStructure S}
    (hn₁ : IsMarkedPullback f m₁ n₁) (hn₂ : IsMarkedPullback f m₂ n₂) :
    MarkedStructure.teichDist A n₁ n₂ ≤ MarkedStructure.teichDist A m₁ m₂ := by
  obtain ⟨K, hK, hqc⟩ := h.qc
  exact teichDist_le_of_isMarkedPullback h.finite f h.continuous h.singularValues h.forward
    h.isOpenMap hK hqc h.isolated h.descent hn₁ hn₂

end PullbackHyp

namespace Teich

variable {A : Set S} {f : LocalMap S}

/-- **The pullback map** `σ : Teich(S, A) → Teich(S, A)`. -/
def pullback (h : PullbackHyp A f) : Teich S A → Teich S A :=
  Quotient.map h.pb fun _ _ hab =>
    h.equiv_of_isMarkedPullback hab (h.isMarkedPullback_pb _) (h.isMarkedPullback_pb _)

/-- `σ [m] = [m']` for every marked pullback `m'` of `m`. -/
theorem pullback_mk (h : PullbackHyp A f) {m m' : MarkedStructure S}
    (hm : IsMarkedPullback f m m') :
    pullback h (Quotient.mk _ m) = Quotient.mk (MarkedStructure.setoid S A) m' :=
  Quotient.sound (h.equiv_of_isMarkedPullback (MarkedStructure.Equiv.refl m)
    (h.isMarkedPullback_pb m) hm)

/-- The Teichmüller (pseudo)distance on `Teich(S, A)`. -/
def dist (A : Set S) : Teich S A → Teich S A → ℝ :=
  Quotient.lift₂ (MarkedStructure.teichDist A) fun _ _ _ _ h₁ h₂ =>
    (MarkedStructure.teichDist_congr_left h₁).trans (MarkedStructure.teichDist_congr_right h₂)

/-- **`σ` is nonexpanding** for the Teichmüller distance. -/
theorem dist_pullback_le (h : PullbackHyp A f) (X Y : Teich S A) :
    dist A (pullback h X) (pullback h Y) ≤ dist A X Y := by
  induction X using Quotient.inductionOn with
  | h m₁ =>
  induction Y using Quotient.inductionOn with
  | h m₂ =>
  exact h.teichDist_le (h.isMarkedPullback_pb m₁) (h.isMarkedPullback_pb m₂)

/-- **Fixed points are holomorphic realisations.** -/
theorem exists_fixed_iff (h : PullbackHyp A f) :
    (∃ X : Teich S A, pullback h X = X) ↔ Nonempty (HolomorphicRealisation f A) := by
  rw [nonempty_holomorphicRealisation_iff]
  constructor
  · rintro ⟨X, hX⟩
    induction X using Quotient.inductionOn with
    | h m =>
    exact ⟨m, h.pb m, h.isMarkedPullback_pb m, Quotient.exact hX⟩
  · rintro ⟨m, m', hm, he⟩
    exact ⟨Quotient.mk _ m, (pullback_mk h hm).trans (Quotient.sound he)⟩

end Teich

end Thurston

end
