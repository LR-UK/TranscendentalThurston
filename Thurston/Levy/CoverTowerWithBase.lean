module

public import Thurston.Levy.RetainedBufferedStableTower
public import Mathlib.Order.WithBot

@[expose] public section

/-! # Adding the raw base differential to the marked regular cover tower -/

open Set Function Topology
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

universe u v

/-- The extra bottom level records the raw base quadratic differential.
The zero-step pushed differential remains at its own regular level. -/
def CoverTowerWithBase {I : Type v} (X : ℕ → Type u) (Y : I → ℕ → Type u) :
    WithBot I → ℕ → Type u := WithBot.recBotCoe X Y

namespace CoverTowerWithBase

variable {I : Type v} {X : ℕ → Type u} {Y : I → ℕ → Type u}

instance instTopology [∀ n, TopologicalSpace (X n)] [∀ i n, TopologicalSpace (Y i n)] :
    ∀ i n, TopologicalSpace (CoverTowerWithBase X Y i n) :=
  WithBot.recBotCoe (fun n => inferInstanceAs (TopologicalSpace (X n)))
    (fun i n => inferInstanceAs (TopologicalSpace (Y i n)))

variable [∀ n, TopologicalSpace (X n)] [∀ i n, TopologicalSpace (Y i n)]

instance instCharts [∀ n, ChartedSpace ℂ (X n)] [∀ i n, ChartedSpace ℂ (Y i n)] :
    ∀ i n, ChartedSpace ℂ (CoverTowerWithBase X Y i n) :=
  WithBot.recBotCoe (fun n => inferInstanceAs (ChartedSpace ℂ (X n)))
    (fun i n => inferInstanceAs (ChartedSpace ℂ (Y i n)))

instance instManifold [∀ n, ChartedSpace ℂ (X n)] [∀ i n, ChartedSpace ℂ (Y i n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)] [∀ i n, IsManifold 𝓘(ℂ) ω (Y i n)] :
    ∀ i n, IsManifold 𝓘(ℂ) ω (CoverTowerWithBase X Y i n) :=
  WithBot.recBotCoe (fun n => inferInstanceAs (IsManifold 𝓘(ℂ) ω (X n)))
    (fun i n => inferInstanceAs (IsManifold 𝓘(ℂ) ω (Y i n)))

instance instSecondCountable [∀ n, SecondCountableTopology (X n)] [∀ i n, SecondCountableTopology (Y i n)] :
    ∀ i n, SecondCountableTopology (CoverTowerWithBase X Y i n) :=
  WithBot.recBotCoe (fun n => inferInstanceAs (SecondCountableTopology (X n)))
    (fun i n => inferInstanceAs (SecondCountableTopology (Y i n)))

instance instHausdorff [∀ n, T2Space (X n)] [∀ i n, T2Space (Y i n)] :
    ∀ i n, T2Space (CoverTowerWithBase X Y i n) :=
  WithBot.recBotCoe (fun n => inferInstanceAs (T2Space (X n)))
    (fun i n => inferInstanceAs (T2Space (Y i n)))

instance instNonempty [∀ n, Nonempty (X n)] [∀ i n, Nonempty (Y i n)] :
    ∀ i n, Nonempty (CoverTowerWithBase X Y i n) :=
  WithBot.recBotCoe (fun n => inferInstanceAs (Nonempty (X n)))
    (fun i n => inferInstanceAs (Nonempty (Y i n)))

instance instMeasurable [∀ n, MeasurableSpace (X n)] [∀ i n, MeasurableSpace (Y i n)] :
    ∀ i n, MeasurableSpace (CoverTowerWithBase X Y i n) :=
  WithBot.recBotCoe (fun n => inferInstanceAs (MeasurableSpace (X n)))
    (fun i n => inferInstanceAs (MeasurableSpace (Y i n)))

instance instBorel [∀ n, MeasurableSpace (X n)] [∀ i n, MeasurableSpace (Y i n)]
    [∀ n, BorelSpace (X n)] [∀ i n, BorelSpace (Y i n)] :
    ∀ i n, BorelSpace (CoverTowerWithBase X Y i n) :=
  WithBot.recBotCoe (fun n => inferInstanceAs (BorelSpace (X n)))
    (fun i n => inferInstanceAs (BorelSpace (Y i n)))

/-- The endpoint map at the extra base level is the identity. -/
def projection (p : ∀ i n, C(Y i n, X n)) :
    ∀ i n, C(CoverTowerWithBase X Y i n, X n) :=
  WithBot.recBotCoe (fun n => ContinuousMap.id (X n)) p

/-- The intervening maps on the regular levels are unchanged. -/
def between [Preorder I] (p : ∀ i n, C(Y i n, X n))
    (P : ∀ n {i j : I}, i ≤ j → C(Y j n, Y i n)) :
    ∀ n {i j : WithBot I}, i ≤ j → C(CoverTowerWithBase X Y j n, CoverTowerWithBase X Y i n)
  | n, ⊥, j, _ => projection p j n
  | _, (i : I), ⊥, h => (WithBot.not_coe_le_bot i h).elim
  | n, (i : I), (j : I), h => P n (WithBot.coe_le_coe.1 h)

theorem projection_comp_between [Preorder I] (p : ∀ i n, C(Y i n, X n))
    (P : ∀ n {i j : I}, i ≤ j → C(Y j n, Y i n))
    (hP : ∀ n {i j : I} (h : i ≤ j), (p i n).comp (P n h) = p j n)
    (n : ℕ) {i j : WithBot I} (h : i ≤ j) :
    (projection p i n).comp (between p P n h) = projection p j n := by
  cases i using WithBot.recBotCoe with
  | bot => rfl
  | coe i =>
    cases j using WithBot.recBotCoe with
    | bot => exact (WithBot.not_coe_le_bot i h).elim
    | coe j => exact hP n (WithBot.coe_le_coe.1 h)

end CoverTowerWithBase
end Thurston

