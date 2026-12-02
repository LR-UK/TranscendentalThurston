module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Order
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Constructions

@[expose] public section

/-! # Stabilising the closed-lift subgroups along one subsequence -/

open Set Function Filter Topology

namespace Thurston

/-- For countably many depths and based-loop classes, one subsequence stabilises
membership in every closed-lift subgroup. Nesting at each approximating stage
implies nesting of the limiting subgroups. -/
theorem exists_stabilising_subsequence_subgroups {J G : Type*} [Preorder J] [Countable J]
    [Group G] [Countable G] (H : ℕ → J → Subgroup G) (hH : ∀ n, Antitone (H n)) :
    ∃ (φ : ℕ → ℕ) (K : J → Subgroup G), StrictMono φ ∧ Antitone K ∧
      ∀ j g, ∀ᶠ n in atTop, g ∈ H (φ n) j ↔ g ∈ K j := by
  classical
  let x : ℕ → J → G → Bool := fun n j g => decide (g ∈ H n j)
  obtain ⟨b, φ, hφ, h⟩ := CompactSpace.tendsto_subseq x
  have hconst (j : J) (g : G) :
      ∀ᶠ n in atTop, g ∈ H (φ n) j ↔ b j g = true := by
    have h' := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) g
    rw [nhds_discrete] at h'
    filter_upwards [tendsto_pure.1 h'] with n hn
    change decide (g ∈ H (φ n) j) = b j g at hn
    rw [← hn, decide_eq_true_eq]
  let K (j : J) : Subgroup G :=
    { carrier := {g | ∀ᶠ n in atTop, g ∈ H (φ n) j}
      one_mem' := Eventually.of_forall fun n => (H (φ n) j).one_mem
      mul_mem' := fun ha hb => (ha.and hb).mono fun n h => (H (φ n) j).mul_mem h.1 h.2
      inv_mem' := fun ha => ha.mono fun n h => (H (φ n) j).inv_mem h }
  have hk (j : J) (g : G) : g ∈ K j ↔ b j g = true := by
    change (∀ᶠ n in atTop, g ∈ H (φ n) j) ↔ _
    exact ⟨fun h => let ⟨_, hg, hn⟩ := (h.and (hconst j g)).exists; hn.mp hg,
      fun h => (hconst j g).mono fun _ hn => hn.mpr h⟩
  refine ⟨φ, K, hφ, ?_, fun j g => ?_⟩
  · intro i j hij g hg
    exact hg.mono fun n hn => hH (φ n) hij hn
  · simpa only [hk] using hconst j g

end Thurston

