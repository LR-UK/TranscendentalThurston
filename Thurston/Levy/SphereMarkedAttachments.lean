module

public import Thurston.Levy.AttachmentCompatibility
public import Thurston.Levy.RootedSphereClusters

@[expose] public section

/-! # Compatible marked attachment points from the collapsing transitions -/

open Set Filter Topology

namespace Thurston

/-- Choose the exceptional points of a family of compatible collapsing
transitions. Each is a limiting marked position. Transitions collapse
towards the reciprocal attachment points, so the attachment blocks cover
the labels and satisfy the compatibility of rooted clusters. -/
theorem exists_marked_attachment_system_of_collapsing_transitions
    {V J X : Type*} [TopologicalSpace X] [T2Space X]
    (z₀ : X) (g : ℕ → V → V → X → X)
    (x : ℕ → V → J → X) (u : V → J → X)
    (hx : ∀ i k, Tendsto (fun n => x n i k) atTop (𝓝 (u i k)))
    (hg : ∀ n i j k, g n i j (x n i k) = x n j k)
    (hcomp : ∀ n i j k z, g n j k (g n i j z) = g n i k z)
    (hthree : ∀ (i : V) (s t : X), ∃ k : J, u i k ≠ s ∧ u i k ≠ t)
    (hpair : ∀ i j, i ≠ j → ∃ a b : X,
      (∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (v : ℕ → X) {v₀ : X},
        Tendsto v atTop (𝓝 v₀) → v₀ ≠ a →
          Tendsto (fun n => g (τ n) i j (v n)) atTop (𝓝 b)) ∧
      ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (v : ℕ → X) {v₀ : X},
        Tendsto v atTop (𝓝 v₀) → v₀ ≠ b →
          Tendsto (fun n => g (τ n) j i (v n)) atTop (𝓝 a)) :
    ∃ a : V → V → X,
      (∀ i j, i ≠ j → a i j ∈ range (u i)) ∧
      (∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → a j i ≠ a j k → a k i = a k j) ∧
      ∀ i j, i ≠ j → ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (v : ℕ → X) {v₀ : X},
        Tendsto v atTop (𝓝 v₀) → v₀ ≠ a i j →
          Tendsto (fun n => g (τ n) i j (v n)) atTop (𝓝 (a j i)) := by
  classical
  let a (i j : V) := if h : i ≠ j then (hpair i j h).choose else z₀
  let b (i j : V) := if h : i ≠ j then (hpair i j h).choose_spec.choose else z₀
  have hf (i j : V) (hij : i ≠ j) (τ : ℕ → ℕ) (hτ : StrictMono τ) (v : ℕ → X) {v₀ : X}
      (hv : Tendsto v atTop (𝓝 v₀)) (hne : v₀ ≠ a i j) :
      Tendsto (fun n => g (τ n) i j (v n)) atTop (𝓝 (b i j)) := by
    simp only [a, b, dite_eq_left hij] at hne ⊢
    exact (hpair i j hij).choose_spec.choose_spec.1 τ hτ v hv hne
  have hr (i j : V) (hij : i ≠ j) (τ : ℕ → ℕ) (hτ : StrictMono τ) (v : ℕ → X) {v₀ : X}
      (hv : Tendsto v atTop (𝓝 v₀)) (hne : v₀ ≠ b i j) :
      Tendsto (fun n => g (τ n) j i (v n)) atTop (𝓝 (a i j)) := by
    simp only [a, b, dite_eq_left hij] at hne ⊢
    exact (hpair i j hij).choose_spec.choose_spec.2 τ hτ v hv hne
  have hba (i j : V) (hij : i ≠ j) : b i j = a j i := by
    obtain ⟨k, ha, hb⟩ := hthree i (a i j) (b j i)
    exact tendsto_nhds_unique (hf i j hij id strictMono_id (fun _ => u i k) tendsto_const_nhds ha)
      (hr j i hij.symm id strictMono_id (fun _ => u i k) tendsto_const_nhds hb)
  have hlim (i j : V) (hij : i ≠ j) (τ : ℕ → ℕ) (hτ : StrictMono τ) (v : ℕ → X) {v₀ : X}
      (hv : Tendsto v atTop (𝓝 v₀)) (hne : v₀ ≠ a i j) :
      Tendsto (fun n => g (τ n) i j (v n)) atTop (𝓝 (a j i)) :=
    hba i j hij ▸ hf i j hij τ hτ v hv hne
  have hblock (i j : V) (hij : i ≠ j) :
      (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i := by
    intro k hk
    have hv := hlim i j hij id strictMono_id (fun n => x n i k) (hx i k) (show u i k ≠ a i j from hk)
    exact tendsto_nhds_unique (hx j k) (by simpa only [id_eq, hg] using hv)
  refine ⟨a, ?_, hblock, ?_, hlim⟩
  · intro i j hij
    obtain ⟨k, hk, -⟩ := hthree j (a j i) (a j i)
    exact ⟨k, hblock j i hij.symm (show k ∈ (sphereAttachmentBlock u a j i)ᶜ from hk)⟩
  · intro i j k hij hjk hik hne
    obtain ⟨l, hli, hlk⟩ := hthree i (a i j) (a i k)
    exact attachment_eq_of_distinct_middle_attachments (fun n => g n i j) (fun n => g n j k)
      (fun n => g n i k) (fun n => hcomp n i j k)
      (fun v hv => hlim i j hij id strictMono_id (fun _ => v) tendsto_const_nhds hv)
      (fun v {v₀} hv hv₀ => hlim j k hjk id strictMono_id v (v₀ := v₀) hv hv₀)
      (fun v hv => hlim i k hik id strictMono_id (fun _ => v) tendsto_const_nhds hv)
      hne ⟨u i l, hli, hlk⟩

end Thurston
