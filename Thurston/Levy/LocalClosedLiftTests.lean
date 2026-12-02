module

public import Thurston.Levy.CompatibleSheetLabels

@[expose] public section

/-! # Stabilisation of loop tests made on finite compact parts -/

open Set Function Filter Topology

namespace Thurston

/-- Each finite collection of loops can be tested on a sufficiently late
compact placement. It suffices that the subgroup laws hold eventually for
each fixed collection of loops. -/
theorem exists_stabilising_subsequence_of_local_closed_tests {J G : Type*}
    [Preorder J] [Countable J] [Group G] [Countable G]
    (closed : ℕ → J → G → Prop)
    (hone : ∀ j, ∀ᶠ n in atTop, closed n j 1)
    (hmul : ∀ j a b, ∀ᶠ n in atTop, closed n j a → closed n j b → closed n j (a * b))
    (hinv : ∀ j a, ∀ᶠ n in atTop, closed n j a → closed n j a⁻¹)
    (hnest : ∀ i j, i ≤ j → ∀ a, ∀ᶠ n in atTop, closed n j a → closed n i a) :
    ∃ (φ : ℕ → ℕ) (K : J → Subgroup G), StrictMono φ ∧ Antitone K ∧
      ∀ j a, ∀ᶠ n in atTop, closed (φ n) j a ↔ a ∈ K j := by
  classical
  let test : ℕ → J → G → Bool := fun n j a => decide (closed n j a)
  obtain ⟨b, φ, hφ, hb⟩ := CompactSpace.tendsto_subseq test
  have hf : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hconst (j : J) (a : G) : ∀ᶠ n in atTop, closed (φ n) j a ↔ b j a = true := by
    have h := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hb j) a
    rw [nhds_discrete] at h
    filter_upwards [tendsto_pure.1 h] with n hn
    change decide (closed (φ n) j a) = b j a at hn
    rw [← hn, decide_eq_true_eq]
  let K (j : J) : Subgroup G :=
    { carrier := {a | ∀ᶠ n in atTop, closed (φ n) j a}
      one_mem' := hf.eventually (hone j)
      mul_mem' := fun {a b} ha hb => by
        filter_upwards [ha, hb, hf.eventually (hmul j a b)] with n h₁ h₂ h₃
        exact h₃ h₁ h₂
      inv_mem' := fun {a} ha => by
        filter_upwards [ha, hf.eventually (hinv j a)] with n h₁ h₂
        exact h₂ h₁ }
  have hK (j : J) (a : G) : a ∈ K j ↔ b j a = true := by
    change (∀ᶠ n in atTop, closed (φ n) j a) ↔ _
    exact ⟨fun h => let ⟨_, h₁, h₂⟩ := (h.and (hconst j a)).exists; h₂.1 h₁,
      fun h => (hconst j a).mono fun _ h' => h'.2 h⟩
  refine ⟨φ, K, hφ, ?_, fun j a => ?_⟩
  · intro i j hij a ha
    change ∀ᶠ n in atTop, closed (φ n) i a
    change ∀ᶠ n in atTop, closed (φ n) j a at ha
    filter_upwards [ha, hf.eventually (hnest i j hij a)] with n h₁ h₂
    exact h₂ h₁
  · simpa only [hK] using hconst j a

/-- Finite path labels place the corresponding limiting sheets whenever the
local equality tests agree eventually on every pair of labels. No global
monodromy action on an approximating surface is needed for this step. -/
theorem eventually_exists_embedding_from_local_sheet_tests {I G : Type*} [Finite I] [Group G]
    {X : ℕ → Type*} (K : Subgroup G) (labels : I → G) (points : (n : ℕ) → I → X n)
    (hmatch : ∀ i j, ∀ᶠ n in atTop, points n i = points n j ↔ (labels i)⁻¹ * labels j ∈ K) :
    ∀ᶠ n in atTop, ∃ E : namedSheetSet K labels ↪ X n,
      ∀ i, E ⟨QuotientGroup.mk (labels i), mem_range_self i⟩ = points n i := by
  classical
  let L (i : I) : G ⧸ K := QuotientGroup.mk (labels i)
  have he : ∀ᶠ n in atTop, ∀ i j, points n i = points n j ↔ L i = L j := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    filter_upwards [hmatch i j] with n hn
    exact hn.trans QuotientGroup.eq.symm
  filter_upwards [he] with n hn
  let F (z : namedSheetSet K labels) := points n z.2.choose
  have hF : Injective F := by
    intro u v huv
    apply Subtype.ext
    exact u.2.choose_spec.symm.trans (((hn _ _).1 huv).trans v.2.choose_spec)
  refine ⟨⟨F, hF⟩, fun i => ?_⟩
  let z : namedSheetSet K labels := ⟨L i, mem_range_self i⟩
  exact (hn z.2.choose i).2 z.2.choose_spec

end Thurston
