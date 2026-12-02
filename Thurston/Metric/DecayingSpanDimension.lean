module

public import Thurston.Metric.RayDecay
public import Thurston.Metric.FiniteEuclideanDimension

@[expose] public section

/-! # Finite-dimensionality of the span of decaying intersection functions -/

open Set Function Topology
noncomputable section

namespace Thurston

/-- Compatible nonnegative combinations of independent decaying
foliations give a continuous injection of a positive orthant into
the finite-dimensional foliation space. -/
theorem finite_decaying_span_of_euclidean_model
    {T M : Type*} [TopologicalSpace M]
    {N : T → M → ℝ} {i : M → M → ℝ} (X : ℝ → T)
    (hN0 : ∀ X F, 0 ≤ N X F) (hi0 : ∀ H L, 0 ≤ i H L)
    (hsymm : ∀ H L, i H L = i L H) (hile : ∀ X H L, i H L ≤ N X H * N X L)
    (hzero : ∃ Z, ∀ L, i Z L = 0)
    (hscale : ∀ c : ℝ, 0 ≤ c → ∀ H, ∃ H', ∀ L, i H' L = c * i H L)
    (hadd : ∀ H H', i H H' = 0 → ∃ K, ∀ L, i K L = i H L + i H' L)
    {n : ℕ} (E : M → (Fin n → ℝ)) (hE : Continuous E) (hEi : Injective E)
    (hCoord : ∀ {Z : Type} [TopologicalSpace Z] (H : Z → M),
      (∀ L, Continuous (fun z => i (H z) L)) → Continuous H) :
    Module.Finite ℝ (Submodule.span ℝ (range fun H : {H // DecaysAlong N X H} => i H.1)) := by
  classical
  let C := {H // DecaysAlong N X H}
  let g (H : C) := i H.1
  have hBound {m : ℕ} (c : Fin m → C) (hc : LinearIndependent ℝ (g ∘ c)) : m ≤ n := by
    let P : Set (Fin m → ℝ) := {a | ∀ j, 0 < a j}
    have hP : IsOpen P := by
      have he : P = ⋂ j : Fin m, (fun a : Fin m → ℝ => a j) ⁻¹' Ioi 0 := by
        ext a
        simp [P]
      rw [he]
      exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (continuous_apply j)
    have hPn : P.Nonempty := ⟨fun _ => 1, fun _ => zero_lt_one⟩
    have hComb (a : P) : ∃ H, ∀ L, i H L = ∑ j, (a.1 j) * i (c j).1 L :=
      exists_nonneg_combination hN0 hi0 hsymm hile hzero hscale hadd
        Finset.univ (fun j => (c j).1) a.1 (fun j _ => (c j).2)
        (fun j _ => (a.2 j).le)
    choose H hH using hComb
    have hCont : Continuous H := by
      apply hCoord H
      intro L
      have hh : Continuous fun a : P => ∑ j, (a.1 j) * i (c j).1 L :=
        continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_subtype_val).mul
          continuous_const
      exact hh.congr fun a => (hH a L).symm
    let F (a : Fin m → ℝ) := if ha : a ∈ P then E (H ⟨a, ha⟩) else 0
    have hF : ContinuousOn F P := by
      apply continuousOn_iff_continuous_domRestrict.2
      convert hE.comp hCont using 1
      funext a
      simp [F, a.2]
    have hFj : InjOn F P := by
      intro a ha b hb he
      have hEq : H ⟨a, ha⟩ = H ⟨b, hb⟩ := hEi (by simpa [F, ha, hb] using he)
      apply (linearIndependent_iff_injective_fintypeLinearCombination.1 hc)
      funext L
      simpa [Fintype.linearCombination, g, hH] using congrArg (fun K => i K L) hEq
    exact dimension_le_of_continuous_injOn_open hP hPn hF hFj
  obtain ⟨J, c, -, hcSpan, hcFree⟩ := exists_linearIndependent' ℝ g
  have hJ : Finite J := by
    by_contra hn
    let _ : Infinite J := not_finite_iff_infinite.1 hn
    let e : Fin (n + 1) ↪ J :=
      (⟨Fin.val, Fin.val_injective⟩ : Fin (n + 1) ↪ ℕ).trans (Infinite.natEmbedding J)
    have hi : LinearIndependent ℝ (g ∘ (c ∘ e)) := hcFree.comp e e.injective
    exact (Nat.not_succ_le_self n) (hBound (c ∘ e) hi)
  let _ : Finite J := hJ
  change Module.Finite ℝ (Submodule.span ℝ (range g))
  rw [← hcSpan]
  exact FiniteDimensional.span_of_finite ℝ (finite_range _)

end Thurston
