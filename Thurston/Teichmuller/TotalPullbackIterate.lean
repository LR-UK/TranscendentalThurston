module

public import Thurston.Teichmuller.BoundedOrbit

@[expose] public section

/-! # Iterating the pullback of a total marked map -/

open Set Function SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Set S} {f F : LocalMap S}

private theorem isConformalAEOn_empty_of_isQuasiconformal
    {m : MarkedStructure S} : IsConformalAEOn m.marking ∅ := by
  obtain ⟨K, hK⟩ := m.isQuasiconformal
  intro x
  obtain ⟨hΩ, _, D, hWeak, _, _⟩ := isQuasiregularOn_of_isKQC (hK.2 x)
  exact ⟨hΩ, D, hWeak, by simp⟩

/-- The iterated marked structure makes the iterate of a total map
holomorphic. A conformality requirement on the empty exterior follows
from quasiconformality of the marking. -/
theorem PullbackHyp.isMarkedPullback_iterate_total
    (h : PullbackHyp A f) (hf : (f.source : Set S) = univ)
    (hF : (F.source : Set S) = univ) {n : ℕ} (he : F.totalize = f.totalize^[n])
    (m : MarkedStructure S) :
    IsMarkedPullback F m ((h.pb^[n]) m) := by
  have hstep (a : MarkedStructure S) :
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (a.marking ∘ f.totalize ∘ (h.pb a).marking.symm) := by
    have hh := (h.isMarkedPullback_pb a).1
    rwa [hf, Set.image_univ_of_surjective (h.pb a).marking.surjective, mdifferentiableOn_univ] at hh
  have hall (k : ℕ) :
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (m.marking ∘ f.totalize^[k] ∘ ((h.pb^[k]) m).marking.symm) := by
    induction k with
    | zero =>
        simp only [Function.iterate_zero_apply, Function.iterate_zero, Function.id_comp]
        change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (m.marking ∘ m.marking.symm)
        have heq : m.marking ∘ m.marking.symm = (id : m.carrier → m.carrier) :=
          funext m.marking.apply_symm_apply
        rw [heq]
        exact mdifferentiable_id
    | succ k ih =>
        let a := (h.pb^[k]) m
        rw [Function.iterate_succ_apply' h.pb]
        convert ih.comp (hstep a) using 1
        funext x
        simp only [a, Function.comp_apply, Homeomorph.symm_apply_apply,
          Function.iterate_succ_apply]
  constructor
  · rw [he]
    exact (hall n).mdifferentiableOn
  · rw [hF, compl_univ]
    exact isConformalAEOn_empty_of_isQuasiconformal

/-- Pullback by the total iterate acts on the marked Teichmüller space
by the corresponding iterate of the original pullback. -/
theorem Teich.pullback_eq_iterate_total
    (h : PullbackHyp A f) (hf : (f.source : Set S) = univ)
    (H : PullbackHyp A F) (hF : (F.source : Set S) = univ) {n : ℕ}
    (he : F.totalize = f.totalize^[n]) :
    Teich.pullback H = (Teich.pullback h)^[n] := by
  funext Q
  induction Q using Quotient.inductionOn with
  | h m =>
    let mk : MarkedStructure S → Teich S A := Quotient.mk (MarkedStructure.setoid S A)
    have hQ (k : ℕ) : (Teich.pullback h)^[k] (mk m) = mk ((h.pb^[k]) m) := by
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
          rfl
    change Teich.pullback H (mk m) = (Teich.pullback h)^[n] (mk m)
    rw [hQ]
    exact Teich.pullback_mk H (h.isMarkedPullback_iterate_total hf hF he m)

end Thurston
