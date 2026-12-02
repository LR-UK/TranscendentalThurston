module

public import Thurston.Levy.QuadraticZeroBound

@[expose] public section

/-! # At least four of the added points of a spherical component are simple poles -/

open Set Function Topology LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

/-- A nonzero integrable quadratic differential on a capped
genus-zero component has at least four simple-pole caps, provided
its poles are among the added points. -/
theorem four_le_number_of_simple_pole_caps
    {X I : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [Fintype I]
    (hX : HasGenus X 0) (b : I → X) (m : I → ℤ)
    {q : X → ℂ → ℂ} (hq : IsDiffFamily 2 0 q)
    (hqm : ∀ x, MeromorphicAt (q x) (chartAt ℂ x x))
    (hfin : ∀ x, meromorphicOrderAt (q x) (chartAt ℂ x x) ≠ ⊤)
    (hSimple : ∀ x, -1 ≤ meromorphicOrderAt (q x) (chartAt ℂ x x))
    (hPoles : ∀ x, meromorphicOrderAt (q x) (chartAt ℂ x x) < 0 → x ∈ range b)
    (hm : ∀ i, meromorphicOrderAt (q (b i)) (chartAt ℂ (b i) (b i)) = (m i : WithTop ℤ)) :
    4 ≤ (Finset.univ.filter fun i => m i = -1).card := by
  classical
  obtain ⟨Q, hdeg, hQ⟩ := exists_quadDivisor_degree hX hq hqm hfin
  have hQs (x : X) : -1 ≤ Q x := by
    have h := hSimple x
    rw [← hQ x] at h
    change ((-1 : ℤ) : WithTop ℤ) ≤ (Q x : WithTop ℤ) at h
    exact WithTop.coe_le_coe.1 h
  let P := Q.support.filter fun x => Q x < 0
  let C := Finset.univ.filter fun i => m i = -1
  have hdeg' : Q.deg = -4 := by simpa using hdeg
  have hP : 4 ≤ P.card := four_le_number_of_simple_poles Q hdeg' hQs
  have hb (x : P) : ∃ i : C, b i = x := by
    have hneg : (Q x : ℤ) < 0 := (Finset.mem_filter.1 x.2).2
    have hO : meromorphicOrderAt (q x) (chartAt ℂ (x : X) (x : X)) < 0 := by
      rw [← hQ x]
      exact_mod_cast hneg
    obtain ⟨i, hi⟩ := hPoles x hO
    have he : Q (b i) = m i := WithTop.coe_injective ((hQ (b i)).trans (hm i))
    have hneg' : Q (b i) < 0 := hi.symm ▸ hneg
    have hLower := hQs (b i)
    have hm' : m i = -1 := by omega
    exact ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm'⟩⟩, hi⟩
  choose c hc using hb
  have hcI : Injective c := by
    intro x y h
    apply Subtype.ext
    exact (hc x).symm.trans ((congrArg (fun i : C => b i) h).trans (hc y))
  have hPC : P.card ≤ C.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective c hcI
  exact hP.trans hPC

end Thurston
