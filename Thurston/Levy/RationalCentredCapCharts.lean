module

public import Thurston.Levy.RationalMarkedCapContradiction
public import Thurston.Levy.CentredCapChart
public import Thurston.Levy.CapEnlargements

@[expose] public section

/-! # Centring and enlarging the actual complementary discs in a marked sphere -/

open Set Function Metric Topology
noncomputable section
namespace Thurston

/-- An outward disc with at most one mark can be centred and enlarged
across its boundary. The old disc and boundary are unchanged, and
the enlargement avoids all marks except the centre. -/
theorem exists_centred_marked_cap_charts_of_outward_discs
    {I S : Type*} [Finite I] [TopologicalSpace S] [T2Space S]
    (A : Finset S) (Φ : I → ℂ → S) (hΦ : ∀ i, IsLocalHomeomorph (Φ i))
    (hInj : ∀ i, InjOn (Φ i) (closedBall (0 : ℂ) 1))
    (hSmall : ∀ i, ((Φ i '' closedBall (0 : ℂ) 1) ∩ (A : Set S)).Subsingleton)
    (hBoundary : ∀ i, Disjoint (Φ i '' sphere (0 : ℂ) 1) (A : Set S))
    (hDisjoint : Pairwise fun i j =>
      Disjoint (Φ i '' closedBall (0 : ℂ) 1) (Φ j '' closedBall (0 : ℂ) 1)) :
    ∃ D : I → CentredMarkedCap A, ∀ i, (D i).disc = Φ i '' ball (0 : ℂ) 1 ∧
      (D i).chart.symm '' sphere (0 : ℂ) 1 = Φ i '' sphere (0 : ℂ) 1 := by
  classical
  choose e he hInj₁ hOpen hClosed hCircle hCentre using fun i =>
    exists_centred_cap_chart (hΦ i) (hInj i) (hSmall i) (hBoundary i)
  have hDisjoint' : Pairwise fun i j =>
      Disjoint (e i '' closedBall (0 : ℂ) 1) (e j '' closedBall (0 : ℂ) 1) := by
    intro i j hij
    rw [hClosed i, hClosed j]
    exact hDisjoint hij
  obtain ⟨r, hr⟩ := exists_avoiding_cap_enlargements A.finite_toSet e he hInj₁ hDisjoint'
  have hChart (i : I) : ∃ D : CentredMarkedCap A, D.disc = Φ i '' ball (0 : ℂ) 1 ∧
      D.chart.symm '' sphere (0 : ℂ) 1 = Φ i '' sphere (0 : ℂ) 1 := by
    obtain ⟨hR, hInjective, -, hAvoid⟩ := hr i
    let U : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (r i), isOpen_ball⟩
    let _ : Nonempty U := ⟨⟨0, mem_ball_self (zero_lt_one.trans hR)⟩⟩
    let u : U → S := e i ∘ Subtype.val
    have hu : IsOpenEmbedding u := by
      apply isOpenEmbedding_iff_continuous_injective_isOpenMap.2
      refine ⟨(he i).continuous.comp continuous_subtype_val, ?_,
        (he i).isOpenMap.comp U.isOpen.isOpenMap_subtype_val⟩
      intro x y h
      exact Subtype.ext (hInjective (ball_subset_closedBall x.2) (ball_subset_closedBall y.2) h)
    let J := IsOpenEmbedding.toOpenPartialHomeomorph u hu
    let K := U.openPartialHomeomorphSubtypeCoe ⟨⟨0, mem_ball_self (zero_lt_one.trans hR)⟩⟩
    let χ := J.symm.trans K
    have hK : K.target = ball (0 : ℂ) (r i) := U.openPartialHomeomorphSubtypeCoe_target _
    have hTarget : ball (0 : ℂ) (r i) ⊆ χ.target := by
      intro z hz
      change z ∈ K.target ∧ K.symm z ∈ J.source
      exact ⟨hK.symm ▸ hz, mem_univ _⟩
    have hEq (z : ℂ) (hz : z ∈ ball (0 : ℂ) (r i)) : χ.symm z = e i z := by
      change e i (K.symm z : ℂ) = e i z
      exact congrArg (e i) (K.right_inv (hK.symm ▸ hz))
    have hMark : χ.symm '' (ball (0 : ℂ) (r i) \ {0}) ⊆ (A : Set S)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ hx
      rw [hEq z hz.1] at hx
      have hFound : e i z ∈ e i '' closedBall (0 : ℂ) 1 :=
        hAvoid ⟨mem_image_of_mem _ hz.1, hx⟩
      have he₀ : e i z = e i 0 := hCentre i ⟨hFound, hx⟩
      exact hz.2 (hInjective (ball_subset_closedBall hz.1)
        (mem_closedBall_self (zero_lt_one.trans hR).le) he₀)
    let D : CentredMarkedCap A := ⟨χ, r i, hR, hTarget, hMark⟩
    refine ⟨D, ?_, ?_⟩
    · change χ.symm '' ball (0 : ℂ) 1 = _
      rw [image_congr (fun z hz => hEq z (ball_subset_ball hR.le hz)), hOpen i]
    · change χ.symm '' sphere (0 : ℂ) 1 = _
      rw [image_congr (fun z hz => hEq z (sphere_subset_ball hR hz)), hCircle i]
  choose D hD using hChart
  exact ⟨D, hD⟩

end Thurston