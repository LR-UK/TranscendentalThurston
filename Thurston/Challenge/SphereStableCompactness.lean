module

public import Thurston.Challenge.SphereStableLimit
public import Thurston.Levy.SphereTriplePlacement
public import Thurston.Obstruction.TotalSphereModel

@[expose] public section

/-! # Stable compactness for finite markings on conformal spheres -/

open Set Filter Function Topology Matrix LiZhongQC Thurston
open scoped Manifold ContDiff Matrix MatrixGroups

noncomputable section
namespace TranscendentalThurston

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] (P : SurfacePredicates.{0})

local instance sphereStableCompactnessSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

set_option maxHeartbeats 1600000 in
/-- With at least three marks, compactness of the normalized triples
gives the marked stable degeneration of the sequence of spheres. -/
theorem hasStableDegeneration_of_genus_zero
    (A : Finset S) (hg : HasGenus S 0) (hCard : 3 ≤ A.card) :
    HasStableDegeneration P (A : Set S) := by
  classical
  intro X
  have hCharts (n : ℕ) : Nonempty ((X n).surface.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Sphere) := by
    let e := (X n).marking
    letI : T2Space (X n).surface.carrier := e.t2Space
    letI : CompactSpace (X n).surface.carrier := e.compactSpace
    letI : ConnectedSpace (X n).surface.carrier := e.surjective.connectedSpace e.continuous
    have h := hasGenus_of_homeomorph hg (X := LZBridge.closedRS (X n).surface.carrier) e
    exact exists_biholomorphic_sphere_of_hasGenus_zero h
  let C (n : ℕ) := Classical.choice (hCharts n)
  let x (n : ℕ) (k : A) := C n ((X n).marking k)
  have hx (n : ℕ) : Injective (x n) :=
    (C n).injective.comp ((X n).marking.injective.comp Subtype.val_injective)
  let T := Fin 3 ↪ A
  have t : T := (Fin.castLEEmb (show 3 ≤ Fintype.card A by simpa using hCard)).trans
    (Fintype.equivFin A).symm.toEmbedding
  obtain ⟨g, τ, w, W, a, hτ, hW, -, hw, hTr, hMark, hBranch, hCompat, hContain, -⟩ :=
    exists_subseq_sphere_triple_core_placement x hx (id : T → T)
  let V := ↥(W : Set T)
  haveI : Nonempty V := by
    obtain ⟨i, hi, -⟩ := hW t
    exact ⟨⟨i, hi⟩⟩
  let X' := X ∘ τ
  let E (n : ℕ) (v : V) : Sphere ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (X' n).surface.carrier :=
    (Diffeomorph.constSmul 𝓘(ℂ) ω (g (τ n) v.1)⁻¹).trans (C (τ n)).symm
  have hPos (n : ℕ) (v : V) (k : A) :
      (E n v).symm ((X' n).marking k) = g (τ n) v.1 • x (τ n) k := by
    apply (E n v).injective
    change E n v ((E n v).symm ((X' n).marking k)) = E n v (g (τ n) v.1 • x (τ n) k)
    rw [(E n v).apply_symm_apply]
    simp only [E, Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.constSmul_apply,
      inv_smul_smul, x, Diffeomorph.symm_apply_apply, X']
  have hEw (v : V) (k : A) :
      Tendsto (fun n => (E n v).symm ((X' n).marking k)) atTop (𝓝 (w v.1 k)) := by
    simpa only [hPos] using hw v.1 k
  have hLift (n : ℕ) (i j : V) : ∃ G : SL(2, ℂ),
      (G : PSL(2, ℂ)) = g (τ n) j.1 * (g (τ n) i.1)⁻¹ :=
    QuotientGroup.mk_surjective _
  choose G hG using hLift
  have hAct (n : ℕ) (i j : V) (z : Sphere) :
      (G n i j : GL (Fin 2) ℂ) • z = (g (τ n) j.1 * (g (τ n) i.1)⁻¹) • z := by
    rw [← OnePoint.pslMk_smul, hG n i j]
  have hRead (n : ℕ) (i j : V) (z : Sphere) :
      E n j ((G n i j : GL (Fin 2) ℂ) • z) = E n i z := by
    simp only [E, Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.constSmul_apply,
      hAct, mul_smul, inv_smul_smul]
  have hThree (i : V) (p q : Sphere) : ∃ k : A, w i.1 k ≠ p ∧ w i.1 k ≠ q := by
    apply exists_marked_position_off_two_of_injective_triple (w i.1) i.1 _ p q
    rw [show w i.1 ∘ i.1 = (OnePoint.zeroOneInftyTriple ℂ : Fin 3 → Sphere) from funext (hTr i.1)]
    exact (OnePoint.zeroOneInftyTriple ℂ).2
  have hFull := exists_chart_separating_triple_of_limiting_representatives w
    (fun t => by
      rw [show w t ∘ t = (OnePoint.zeroOneInftyTriple ℂ : Fin 3 → Sphere) from funext (hTr t)]
      exact (OnePoint.zeroOneInftyTriple ℂ).2) W hW
  have hCollapse (i j : V) (hij : i ≠ j) (z : ℕ → Sphere) {z₀ : Sphere}
      (hz : Tendsto z atTop (𝓝 z₀)) (hne : z₀ ≠ a i j) :
      Tendsto (fun n => (G n i j : GL (Fin 2) ℂ) • z n) atTop (𝓝 (a j i)) := by
    apply tendsto_of_eventually_mapsTo_compact_off_exceptional _ _ hz hne
    intro K U hK hOutside hU
    filter_upwards [hContain i j hij K U hK hOutside hU] with n hn z hz
    exact hAct n i j z ▸ hn hz
  obtain ⟨σ, hσ, stable, hAvoid⟩ := exists_stableLimit_of_sphere_placements (X := X') A E
    (fun i => w i.1) a hEw hMark hBranch hCompat hThree hFull G hRead hCollapse
  exact ⟨τ ∘ σ, hτ.comp hσ, stable, hAvoid⟩

end TranscendentalThurston
