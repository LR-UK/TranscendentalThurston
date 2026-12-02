module

public import Thurston.Levy.SphereTripleLimits
public import Thurston.Levy.SphereRootedDegeneration
public import Thurston.Levy.TripleSeparation
public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul

@[expose] public section

/-! # Compact placements in the limits of marked triple normalisations -/

open Set Filter Topology Function
open scoped Matrix MatrixGroups

noncomputable section
namespace Thurston

/-- Among the triple-normalised limiting sphere charts, choose one for
each marked partition and place compact subsets of their cores disjointly
along a common subsequence. Each chart retains its three distinct marked
positions. -/
theorem exists_subseq_sphere_triple_core_placement
    {J T : Type*} [Finite J] [Finite T]
    (x : ℕ → J → OnePoint ℂ) (hx : ∀ n, Injective (x n)) (trip : T → Fin 3 ↪ J) :
    ∃ (g : ℕ → T → PSL(2, ℂ)) (σ : ℕ → ℕ) (w : T → J → OnePoint ℂ) (W : Finset T)
      (a : (↥(W : Set T)) → (↥(W : Set T)) → OnePoint ℂ),
      StrictMono σ ∧
      (∀ t, ∃ v ∈ W, (limitingPartitionSetoid w).r t v) ∧
      (∀ t ∈ W, ∀ v ∈ W, (limitingPartitionSetoid w).r t v → t = v) ∧
      (∀ t j, Tendsto (fun n => g (σ n) t • x (σ n) j) atTop (𝓝 (w t j))) ∧
      (∀ t i, w t (trip t i) = (OnePoint.zeroOneInftyTriple ℂ : Fin 3 → OnePoint ℂ) i) ∧
      (∀ i j, i ≠ j → a i j ∈ range (w i.1)) ∧
      (∀ i j, i ≠ j → (sphereAttachmentBlock (fun v => w v.1) a i j)ᶜ ⊆
        sphereAttachmentBlock (fun v => w v.1) a j i) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → a j i ≠ a j k → a k i = a k j) ∧
      (∀ i j, i ≠ j → ∀ (K U : Set (OnePoint ℂ)), IsCompact K → a i j ∉ K →
        U ∈ 𝓝 (a j i) → ∀ᶠ n in atTop,
          MapsTo (fun z => (g (σ n) j.1 * (g (σ n) i.1)⁻¹) • z) K U) ∧
      ∀ (K : (↥(W : Set T)) → Set (OnePoint ℂ)), (∀ i, IsCompact (K i)) →
        (∀ i, Disjoint (K i) (range (w i.1))) →
        ∀ᶠ n in atTop, Pairwise fun i j : (↥(W : Set T)) =>
          Disjoint ((fun z => (g (σ n) i.1)⁻¹ • z) '' K i)
            ((fun z => (g (σ n) j.1)⁻¹ • z) '' K j) := by
  obtain ⟨g, σ, w, hσ, -, hlim, htr⟩ := exists_common_subseq_of_sphere_triple_normalisations x hx trip
  obtain ⟨W, hW, hWu⟩ := exists_finset_representatives_of_limiting_partitions w
  let V := ↥(W : Set T)
  let H (n : ℕ) (i : V) := Homeomorph.smul (α := OnePoint ℂ) (g (σ n) i.1)⁻¹
  have hLift (n : ℕ) (i j : V) : ∃ A : SL(2, ℂ),
      (A : PSL(2, ℂ)) = g (σ n) j.1 * (g (σ n) i.1)⁻¹ :=
    QuotientGroup.mk_surjective _
  choose C hC using hLift
  have hact (n : ℕ) (i j : V) (z : OnePoint ℂ) :
      (C n i j : GL (Fin 2) ℂ) • z = (g (σ n) j.1 * (g (σ n) i.1)⁻¹) • z := by
    rw [← OnePoint.pslMk_smul, hC n i j]
  let y (n : ℕ) (i : V) (k : J) := g (σ n) i.1 • x (σ n) k
  have hH (n : ℕ) (i j : V) (z : OnePoint ℂ) :
      H n j ((C n i j : GL (Fin 2) ℂ) • z) = H n i z := by
    change (g (σ n) j.1)⁻¹ • ((C n i j : GL (Fin 2) ℂ) • z) = _
    rw [hact, mul_smul, inv_smul_smul]
    rfl
  have hy (n : ℕ) (i j : V) (k : J) :
      (C n i j : GL (Fin 2) ℂ) • y n i k = y n j k := by
    rw [hact, mul_smul]
    simp only [y, inv_smul_smul]
  have hthree (i : V) (s t : OnePoint ℂ) : ∃ k : J, w i.1 k ≠ s ∧ w i.1 k ≠ t := by
    apply exists_marked_position_off_two_of_injective_triple (w i.1) (trip i.1) _ s t
    rw [show w i.1 ∘ trip i.1 = (OnePoint.zeroOneInftyTriple ℂ : Fin 3 → OnePoint ℂ) from funext (htr i.1)]
    exact (OnePoint.zeroOneInftyTriple ℂ).2
  obtain ⟨τ, a, hτ, hmark, hblock, hcomp, hcontain, hplace⟩ :=
    exists_subseq_sphere_marked_attachments_and_placement
      H C y (fun i => w i.1) hH hy (fun i k => hlim i.1 k)
      (fun i j hne h => hne (Subtype.ext (hWu i.1 i.2 j.1 j.2 h))) hthree
  refine ⟨g, σ ∘ τ, w, W, a, hσ.comp hτ, hW, hWu,
    fun t j => (hlim t j).comp hτ.tendsto_atTop, htr, hmark, hblock, hcomp, ?_, hplace⟩
  intro i j hij K U hK ha hU
  have he (n : ℕ) (z : OnePoint ℂ) :
      (H (τ n) j).symm (H (τ n) i z) =
        (g (σ (τ n)) j.1 * (g (σ (τ n)) i.1)⁻¹) • z := by
    apply (H (τ n) j).injective
    rw [Homeomorph.apply_symm_apply]
    exact (hH (τ n) i j z).symm.trans (congrArg (H (τ n) j) (hact (τ n) i j z))
  simpa only [he, Function.comp_apply] using hcontain i j hij K U hK ha hU

end Thurston
