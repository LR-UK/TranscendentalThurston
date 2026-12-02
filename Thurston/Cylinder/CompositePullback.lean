module

public import Thurston.Teichmuller.Descent
public import Thurston.PartialMap.SurfaceIterateCovering

@[expose] public section

/-! # The composite of marked representatives (Stage 5.2, step 1: the surface model)

Let `M 0, M 1, …, M k` be marked structures with `M (j+1)` a marked pullback of `M j` by `f`
(`IsPullbackChain`). In the paper's notation `M j = σ^j X_t`, the composite of the `k` marked
holomorphic representatives with target `M 0` and source `M k` is
`compMap f M k = φ₀ ∘ f^k ∘ φ_k⁻¹`.

* `compMap_succ`: `compMap (k+1) = compMap k ∘ pbMap`. This is one marked representative
  followed by the composite.
* `mdifferentiableAt_compMap`: the composite is holomorphic on `φ_k(D_k)`, the image of the domain
  of `f^k`.
* `isCoveringMap_compMap`: on `φ_k(D_k ∩ f^{-k}(S ∖ A))` it is a covering of `X ∖ φ₀(A)`. This
  transports `isCoveringMap_restrictPreimage_iterateMap_of_finite`. Removing the preimages of the
  zeros of `q` as well gives the regular covering locus `V` of the paper.
-/

universe u

open Set Topology SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] (f : LocalMap S)

/-- `M (j+1)` is a marked pullback of `M j` for every `j < k`. -/
def IsPullbackChain (M : ℕ → MarkedStructure S) (k : ℕ) : Prop :=
  ∀ j < k, IsMarkedPullback f (M j) (M (j + 1))

/-- **The composite of the `k` marked representatives** `φ₀ ∘ f^k ∘ φ_k⁻¹`. -/
def compMap (M : ℕ → MarkedStructure S) (k : ℕ) : (M k).carrier → (M 0).carrier :=
  (M 0).marking ∘ f.totalize^[k] ∘ (M k).marking.symm

variable {f}

theorem compMap_zero (M : ℕ → MarkedStructure S) : compMap f M 0 = id := by
  funext u; simp [compMap]

theorem compMap_succ (M : ℕ → MarkedStructure S) (k : ℕ) :
    compMap f M (k + 1) = compMap f M k ∘ pbMap f (M k) (M (k + 1)) := by
  funext u
  simp [compMap, pbMap, Function.iterate_succ_apply]

/-- **The composite is holomorphic on the image of the `k`-step domain.** -/
theorem mdifferentiableAt_compMap {M : ℕ → MarkedStructure S} {k : ℕ}
    (hc : IsPullbackChain f M k) (u : (M k).carrier)
    (hu : (M k).marking.symm u ∈ f.iterateDomain k) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (compMap f M k) u := by
  induction k with
  | zero => rw [compMap_zero]; exact mdifferentiableAt_id
  | succ k ih =>
    have hpb := hc k (Nat.lt_succ_self k)
    have hck : IsPullbackChain f M k := fun j hj => hc j (hj.trans (Nat.lt_succ_self k))
    obtain ⟨hsrc, hnext⟩ := f.mem_iterateDomain_succ.1 hu
    rw [compMap_succ]
    have hO : IsOpen ((M (k + 1)).marking '' (f.source : Set S)) :=
      (M (k + 1)).marking.isOpenMap _ f.source.isOpen
    have hmem : u ∈ (M (k + 1)).marking '' (f.source : Set S) :=
      ⟨_, hsrc, (M (k + 1)).marking.apply_symm_apply u⟩
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (pbMap f (M k) (M (k + 1))) u :=
      hpb.1.mdifferentiableAt (hO.mem_nhds hmem)
    have h2 := ih hck (pbMap f (M k) (M (k + 1)) u) (by
      simp only [pbMap, Function.comp_apply, Homeomorph.symm_apply_apply]
      exact hnext)
    exact h2.comp u h1

variable (f)

/-- The regular domain of the composite: `φ_k(D_k ∩ f^{-k}(S ∖ A))`. -/
def compDomain (A : Set S) (M : ℕ → MarkedStructure S) (k : ℕ) : Set (M k).carrier :=
  (M k).marking.symm ⁻¹' {x | x ∈ f.iterateDomain k ∧ f.totalize^[k] x ∉ A}

variable {f}

theorem mapsTo_compMap {A : Set S} (M : ℕ → MarkedStructure S) (k : ℕ) :
    MapsTo (compMap f M k) (compDomain f A M k) ((M 0).marking '' A)ᶜ := by
  rintro y hy ⟨a, ha, he⟩
  have e : a = f.totalize^[k] ((M k).marking.symm y) := (M 0).marking.injective he
  exact hy.2 (e ▸ ha)

/-- The regular domain, identified with `(f^k)⁻¹(S ∖ A)` inside `D_k`. -/
def compDomainEquiv {A : Set S} (M : ℕ → MarkedStructure S) (k : ℕ) :
    compDomain f A M k ≃ₜ ((f.iterateMap k) ⁻¹' Aᶜ) where
  toFun u := ⟨⟨(M k).marking.symm u, u.2.1⟩, u.2.2⟩
  invFun e := ⟨(M k).marking e.1.1, by
    refine ⟨?_, ?_⟩
    · simp only [Homeomorph.symm_apply_apply]; exact e.1.2
    · simp only [mem_preimage, Homeomorph.symm_apply_apply]; exact e.2⟩
  left_inv u := Subtype.ext (by simp)
  right_inv e := Subtype.ext (Subtype.ext (by simp))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (M k).marking.symm.continuous.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (M k).marking.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- **The composite is a covering of `X ∖ φ₀(A)`** on its regular domain. -/
theorem isCoveringMap_compMap [T2Space S] {A : Set S} (hAfin : A.Finite)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (M : ℕ → MarkedStructure S) (k : ℕ) :
    IsCoveringMap (MapsTo.restrict (compMap f M k) (compDomain f A M k) _
      (mapsTo_compMap M k)) := by
  have h := ((f.isCoveringMap_restrictPreimage_iterateMap_of_finite hAfin hf hsing hA k
    ).comp_homeomorph (compDomainEquiv M k)).homeomorph_comp (complEquiv (M 0) A)
  convert h using 1
  funext u
  apply Subtype.ext
  rfl

end Thurston
