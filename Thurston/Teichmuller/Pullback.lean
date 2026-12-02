module

public import Thurston.Teichmuller.Marked
public import Thurston.Donor.LocalMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

@[expose] public section

/-! # The marked pullback and the lifting of marking isotopies

§2 of the manuscript defines the canonical marked pullback `σ`: "for a marking `φ` of `X` the
marking `ψ` of `σX` makes `φ ∘ f ∘ ψ⁻¹` holomorphic and is conformal almost everywhere on the
exterior". `IsMarkedPullback f m m'` is this relation between marked structures `m = (X, φ)` and
`m' = (X', ψ)`. Here `f ∘ ψ⁻¹` is read on `ψ(W)`, through the total extension `f.totalize`, whose
values off `W` play no role.

To show that `σ` is well defined on `Teich(S, A)`, the manuscript lifts a marking isotopy through
the regular covering, starting at the identity. This file proves the topological part of that
step. Write `W_reg = W ∖ f⁻¹(A)`, as the subtype `f.map ⁻¹' Aᶜ` of the source.

* `liftIsotopy`: an ambient isotopy `Φ_t` of `S` fixing `A` pointwise lifts through the covering
  `f : W_reg → S ∖ A` to a homotopy `L_t` of `W_reg` with `L_0 = id` and `f ∘ L_t = Φ_t ∘ f`.
* `liftIsotopy_symm_apply_apply`, `liftIsotopy_apply_symm_apply`: the lift of `Φ⁻¹` inverts `L_t`
  at every time, by uniqueness of lifts of constant paths.
* `liftSlice Φ t : W_reg ≃ₜ W_reg`: every time slice of the lift is a homeomorphism.

The analytic part of the argument (extension by the identity off the regular domain, and the
conformality of the resulting change of marking) is planned in `docs/SECTION2-DESCENT.md`.
-/

universe u

open Set TauCeti unitInterval SurfaceDynamics
open scoped Manifold ContDiff

namespace Thurston

/-- `m' = (X', ψ)` is a marked pullback of `m = (X, φ)` under `f`: the map `φ ∘ f ∘ ψ⁻¹` is
holomorphic on `ψ(W)`, and `ψ` is conformal almost everywhere on `S ∖ W`. -/
def IsMarkedPullback {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] (f : LocalMap S)
    (m m' : MarkedStructure S) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (m.marking ∘ f.totalize ∘ m'.marking.symm)
      (m'.marking '' (f.source : Set S)) ∧
    IsConformalAEOn m'.marking (f.source : Set S)ᶜ

section Lift

variable {S : Type u} [TopologicalSpace S] (f : LocalMap S) {A : Set S}
  (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)

/-- The regular part of `f` is a covering of `S ∖ A`. -/
theorem isCoveringMap_regular (hsing : f.singularValues ⊆ A) :
    IsCoveringMap ((Aᶜ).restrictPreimage f.map) :=
  f.isCoveringMap_restrictPreimage_regular Aᶜ fun _ hy => by
    by_contra h
    exact hy (hsing h)

/-- The isotopy `Φ_t ∘ f` on `W_reg`, as a homotopy into `S ∖ A`. -/
noncomputable def isotopyAlong (Φ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) :
    C(I × (f.map ⁻¹' Aᶜ), (Aᶜ : Set S)) :=
  ⟨fun p => ⟨Φ.toContinuousMap (p.1, f.map p.2), apply_not_mem_of_fixes hΦA p.1 p.2.2⟩,
    (Φ.toContinuousMap.continuous.comp (continuous_fst.prodMk
      (hf.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩

theorem isotopyAlong_zero (Φ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) (e : f.map ⁻¹' Aᶜ) :
    isotopyAlong f hf Φ hΦA (0, e) = (Aᶜ).restrictPreimage f.map (ContinuousMap.id _ e) :=
  Subtype.ext (Φ.map_zero_left (f.map e))

/-- **The lift of a marking isotopy** through the regular covering, starting at the identity. -/
noncomputable def liftIsotopy (Φ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) :
    C(I × (f.map ⁻¹' Aᶜ), f.map ⁻¹' Aᶜ) :=
  (isCoveringMap_regular f hsing).liftHomotopy (isotopyAlong f hf Φ hΦA) (ContinuousMap.id _)
    (isotopyAlong_zero f hf Φ hΦA)

theorem liftIsotopy_zero (Φ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) (e : f.map ⁻¹' Aᶜ) :
    liftIsotopy f hf hsing Φ hΦA (0, e) = e :=
  (isCoveringMap_regular f hsing).liftHomotopy_zero _ _ _ e

/-- The lift covers the isotopy: `f ∘ L_t = Φ_t ∘ f`. -/
theorem map_liftIsotopy (Φ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) (t : I) (e : f.map ⁻¹' Aᶜ) :
    f.map (liftIsotopy f hf hsing Φ hΦA (t, e)) = Φ.toContinuousMap (t, f.map e) :=
  congrArg Subtype.val
    (congrFun ((isCoveringMap_regular f hsing).liftHomotopy_lifts _ _
      (isotopyAlong_zero f hf Φ hΦA)) (t, e))

include hf hsing in
/-- **Lifting a marking isotopy through the regular covering** (existence form). -/
theorem exists_lift_isotopy (Φ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) :
    ∃ L : C(I × (f.map ⁻¹' Aᶜ), f.map ⁻¹' Aᶜ), (∀ e, L (0, e) = e) ∧
      ∀ t e, f.map (L (t, e)) = Φ.toContinuousMap (t, f.map e) :=
  ⟨liftIsotopy f hf hsing Φ hΦA, liftIsotopy_zero f hf hsing Φ hΦA,
    map_liftIsotopy f hf hsing Φ hΦA⟩

/-- Two lifts that cover mutually inverse isotopies compose to the identity: for each `e`, the path
`s ↦ M_s (L_s e)` lifts the constant path at `f e` and starts at `e`, so it is constant. -/
theorem liftIsotopy_comp_eq_self (Φ Ψ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a)
    (hΨA : ∀ t : I, ∀ a ∈ A, Ψ.toContinuousMap (t, a) = a)
    (hinv : ∀ (t : I) (y : S), Ψ.toContinuousMap (t, Φ.toContinuousMap (t, y)) = y)
    (t : I) (e : f.map ⁻¹' Aᶜ) :
    liftIsotopy f hf hsing Ψ hΨA (t, liftIsotopy f hf hsing Φ hΦA (t, e)) = e := by
  set L := liftIsotopy f hf hsing Φ hΦA
  set M := liftIsotopy f hf hsing Ψ hΨA
  let g : I → f.map ⁻¹' Aᶜ := fun s => M (s, L (s, e))
  have hg : Continuous g :=
    M.continuous.comp (continuous_id.prodMk (L.continuous.comp (continuous_id.prodMk
      continuous_const)))
  have hp : ∀ s, (Aᶜ).restrictPreimage f.map (g s) = (Aᶜ).restrictPreimage f.map e := by
    intro s
    apply Subtype.ext
    change f.map (M (s, L (s, e))) = f.map e
    rw [map_liftIsotopy, map_liftIsotopy, hinv]
  have hconst := (isCoveringMap_regular f hsing).const_of_comp hg
    (fun s s' => (hp s).trans (hp s').symm) t 0
  change g t = e
  rw [hconst]
  change M (0, L (0, e)) = e
  rw [liftIsotopy_zero, liftIsotopy_zero]

/-- The lift of `Φ⁻¹` is a left inverse of the lift of `Φ` at every time. -/
theorem liftIsotopy_symm_apply_apply (Φ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) (t : I) (e : f.map ⁻¹' Aᶜ) :
    liftIsotopy f hf hsing Φ.symm (symm_fixes hΦA) (t, liftIsotopy f hf hsing Φ hΦA (t, e)) =
      e :=
  liftIsotopy_comp_eq_self f hf hsing Φ Φ.symm hΦA (symm_fixes hΦA)
    (fun t y => Φ.symm_apply_apply_slice t y) t e

/-- The lift of `Φ⁻¹` is a right inverse of the lift of `Φ` at every time. -/
theorem liftIsotopy_apply_symm_apply (Φ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) (t : I) (e : f.map ⁻¹' Aᶜ) :
    liftIsotopy f hf hsing Φ hΦA (t, liftIsotopy f hf hsing Φ.symm (symm_fixes hΦA) (t, e)) =
      e :=
  liftIsotopy_comp_eq_self f hf hsing Φ.symm Φ (symm_fixes hΦA) hΦA
    (fun t y => Φ.apply_symm_apply_slice t y) t e

/-- **Every time slice of the lifted isotopy is a homeomorphism of `W_reg`.** Its inverse is the
corresponding slice of the lift of `Φ⁻¹`. -/
noncomputable def liftSlice (Φ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) (t : I) :
    (f.map ⁻¹' Aᶜ) ≃ₜ (f.map ⁻¹' Aᶜ) where
  toFun e := liftIsotopy f hf hsing Φ hΦA (t, e)
  invFun e := liftIsotopy f hf hsing Φ.symm (symm_fixes hΦA) (t, e)
  left_inv e := liftIsotopy_symm_apply_apply f hf hsing Φ hΦA t e
  right_inv e := liftIsotopy_apply_symm_apply f hf hsing Φ hΦA t e
  continuous_toFun := (liftIsotopy f hf hsing Φ hΦA).continuous.comp
    (continuous_const.prodMk continuous_id)
  continuous_invFun := (liftIsotopy f hf hsing Φ.symm (symm_fixes hΦA)).continuous.comp
    (continuous_const.prodMk continuous_id)

theorem liftSlice_apply (Φ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) (t : I) (e : f.map ⁻¹' Aᶜ) :
    liftSlice f hf hsing Φ hΦA t e = liftIsotopy f hf hsing Φ hΦA (t, e) := rfl

/-- The slice at time `0` is the identity. -/
theorem liftSlice_zero (Φ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) (e : f.map ⁻¹' Aᶜ) :
    liftSlice f hf hsing Φ hΦA 0 e = e :=
  liftIsotopy_zero f hf hsing Φ hΦA e

/-- Each slice covers the corresponding slice of the isotopy: `f ∘ L_t = Φ_t ∘ f`. -/
theorem map_liftSlice (Φ : AmbientIsotopy S)
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) (t : I) (e : f.map ⁻¹' Aᶜ) :
    f.map (liftSlice f hf hsing Φ hΦA t e) = Φ.toContinuousMap (t, f.map e) :=
  map_liftIsotopy f hf hsing Φ hΦA t e

end Lift

end Thurston
