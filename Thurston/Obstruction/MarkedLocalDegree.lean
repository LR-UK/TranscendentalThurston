module

public import Thurston.Obstruction.UnramifiedPreimageSets
public import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
public import TauCeti.Analysis.Complex.RiemannSurface.Degree

@[expose] public section

/-! # Local degree and unramified preimages in the pulled-back markings -/

open Set Function TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- A target homeomorphism preserves the local power in a topological
branched-cover chart. -/
theorem localPowerAt_postcomp_homeomorph {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {x : X} {d : ℕ} (h : IsLocalPowerAt f x d) (a : Y ≃ₜ Z) :
    IsLocalPowerAt (a ∘ f) x d := by
  obtain ⟨φ, ψ, hx, hmap, hφ, hψ, hpow⟩ := isLocalPowerAt_iff.1 h
  let E := a.symm.toOpenPartialHomeomorph.trans ψ
  have hE : E.source = a.symm ⁻¹' ψ.source := by simp [E]
  refine isLocalPowerAt_iff.2 ⟨φ, E, hx, fun y hy => ?_, hφ, ?_, fun z hz => ?_⟩
  · rw [hE]
    change a.symm (a (f y)) ∈ ψ.source
    rw [a.symm_apply_apply]
    exact hmap hy
  · change ψ (a.symm (a (f x))) = 0
    rw [a.symm_apply_apply, hψ]
  · change ψ (a.symm (a (f (φ.symm z)))) = z ^ d
    rw [a.symm_apply_apply]
    exact hpow z hz

/-- The local multiplicity in the holomorphic pullback is the local
topological degree of the original marked map. -/
theorem localMultiplicity_eq_of_marked_localPower
    {S T X Y : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    {f : S → T} (α : T ≃ₜ Y) (β : S ≃ₜ X) (g : FiniteHolomorphicMap X Y)
    (hEq : ∀ z, g (β z) = α (f z)) {x : S} {d : ℕ} (h : IsLocalPowerAt f x d) :
    localMultiplicity g (β x) = d := by
  have hTop : IsLocalPowerAt (α ∘ f) (β.symm (β x)) d := by
    rw [β.symm_apply_apply]
    exact localPowerAt_postcomp_homeomorph h α
  have hx := hTop.comp_homeomorph β.symm
  have he : (α ∘ f) ∘ β.symm = g := by
    funext y
    change α (f (β.symm y)) = g y
    rw [← hEq, β.apply_symm_apply]
  rw [he] at hx
  exact (isLocalPowerAt_localMultiplicity (Filter.Eventually.of_forall g.holomorphic)
    (g.not_eventuallyConst (β x))).unique hx

private theorem exists_openPartialHomeomorph_of_localPower_one
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} (h : IsLocalPowerAt f x 1) :
    ∃ E : OpenPartialHomeomorph X Y, x ∈ E.source ∧ EqOn f E E.source := by
  obtain ⟨φ, ψ, hx, hmap, hφ, hψ, hpow⟩ := isLocalPowerAt_iff.1 h
  let E := φ.trans ψ.symm
  have hE : E.source = φ.source ∩ φ ⁻¹' ψ.target := rfl
  refine ⟨E, ?_, fun y hy => ?_⟩
  · rw [hE]
    exact ⟨hx, by change φ x ∈ ψ.target; rw [hφ, ← hψ]; exact ψ.map_source (hmap hx)⟩
  · have hy' : y ∈ φ.source := (hE ▸ hy).1
    have he := hpow (φ y) (φ.map_source hy')
    rw [φ.left_inv hy', pow_one] at he
    change f y = ψ.symm (φ y)
    rw [← he, ψ.left_inv (hmap hy')]

/-- A chain all of whose steps have local degree one is unramified
for the actual iterate of the topological map. -/
theorem exists_openPartialHomeomorph_of_unramifiedAlong
    {X : Type*} [TopologicalSpace X] {f : X → X} {e : X → ℕ}
    (h : ∀ x, IsLocalPowerAt f x (e x)) {n : ℕ} {x : X} (hx : UnramifiedAlong f e n x) :
    ∃ E : OpenPartialHomeomorph X X, x ∈ E.source ∧ EqOn (f^[n]) E E.source := by
  induction n generalizing x with
  | zero => exact ⟨(Homeomorph.refl X).toOpenPartialHomeomorph, mem_univ x, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ : e x = 1 ∧ UnramifiedAlong f e n (f x) := hx
    have hloc := h x
    rw [h₁] at hloc
    obtain ⟨A, hxA, hA⟩ := exists_openPartialHomeomorph_of_localPower_one hloc
    obtain ⟨B, hxB, hB⟩ := ih h₂
    refine ⟨A.trans B, ⟨hxA, ?_⟩, ?_⟩
    · change A x ∈ B.source
      rwa [← hA hxA]
    · intro y hy
      rw [Function.iterate_succ_apply, OpenPartialHomeomorph.trans_apply, hA hy.1]
      exact hB hy.2

/-- A germ given by an open partial homeomorphism has local degree one. -/
theorem localPowerAt_one_of_eqOn_openPartialHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {f : X → Y} {x : X} (E : OpenPartialHomeomorph X Y) (hx : x ∈ E.source)
    (h : EqOn f E E.source) : IsLocalPowerAt f x 1 := by
  let c := chartAt ℂ (f x)
  let ψ := c.trans (Homeomorph.addRight (-c (f x))).toOpenPartialHomeomorph
  have hψ : ψ.source = c.source := by simp [ψ]
  let φ := E.trans ψ
  have hφ : φ.source = E.source ∩ E ⁻¹' ψ.source := rfl
  have hxψ : f x ∈ ψ.source := hψ.symm ▸ mem_chart_source ℂ (f x)
  have hψx : ψ (f x) = 0 := by simp [ψ]
  have hxφ : x ∈ φ.source := by
    rw [hφ]
    refine ⟨hx, ?_⟩
    change E x ∈ ψ.source
    rwa [← h hx]
  refine isLocalPowerAt_iff.2 ⟨φ, ψ, hxφ, fun z hz => ?_, ?_, hψx, fun w hw => ?_⟩
  · have hz' := hφ ▸ hz
    rw [h hz'.1]
    exact hz'.2
  · change ψ (E x) = 0
    rw [← h hx, hψx]
  · have hz : φ.symm w ∈ φ.source := φ.map_target hw
    have hzE := (hφ ▸ hz).1
    rw [h hzE, pow_one]
    exact φ.right_inv hw

/-- An unramified preimage in the original topological iterate remains
unramified in its holomorphic representative between marked spheres. -/
theorem localMultiplicity_one_of_unramified_marked_iterate
    {S X Y : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    {f : S → S} {e : S → ℕ} (h : ∀ x, IsLocalPowerAt f x (e x))
    (α : S ≃ₜ Y) (β : S ≃ₜ X) (g : FiniteHolomorphicMap X Y)
    {n : ℕ} (hEq : ∀ z, g (β z) = α (f^[n] z)) {x : S} (hx : UnramifiedAlong f e n x) :
    localMultiplicity g (β x) = 1 := by
  obtain ⟨E, hxE, hE⟩ := exists_openPartialHomeomorph_of_unramifiedAlong h hx
  exact localMultiplicity_eq_of_marked_localPower α β g hEq
    (localPowerAt_one_of_eqOn_openPartialHomeomorph E hxE hE)

end Thurston
