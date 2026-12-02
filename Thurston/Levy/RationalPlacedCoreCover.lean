module

public import Thurston.Levy.PlacedCapCoreInterior
public import Mathlib.Topology.Covering.Basic

@[expose] public section

/-! # The finite covering between two placed cores -/

open Set Function Topology
noncomputable section
namespace Thurston

/-- A compatible placement identifies the covering between the
reference cores with the covering of their actual interiors. Its image
is exactly the regular interior of the upper placed core. -/
theorem exists_covering_of_compatible_placed_core_interiors
    {S X Y : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {A K L : Set S} {K₀ L₀ : Set X} {K₁ L₁ : Set Y}
    (hKL : K₀ ⊆ interior L₀) (hKL' : K₁ ⊆ interior L₁)
    (J₀ : C(L₀, S)) (J₁ : C(L₁, S)) (hJ₀ : Injective J₀) (hJ₁ : Injective J₁)
    (hA₀ : ∀ x : L₀, J₀ x ∈ Aᶜ) (hA₁ : ∀ x : L₁, J₁ x ∈ Aᶜ)
    (hK : K = J₀ '' ((Subtype.val : L₀ → X) ⁻¹' K₀))
    (hL : L = J₁ '' ((Subtype.val : L₁ → Y) ⁻¹' K₁))
    (p : Y → X) (hp : IsCoveringMap p) (hPre : p ⁻¹' K₀ = K₁)
    (hPreInt : p ⁻¹' interior K₀ = interior K₁)
    (f : S → S) (hBuf : MapsTo p L₁ L₀)
    (hComm : ∀ y : L₁, f (J₁ y) = J₀ ⟨p y, hBuf y.2⟩) :
    MapsTo f L K ∧
      ∃ (g : C(p ⁻¹' interior K₀, ↥(f ⁻¹' Aᶜ)))
        (q : (p ⁻¹' interior K₀) → ↥((Subtype.val : ↥(Aᶜ) → S) ⁻¹' interior K)),
        IsCoveringMap q ∧ Aᶜ.restrictPreimage f ∘ g = Subtype.val ∘ q ∧
        range g = Subtype.val ⁻¹' interior L := by
  subst K L
  obtain ⟨E₀, hE₀⟩ := exists_placed_core_interior_homeomorph hKL J₀ hJ₀ hA₀
  obtain ⟨E₁, hE₁⟩ := exists_placed_core_interior_homeomorph hKL' J₁ hJ₁ hA₁
  have hMap : MapsTo f (J₁ '' ((Subtype.val : L₁ → Y) ⁻¹' K₁))
      (J₀ '' ((Subtype.val : L₀ → X) ⁻¹' K₀)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : (y : Y) ∈ K₁ := hy
    have hpy : (y : Y) ∈ p ⁻¹' K₀ := hPre.symm ▸ hy'
    exact ⟨⟨p y, hBuf y.2⟩, hpy, (hComm y).symm⟩
  let q := E₀ ∘ (interior K₀).restrictPreimage p
  let E := (Homeomorph.setCongr hPreInt).trans E₁
  let g₀ : C(p ⁻¹' interior K₀, S) :=
    (ContinuousMap.subtypeVal Aᶜ).comp ((ContinuousMap.subtypeVal _).comp ⟨E, E.continuous⟩)
  have hEq (z : (p ⁻¹' interior K₀ : Set Y)) : f (g₀ z) = (q z : S) := by
    change f ((E₁ ⟨z, hPreInt ▸ z.2⟩ : ↥(Aᶜ)) : S) = ((E₀ ⟨p z, z.2⟩ : ↥(Aᶜ)) : S)
    rw [hE₀, hE₁]
    exact hComm _
  have hg (z : (p ⁻¹' interior K₀ : Set Y)) : g₀ z ∈ f ⁻¹' Aᶜ := by
    rw [mem_preimage, hEq]
    exact ((q z : ↥(Aᶜ)).2)
  let g : C(p ⁻¹' interior K₀, ↥(f ⁻¹' Aᶜ)) :=
    ⟨fun z => ⟨g₀ z, hg z⟩, g₀.continuous.subtype_mk hg⟩
  refine ⟨hMap, g, q, (hp.restrictPreimage _).homeomorph_comp E₀, ?_, ?_⟩
  · funext z
    exact Subtype.ext (hEq z)
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (E z).2
    · intro hx
      have hxA : (x : S) ∈ Aᶜ := by
        obtain ⟨z, -, hz⟩ := interior_subset hx
        rw [← hz]
        exact hA₁ z
      obtain ⟨z, hz⟩ := E.surjective ⟨⟨x, hxA⟩, hx⟩
      have hAeq := congrArg Subtype.val hz
      have hSeq := congrArg Subtype.val hAeq
      exact ⟨z, Subtype.ext hSeq⟩

end Thurston
