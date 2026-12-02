module

public import TauCeti.Topology.PunctureFilling

@[expose] public section

open Set Function Filter Metric Topology TauCeti

noncomputable section

namespace Thurston

local notation "𝔻" => Set.Elem (ball (0 : ℂ) 1)
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- Filling the punctured coordinate discs of a marked surface recovers
the original surface, with its original disc coordinates. -/
theorem exists_homeomorph_punctureFilling_of_discs
    {B : Type*} [TopologicalSpace B] [T2Space B] (A : Finset B)
    (e : A → 𝔻 → B) (he : ∀ i, IsOpenEmbedding (e i))
    (hCenter : ∀ i, e i ⟨0, mem_ball_self zero_lt_one⟩ = (i : B))
    (hSep : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) :
    ∃ (φ : A → 𝔻* → ↥((A : Set B)ᶜ)),
      (∀ i z, (φ i z : B) = e i (inclusion sdiff_subset z)) ∧
      ∃ H : PunctureFilling φ ≃ₜ B,
        (∀ x, H (PunctureFilling.incl φ x) = (x : B)) ∧
        ∀ i z, H (PunctureFilling.disc φ i z) = e i z := by
  classical
  let z₀ : 𝔻 := ⟨0, mem_ball_self zero_lt_one⟩
  have hAvoid (i : A) (z : 𝔻*) : e i (inclusion sdiff_subset z) ∉ (A : Set B) := by
    intro hz
    let j : A := ⟨_, hz⟩
    by_cases h : i = j
    · have heq : e i (inclusion sdiff_subset z) = e i z₀ := by
        rw [hCenter]
        exact (congrArg Subtype.val h).symm
      have hz₀ : (z : ℂ) = 0 :=
        congrArg (fun z : 𝔻 => (z : ℂ)) ((he i).injective heq)
      exact z.property.2 (mem_singleton_iff.2 hz₀)
    · apply (disjoint_left.1 (hSep h)) (mem_range_self (inclusion sdiff_subset z))
      exact ⟨z₀, hCenter j⟩
  let φ (i : A) (z : 𝔻*) : ↥((A : Set B)ᶜ) :=
    ⟨e i (inclusion sdiff_subset z), hAvoid i z⟩
  let F : PunctureFilling φ → B := PunctureFilling.extend Subtype.val Subtype.val
  have hIncl (x : ↥((A : Set B)ᶜ)) : F (PunctureFilling.incl φ x) = (x : B) :=
    PunctureFilling.extend_incl _ _ _
  have hFill (i : A) : F (PunctureFilling.center φ i) = (i : B) :=
    PunctureFilling.extend_center _ _ _
  have hDisc (i : A) (z : 𝔻) : F (PunctureFilling.disc φ i z) = e i z := by
    by_cases hz : (z : ℂ) = 0
    · have hs : z = z₀ := Subtype.ext hz
      subst z
      rw [show PunctureFilling.disc φ i z₀ = PunctureFilling.center φ i from
        PunctureFilling.disc_zero i, hFill, hCenter]
    · let w : 𝔻* := ⟨z, z.property, fun h => hz (mem_singleton_iff.1 h)⟩
      have heq : inclusion sdiff_subset w = z := Subtype.ext rfl
      rw [← heq, PunctureFilling.disc_inclusion, hIncl]
  have hContinuous : Continuous F := by
    apply PunctureFilling.continuous_iff.2
    refine ⟨?_, fun i => ?_⟩
    · have hEq : F ∘ PunctureFilling.incl φ = ((↑) : ↥((A : Set B)ᶜ) → B) := funext hIncl
      rw [hEq]
      exact continuous_subtype_val
    · have hEq : F ∘ PunctureFilling.disc φ i = e i := funext (hDisc i)
      rw [hEq]
      exact (he i).continuous
  have hInjective : Injective F := by
    intro a b hab
    induction a using PunctureFilling.induction with
    | incl x =>
      induction b using PunctureFilling.induction with
      | incl y =>
        exact congrArg (PunctureFilling.incl φ) (Subtype.ext ((hIncl x).symm.trans (hab.trans (hIncl y))))
      | center j =>
        have h : (x : B) = (j : B) := (hIncl x).symm.trans (hab.trans (hFill j))
        exact (x.property (h.symm ▸ j.property)).elim
    | center i =>
      induction b using PunctureFilling.induction with
      | incl y =>
        have h : (i : B) = (y : B) := (hFill i).symm.trans (hab.trans (hIncl y))
        exact (y.property (h ▸ i.property)).elim
      | center j =>
        exact congrArg (PunctureFilling.center φ) (Subtype.ext ((hFill i).symm.trans (hab.trans (hFill j))))
  have hSurjective : Surjective F := by
    intro x
    by_cases hx : x ∈ (A : Set B)
    · exact ⟨PunctureFilling.center φ ⟨x, hx⟩, hFill ⟨x, hx⟩⟩
    · exact ⟨PunctureFilling.incl φ ⟨x, hx⟩, hIncl ⟨x, hx⟩⟩
  have hOpen : IsOpenMap F := by
    intro U hU
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    induction x using PunctureFilling.induction with
    | incl x =>
      have hO : IsOpen (Subtype.val '' (PunctureFilling.incl φ ⁻¹' U)) :=
        A.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _
          (hU.preimage PunctureFilling.continuous_incl)
      rw [hIncl]
      apply mem_of_superset (hO.mem_nhds (mem_image_of_mem _ hx))
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hw, hIncl w⟩
    | center i =>
      have hx₀ : PunctureFilling.disc φ i z₀ ∈ U := by
        rwa [show PunctureFilling.disc φ i z₀ = PunctureFilling.center φ i from
          PunctureFilling.disc_zero i]
      have hO : IsOpen (e i '' (PunctureFilling.disc φ i ⁻¹' U)) :=
        (he i).isOpenMap _ (hU.preimage (PunctureFilling.continuous_disc i))
      rw [hFill, ← hCenter i]
      apply mem_of_superset (hO.mem_nhds (mem_image_of_mem _ hx₀))
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hw, hDisc i w⟩
  let H := (Equiv.ofBijective F ⟨hInjective, hSurjective⟩).toHomeomorphOfContinuousOpen hContinuous hOpen
  exact ⟨φ, fun _ _ => rfl, H, hIncl, hDisc⟩

end Thurston

