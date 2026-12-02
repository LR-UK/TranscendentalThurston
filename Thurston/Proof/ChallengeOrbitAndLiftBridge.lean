module

public import Thurston.Proof.PublicDefinitions
public import Thurston.PartialMap.PostsingularSet
public import Thurston.PartialMap.ClosedLiftHomotopy
public import Thurston.PartialMap.IterateFactor
public import Thurston.Teichmuller.Isotopy
public import Thurston.Topology.OrientedSphereMarkings

@[expose] public section

/-! # Partial iteration in the challenge coordinates -/

open Set Function SurfaceDynamics
namespace TranscendentalThurston

variable {S : Type*} [TopologicalSpace S]

theorem isotopicRel_iff (A : Set S) (h : S ≃ₜ S) :
    IsotopicRel A h ↔ Thurston.IsotopicToIdRel A h :=
  Iff.rfl

theorem positiveSphereHomeomorph_iff (h : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    PositiveSphereHomeomorph h ↔ Thurston.PositiveSphereHomeomorph h :=
  Iff.rfl

/-- Restrict the ambient function to its prescribed open domain. -/
def asLocalMap (Ω : TopologicalSpace.Opens S) (f : S → S) : LocalMap S :=
  ⟨Ω, fun x => f x⟩

@[simp]
theorem asLocalMap_singularValues (Ω : TopologicalSpace.Opens S) (f : S → S) :
    (asLocalMap Ω f).singularValues = singularValues Ω f :=
  rfl

/-- A defined partial iterate agrees with the ambient iterate, and all
earlier points lie in the source. -/
theorem asLocalMap_iterate_eq_some_iff (Ω : TopologicalSpace.Opens S) (f : S → S)
    (n : ℕ) (x y : S) :
    (asLocalMap Ω f).iterate n x = some y ↔
      (∀ j < n, f^[j] x ∈ (Ω : Set S)) ∧ f^[n] x = y := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    by_cases hx : x ∈ (Ω : Set S)
    · rw [(asLocalMap Ω f).iterate_succ n x hx]
      change (asLocalMap Ω f).iterate n (f x) = some y ↔
        (∀ j < n + 1, f^[j] x ∈ (Ω : Set S)) ∧ f^[n + 1] x = y
      rw [ih, Function.iterate_succ_apply]
      constructor
      · rintro ⟨h, hy⟩
        refine ⟨?_, hy⟩
        intro j hj
        cases j with
        | zero => exact hx
        | succ j =>
          rw [Function.iterate_succ_apply]
          exact h j (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨h, hy⟩
        refine ⟨fun j hj => ?_, hy⟩
        simpa only [Function.iterate_succ_apply] using h (j + 1) (Nat.succ_lt_succ hj)
    · constructor
      · intro h
        have hx' : x ∉ (asLocalMap Ω f).source := hx
        simp [LocalMap.iterate, LocalMap.step, hx'] at h
      · rintro ⟨h, _⟩
        exact (hx (h 0 (Nat.zero_lt_succ n))).elim

/-- The challenge marking is the same set as the native partial-orbit marking. -/
theorem asLocalMap_postsingularSet (Ω : TopologicalSpace.Opens S) (f : S → S) :
    (asLocalMap Ω f).postsingularSet = singularOrbitSet Ω f := by
  ext z
  simp only [LocalMap.postsingularSet, singularOrbitSet, mem_ofPred_eq,
    asLocalMap_singularValues, asLocalMap_iterate_eq_some_iff]


/-- The degree and projected loop are unchanged when a closed lift is
viewed in the one-step regular covering domain. -/
theorem closedLift_iff_exists_regularCircleLift
    (Ω : TopologicalSpace.Opens S) (f : S → S) (A : Set S)
    (γ β : C(Circle, ↥(Aᶜ : Set S))) (d : ℕ) :
    ClosedLift Ω f ((ContinuousMap.subtypeVal (Aᶜ : Set S)).comp γ)
      ((ContinuousMap.subtypeVal (Aᶜ : Set S)).comp β) d ↔
    ∃ L : Thurston.ClosedCircleLift ((asLocalMap Ω f).regularIterateMap A 1) β,
      L.degree = d ∧
        (ContinuousMap.subtypeVal ((asLocalMap Ω f).regularIterateDomain A 1)).comp L.loop =
          (ContinuousMap.subtypeVal (Aᶜ : Set S)).comp γ := by
  let F := asLocalMap Ω f
  have hfTotal (x : S) (hx : x ∈ (Ω : Set S)) : F.totalize x = f x := F.totalize_eq hx
  have hDomain (x : S) :
      x ∈ F.regularIterateDomain A 1 ↔ x ∈ (Ω : Set S) ∧ f x ∉ A := by
    change (x ∈ F.iterateDomain 1 ∧ F.totalize^[1] x ∉ A) ↔
      x ∈ (Ω : Set S) ∧ f x ∉ A
    rw [F.iterateDomain_one, Function.iterate_one]
    constructor <;> rintro ⟨hx, hn⟩ <;> exact ⟨hx, by simpa only [hfTotal x hx] using hn⟩
  constructor
  · rintro ⟨hd, hSimple, hProj⟩
    have hReg (z : Circle) : (γ z : S) ∈ F.regularIterateDomain A 1 := by
      refine (hDomain _).2 ⟨(hProj z).1, ?_⟩
      change f (γ z) ∉ A
      rw [show f (γ z) = (β (z ^ d) : S) from (hProj z).2]
      exact (β (z ^ d)).property
    let γ' : C(Circle, F.regularIterateDomain A 1) :=
      ⟨fun z => ⟨γ z, hReg z⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk hReg⟩
    refine ⟨⟨γ', ?_, d, hd, ?_⟩, rfl, ?_⟩
    · intro z w h
      exact hSimple (congrArg (fun x : F.regularIterateDomain A 1 => (x : S)) h)
    · intro z
      apply Subtype.ext
      change F.totalize^[1] (γ z : S) = (β (Thurston.circlePower (d : ℤ) z) : S)
      have hz : (γ z : S) ∈ (Ω : Set S) := (hProj z).1
      simpa [hfTotal _ hz, Thurston.circlePower] using (hProj z).2
    · ext z
      rfl
  · rintro ⟨L, rfl, hLoop⟩
    rw [← hLoop]
    refine ⟨L.degree_pos, ?_, fun z => ?_⟩
    · intro z w h
      exact L.simple (Subtype.ext h)
    · have hx := (hDomain _).1 (L.loop z).property
      refine ⟨hx.1, ?_⟩
      have hProj := congrArg Subtype.val (L.projection z)
      change F.totalize^[1] (L.loop z : S) =
        (β (Thurston.circlePower (L.degree : ℤ) z) : S) at hProj
      simpa [hfTotal _ hx.1, Thurston.circlePower] using hProj

end TranscendentalThurston


