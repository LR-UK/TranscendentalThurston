module

public import Thurston.Modulus.CurveModulus
public import Thurston.MS.LocalInverse

@[expose] public section

/-! # The holomorphic transition between two embedded annuli -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold

noncomputable section
namespace Thurston.ConfAnnulus

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) 1 X]

private theorem localInverse (B : ConfAnnulus X) {w : ℂ} (hw : w ∈ B.dom) :
    ∃ s : X → ℂ, (∀ᶠ x in 𝓝 (B.e w), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s x) ∧
      (∀ᶠ x in 𝓝 (B.e w), s x ∈ B.dom ∧ B.e (s x) = x) := by
  have ho : IsOpen B.dom := isOpen_annulus _ _
  have hdom : ∀ᶠ z in 𝓝 w, z ∈ B.dom := ho.mem_nhds hw
  obtain ⟨s, hd, hl, hr⟩ := MS.exists_holomorphic_localInverse
    (g := B.e) (u := w) (hdom.mono fun z hz => B.holo z hz)
    ⟨B.dom, ho.mem_nhds hw, B.inj⟩
  have hs : s (B.e w) = w := hl.self_of_nhds
  have hcont := hd.self_of_nhds.continuousAt
  have hmem : ∀ᶠ x in 𝓝 (B.e w), s x ∈ B.dom :=
    hcont.eventually (ho.mem_nhds (hs.symm ▸ hw))
  exact ⟨s, hd, hmem.and hr⟩

/-- The range of an embedded conformal annulus is open. -/
theorem isOpen_image_dom (B : ConfAnnulus X) : IsOpen (B.e '' B.dom) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨s, -, hs⟩ := B.localInverse hw
  exact hs.mono fun x hx => ⟨s x, hx.1, hx.2⟩

/-- The part of one annulus whose image lies in the other. -/
def overlap (A B : ConfAnnulus X) : Set ℂ :=
  A.dom ∩ A.e ⁻¹' (B.e '' B.dom)

theorem isOpen_overlap (A B : ConfAnnulus X) : IsOpen (A.overlap B) := by
  exact A.continuousOn_e.isOpen_inter_preimage (isOpen_annulus _ _) B.isOpen_image_dom

/-- Coordinates in the second annulus, as a function on the overlap. -/
def transition (A B : ConfAnnulus X) : ℂ → ℂ :=
  invFunOn B.e B.dom ∘ A.e

omit [IsManifold 𝓘(ℂ) 1 X] in
theorem transition_mem {A B : ConfAnnulus X} {z : ℂ} (hz : z ∈ A.overlap B) :
    A.transition B z ∈ B.dom := invFunOn_mem hz.2

omit [IsManifold 𝓘(ℂ) 1 X] in
theorem transition_apply {A B : ConfAnnulus X} {z : ℂ} (hz : z ∈ A.overlap B) :
    B.e (A.transition B z) = A.e z :=
  (show SurjOn B.e B.dom (B.e '' B.dom) from fun _ h => h).rightInvOn_invFunOn hz.2

omit [IsManifold 𝓘(ℂ) 1 X] in
theorem transition_injOn (A B : ConfAnnulus X) : InjOn (A.transition B) (A.overlap B) :=
  fun _ hz _ hw h => A.inj hz.1 hw.1
    ((transition_apply hz).symm.trans ((congrArg B.e h).trans (transition_apply hw)))

theorem differentiableAt_transition {A B : ConfAnnulus X} {z : ℂ} (hz : z ∈ A.overlap B) :
    DifferentiableAt ℂ (A.transition B) z := by
  obtain ⟨w, hw, he⟩ := hz.2
  obtain ⟨s, hd, hs⟩ := B.localInverse hw
  rw [he] at hd hs
  have hA := A.holo z hz.1
  have hcomp := hd.self_of_nhds.comp z hA
  have hev : s ∘ A.e =ᶠ[𝓝 z] A.transition B := by
    filter_upwards [(A.isOpen_overlap B).mem_nhds hz, hA.continuousAt.eventually hs] with x hx hxs
    exact B.inj hxs.1 (transition_mem hx) (hxs.2.trans (transition_apply hx).symm)
  exact (mdifferentiableAt_iff_differentiableAt.1 hcomp).congr_of_eventuallyEq hev.symm

end Thurston.ConfAnnulus
