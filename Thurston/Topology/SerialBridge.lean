module

public import Thurston.Modulus.SerialFamily
public import LiZhongQC.Lemmas.S32wSymmExtPunctured

@[expose] public section

/-! # Annuli in an open subsurface (band route A, M2)

Let `U ⊆ X` be open. An embedded annulus of `X` whose image lies in `U` is an embedded annulus of
`U` with the same modulus (`ConfAnnulus.toOpens`). Its core is the restricted core loop
(`toOpens_core`).

* `codRestrictOpens`, `mdifferentiableAt_codRestrictOpens`: restricting the codomain of a
  holomorphic map to an open subset keeps it holomorphic. The charts of `U` are restrictions of
  those of `X` (`s32w_opens_chart_facts`).
-/

open Set Filter Topology TopologicalSpace LiZhongQC
open scoped Manifold

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Codomain restriction of `f : ℂ → X` to an open subset `U` (junk value `y₀`). -/
def codRestrictOpens (U : Opens X) (f : ℂ → X) (y₀ : U) : ℂ → U := by
  classical
  exact fun z => if h : f z ∈ U then ⟨f z, h⟩ else y₀

theorem val_codRestrictOpens {U : Opens X} {f : ℂ → X} {y₀ : U} {z : ℂ} (h : f z ∈ U) :
    (codRestrictOpens U f y₀ z : X) = f z := by
  simp [codRestrictOpens, h]

/-- **Codomain restriction to an open subset keeps holomorphy.** -/
theorem mdifferentiableAt_codRestrictOpens {U : Opens X} {f : ℂ → X} (y₀ : U) {W : Set ℂ}
    (hWo : IsOpen W) (hWU : ∀ z ∈ W, f z ∈ U) {z : ℂ} (hz : z ∈ W)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (codRestrictOpens U f y₀) z := by
  set g := codRestrictOpens U f y₀
  have hev : ∀ᶠ w in 𝓝 z, ((g w : U) : X) = f w := by
    filter_upwards [hWo.mem_nhds hz] with w hw using val_codRestrictOpens (hWU w hw)
  have hgc : ContinuousAt g z := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    exact hf.continuousAt.congr (by filter_upwards [hev] with w hw; exact hw.symm)
  rw [mdifferentiableAt_iff_target] at hf ⊢
  refine ⟨hgc, ?_⟩
  obtain ⟨-, hV2, -⟩ := s32w_opens_chart_facts U (g z)
  have hgz : ((g z : U) : X) = f z := hev.self_of_nhds
  refine hf.2.congr_of_eventuallyEq ?_
  filter_upwards [hev] with w hw
  simp only [Function.comp_apply, extChartAt_coe, modelWithCornersSelf_coe, id]
  rw [hV2, hw, hgz]

namespace ConfAnnulus

/-- **An annulus of `X` with image in `U` is an annulus of `U`.** -/
def toOpens (C : ConfAnnulus X) (U : Opens X) (hU : ∀ z ∈ C.dom, C.e z ∈ U) : ConfAnnulus U where
  r₁ := C.r₁
  r₂ := C.r₂
  pos := C.pos
  lt := C.lt
  e := codRestrictOpens U C.e ⟨_, hU _ (C.mem_dom_of_norm C.coreRadius_mem 1)⟩
  inj := fun z hz z' hz' h => C.inj hz hz' (by
    have := congrArg Subtype.val h
    rwa [val_codRestrictOpens (hU z hz), val_codRestrictOpens (hU z' hz')] at this)
  holo := fun z hz => mdifferentiableAt_codRestrictOpens _ (isOpen_annulus _ _) hU hz (C.holo z hz)

variable (C : ConfAnnulus X) (U : Opens X) (hU : ∀ z ∈ C.dom, C.e z ∈ U)

@[simp] theorem mod_toOpens : (C.toOpens U hU).mod = C.mod := rfl

theorem val_toOpens_e {z : ℂ} (hz : z ∈ C.dom) : ((C.toOpens U hU).e z : X) = C.e z :=
  val_codRestrictOpens (hU z hz)

/-- The core of the restricted annulus is any loop of `U` lifting the core of `C`. -/
theorem toOpens_core {δ : C(Circle, U)} (hδ : ∀ θ, (δ θ : X) = C.core θ) :
    (C.toOpens U hU).core = δ := by
  ext θ
  rw [hδ]
  exact val_codRestrictOpens (hU _ (C.mem_dom_of_norm C.coreRadius_mem θ))

theorem toOpens_image : Subtype.val '' (C.toOpens U hU).image = C.image := by
  ext y
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, (val_toOpens_e C U hU hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, val_toOpens_e C U hU hz⟩

end ConfAnnulus

end Thurston
