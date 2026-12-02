module

/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
Ported to the Thurston project (slim extract of `Expansion`, `Tract`, `LogarithmicTransform`).
-/

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

open Filter Function Set
open scoped Topology

namespace EremenkoLyubichConstant

noncomputable section

/-- The right half-plane `{ρ < Re z}`. -/
def rightHalfPlane (ρ : ℝ) : Set ℂ := {z | ρ < z.re}

lemma isOpen_rightHalfPlane (ρ : ℝ) : IsOpen (rightHalfPlane ρ) :=
  isOpen_lt continuous_const Complex.continuous_re


/-- The exterior disk naturally covered by `exp` on `rightHalfPlane ρ`. -/
def exponentialExterior (ρ : ℝ) : Set ℂ :=
  {w | Real.exp ρ < ‖w‖}

/-- The exponential preimage of the exterior of the circle of radius `exp ρ`
is the right half-plane with boundary real part `ρ`. -/
lemma exp_preimage_exponentialExterior (ρ : ℝ) :
    Complex.exp ⁻¹' exponentialExterior ρ = rightHalfPlane ρ := by
  ext z
  simp only [Set.mem_preimage, exponentialExterior, Set.mem_ofPred_eq, Complex.norm_exp,
    rightHalfPlane]
  exact Real.exp_lt_exp

/-- The exponential restricted to a right half-plane is a covering of the corresponding
exterior disk. -/
theorem isCoveringMap_exp_rightHalfPlane (ρ : ℝ) :
    IsCoveringMap fun z : rightHalfPlane ρ ↦
      (⟨Complex.exp z, by
        simpa only [exponentialExterior, Set.mem_ofPred_eq, Complex.norm_exp,
          rightHalfPlane, Set.mem_ofPred_eq] using Real.exp_lt_exp.mpr z.2⟩ : exponentialExterior ρ) := by
  have hsub : exponentialExterior ρ ⊆ ({0}ᶜ : Set ℂ) := by
    intro w hw
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    change Real.exp ρ < ‖w‖ at hw
    rw [h, norm_zero] at hw
    exact (not_lt_of_ge (Real.exp_pos ρ).le) hw
  have hcov := (Complex.isCoveringMapOn_exp.mono hsub).isCoveringMap_restrictPreimage
  have heq := exp_preimage_exponentialExterior ρ
  convert hcov.comp_homeomorph (.setCongr heq.symm) using 1
  funext z
  apply Subtype.ext
  rfl

private noncomputable def extendSubtype {s : Set ℂ} (f : s → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ s then f ⟨z, hz⟩ else 0

end

end EremenkoLyubichConstant
