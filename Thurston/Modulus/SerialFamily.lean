module

public import Thurston.Modulus.QCDistortion

@[expose] public section

/-! # The serial modulus of a curve class: disjoint families of annuli

The cylinder argument (`Cylinder-implies-Thurston-obstruction.md`, equation (2)) uses the
**disjoint-annuli inequality**: the moduli of any finite collection of pairwise disjoint annuli in
class `α` sum to at most `M_Y(α)`. When `M_Y(α)` is a supremum over *single* annuli, this is the
extremal-annulus theorem `M = 1/EL` (Jenkins–Strebel strength). We therefore also define

  `curveModFam γ = sup { ∑ mod A_i : A_1, …, A_n pairwise disjoint embedded annuli, cores in γ }`.

* `serial_inequality`: the disjoint-annuli inequality for any finite family (by definition).
* `curveMod_le_curveModFam`: a single annulus is a family. Equality of the two moduli is the
  extremal-annulus theorem, not proved here.
* `curveModFam_congr`, `curveModFam_reverse`: dependence only on the unoriented free homotopy
  class.
* `curveModFam_le_mul_comp`, `curveModFam_comp_le_mul`: **sharp `K`-QC distortion**, from the
  single-annulus construction (`ConfAnnulus.exists_qc_image`). That construction keeps images, so
  disjointness is preserved.
-/

universe u v

open Set Function
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

section Defs

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The image of an embedded annulus. -/
def ConfAnnulus.image (A : ConfAnnulus X) : Set X := A.e '' A.dom

/-- **Serial modulus** of a curve class: supremum over finite pairwise disjoint families of
embedded annuli with cores in the class of `γ`, of the sum of their moduli. -/
def curveModFam (γ : C(Circle, X)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (A : Fin n → ConfAnnulus X) (_ : ∀ i, (A i).HasCore γ)
    (_ : Pairwise fun i j => Disjoint (A i).image (A j).image), ∑ i, (A i).mod

theorem sum_mod_le_curveModFam {γ : C(Circle, X)} {n : ℕ} (A : Fin n → ConfAnnulus X)
    (hA : ∀ i, (A i).HasCore γ) (hd : Pairwise fun i j => Disjoint (A i).image (A j).image) :
    ∑ i, (A i).mod ≤ curveModFam γ :=
  le_iSup_of_le n (le_iSup_of_le A (le_iSup_of_le hA (le_iSup_of_le hd le_rfl)))

/-- **The disjoint-annuli (serial) inequality.** -/
theorem serial_inequality {γ : C(Circle, X)} {ι : Type*} [Fintype ι] (A : ι → ConfAnnulus X)
    (hA : ∀ i, (A i).HasCore γ) (hd : Pairwise fun i j => Disjoint (A i).image (A j).image) :
    ∑ i, (A i).mod ≤ curveModFam γ := by
  set e := Fintype.equivFin ι
  have h := sum_mod_le_curveModFam (A ∘ e.symm) (fun i => hA _)
    (fun i j hij => hd (e.symm.injective.ne hij))
  rwa [show ∑ i, ((A ∘ e.symm) i).mod = ∑ i, (A i).mod from
    Fintype.sum_equiv e.symm _ _ fun _ => rfl] at h

theorem curveMod_le_curveModFam (γ : C(Circle, X)) : curveMod γ ≤ curveModFam γ := by
  refine iSup₂_le fun A hA => ?_
  have h := sum_mod_le_curveModFam (n := 1) (fun _ => A) (fun _ => hA)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  simpa using h

theorem curveModFam_mono_of {γ γ' : C(Circle, X)}
    (h : ∀ A : ConfAnnulus X, A.HasCore γ → A.HasCore γ') : curveModFam γ ≤ curveModFam γ' :=
  iSup_le fun _ => iSup_le fun A => iSup_le fun hA => iSup_le fun hd =>
    sum_mod_le_curveModFam A (fun i => h _ (hA i)) hd

theorem curveModFam_congr {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') :
    curveModFam γ = curveModFam γ' :=
  le_antisymm (curveModFam_mono_of fun A => (A.hasCore_congr h).1)
    (curveModFam_mono_of fun A => (A.hasCore_congr h).2)

theorem curveModFam_reverse (γ : C(Circle, X)) :
    curveModFam (reverseLoop γ) = curveModFam γ :=
  le_antisymm (curveModFam_mono_of fun A => A.hasCore_reverseLoop.1)
    (curveModFam_mono_of fun A => A.hasCore_reverseLoop.2)

end Defs

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- The quasiconformal image of an embedded annulus, with its core class. -/
theorem ConfAnnulus.exists_qc_image' (A : ConfAnnulus X) {K : ℝ} {φ : X ≃ₜ Y}
    (hφ : IsKQuasiconformal K φ) :
    ∃ A' : ConfAnnulus Y, A'.image = φ '' A.image ∧ A.mod ≤ ENNReal.ofReal K * A'.mod ∧
      ∀ γ : C(Circle, X), A.HasCore γ → A'.HasCore ((φ : C(X, Y)).comp γ) := by
  obtain ⟨A', himg, hmod, hcore⟩ := A.exists_qc_image hφ
  refine ⟨A', himg, hmod, fun γ hA => ?_⟩
  have hrev : ∀ δ : C(Circle, X), (φ : C(X, Y)).comp (reverseLoop δ) =
      reverseLoop ((φ : C(X, Y)).comp δ) := fun δ => rfl
  have hφh : ∀ {δ δ' : C(Circle, X)}, δ.Homotopic δ' →
      ((φ : C(X, Y)).comp δ).Homotopic ((φ : C(X, Y)).comp δ') := fun h =>
    (ContinuousMap.Homotopic.refl _).comp h
  rcases hcore with h1 | h1 <;> rcases hA with h2 | h2
  · exact Or.inl (h1.trans (hφh h2))
  · exact Or.inr (h1.trans (by rw [← hrev]; exact hφh h2))
  · exact Or.inr (h1.trans (homotopic_reverseLoop (hφh h2)))
  · left
    have := h1.trans (homotopic_reverseLoop (hφh h2))
    rwa [hrev, reverseLoop_reverseLoop] at this

/-- **Sharp `K`-QC distortion of the serial modulus**, lower bound. -/
theorem curveModFam_le_mul_comp {K : ℝ} {φ : X ≃ₜ Y} (hφ : IsKQuasiconformal K φ)
    (γ : C(Circle, X)) :
    curveModFam γ ≤ ENNReal.ofReal K * curveModFam ((φ : C(X, Y)).comp γ) := by
  refine iSup_le fun n => iSup_le fun A => iSup_le fun hA => iSup_le fun hd => ?_
  choose A' himg hmod hcore using fun i => (A i).exists_qc_image' hφ
  have hd' : Pairwise fun i j => Disjoint (A' i).image (A' j).image := fun i j hij => by
    show Disjoint (A' i).image (A' j).image
    rw [himg, himg, disjoint_image_iff φ.injective]; exact hd hij
  calc ∑ i, (A i).mod ≤ ∑ i, ENNReal.ofReal K * (A' i).mod := Finset.sum_le_sum fun i _ => hmod i
    _ = ENNReal.ofReal K * ∑ i, (A' i).mod := (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal K * curveModFam ((φ : C(X, Y)).comp γ) := by
      gcongr; exact sum_mod_le_curveModFam A' (fun i => hcore i γ (hA i)) hd'

/-- **Sharp `K`-QC distortion of the serial modulus**, upper bound. -/
theorem curveModFam_comp_le_mul {K : ℝ} {φ : X ≃ₜ Y} (hφ : IsKQuasiconformal K φ)
    (γ : C(Circle, X)) :
    curveModFam ((φ : C(X, Y)).comp γ) ≤ ENNReal.ofReal K * curveModFam γ := by
  have h := curveModFam_le_mul_comp hφ.symm ((φ : C(X, Y)).comp γ)
  have he : (φ.symm : C(Y, X)).comp ((φ : C(X, Y)).comp γ) = γ := by ext t; simp
  rwa [he] at h

end Thurston
