module

public import Thurston.Levy.SphereClusterCollars
public import Thurston.Topology.GenusOfSphereFilling

@[expose] public section

/-! # Simultaneous subsequences of finite marked sphere configurations -/

open Set Filter Metric Topology LiZhongQC
open scoped Classical

noncomputable section
namespace Thurston

local instance sphereConfigurationLimitsChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

/-- All marked positions in a finite labelled sphere configuration
converge on a single subsequence. Coincident limits are allowed. -/
theorem exists_tendsto_sphereConfiguration_subseq
    {J : Type*} [Finite J] (z : ℕ → J → OnePoint ℂ) :
    ∃ (w : J → OnePoint ℂ) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ j, Tendsto (fun n => z (σ n) j) atTop (𝓝 (w j)) := by
  let E := onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
    (by simp [Complex.finrank_real_complex])
  let _ : FirstCountableTopology (OnePoint ℂ) := E.isEmbedding.firstCountableTopology
  let _ : Countable J := Finite.to_countable
  obtain ⟨w, σ, hσ, hlim⟩ := CompactSpace.tendsto_subseq z
  exact ⟨w, σ, hσ, fun j => (continuous_apply j |>.tendsto w).comp hlim⟩

/-- Compact sets away from the limiting marks are eventually disjoint
from the moving marks. -/
theorem eventually_disjoint_of_tendsto_sphereConfiguration
    {J : Type*} [Finite J] {z : ℕ → J → OnePoint ℂ} {w : J → OnePoint ℂ}
    (hz : ∀ j, Tendsto (fun n => z n j) atTop (𝓝 (w j)))
    {K : Set (OnePoint ℂ)} (hK : IsCompact K) (h : Disjoint K (range w)) :
    ∀ᶠ n in atTop, Disjoint K (range (z n)) := by
  have he (j : J) : ∀ᶠ n in atTop, z n j ∉ K :=
    (hz j).eventually (hK.isClosed.isOpen_compl.mem_nhds
      (fun hmem => Set.disjoint_left.1 h hmem (mem_range_self j)))
  filter_upwards [Filter.eventually_all.2 he] with n hn
  exact Set.disjoint_left.2 (fun y hy ⟨j, e⟩ => hn j (e.symm ▸ hy))

/-- A finite limiting mark has affine convergence. A mark converging to
infinity escapes every closed affine disc. -/
theorem tendsto_affine_of_tendsto_sphereConfiguration
    {z : ℕ → ℂ} {w : OnePoint ℂ}
    (hz : Tendsto (fun n => (z n : OnePoint ℂ)) atTop (𝓝 w)) :
    (∀ a : ℂ, w = (a : OnePoint ℂ) → Tendsto z atTop (𝓝 a)) ∧
      (w = OnePoint.infty → ∀ p : ℂ, ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖z n - p‖) := by
  constructor
  · rintro a rfl
    rw [← OnePoint.comap_coe_nhds a, tendsto_comap_iff]
    exact hz
  · rintro rfl p R
    have hK : (OnePoint.some '' (closedBall p R)ᶜ ∪ {OnePoint.infty} : Set (OnePoint ℂ)) ∈
        𝓝 (OnePoint.infty : OnePoint ℂ) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_closedBall, isCompact_closedBall p R⟩
    filter_upwards [hz.eventually hK] with n hn
    rcases hn with ⟨x, hx, e⟩ | h
    · have he := OnePoint.coe_injective e
      subst x
      exact lt_of_not_ge fun hr => hx (mem_closedBall.2 (by simpa only [dist_eq_norm] using hr))
    · exact (OnePoint.coe_ne_infty _ (mem_singleton_iff.1 h)).elim

/-- A fixed round collar separating one finite cluster from every other
limiting mark embeds eventually, including when other marks escape to infinity. -/
theorem eventually_affineSphereAnnulus_of_sphere_cluster
    {J : Type*} [Fintype J] (z : ℕ → J → ℂ) (w : J → OnePoint ℂ)
    (hz : ∀ j, Tendsto (fun n => (z n j : OnePoint ℂ)) atTop (𝓝 (w j)))
    (p : ℂ) {r R : ℝ} (hr : 0 < r) (h : r < R)
    (hsep : ∀ j (q : ℂ), w j = (q : OnePoint ℂ) → q = p ∨ R < ‖q - p‖) :
    ∀ᶠ n in atTop, ∃ B : ConfAnnulus (puncturedOpens (sphereMarksOfAffineConfiguration (z n))),
      B.r₁ = r ∧ B.r₂ = R ∧
      (∀ u ∈ B.dom, (B.e u : OnePoint ℂ) = OnePoint.some (u + p)) ∧
      (∀ j, w j = (p : OnePoint ℂ) → ‖z n j - p‖ < r) ∧
      (∀ j, w j ≠ (p : OnePoint ℂ) → R < ‖z n j - p‖) := by
  have hm (j : J) : ∀ᶠ n in atTop,
      (w j = (p : OnePoint ℂ) → ‖z n j - p‖ < r) ∧
      (w j ≠ (p : OnePoint ℂ) → R < ‖z n j - p‖) := by
    obtain ⟨hfinite, hinfty⟩ := tendsto_affine_of_tendsto_sphereConfiguration (hz j)
    by_cases hw : w j = (p : OnePoint ℂ)
    · have ht := ((hfinite p hw).sub_const p).norm
      rw [sub_self, norm_zero] at ht
      exact (ht.eventually_lt_const hr).mono (fun _ hi => ⟨fun _ => hi, fun hn => (hn hw).elim⟩)
    · have ho : ∀ᶠ n in atTop, R < ‖z n j - p‖ := by
        rcases eq_or_ne (w j) OnePoint.infty with hi | hi
        · exact hinfty hi p R
        · obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.mp hi
          have hq' : w j = (q : OnePoint ℂ) := hq.symm
          have hqp : q ≠ p := fun he => hw (he ▸ hq')
          exact (((hfinite q hq').sub_const p).norm.eventually_const_lt
            ((hsep j q hq').resolve_left hqp))
      exact ho.mono (fun _ hi => ⟨fun he => (hw he).elim, fun _ => hi⟩)
  filter_upwards [Filter.eventually_all.2 hm] with n hn
  have hside (j : J) : ‖z n j - p‖ < r ∨ R < ‖z n j - p‖ := by
    by_cases hmem : w j = (p : OnePoint ℂ)
    · exact Or.inl ((hn j).1 hmem)
    · exact Or.inr ((hn j).2 hmem)
  obtain ⟨B, h₁, h₂, hB⟩ := exists_affineSphereAnnulus_of_mark_separation (z n) p hr h hside
  exact ⟨B, h₁, h₂, hB, fun j => (hn j).1, fun j => (hn j).2⟩

end Thurston
