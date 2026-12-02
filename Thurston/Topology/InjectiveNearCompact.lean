module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-! # Injectivity on a neighbourhood of a compact set -/

open Set Filter Topology

namespace Thurston

/-- If a map is continuous and locally injective along a compact set,
injectivity on that set extends to an open neighbourhood. -/
theorem exists_open_injOn_of_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {K : Set X} (hK : IsCompact K) (hinj : InjOn f K)
    (hc : ∀ x ∈ K, ContinuousAt f x)
    (hlocal : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ InjOn f V := by
  have hP : ∀ᶠ p : X × X in 𝓝ˢ (K ×ˢ K), f p.1 = f p.2 → p.1 = p.2 := by
    apply eventually_nhdsSet_iff_forall.2
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : x = y
    · subst y
      obtain ⟨U, hU, hu⟩ := hlocal x hx
      have hs : U ×ˢ U ∈ 𝓝 (x, x) := by
        rw [nhds_prod_eq]
        exact prod_mem_prod hU hU
      filter_upwards [hs] with z hz using hu hz.1 hz.2
    · have hne : f x ≠ f y := fun he => hxy (hinj hx hy he)
      have hf : ContinuousAt (fun z : X × X => (f z.1, f z.2)) (x, y) :=
        ((hc x hx).comp continuousAt_fst).prodMk ((hc y hy).comp continuousAt_snd)
      have ho : IsOpen {q : Y × Y | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
      have hn := hf.preimage_mem_nhds (ho.mem_nhds hne)
      filter_upwards [hn] with z hz
      intro he
      exact (hz he).elim
  rw [hK.nhdsSet_prod_eq hK, ((hasBasis_nhdsSet K).prod (hasBasis_nhdsSet K)).eventually_iff] at hP
  obtain ⟨⟨U, V⟩, ⟨⟨hU, hKU⟩, hV, hKV⟩, h⟩ := hP
  refine ⟨U ∩ V, hU.inter hV, subset_inter hKU hKV, ?_⟩
  intro x hx y hy hxy
  have hxyUV : (x, y) ∈ U ×ˢ V := ⟨hx.1, hy.2⟩
  exact h hxyUV hxy

end Thurston

