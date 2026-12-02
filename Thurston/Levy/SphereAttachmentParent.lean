module

public import Thurston.Levy.SphereAttachmentEdges
public import Thurston.Levy.SphereClusterParent

@[expose] public section

/-! # The relation between geometric attachments and rooted parents -/

open Set Function

namespace Thurston

/-- For distinct non-root charts, strict nesting is equivalent to the
smaller chart lying in a direction separate from the root. -/
theorem rootedSphereCluster_ssubset_iff_distinct_attachment
    {V J X : Type*} (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hcompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      a j i ≠ a j k → a k i = a k j)
    (hthree : ∀ (i : V) (x y : X), ∃ k : J, u i k ≠ x ∧ u i k ≠ y)
    {root i j : V} (hi : i ≠ root) (hj : j ≠ root) (hij : i ≠ j) :
    rootedSphereCluster u a root i ⊂ rootedSphereCluster u a root j ↔ a j i ≠ a j root := by
  refine ⟨fun h he => ?_,
    rootedSphereCluster_ssubset_of_distinct_attachment u a hbranch hcompat hthree hi hj hij⟩
  by_cases hd : a i j = a i root
  · obtain ⟨k, hk, -⟩ := hthree i (a i root) (a i root)
    have hiK : k ∈ rootedSphereCluster u a root i := hk
    have hjK := h.subset hiK
    have hk' : k ∈ (sphereAttachmentBlock u a i j)ᶜ := by
      change u i k ≠ a i j
      exact hd.symm ▸ hk
    have e : u j k = a j root := (hbranch i j hij hk').trans he
    exact hjK e
  · have h' := rootedSphereCluster_ssubset_of_distinct_attachment u a hbranch hcompat hthree
      hj hi hij.symm hd
    exact h.ne (subset_antisymm h.subset h'.subset)

/-- When two adjacent charts are nested relative to the root, no chart
has a rooted cluster strictly between them. -/
theorem sphereAttachmentAdjacent_no_intermediate_rooted_cluster
    {V J X : Type*} (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hcompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      a j i ≠ a j k → a k i = a k j)
    (hthree : ∀ (i : V) (x y : X), ∃ k : J, u i k ≠ x ∧ u i k ≠ y)
    {root i j k : V} (hi : i ≠ root) (hj : j ≠ root) (hk : k ≠ root)
    (hAdj : sphereAttachmentAdjacent u a i j)
    (hik : rootedSphereCluster u a root i ⊂ rootedSphereCluster u a root k)
    (hkj : rootedSphereCluster u a root k ⊂ rootedSphereCluster u a root j) : False := by
  have hik' : i ≠ k := fun e => hik.ne (congrArg (rootedSphereCluster u a root) e)
  have hkj' : k ≠ j := fun e => hkj.ne (congrArg (rootedSphereCluster u a root) e)
  have hDirIK := (rootedSphereCluster_ssubset_iff_distinct_attachment u a hbranch hcompat hthree
    hi hk hik').1 hik
  have hDirKJ := (rootedSphereCluster_ssubset_iff_distinct_attachment u a hbranch hcompat hthree
    hk hj hkj').1 hkj
  have hDirIJ := (rootedSphereCluster_ssubset_iff_distinct_attachment u a hbranch hcompat hthree
    hi hj hAdj.1).1 (hik.trans hkj)
  have hKroot : a k root = a k j := hcompat root j k hj.symm hkj'.symm hk.symm hDirKJ.symm
  have e : a j i = a j k :=
    hcompat i k j hik' hkj' hAdj.1 (fun h => hDirIK (h.trans hKroot.symm))
  have hIroot : a i root = a i j := hcompat root j i hj.symm hAdj.1.symm hi.symm hDirIJ.symm
  have hI : rootedSphereCluster u a root i = sphereAttachmentBlock u a j i := by
    have he : sphereAttachmentBlock u a i root = sphereAttachmentBlock u a i j := by
      simp only [sphereAttachmentBlock, hIroot]
    rw [rootedSphereCluster, he]
    exact rootedSphereCluster_eq_attachmentBlock_of_adjacent u a hbranch
      ((sphereAttachmentAdjacent_comm u a i j).1 hAdj)
  have hK := rootedSphereCluster_subset_attachmentBlock_of_distinct u a hbranch hcompat hk hj hkj' hDirKJ
  have hx : sphereAttachmentBlock u a j k = sphereAttachmentBlock u a j i := by
    simp only [sphereAttachmentBlock, e]
  rw [hx, ← hI] at hK
  exact hik.ne (subset_antisymm hik.subset hK)


/-- Adjacent non-root charts have nested clusters. -/
theorem sphereAttachmentAdjacent_rooted_clusters_nested
    {V J X : Type*} (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hcompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      a j i ≠ a j k → a k i = a k j)
    (hthree : ∀ (i : V) (x y : X), ∃ k : J, u i k ≠ x ∧ u i k ≠ y)
    {root i j : V} (hi : i ≠ root) (hj : j ≠ root)
    (hAdj : sphereAttachmentAdjacent u a i j) :
    rootedSphereCluster u a root i ⊂ rootedSphereCluster u a root j ∨
      rootedSphereCluster u a root j ⊂ rootedSphereCluster u a root i := by
  by_cases hji : a j i ≠ a j root
  · exact Or.inl ((rootedSphereCluster_ssubset_iff_distinct_attachment u a hbranch hcompat hthree
      hi hj hAdj.1).2 hji)
  by_cases hij : a i j ≠ a i root
  · exact Or.inr ((rootedSphereCluster_ssubset_iff_distinct_attachment u a hbranch hcompat hthree
      hj hi hAdj.1.symm).2 hij)
  obtain ⟨k, hk, hk'⟩ := hthree root (a root i) (a root j)
  have hki : u i k = a i root := hbranch root i hi.symm hk
  have hkj : u j k = a j root := hbranch root j hj.symm hk'
  exact (Set.disjoint_left.1 hAdj.2 (hki.trans (not_ne_iff.mp hij).symm)
    (hkj.trans (not_ne_iff.mp hji).symm)).elim

/-- A chart adjacent to the root has a maximal proper cluster. -/
theorem sphereAttachmentAdjacent_rooted_cluster_maximal
    {V J X : Type*} (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hcompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      a j i ≠ a j k → a k i = a k j)
    (hthree : ∀ (i : V) (x y : X), ∃ k : J, u i k ≠ x ∧ u i k ≠ y)
    {root i j : V} (hj : j ≠ root) (hAdj : sphereAttachmentAdjacent u a root i)
    (hij : rootedSphereCluster u a root i ⊂ rootedSphereCluster u a root j) : False := by
  have hne : i ≠ j := fun h => hij.ne (congrArg (rootedSphereCluster u a root) h)
  have hd := (rootedSphereCluster_ssubset_iff_distinct_attachment u a hbranch hcompat hthree
    hAdj.1.symm hj hne).1 hij
  have ha : a root i = a root j := hcompat i j root hne hj hAdj.1.symm hd
  have hjsub := hbranch j root hj
  have hiEq := rootedSphereCluster_eq_attachmentBlock_of_adjacent u a hbranch hAdj
  change rootedSphereCluster u a root j ⊆ sphereAttachmentBlock u a root j at hjsub
  rw [show sphereAttachmentBlock u a root j = sphereAttachmentBlock u a root i by
    simp only [sphereAttachmentBlock, ha]] at hjsub
  exact hij.ne (subset_antisymm hij.subset (hiEq ▸ hjsub))

/-- The rooted parent map records exactly the geometric adjacencies of
the sphere charts. -/
theorem exists_geometric_parent_of_marked_sphere_attachments
    {V J X : Type*} [Finite J] (u : V → J → X) (a : V → V → X) (root : V)
    (hmark : ∀ i j, i ≠ j → a i j ∈ range (u i))
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hcompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      a j i ≠ a j k → a k i = a k j)
    (hthree : ∀ (i : V) (x y : X), ∃ k : J, u i k ≠ x ∧ u i k ≠ y)
    (hfull : ∀ i j k : J, i ≠ j → i ≠ k → j ≠ k →
      ∃ v : V, u v i ≠ u v j ∧ u v i ≠ u v k ∧ u v j ≠ u v k) :
    ∃ (p : V → V) (rank : V → ℕ), p root = root ∧ (∀ v, ∃ n : ℕ, p^[n] v = root) ∧
      (∀ v, v ≠ root → rank v < rank (p v)) ∧
      ∀ i j, sphereAttachmentAdjacent u a i j ↔
        (i ≠ root ∧ p i = j) ∨ (j ≠ root ∧ p j = i) := by
  obtain ⟨B, p, hB, hp, hmin, hreach⟩ :=
    exists_parent_of_marked_sphere_attachments u a root hmark hbranch hcompat hthree
  have hGo {i j : V} (hi : i ≠ root) (hAdj : sphereAttachmentAdjacent u a i j)
      (hDir : a i j = a i root) : p i = j := by
    have hlt : B i ⊂ B j := by
      by_cases hj : j = root
      · subst j
        have hsub : B (p i) ⊆ B root := by rw [hB]; exact subset_univ _
        have hs := (hmin i hi).2.1.trans_subset hsub
        exact hs
      · rw [(hmin i hi).1, (hmin j hj).1]
        rcases sphereAttachmentAdjacent_rooted_clusters_nested u a hbranch hcompat hthree
            hi hj hAdj with h | h
        · exact h
        · exact ((rootedSphereCluster_ssubset_iff_distinct_attachment u a hbranch hcompat
            hthree hj hi hAdj.1.symm).1 h hDir).elim
    have hle := (hmin i hi).2.2 j hlt
    by_contra hne
    have hpi : p i ≠ root := by
      intro he
      have htop : B j = univ := by
        apply eq_univ_of_univ_subset
        exact (congrArg B he |>.trans hB) ▸ hle
      by_cases hj : j = root
      · exact hne (he.trans hj.symm)
      · obtain ⟨k, hk⟩ := hmark j root hj
        have hk' : k ∈ B j := htop ▸ mem_univ k
        exact ((hmin j hj).1 ▸ hk') hk
    have hmid : B (p i) ⊂ B j := by
      refine ssubset_iff_subset_ne.2 ⟨hle, ?_⟩
      intro he
      by_cases hj : j = root
      · obtain ⟨k, hk⟩ := hmark (p i) root hpi
        have hk' : k ∈ B (p i) := (he.trans (hj ▸ hB)).symm ▸ mem_univ k
        exact ((hmin (p i) hpi).1 ▸ hk') hk
      · have e : rootedSphereCluster u a root (p i) = rootedSphereCluster u a root j :=
          ((hmin (p i) hpi).1).symm.trans (he.trans (hmin j hj).1)
        rcases rootedSphereCluster_laminar u a hbranch hcompat hthree hpi hj hne with h | h | h
        · exact h.ne e
        · exact h.ne e.symm
        · obtain ⟨k, hk, -⟩ := hthree (p i) (a (p i) root) (a (p i) root)
          exact Set.disjoint_left.1 h hk (e ▸ hk)
    by_cases hj : j = root
    · subst j
      exact sphereAttachmentAdjacent_rooted_cluster_maximal u a hbranch hcompat hthree hpi
        ((sphereAttachmentAdjacent_comm u a i root).1 hAdj) (by
          simpa only [(hmin i hi).1, (hmin (p i) hpi).1] using (hmin i hi).2.1)
    · exact sphereAttachmentAdjacent_no_intermediate_rooted_cluster u a hbranch hcompat hthree
        hi hj hpi hAdj
        (by simpa only [(hmin i hi).1, (hmin (p i) hpi).1] using (hmin i hi).2.1)
        (by simpa only [(hmin (p i) hpi).1, (hmin j hj).1] using hmid)
  have hP (v : V) (hv : v ≠ root) : sphereAttachmentAdjacent u a v (p v) := by
    obtain ⟨k, hk, -⟩ := hthree root (a root v) (a root v)
    obtain ⟨l, hl, hlk⟩ := hthree root (a root v) (u root k)
    have hkl : k ≠ l := fun e => hlk (congrArg (u root) e.symm)
    have hk' : u v k = a v root := hbranch root v hv.symm hk
    have hl' : u v l = a v root := hbranch root v hv.symm hl
    obtain ⟨j, ⟨hAdj, hDir⟩, -⟩ := existsUnique_sphereAttachmentAdjacent_of_collision
      u a hbranch hcompat hthree hfull v (a v root) k l hkl hk' hl'
    exact (hGo hv hAdj hDir).symm ▸ hAdj
  refine ⟨p, fun v => (B v).ncard, hp, hreach, fun v hv => ncard_lt_ncard (hmin v hv).2.1,
    fun i j => ⟨fun hAdj => ?_, ?_⟩⟩
  · have hRev := (sphereAttachmentAdjacent_comm u a i j).1 hAdj
    by_cases hi : i = root
    · subst i
      exact Or.inr ⟨hAdj.1.symm, hGo hAdj.1.symm hRev rfl⟩
    by_cases hj : j = root
    · subst j
      exact Or.inl ⟨hi, hGo hi hAdj rfl⟩
    rcases sphereAttachmentAdjacent_rooted_clusters_nested u a hbranch hcompat hthree
        hi hj hAdj with h | h
    · have hd := (rootedSphereCluster_ssubset_iff_distinct_attachment u a hbranch hcompat
        hthree hi hj hAdj.1).1 h
      exact Or.inl ⟨hi, hGo hi hAdj (hcompat root j i (Ne.symm hj) hAdj.1.symm (Ne.symm hi) hd.symm).symm⟩
    · have hd := (rootedSphereCluster_ssubset_iff_distinct_attachment u a hbranch hcompat
        hthree hj hi hAdj.1.symm).1 h
      exact Or.inr ⟨hj, hGo hj hRev (hcompat root i j (Ne.symm hi) hAdj.1 (Ne.symm hj) hd.symm).symm⟩
  · rintro (⟨hi, rfl⟩ | ⟨hj, rfl⟩)
    · exact hP i hi
    · exact (sphereAttachmentAdjacent_comm u a j (p j)).1 (hP j hj)
end Thurston
