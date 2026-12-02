module

public import Thurston.Levy.RootedSphereClusters
public import Mathlib.Data.Set.Card
public import Mathlib.Order.WellFounded
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-! # A parent map for the nested clusters of marked sphere charts -/

open Set Function

namespace Thurston

/-- In a laminar family of nonempty subsets of a finite label set,
each proper cluster has a least strict parent. Iterated parents reach
the root. -/
theorem exists_parent_of_laminar_clusters
    {V J : Type*} [Finite J] (S : V → Set J) (root : V)
    (hnon : ∀ v, (S v).Nonempty)
    (hproper : ∀ v, v ≠ root → S v ⊂ S root)
    (hlam : ∀ v w, v ≠ w → S v ⊂ S w ∨ S w ⊂ S v ∨ Disjoint (S v) (S w)) :
    ∃ p : V → V, p root = root ∧
      (∀ v, v ≠ root → S v ⊂ S (p v) ∧ ∀ w, S v ⊂ S w → S (p v) ⊆ S w) ∧
      ∀ v, ∃ n : ℕ, p^[n] v = root := by
  classical
  have h (v : V) (hv : v ≠ root) : ∃ u, S v ⊂ S u ∧
      ∀ w, S v ⊂ S w → S u ⊆ S w := by
    let P (n : ℕ) := ∃ w, S v ⊂ S w ∧ (S w).ncard = n
    have hP : ∃ n, P n := ⟨(S root).ncard, root, hproper v hv, rfl⟩
    obtain ⟨u, hu, hcard⟩ := Nat.find_spec hP
    refine ⟨u, hu, fun w hw => ?_⟩
    by_cases he : u = w
    · exact he ▸ subset_refl _
    have hmin : (S u).ncard ≤ (S w).ncard :=
      hcard ▸ Nat.find_min' hP ⟨w, hw, rfl⟩
    rcases hlam u w he with h₁ | h₂ | hd
    · exact h₁.subset
    · exact ((ncard_lt_ncard h₂).not_ge hmin).elim
    · obtain ⟨k, hk⟩ := hnon v
      exact (Set.disjoint_left.1 hd (hu.subset hk) (hw.subset hk)).elim
  let p (v : V) := if hv : v ≠ root then (h v hv).choose else root
  have hp : p root = root := by simp [p]
  have hv (v : V) (hv : v ≠ root) : S v ⊂ S (p v) ∧
      ∀ w, S v ⊂ S w → S (p v) ⊆ S w := by
    simpa only [p, dite_eq_left hv] using (h v hv).choose_spec
  refine ⟨p, hp, hv, fun v => ?_⟩
  by_contra! hvr
  have hm : StrictMono (fun n : ℕ => (S (p^[n] v)).ncard) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact ncard_lt_ncard (hv _ (hvr n)).1
  let b := Nat.card J
  have hn : b + 1 ≤ (S (p^[b + 1] v)).ncard := hm.id_le (b + 1)
  exact (Nat.not_succ_le_self b) (hn.trans (ncard_le_card _))

/-- The marked sphere attachment blocks have a rooted cluster tree.
Every non-root chart has a parent whose cluster is the least strictly
larger one, and iterating the parent reaches the root. -/
theorem exists_parent_of_marked_sphere_attachments
    {V J X : Type*} [Finite J] (u : V → J → X) (a : V → V → X) (root : V)
    (hmark : ∀ i j, i ≠ j → a i j ∈ range (u i))
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hcompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      a j i ≠ a j k → a k i = a k j)
    (hthree : ∀ (i : V) (x y : X), ∃ k : J, u i k ≠ x ∧ u i k ≠ y) :
    ∃ (S : V → Set J) (p : V → V), S root = univ ∧ p root = root ∧
      (∀ v, v ≠ root → S v = rootedSphereCluster u a root v ∧
        S v ⊂ S (p v) ∧ ∀ w, S v ⊂ S w → S (p v) ⊆ S w) ∧
      ∀ v, ∃ n : ℕ, p^[n] v = root := by
  classical
  let S (v : V) := if v = root then univ else rootedSphereCluster u a root v
  have hSr : S root = univ := if_pos rfl
  have hSv {v : V} (hv : v ≠ root) : S v = rootedSphereCluster u a root v := if_neg hv
  have hn (v : V) : (S v).Nonempty := by
    obtain ⟨j, hj, -⟩ := hthree v (a v root) (a v root)
    by_cases hv : v = root
    · exact ⟨j, by simp [S, hv]⟩
    · exact ⟨j, (hSv hv).symm ▸ hj⟩
  have hproper (v : V) (hv : v ≠ root) : S v ⊂ S root := by
    rw [hSr, hSv hv]
    obtain ⟨j, hj⟩ := hmark v root hv
    exact ssubset_univ_iff.2 fun he => (he.symm ▸ mem_univ j : j ∈ rootedSphereCluster u a root v) hj
  have hL (v w : V) (hne : v ≠ w) : S v ⊂ S w ∨ S w ⊂ S v ∨ Disjoint (S v) (S w) := by
    by_cases hv : v = root
    · subst v
      exact Or.inr (Or.inl (hproper w hne.symm))
    · by_cases hw : w = root
      · subst w
        exact Or.inl (hproper v hv)
      · rw [hSv hv, hSv hw]
        exact rootedSphereCluster_laminar u a hbranch hcompat hthree hv hw hne
  obtain ⟨p, hp, hmin, hreach⟩ := exists_parent_of_laminar_clusters S root hn hproper hL
  exact ⟨S, p, hSr, hp, fun v hv => ⟨hSv hv, hmin v hv⟩, hreach⟩

end Thurston
