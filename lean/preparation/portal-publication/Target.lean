import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Index

universe u

/-- The paper's set `ω_α(G)`. -/
def KhaefiSeiedaliTwistedImage.image {G : Type u} [Group G] (α : MulAut G) : Set G :=
  Set.range (fun g : G => α (g⁻¹) * g)

/-- The normalizer criterion for a single automorphism. -/
def KhaefiSeiedaliTwistedImage.normalizerTest {G : Type u} [Group G] (α : MulAut G) : Prop :=
  let N := Subgroup.normalClosure (KhaefiSeiedaliTwistedImage.image α)
  (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) ∧
    ∀ K : Subgroup G, K ≤ N → K.relIndex N = 2 →
      ∃ h ∈ Subgroup.normalizer (K : Set G), α h * h⁻¹ ∉ K

/-- Khaefi–Seiedali, arXiv:2611.00893v1, first closing Problem, p. 12. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type u) [Group G] [Finite G],
    (∀ α : MulAut G, Function.Involutive α →
      ∃ W : Subgroup G, (W : Set G) = KhaefiSeiedaliTwistedImage.image α) ↔
    (∀ α : MulAut G, Function.Involutive α → KhaefiSeiedaliTwistedImage.normalizerTest α)
