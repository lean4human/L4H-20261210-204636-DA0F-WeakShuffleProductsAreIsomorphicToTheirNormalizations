import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] (X : Type) [Countable X] [Nonempty X]
      (f1 f2 : X → X → K),
      let W := List X →₀ K
      let WordProduct := List X → List X → W
      let word : List X → W := fun u => Finsupp.single u 1
      let recSpec : (X → X → K) → (X → X → K) → WordProduct → Prop :=
        fun c1 c2 p =>
          (∀ v, p [] v = word v) ∧
          (∀ u, p u [] = word u) ∧
          (∀ (a b : X) (u v : List X),
            p (a :: u) (b :: v) =
              c1 a b • Finsupp.lmapDomain K K (List.cons a) (p u (b :: v)) +
              c2 a b • Finsupp.lmapDomain K K (List.cons b) (p (a :: u) v))
      let mul : WordProduct → W → W → W :=
        fun p x y => Finsupp.sum x fun u a =>
          Finsupp.sum y fun v b => (a * b) • p u v
      let g1 : X → X → K := fun a b =>
        if a ≠ b ∧ f1 a b ∉ ({0, 1} : Set K) then 1
        else if a ≠ b ∧ f1 b a ∉ ({0, 1} : Set K) then 0
        else f1 a b
      let g2 : X → X → K := fun a b =>
        if a = b then f2 a a else g1 b a
      ∀ p : WordProduct,
        recSpec f1 f2 p →
        ((∀ x y, mul p x y = mul p y x) ∧
          (∀ x y z, mul p (mul p x y) z = mul p x (mul p y z))) →
        ∃ q : WordProduct, recSpec g1 g2 q ∧
          ∃ Φ : W ≃ₗ[K] W,
            Φ (word []) = word [] ∧
              ∀ x y, Φ (mul p x y) = mul q (Φ x) (Φ y)
