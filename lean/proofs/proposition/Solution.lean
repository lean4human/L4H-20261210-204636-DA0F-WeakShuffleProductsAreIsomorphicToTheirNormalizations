-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Words.WeakShuffleNormalization

open D5.S1.Words.WeakShuffleNormalization

private theorem mammezWordProduct_eq {K X : Type} [Field K] [DecidableEq X]
    (f1 f2 : X → X → K) (p : List X → List X → KX X K)
    (leftUnit : ∀ v, p [] v = Finsupp.single v 1)
    (rightUnit : ∀ u, p u [] = Finsupp.single u 1)
    (recStep : ∀ (a b : X) (u v : List X),
      p (a :: u) (b :: v) =
        f1 a b • Finsupp.lmapDomain K K (List.cons a) (p u (b :: v)) +
        f2 a b • Finsupp.lmapDomain K K (List.cons b) (p (a :: u) v))
    (u v : List X) : p u v = wsWord f1 f2 u v := by
  cases u with
  | nil => simp only [leftUnit, wsWord]
  | cons a u =>
    cases v with
    | nil => simp only [rightUnit, wsWord]
    | cons b v =>
      rw [recStep, wsWord,
        mammezWordProduct_eq f1 f2 p leftUnit rightUnit recStep u (b :: v),
        mammezWordProduct_eq f1 f2 p leftUnit rightUnit recStep (a :: u) v]
termination_by u.length + v.length
decreasing_by
  all_goals simp_wf <;> omega

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro K _ _ X _ _ f1 f2
  dsimp only
  intro p hp hAlg
  rcases hp with ⟨leftUnit, rightUnit, recStep⟩
  have hp_eq : p = wsWord f1 f2 := by
    funext u v
    exact mammezWordProduct_eq f1 f2 p leftUnit rightUnit recStep u v
  subst p
  have hWeak : IsWeakShuffle f1 f2 := hAlg
  obtain ⟨Φ, hUnit, hMul⟩ := result K X f1 f2 hWeak
  refine ⟨wsWord (norm1 f1) (norm2 f1 f2), ?_, Φ, hUnit, hMul⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp only [wsWord]
  · intro u
    cases u <;> simp only [wsWord]
  · intro a b u v
    conv_lhs => rw [wsWord]
    all_goals
      simp only [norm2, norm1] <;> split_ifs <;> rfl
