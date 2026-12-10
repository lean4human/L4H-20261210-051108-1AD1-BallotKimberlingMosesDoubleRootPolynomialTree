-- trureturing-ref: 2882afff00aba75d4fbf75339d3ca237942c4588
import Target
import D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration

/-!
trureturing proves `result : claim` in
`D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration` at the pinned
commit. Its `q`, `addChild`, `mulChild`, `seen`, `generation` and `G` have the same equations as
the topic's divisor, children, reached sets, generations and counts. The child maps agree by
unfolding. The reached sets agree by induction through the equation lemmas, and any remaining
difference between the decidable-equality arguments of the unions, images and differences is
closed by `congr!`, since such arguments are subsingletons. Then the generations and their
cardinalities agree, and the upstream eventual recurrence is the topic's proposition.
-/

theorem BKMBridge.addChild_eq :
    bkmDoubleRootAddChild =
      D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.addChild := by
  funext p
  first
  | rfl
  | (unfold bkmDoubleRootAddChild
      D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.addChild
      bkmDoubleRootDivisor D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.q
     congr 1 <;> ring)

theorem BKMBridge.mulChild_eq :
    bkmDoubleRootMulChild =
      D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.mulChild := by
  funext p
  first
  | rfl
  | (unfold bkmDoubleRootMulChild
      D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.mulChild
      bkmDoubleRootDivisor D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.q
     congr 1 <;> ring)

theorem BKMBridge.seen_eq (n : ℕ) :
    bkmDoubleRootSeen n =
      D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.seen n := by
  induction n with
  | zero =>
    first
    | rfl
    | (simp only [bkmDoubleRootSeen,
        D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.seen]
       try congr!)
  | succ n ih =>
    simp only [bkmDoubleRootSeen,
      D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.seen, ih,
      BKMBridge.addChild_eq, BKMBridge.mulChild_eq]
    try congr!

theorem BKMBridge.generation_eq (n : ℕ) :
    bkmDoubleRootGeneration n =
      D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.generation n := by
  cases n with
  | zero =>
    first
    | rfl
    | (simp only [bkmDoubleRootGeneration,
        D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.generation]
       try congr!)
  | succ n =>
    simp only [bkmDoubleRootGeneration,
      D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.generation,
      BKMBridge.seen_eq]
    try congr!

theorem BKMBridge.count_eq (n : ℕ) :
    bkmDoubleRootCount n =
      D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.G n := by
  simp only [bkmDoubleRootCount,
    D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.G,
    BKMBridge.generation_eq]

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨N, hN, h⟩ :=
    D5.S3.Combinatorics.PolynomialTrees.BallotKimberlingMosesDoubleRootGeneration.result
  refine ⟨N, hN, fun n hn => ?_⟩
  simp only [BKMBridge.count_eq]
  exact h n hn
