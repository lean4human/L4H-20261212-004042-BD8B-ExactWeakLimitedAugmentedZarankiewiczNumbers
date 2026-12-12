import Mathlib

def wishpool_target_prop : Prop :=
  let Cell (m n : ℕ) := Fin m × Fin n
  let TwoEdge (m n : ℕ) := Cell m n × Cell m n
  let halves {m n : ℕ} (e : TwoEdge m n) : Finset (Cell m n) :=
    {e.1, e.2}
  let opposite {m n : ℕ} (e : TwoEdge m n) : Finset (Cell m n) :=
    {(e.1.1, e.2.2), (e.2.1, e.1.2)}
  let nondegenerate {m n : ℕ} (e : TwoEdge m n) : Prop :=
    e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2
  let occupied {m n : ℕ} (one : Finset (Cell m n)) (two : Finset (TwoEdge m n))
      (c : Cell m n) : Prop :=
    c ∈ one ∨ ∃ e ∈ two, c ∈ halves e
  let simple {m n : ℕ} (one : Finset (Cell m n)) (two : Finset (TwoEdge m n)) : Prop :=
    (∀ e ∈ two, e.1 ≠ e.2 ∧ Disjoint (halves e) one) ∧
      ∀ e ∈ two, ∀ f ∈ two, e ≠ f → Disjoint (halves e) (halves f)
  let fourCycleFree {m n : ℕ} (one : Finset (Cell m n)) : Prop :=
    ∀ i k : Fin m, ∀ j l : Fin n, i ≠ k → j ≠ l →
      ¬ ((i, j) ∈ one ∧ (i, l) ∈ one ∧ (k, j) ∈ one ∧ (k, l) ∈ one)
  let limited {m n : ℕ} (one : Finset (Cell m n)) : Prop :=
    fourCycleFree one ∧
      ∀ other : Finset (Cell m n), fourCycleFree other → other.card ≤ one.card
  let complementary {m n : ℕ} (e f : TwoEdge m n) : Prop :=
    nondegenerate e ∧ nondegenerate f ∧ halves f = opposite e
  let dependency {m n : ℕ} (one : Finset (Cell m n)) (two : Finset (TwoEdge m n))
      (e f : TwoEdge m n) : Prop :=
    e ∈ two ∧ f ∈ two ∧ e ≠ f ∧ nondegenerate e ∧ nondegenerate f ∧
      (∀ c ∈ opposite e, occupied one two c) ∧
      ∃ c ∈ halves f, c ∈ opposite e
  let wTwo {m n : ℕ} (one : Finset (Cell m n)) (two : Finset (TwoEdge m n)) : Prop :=
    ∀ k : ℕ, 2 ≤ k → ∀ cycle : Fin k → TwoEdge m n,
      Function.Injective cycle →
      (∀ i : Fin k, dependency one two (cycle i) (cycle (finRotate k i))) →
      k = 2 ∧ ∀ i : Fin k, complementary (cycle i) (cycle (finRotate k i))
  let wTwoPrime {m n : ℕ} (one : Finset (Cell m n)) (two : Finset (TwoEdge m n)) : Prop :=
    ∀ e ∈ two, nondegenerate e → ¬ ∀ c ∈ opposite e, c ∈ one
  let vertexDisjoint {m n : ℕ} (A B : Finset (Cell m n)) : Prop :=
    Disjoint (A.image Prod.fst) (B.image Prod.fst) ∧
      Disjoint (A.image Prod.snd) (B.image Prod.snd)
  let crossCells {m n : ℕ} (A B : Finset (Cell m n)) : Finset (Cell m n) :=
    (A.image Prod.fst).product (B.image Prod.snd) ∪
      (B.image Prod.fst).product (A.image Prod.snd)
  let wThree {m n : ℕ} (one : Finset (Cell m n)) (two : Finset (TwoEdge m n)) : Prop :=
    (∀ c ∈ one, ∀ e ∈ two, vertexDisjoint {c} (halves e) →
      ∃ q ∈ crossCells {c} (halves e), ¬ occupied one two q) ∧
    (∀ e ∈ two, ∀ f ∈ two, e ≠ f → vertexDisjoint (halves e) (halves f) →
      ∃ q ∈ crossCells (halves e) (halves f), ¬ occupied one two q)
  let weakLimited {m n : ℕ} (one : Finset (Cell m n)) (two : Finset (TwoEdge m n)) : Prop :=
    simple one two ∧ limited one ∧ wTwo one two ∧ wTwoPrime one two ∧ wThree one two
  let exactValue (m n value : ℕ) : Prop :=
    (∃ (one : Finset (Cell m n)) (two : Finset (TwoEdge m n)),
      weakLimited one two ∧ one.card + two.card = value) ∧
    (∀ (one : Finset (Cell m n)) (two : Finset (TwoEdge m n)),
      weakLimited one two → one.card + two.card ≤ value)
  ∃ a b c : ℕ,
    10 ≤ a ∧ exactValue 5 3 a ∧
    12 ≤ b ∧ exactValue 6 3 b ∧
    44 ≤ c ∧ exactValue 15 6 c
