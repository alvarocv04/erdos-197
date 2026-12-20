/-
Exact upstream definitions from `google-deepmind/formal-conjectures`:
- `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`
- `FormalConjectures/ErdosProblems/197.lean` (saved verbatim in `reference_197.lean`)

Zero `sorry`, zero axioms.
-/
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Order.BooleanAlgebra.Set

namespace Erdos197

section Definitions

variable {α : Type*} [AddCommMonoid α]

/--
A list version of `Set.IsAPOfLengthWith`, verbatim from
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`.
-/
def List.IsAPOfLengthWith (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨
    s = (List.range l).reverse.map (fun n ↦ a + n • d)

/--
A list version of `Set.IsAPOfLength`, verbatim from
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`.
-/
def List.IsAPOfLength (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, List.IsAPOfLengthWith s l a d

/--
A function `f : β → α` has a monotone `k`-term arithmetic progression if there exists a choice
of indices `b₁ < b₂ < ... < bₖ` such that the subsequence `f (bᵢ)` forms an increasing or
decreasing arithmetic progression of length `k`.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`.
-/
def HasMonotoneAP {β : Type*} [Preorder β] (f : β → α) (k : ℕ) : Prop :=
  ∃ l : List β, List.IsAPOfLength (l.map f) k ∧ l.Pairwise (· < ·)

end Definitions

/--
A subset `S ⊆ ℕ` is (3-)permutable (admissible) if there exists a bijection `f : ℕ ≃ S`
whose sequence of values avoids monotone 3-term arithmetic progressions.
-/
def Permutable (S : Set ℕ) : Prop :=
  ∃ f : ℕ ≃ S, ¬HasMonotoneAP (Subtype.val ∘ f) 3

/--
The open statement of Erdős Problem #197, matching `FormalConjectures/ErdosProblems/197.lean`:
Can `ℕ` be partitioned into two sets, each of which can be permuted to avoid monotone
3-term arithmetic progressions?
-/
def Erdos197Prop : Prop :=
  ∃ A B : Set ℕ, IsCompl A B ∧ Permutable A ∧ Permutable B

end Erdos197
