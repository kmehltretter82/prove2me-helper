import Mathlib
import Definitions.Def_CongruencyTU_Sums

namespace CongruencyTU

/-! # Pivot minors and 3-connectivity of integer matrices

For a totally unimodular `k × n` matrix `C`, the binary (regular) matroid of `[I | C]` has ground
set the `k` rows together with the `n` columns. Its minors are, up to isomorphism, represented by
the submatrices of the matrices obtained from `C` by repeated pivoting (changing the basis), with
rows and columns permuted and possibly negated (K. Truemper, *Matroid Decomposition*, Ch. 3;
P. Seymour, *Decomposition of regular matroids*, J. Combin. Theory Ser. B 28 (1980)).
Pivoting is `CongruencyTU.pivot` (Nägele–Santiago–Zenklusen, arXiv:2109.03148v3, Definition 13).

A set `X` of ground-set elements is given by a set `I` of rows and a set `J` of columns, and
`rank C[I, Jᶜ] + rank C[Iᶜ, J]` (ranks over `ℚ`) is its connectivity `r(X) + r(E − X) − r(E)`.
-/

variable {k n p q : ℕ}

/-- One pivot on a non-zero entry. -/
def PivotStep (T T' : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  ∃ i j, T i j ≠ 0 ∧ T' = pivot T i j

/-- `N` is obtained from `C` by pivots, then taking a submatrix, permuting its rows and columns,
and negating some of them. -/
def HasPivotMinor (C : Matrix (Fin k) (Fin n) ℤ) (N : Matrix (Fin p) (Fin q) ℤ) : Prop :=
  ∃ D : Matrix (Fin k) (Fin n) ℤ, Relation.ReflTransGen PivotStep C D ∧
    ∃ (σ : Fin p → Fin k) (τ : Fin q → Fin n), Function.Injective σ ∧ Function.Injective τ ∧
      ∃ (s : Fin p → ℤ) (t : Fin q → ℤ), (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
        ∀ i j, N i j = s i * t j * D (σ i) (τ j)

/-- The connectivity of the element set formed by the rows `I` and the columns `J`. -/
noncomputable def connectivity (C : Matrix (Fin k) (Fin n) ℤ) (I : Finset (Fin k))
    (J : Finset (Fin n)) : ℕ :=
  ((C.submatrix (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∉ J} => j.1)).map
      (Int.cast : ℤ → ℚ)).rank +
  ((C.submatrix (fun i : {i // i ∉ I} => i.1) (fun j : {j // j ∈ J} => j.1)).map
      (Int.cast : ℤ → ℚ)).rank

/-- No 1- or 2-separation with at least two elements on each side. For `k + n ≥ 4` this says that
the matroid of `[I | C]` is 3-connected. -/
def IsThreeConnected (C : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  ∀ (I : Finset (Fin k)) (J : Finset (Fin n)),
    2 ≤ I.card + J.card → 2 ≤ Iᶜ.card + Jᶜ.card → 2 ≤ connectivity C I J

/-- A totally unimodular representation of the regular matroid `R₁₂` (`[I₆ | R]`). -/
def signedR12 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 1, 1, 0, 0, 0; 1, 1, 0, 1, 0, 0; 1, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 1; 0, 0, 1, 0, -1, -1; 0, 0, 0, 1, -1, -1]

end CongruencyTU
