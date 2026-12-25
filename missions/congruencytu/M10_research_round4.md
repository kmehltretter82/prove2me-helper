# M10 research, round 4: proofs of B.4 / B.6 / case order, classical inputs, and a decomposition of `decomposition_cases_transpose`

2026-12-25. Mathematics only: **no Lean was compiled**, every Lean snippet below is unchecked. Nothing was uploaded.
Sources: `M10_artmann_thm2_4.md` (thesis, quoted), `canonical_snapshot/live/Definitions/*`, `Lean/Proofs/M10_ArtmannBridge.lean` (read only).

## 0. Main results

1. **Only one classical input is needed:** Schrijver Cor. 19.6b (= Artmann Thm 1.14) for matrices with no deletable line. Artmann Lemma 1.15 is *not* needed as a black box. §4 proves what we need from it, elementarily, in the canonical encoding.
2. **The negative clauses are not needed.** The canonical cases have none, and a canonical 1- or 2-sum is also a canonical 3-sum (§1, K). So "2-sum of the pivoted matrix" still gives `SeymourCase4`, which requires `kind = 3`.
3. **The signs (Lemma B.1) are not needed** on this route: Cor. 19.6b's block case uses permutations only, and §4 introduces no sign changes.
4. **The transposition can be skipped.** Put S := Tᵀ and prove `SeymourCase1 S ∨ … ∨ SeymourCase4 S` directly, with the column versions of B.2 and B.4.
5. **`baseR12` is not R₁₂.** It is the second standard representation of **R₁₀**. Computer check: one pivot on `baseR10` always gives, up to permutation and zero pattern, `baseR10` (5 of 15 pivots) or `baseR12` (10 of 15). R₁₂ is a 6×6 matrix (§5.3) and is decomposable. Do not write a child that treats `baseR12` as R₁₂.
6. No Lean formalization of the decomposition direction was found (§6).

### Conventions
TU implies entries in {0,±1}. "Line" = row or column. For A ⊆ rows, B ⊆ columns, S[A,B] is the submatrix.
**Irreducible**: `∀ c', ¬ DelStep C (univ, univ) c'`, i.e. every line has ≥ 2 nonzeros and no two parallel lines (rows, or columns) are equal or opposite.
**Row form / column form**: bounds on block rows (Artmann) / block columns (canonical `2 ≤ nA, nB`). Each lemma transposes. Under transposition [L D₁; D₂ R] becomes [Lᵀ D₂ᵀ; D₁ᵀ Rᵀ].

### Mismatches between Artmann and the canonical definitions
| Item | Artmann | Canonical | Effect |
|---|---|---|---|
| Size bound | rows m_L, m_R ≥ 2 | columns nA, nB ≥ 2 | transpose, or use column forms on S = Tᵀ |
| 3-sum right summand | (1 0 dᵀ; g g R) | (0 1 fᵀ; g g B) | swap the two extra columns; TU is unaffected. The sum itself is identical |
| 3-sum letters | L,a,f / d,g,R | A,e,h / f,g,B | **Artmann's d is canonical f; Artmann's f is canonical h** |
| Transposed 2-sum | – | rank-1 block must be top right | swap the blocks after transposing |
| Transposed 3-sum | – | – | the summand's transpose is not literally a canonical summand (the bridge file has a determinant argument). Not needed in §4: its criterion (★) is self-transpose |
| Negative clauses | cases 4–6 | none | §3 |
| Core | "iteratively delete" | `DelReachable` and stuck | canonical is precise; no uniqueness needed |
| Pivot | p_ij | `pivot` | same formula. `pivot` applied twice is **not** the identity: it negates the rest of row i and of column j (§2, step 4). The "involution" remark in `M10_artmann_thm2_4.md` is only true up to signs |
| Case 2 | core(T) is a base matrix up to perm./signs | `ReducesTo Tᵀ` | `baseR12` is not symmetric; baseR12ᵀ is a permutation of it (`M10_R10.baseR12_transpose_eq_submatrix_swap`) |
| Unused vectors | – | ignored for kind 1, 2 | set them to 0 |

## 1. Lemma B.4 in canonical form

**Statement (E, extension).** Let S be TU, `DelReachable S (I,J)`, and suppose S[I,J] (indexed by `Fin` through equivalences) has a decomposition d of kind κ with TU summands. Then S has one, d', of the same kind, with kA ≤ kA', nA ≤ nA', kB ≤ kB', nB ≤ nB'. In particular `IsSumOf` (nA, nB ≥ 2) passes from S[I,J] to S.

**Preservation facts (P).** Appending to a TU matrix (P0) a zero line, (P1) a line with one nonzero entry ±1, (P2) ± a copy of a parallel line keeps it TU. P0, P1: expand the determinant along the new line. P2: if a minor uses both the line and its copy it is 0; otherwise it is ± a minor of the old matrix.

**Proof.** Induct backwards along (univ,univ) = c₀ → c₁ → … → c_N = (I,J) (`Relation.ReflTransGen.head_induction_on`, generalised over the start point). The claim for c_N is the hypothesis. It remains to pass from c_{t+1} to c_t. **The deletion condition is read inside c_t**, so the restored line ℓ, restricted to c_t, is (i) zero, (ii) one nonzero entry ±1, or (iii) σ·(another line of c_t), σ = ±1. In (iii) that other line is not ℓ, so it is still present in c_{t+1}. Also ℓ's entries are in {0,±1} because S is TU.

Write the matrix of c_{t+1} as (A, e fᵀ; g hᵀ, B), where kind 1 has e=f=g=h=0 and kind 2 has g=h=0. Add ℓ as follows. "New h" etc. is the new coordinate of that vector.

| Restored line | Goes to | New entries of the block | New coordinate | Appended to the summand |
|---|---|---|---|---|
| column, zero | A | 0 | h = 0 | zero column of left (P0) |
| column, ±1 in an A-row a | A | ±u_a | h = 0 | unit column of left (P1) |
| column, ±1 in a B-row b | B | ±u_b | f = 0 | unit column of right (P1) |
| column, σ·(A-column l) | A | σA_l | h = σh_l | σ·copy of column l of left (P2) |
| column, σ·(B-column l) | B | σB_l | f = σf_l | σ·copy of column l of right (P2) |
| row, zero | A | 0 | e = 0 | zero row of left |
| row, ±1 in an A-column | A | unit | e = 0 | unit row of left |
| row, ±1 in a B-column | B | unit | g = 0 | unit row of right |
| row, σ·(A-row l) | A | σA_l | e = σe_l | σ·copy of row l of left |
| row, σ·(B-row l) | B | σB_l | g = σg_l | σ·copy of row l of right |

Three checks per line:
- *Sum formula.* A new A-column j has entries A_{·j} on A-rows and g·h_j on B-rows. Unit case: h_j=0, so the B-part is 0, as required. Copy case: g(σh_l)=σ(g h_l). A new B-column has e·f_j on A-rows and B_{·j} on B-rows, checked the same way. Rows: A-row (A_i, e_i fᵀ), B-row (g_i hᵀ, B_i).
- *Kinds 1, 2.* The convention "unused = 0" is preserved, since σ·0 = 0.
- *Extra lines of a summand.* In `sum3Left` the bottom row (hᵀ 0 1) gets h_j in the new column, and the two e-columns get e_i in the new row. So a unit line stays a unit line (its extra entries are 0), and a copy stays a copy of the whole summand line, extra entries included. The same holds for `sum3Right`.

Nothing is removed, so the block sizes do not decrease. ∎

Notes. (a) No lower size bound and no irreducibility is used. (b) Lean: `artmann_lemma_B4` is this proof in Artmann's encoding and row form (it tracks only mL, mR). The file had not compiled when I read it (77 errors reported fixed, not rebuilt). For the canonical column form one tracks nA, nB instead.

**K (canonical k-sums are 3-sums).** If d has kind 1 or 2 with TU summands, then S has a kind-3 decomposition with the same blocks.
Kind 2: use the same A,e,f,B with g=h=0. Left (A e e; 0 0 1): (A e) with a copied column (P2), then a unit row (P1). Right (0 1 fᵀ; 0 0 B): (fᵀ; B) with a unit column (P1) and a zero column (P0). The sum is (A, e fᵀ; 0, B). Kind 1 is the same with e=f=0; (0ᵀ; B) and (A 0) are TU by P0. ∎

## 2. Lemma B.6 in canonical form

**Statement (V, pivot).** Let S be TU, ε := S_ij ≠ 0, M := `pivot S i j`, i ∈ I, j ∈ J.
(V1) M is TU. (V2) M[I,J] = pivot of S[I,J] at (i,j). (V3) `pivot Sᵀ j i = (pivot S i j)ᵀ`.
(V4) `DelReachable S (I,J) → DelReachable M (I,J)`. (V5) `IsCore S (I,J) → IsCore M (I,J)`.

**V2** is immediate: every entry of `pivot S i j` at (k,l) depends only on S_kl, S_il, S_kj, S_ij. The hypothesis i ∈ I, j ∈ J is essential, and it holds because the pivot is chosen inside S[I,J]. **V3** swaps the 2nd and 3rd branches of the definition.

**V1.** ε = ±1. Let A, B be row and column sets of equal size.
- i ∈ A: add S_kj·(row i of M) to row k of M, for k ∈ A, k ≠ i. In column l ≠ j this gives S_kl − εS_kjS_il + S_kj·εS_il = S_kl. In column j it gives εS_kj − εS_kj = 0. Hence det M[A,B] = ε·det S[A,B] if j ∉ B, and = −ε·(±det S[A∖i, B∖j]) if j ∈ B.
- i ∉ A, j ∈ B: transpose (V3) and use the previous item.
- i ∉ A, j ∉ B: the Schur complement of ε in S[A∪i, B∪j] is M[A,B], so det M[A,B] = ε·(±det S[A∪i, B∪j]).
All values lie in {0,±1}. (Lean: `eliminate_tu` in `M04_Signing.lean` is a compiled model for the last item.) ∎

**V4.** All deleted lines differ from row i and column j, since i ∈ I ⊆ A and j ∈ J ⊆ B at every stage (A,B). So it suffices to show: *if `DelStep S (A,B) (A,B∖l)`, l ≠ j, i ∈ A, j ∈ B, then `DelStep M (A,B) (A,B∖l)`*, and likewise for rows.
Formulas on A: M_il = εS_il and M_kl = S_kl − εS_kjS_il (k ≠ i); M_ij = −ε and M_kj = εS_kj.
1. *Column l sparse, S_il = 0.* Then M_kl = S_kl and M_il = 0. Still sparse.
2. *Column l sparse, S_il ≠ 0.* Then S_kl = 0 for k ≠ i. So M_il = εS_il and M_kl = −εS_kjS_il, that is **M_{·l} = −S_il·M_{·j}** on A, with −S_il = ±1. This is `colRepeat` with j' = j ∈ B, j ≠ l.
3. *S_{·l'} = σS_{·l} on A, l' ≠ l, l' ≠ j.* The formulas for columns ≠ j are linear in the column, so M_{·l'} = σM_{·l}. `colRepeat`.
4. *S_{·j} = σS_{·l} on A.* Then S_il = σε, and M_kl = S_kl − εS_kj·σε = S_kl − σS_kj = 0 for k ≠ i. Only M_il can be nonzero. `colSparse`.

So the type of deletion may change (2 and 4), but the deleted index does not. *Rows:* `DelStep S (A,B) (A',B') ↔ DelStep Sᵀ (B,A) (B',A')` (swap the constructors), then apply the column case to Sᵀ and V3. Finally induct along the chain: every stage contains (I,J), because deletions only shrink. Lean: generalise as "∀ x, ReflTransGen (DelStep S) x c → i ∈ c.1 → j ∈ c.2 → ReflTransGen (DelStep M) x c" and use head induction, with the monotonicity lemma c.1 ⊆ x.1, c.2 ⊆ x.2. ∎

**V5 (nothing more is deletable; the thesis omits this).** Suppose `DelStep M (I,J) c'`.
- *The deleted line is not row i or column j.* By step V4 applied to M at (i,j) (M_ij = −ε ≠ 0), the same line is deletable in S'' := `pivot M i j`. Compute S'': S''_ij = ε, S''_il = (−ε)(εS_il) = −S_il, S''_kj = −S_kj, and S''_kl = M_kl + ε(εS_kj)(εS_il) = S_kl. So S'' is S with **row i and column j negated**. Deletability is invariant under negating lines, so the line is deletable in S at (I,J). Contradiction.
- *Column j is deleted as sparse.* M_{·j} and S_{·j} have the same support, so column j is sparse in S. Contradiction.
- *Column j is deleted as ± column l'.* The relation is symmetric, so column l' ≠ j is also deletable in M. Back to the first item.
- Row i: transpose. ∎

**B.6.** Let (I,J) be reachable from S and i ∈ I, j ∈ J. If M[I,J] has a kind-3 decomposition with nA, nB ≥ 2, then by V4 and §1 so does M. Only V4 is used for the extension. V5 is what allows B.2 to be applied to M[I,J]; it is used for S := C, (I,J) := (univ,univ). ∎

## 3. Case order and negative clauses

Read "is a k-sum" as "after row and column permutations, a k-sum of TU matrices with m_L, m_R ≥ 2". Let P₁, P₂, P₃ say that T is such a 1-, 2-, 3-sum, P₄ that some pivot of T is such a 3-sum, and N that case 1 or 2 holds.
**Proved in §4:** N ∨ P₁ ∨ P₂ ∨ P₃ ∨ P₄. Then propositionally
 N ∨ P₁ ∨ (¬P₁ ∧ P₂) ∨ (¬P₁ ∧ ¬P₂ ∧ P₃) ∨ (¬P₁ ∧ ¬P₂ ∧ ¬P₃ ∧ P₄),
by taking the first of P₁,…,P₄ that is true. This is Artmann's Thm 2.4 with its negative clauses. ∎ (`by tauto`.)

- No information about core(T) is transferred to T here, so the thesis's phrase "no row/column sign changes … after which core(T) can be written as …" is never needed.
- Without the size bound the clauses are false as stated: for T = (1) ⊕₁ C, with C irreducible whose only decompositions are proper 2-sums, T fails cases 1–3 (its unbounded 1-sum has m_L = 1), and the literal clause "T is not a 1-sum" rules out cases 4–6 too.
- The canonical `SeymourCase1–4` are the positive parts only, and by K, P₁ ⇒ P₂ ⇒ P₃. So for the target just prove N ∨ P₃ ∨ P₄.

## 4. From Cor. 19.6b to all four cases (replaces Artmann Lemma 1.15)

Row form, Artmann letters: C = [L, D₁; D₂, R], TU and irreducible. The column form is the transpose.

### 4.1 Rank facts
(R1) If D is TU with rank ≤ 1, then D = u vᵀ with u, v ∈ {0,±1}. If D ≠ 0, take D_pq = ε ≠ 0, u := εD_{·q}, v := D_{p·}: the 2×2 minors vanish, so D_kl = εD_kqD_pl. If D = 0 take u = v = 0.
(R2) If D has rank 2 and D_pq = ε = ±1, then D' := D − εD_{·q}D_{p·} has rank ≤ 1. Its columns lie in col(D) ∩ {x_p = 0}, which is a proper subspace of col(D), since D_{·q} has p-entry ε.

### 4.2 Lemma B.2 (row form)
*If D₁, D₂ have rank ≤ 1 and m_L+n_L ≥ 4, m_R+n_R ≥ 4, then m_L, m_R ≥ 2.*
Proof for R; L is symmetric. By R1 the columns of the R-side are (d_j a; R_{·j}), a, d ∈ {0,±1}. If m_R = 0, then n_R ≥ 4 and each column is d_j a, so two are equal up to sign or one is 0. If m_R = 1, then n_R ≥ 3 and column j is (d_j a; r_j). If d_j = 0 it is sparse. So d_j = ±1 and, up to sign, the column is (a; d_jr_j) with d_jr_j ∈ {0,1,−1}. The values 1 and −1 cannot both occur: with a_k ≠ 0 the minor [a_k a_k; 1 −1] is −2a_k. (If a = 0 the column is sparse.) So at most 2 values occur among ≥ 3 columns, and two columns are equal up to sign. Contradiction. ∎ (Lean: `two_le_of_rank1_complement`.)

### 4.3 At most one of D₁, D₂ is nonzero, both of rank ≤ 1
After swapping blocks D₂ = 0, D₁ = a dᵀ. If D₁ ≠ 0, then (L a) and (dᵀ; R) are, up to the sign of one line, submatrices of C, hence TU: 2-sum. If D₁ = 0: 1-sum. By K, both are kind 3.

### 4.4 The (1,1) lemma
**Lemma S.** *Let C = [L, a dᵀ; g fᵀ, R] be TU and irreducible, with a, d, f, g ≠ 0 having entries in {0,±1}, and m_L, m_R ≥ 2. Then C has a kind-3 decomposition into TU summands with both row numbers ≥ 2* (possibly with other blocks).

For x ∈ {0,±1} write x ∈ G_L iff [L a; fᵀ x] is TU, and x ∈ G_R iff [x dᵀ; g R] is TU.

**(★) If 0, ε ∈ G_L and 0, ε ∈ G_R for some ε = ±1, then C is a 3-sum with these blocks.** Take canonical A := L, e := a, h := εf, f := d, g := εg, B := R. Then g hᵀ is unchanged.
- Left summand [L a a; εfᵀ 0 1]: multiply the last row by ε to get [L a a; fᵀ 0 ε]. A minor using at most one of the two a-columns is a minor of [L a; fᵀ 0] or [L a; fᵀ ε]. For one using both, subtract the first from the second: the column becomes (0; ε), so the minor is 0 or ± a minor of (L a), which is a submatrix of C up to sign because d ≠ 0.
- Right summand [0 1 dᵀ; εg εg R]: multiply its first two columns by ε to get [0 ε dᵀ; g g R], and argue in the same way.

**Determinant identity (I).** For square L', R' over a commutative ring,
 det[L', u pᵀ; q vᵀ, R'] = det L'·det R' − D·E, where D := det[L' u; vᵀ 0], E := det[R' q; pᵀ 0].
*Proof.* The matrix is X + UV with X = diag(L',R'), U = [u 0; 0 q], V = [0 pᵀ; vᵀ 0], so its determinant is det[X U; −V 1₂] (`Matrix.det_fromBlocks_one₂₂`). Call the two extra indices α, β: row α = (0, −pᵀ, 1, 0), row β = (−vᵀ, 0, 0, 1). Exchange rows α and β (sign −1) and group as (L',α | R',β). This gives N = [X₁, K; K, X₂] with X₁ = [L' u; −vᵀ 0], X₂ = [R' q; −pᵀ 0] and K zero except for a 1 in its last corner. Split the last row of the first block row as (−vᵀ, 0 | 0) + (0 | 0, 1). The first part is block triangular and gives det X₁ det X₂ = DE. The second gives −det L' det R'. So det N = DE − det L' det R', and the sign −1 gives (I). ∎

**(M) Every square submatrix R' of R with E = det[R' g'; d'ᵀ 0] = ±1 gives x := −E·det R' ∈ G_L** (g', d' are the restrictions). Proof: x ∈ {0,±1}. Minors of [L a; fᵀ x] that miss the last row or last column are minors of C up to sign. The others are D + x·l with l = det L'. By (I) the corresponding minor of C is l·det R' − D·E, and −E times it is D − E·det R'·l = D + x·l. ∎

**(Two values) If G_L contains two different values, then it contains 0 and one of ±1.** The only case to check is {1,−1}: D+l and D−l lie in {0,±1}, so |2D| ≤ 2 and D ∈ {0,±1}, i.e. 0 ∈ G_L.

**(Dichotomy) Either G_L contains two different values, or C is a 2-sum (D₂ = 0, up to swapping blocks) with both row numbers ≥ 2.**
Let P := supp g, Q := supp d, both nonempty. For i ∈ P, j ∈ Q the 1×1 submatrix (R_ij) has E = −g_id_j, so (M) gives g_id_jR_ij ∈ G_L. If these values are not all equal we are done. Otherwise R_ij = μg_id_j on P×Q for one μ ∈ {0,±1}, and μ ∈ G_L. Put R^μ := R − μ g dᵀ. It is 0 on P×Q and equals R elsewhere. Let H be the bipartite graph of the nonzero entries of R^μ (vertices: rows and columns of R).

*(a) H has a path from P to Q.* Take a shortest one, ρ₁,κ₁,ρ₂,…,ρ_t,κ_t with ρ₁ ∈ P, κ_t ∈ Q. By minimality only ρ₁ is in P, only κ_t is in Q, and R^μ(ρ_i,κ_j) ≠ 0 iff i = j or i = j+1. Let R' be R on these lines and P^μ be R^μ on them. P^μ is lower bidiagonal, so det P^μ = ±1. Let c be the (1,t) cofactor of R'. Deleting row 1 and column t leaves an upper triangular matrix with diagonal R(ρ_{i+1},κ_i) ≠ 0, so c = ±1. R' = P^μ + μg₁d_t·(unit at (1,t)), so det R' = det P^μ + μg₁d_tc. Also E = −g₁d_tc = ±1. (M) gives x = g₁d_tc·det R' = μ + δ with δ = g₁d_tc·det P^μ = ±1. So x ∈ G_L and x ≠ μ. Done.

*(b) No such path.* Let R_g ⊇ P, C_g be the rows and columns reachable from P, and R_d, C_d the rest; Q ⊆ C_d. Then
 R[R_g,C_d] = μ g dᵀ, R[R_d,C_g] = 0, g = 0 on R_d, d = 0 on C_g.
So C has two block forms with one zero off-diagonal block and the other of rank ≤ 1:
- Split 1, rows (L-rows ∪ R_g | R_d), columns (L-cols ∪ C_g | C_d): top right (a; μg)dᵀ, bottom left 0.
- Split 2, rows (R_g | L-rows ∪ R_d), columns (C_g | L-cols ∪ C_d): top right g(fᵀ, μdᵀ), bottom left 0.

If |R_d| ≥ 2, use split 1. If |R_g| ≥ 2, use split 2. The other side contains the L-rows, so it has ≥ 2 rows, and 4.3 gives TU summands. Otherwise |R_g| = |R_d| = 1, because m_R ≥ 2; say R_g = {r}, R_d = {r'}.
- A column in C_g has its only nonzero in row r: sparse. So C_g = ∅.
- Row r' is not sparse, and g_{r'} = 0, so there are j₁ ≠ j₂ in C_d with R_{r'j₁}, R_{r'j₂} ≠ 0.
- Column j is (d_ja; μg_rd_j; R_{r'j}). If d_j = 0 it is sparse. So d_{j₁}, d_{j₂} = ±1.
- Let σ_i := d_{j_i}R_{r'j_i} = ±1. If σ₁ = σ₂, the two columns are equal up to sign. If σ₁ = −σ₂, a row k with a_k ≠ 0 and row r' give the minor ±2. Contradiction in both cases. ∎

**Conclusion of Lemma S.** Apply the dichotomy to C, and to C with its blocks swapped (L↔R, a↔g, d↔f), which gives the statement for G_R. If a 2-sum arises, finish by K. Otherwise 0, ε ∈ G_L and 0, ε' ∈ G_R. If ε can be chosen equal to ε', use (★). If not, ε' = −ε, −ε ∉ G_L and ε ∉ G_R. Since −ε ∉ G_L, some L' has D − εl ∉ {0,±1}. But D and D + εl are in {0,±1} and l ∈ {0,±1}, so D = −εl = ±1. Likewise some R' has E + ε·det R' ∉ {0,±1}, while E and E − ε·det R' are fine, so E = ε·det R' = ±1. By (I), C has the minor l·det R' − DE = (−εD)(εE) − DE = −2DE = ±2. Contradiction. ∎

*Lean remarks.* For (a), add a source s joined to P and a sink t joined to Q and take a walk with length = dist (`SimpleGraph.Reachable.exists_walk_length_eq_dist`, `SimpleGraph.dist_le`). Adjacent vertices of the walk then have positions differing by at most 1, which gives the bidiagonal pattern. For (b), define R_g, C_g by reachability in H.

### 4.5 Rank (2,0): one pivot
Let rank D₁ = 2, D₂ = 0 ((0,2): swap blocks). Take D₁(i,j) = ε ≠ 0 and M := pivot C i j. By §2, M is TU and irreducible. Move column j to the left block and row i to the lower block:
- upper right: D₁(k,l) − εD₁(k,j)D₁(i,l), k ≠ i, l ≠ j: rank ≤ 1 by R2;
- lower left: row i is (εL_{i·}, −ε), row k ∈ R is (−εR_kjL_{i·}, εR_kj) = −R_kj·(row i): rank ≤ 1.
The new sizes are (m_L−1, n_L+1) and (m_R+1, n_R−1), so both sums stay ≥ 4. Then 4.2–4.4 give M a kind-3 decomposition with row numbers ≥ 2.

### 4.6 Assembly
S := Tᵀ, (I,J) a core of S (exists: each deletion lowers |I|+|J|), C := S[I,J]. Apply Cor. 19.6b (child A below) to C:
1. C or Cᵀ network ⇒ S or Sᵀ network: undo the deletions (`isNetworkMatrix_snoc{Row,Col}_{zero,single,copy}`, in `M13_CoreReplay.lean`, which has no olean yet) ⇒ `SeymourCase1 S`.
2. `SeymourCase2 C`: C is irreducible, so the reachable set is (univ,univ); compose σ, τ with the index equivalences ⇒ `SeymourCase2 S` with c = (I,J).
3. Split with both ranks ≤ 1 ⇒ (4.2–4.4, column form) kind-3 `IsSumOf C` ⇒ (§1) `SeymourCase3 S`.
4. Split with ranks {2,0} ⇒ (4.5) kind-3 `IsSumOf (pivot C i j)`. V2 and V4 say it is M[I,J] for M = pivot S i' j', reachable in M ⇒ (§1) `SeymourCase4 S`. ∎

### 4.7 Numerical checks (exact arithmetic, about 30,000 random irreducible TU matrices up to 6×6)
Identity (I) held on 400 random integer instances. No failure of: B.2 (rows ≥ 2); Lemma S's alternative (common ε, or a rank-sum ≤ 1 split with ≥ 2 rows on each side; the second occurred 334 times); 4.5 (about 41,000 pivots); V1 and irreducibility after a pivot (about 20,000).
Cor. 19.6b itself, on 17,663 zero patterns up to 6×6 (distinct up to row order): 17,288 have a split, 348 are (co)network, 27 are one of the two 5×5 matrices, and none is left over. Neither 5×5 matrix is network, conetwork or split. This is evidence, not proof.

## 5. Classical inputs in canonical vocabulary

I could **not** open Schrijver's book, so the numbers 19.6b and 20.2 and their wording rest on the thesis. An independent open source, Elbassioni–Makino, arXiv:1707.03914, Theorem 3 (citing Seymour, Schrijver, Truemper), states the 0/1 version with the same four alternatives, including "n₁+m₁ ≥ 4 and n₂+m₂ ≥ 4" and the rank patterns (0,0), (1,0), (1,1), (2,0). It says "for some positive integers" n_i, m_i, which we do not need. Thm 20.2, as the thesis uses it, concerns finding the split in polynomial time; only its existence content matters here, and it is contained in child A.

### 5.1 Child A: Cor. 19.6b / Artmann Thm 1.14 (the only hard input)
```lean
theorem CongruencyTU.Seymour.irreducible_cases :
    ∀ {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℤ), C.IsTotallyUnimodular →
      (∀ c', ¬ DelStep C (Finset.univ, Finset.univ) c') →
      SeymourCase1 C ∨ SeymourCase2 C ∨
      ∃ (I : Finset (Fin k)) (J : Finset (Fin n)),
        4 ≤ I.card + J.card ∧ 4 ≤ Iᶜ.card + Jᶜ.card ∧
        ((C.submatrix (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∉ J} => j.1)).map
            (Int.cast : ℤ → ℚ)).rank +
        ((C.submatrix (fun i : {i // i ∉ I} => i.1) (fun j : {j // j ∈ J} => j.1)).map
            (Int.cast : ℤ → ℚ)).rank ≤ 2 := by sorry
```
Faithfulness: alternative (iii) of the corollary (a sparse line or two dependent lines) is the negated hypothesis. For irreducible C, `SeymourCase2 C` says exactly "C is one of the two matrices up to permutation and signs". Degenerate sizes: a 0×n matrix with n ≥ 1 is not irreducible (`colSparse`), and 0×0 is a network matrix.

### 5.2 Artmann Lemma 1.15
Not a child. Its content is covered by Lemma S, 4.3 and 4.5. Stated literally it carries "no sign changes and permutations after which …" clauses that are awkward and unused.

### 5.3 Seymour 1980, for splitting child A later
Let `PivotMinor N M` mean: N is obtained from M by a finite sequence of pivots on nonzero entries, row/column permutations, sign changes and passing to submatrices (this is "minor" for the represented matroids). It needs a new definition file. Let R₁₂ˢ be the signed 6×6 matrix
`!![1,1,1,0,0,0; 1,1,0,1,0,0; 1,0,0,0,1,0; 0,1,0,0,0,1; 0,0,1,0,-1,-1; 0,0,0,1,-1,-1]`.
Its zero pattern is the standard R₁₂ as I remember it (Oxley / Seymour; **check against a source**). Computed: TU, irreducible, neither network nor conetwork, and its only splits with sizes ≥ 4 are the 6+6 one with ranks {0,2}.
For C TU and irreducible, let "3-connected" mean: no I, J with both sizes ≥ 4 and rank sum ≤ 1. (This agrees with matroid 3-connectivity, small cases aside: a 2-separation with a side of size ≤ 2 is a loop, coloop, or parallel/series pair. A side X of size 3 has r(X), r*(X) ≥ 2, so λ(X) ≤ 1 would make X both a triangle and a triad, and in a binary matroid circuits and cocircuits meet in an even number of elements.)
- **A1 (R₁₀ is a splitter):** C 3-connected with `PivotMinor baseR10 C` ⇒ `SeymourCase2 C`.
- **A2 (R₁₂ induces a 3-separation):** C irreducible with `PivotMinor R₁₂ˢ C` ⇒ C has the split of child A. (Seymour gives sides of size ≥ 6; ≥ 4 suffices.)
- **A3:** C 3-connected with neither minor ⇒ `SeymourCase1 C`.
- A ⇐ A1 + A2 + A3: if C is not 3-connected, it has a split. Otherwise: R₁₀ minor ⇒ case 2; R₁₂ minor ⇒ split; neither ⇒ case 1.
A3 is the largest piece (Tutte's graphic-matroid theorem, or Geelen–Gerards) and also contains the step from "graphic" to a signed `IsNetworkMatrix` (uniqueness of TU signings). I give these from memory of the literature. **Check them against Seymour (1980) or Oxley Ch. 13 before publishing them as children.**

## 6. Is the decomposition direction formalized in Lean?
No formalization was found (limited search, 2026-12-25).
- The Lean Seymour project (github.com/Ivan-Sergeyev/seymour) states it as `Matroid.IsRegular.isGood_of_rankFinite` in `Seymour/Results/HardDirection.lean`, with proof `sorry`. The README says only the composition direction is proved.
- arXiv:2509.20539 is about the composition direction. arXiv:2601.01255 is a blueprint; per its abstract it covers preservation under sums and regularity of graphic, cographic and R₁₀.
- arXiv:2602.12891 (PhD thesis, March 2026) says "decomposition direction remains unproved" and proposes three further papers: the splitter theorem, Kuratowski, and the rest.
- That statement would not give child A directly: it is about matroids built by sums, not a split with size bounds, and it targets an older Mathlib.

## 7. Recommended decomposition of `decomposition_cases_transpose`

| Child | Statement | Status |
|---|---|---|
| **A** `Seymour.irreducible_cases` | §5.1 | open, classical, hard |
| **B** `Seymour.irreducible_sum3_of_split` | below | proof complete in §4.1–4.4; new Lean, est. 600–1000 lines |
| **C** `Seymour.pivot_core` | below | §2; est. 200–300 lines |
| **D** `Seymour.decomp_extend` | below | §1; mostly in `M10_ArtmannBridge.lean` in row form |
| **E** `Seymour.network_extend` | below | lemmas exist in `M13_CoreReplay.lean` (uncompiled) |

```lean
theorem CongruencyTU.Seymour.irreducible_sum3_of_split :
    ∀ {k n kA nA kB nB : ℕ} (C : Matrix (Fin k) (Fin n) ℤ), C.IsTotallyUnimodular →
      (∀ c', ¬ DelStep C (Finset.univ, Finset.univ) c') →
      ∀ (rows : Fin k ≃ Fin kA ⊕ Fin kB) (cols : Fin n ≃ Fin nA ⊕ Fin nB)
        (A : Matrix (Fin kA) (Fin nA) ℤ) (B : Matrix (Fin kB) (Fin nB) ℤ)
        (e : Fin kA → ℤ) (f : Fin nB → ℤ) (g : Fin kB → ℤ) (h : Fin nA → ℤ),
        (∀ i j, C i j = sum3 A e f g h B (rows i) (cols j)) →
        4 ≤ kA + nA → 4 ≤ kB + nB →
        ∃ d : Decomp k n, d.kind = 3 ∧ d.IsSumOf C := by sorry

theorem CongruencyTU.Seymour.pivot_core :
    ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ), T.IsTotallyUnimodular →
      ∀ (i : Fin k) (j : Fin n), T i j ≠ 0 →
        (pivot T i j).IsTotallyUnimodular ∧
        ∀ c : Finset (Fin k) × Finset (Fin n), i ∈ c.1 → j ∈ c.2 → IsCore T c →
          IsCore (pivot T i j) c := by sorry

theorem CongruencyTU.Seymour.decomp_extend :
    ∀ {k n k' n' : ℕ} (T : Matrix (Fin k) (Fin n) ℤ), T.IsTotallyUnimodular →
      ∀ c : Finset (Fin k) × Finset (Fin n), DelReachable T c →
      ∀ (eI : Fin k' ≃ {i // i ∈ c.1}) (eJ : Fin n' ≃ {j // j ∈ c.2}) (d : Decomp k' n'),
        d.IsSumOf (T.submatrix (fun a => (eI a).1) (fun b => (eJ b).1)) →
        ∃ d' : Decomp k n, d'.kind = d.kind ∧ d'.IsSumOf T := by sorry

theorem CongruencyTU.Seymour.network_extend :
    ∀ {k n k' n' : ℕ} (T : Matrix (Fin k) (Fin n) ℤ), T.IsTotallyUnimodular →
      ∀ c : Finset (Fin k) × Finset (Fin n), DelReachable T c →
      ∀ (eI : Fin k' ≃ {i // i ∈ c.1}) (eJ : Fin n' ≃ {j // j ∈ c.2}),
        IsNetworkMatrix (T.submatrix (fun a => (eI a).1) (fun b => (eJ b).1)) →
        IsNetworkMatrix T := by sorry
```

Truth checks. **B:** e, f, g, h are arbitrary integers. If e fᵀ ≠ 0, then e and f have entries in {0,±1} (e_if_j ∈ {0,±1}, and some e_p, f_q ≠ 0; as integers |e_i|·|f_q| ≤ 1). If e fᵀ = 0, replace both by 0. The same for g, h. **C:** V1 and V5. `IsCore` cannot be weakened to "irreducible" alone, since the parent needs reachability, which it contains. **D:** the hypothesis forces nA, nB ≥ 2, and §1 keeps them. **E:** TU is used only to know the restored single entry is ±1. The conetwork case is E for Tᵀ with the transposed deletion chain.

### Reduction proofs
- **Parent ⇐ A + B + C + D + E:** §4.6. The parent itself must contain: a core exists; irreducibility of S[I,J] (`no_delStep_submatrix_of_isCore`); transport of `DelReachable` under transpose; R1, R2; the block computation of 4.5; and V2. In step 4, apply C twice: to C at (univ,univ), so that `pivot C i j` is TU and irreducible (needed for B), and to S at (I,J), so that (I,J) is reachable in `pivot S i' j'` (needed for D).
- **B:** B.2 (4.2, column form), then 4.3 if e fᵀ = 0 or g hᵀ = 0, else Lemma S, then K. Order of work: identity (I) → (M) → dichotomy → (★).
- **C:** V1, V3, V4, V5. **D:** §1 table. **E:** head induction with the `snoc` lemmas.
- **A ⇐ A1 + A2 + A3:** §5.3, later.

### Recommendation
1. Upload the sketch *parent ⇐ A* alone once B–E are proved locally. Then the only open child is a textbook statement that others can use. If a sketch is wanted sooner, use all five children; B–E are true and each closes independently.
2. Order of Lean work: C (short, no dependencies), D (rebuild the bridge file first), E (rebuild `M13_CoreReplay`), then B.
3. `artmann_lemma_B1` and the summand-transposition lemmas of the bridge file are not needed on this route. `two_le_of_rank1_complement`, the P-lemmas and B.3/B.4 are.

## 8. Not checked
Schrijver's book and Seymour's paper (not accessed); the R₁₂ pattern and A1–A3 (from memory, partly tested); all Lean snippets (not elaborated); Mathlib names other than `Matrix.det_fromBlocks_one₂₂`, `SimpleGraph.Reachable.exists_walk_length_eq_dist` and `SimpleGraph.dist_le`, which were found by grep.
