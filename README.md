# ma102-lean

Lean 4 formalisation following the structure of the LSE MA102 (*Mathematical Proof and Analysis*) course. Exercises are omitted, with only definitions and theorems formalised. Proofs are generally faithful to the lecture notes, though steps left informal in the notes have been made fully rigorous for Lean.

## Chapter 8: Sequences

### Theorems Covered
1. Uniqueness of limit
2. Eventually equal sequences
3. Limits preserve inequalities
4. Bernoulli's inequality
5. Geometric sequence convergence
6. Convergent sequences are bounded
7. Monotone convergence theorem
8. Algebra of limits
9. Squeeze theorem
10. Subsequence convergence
11. Bolzano–Weierstrass theorem

## Differences from the lecture notes

### Note on convergence:
In the lecture notes, $n > N$ is used in the definition of sequence convergence. In the formalisation, $n \geq N$ is used instead to ensure smoother behaviour with tactics in Lean 4.

### Note on natural numbers:
In the lecture notes, $1$ is the least natural number, whereas the standard `ℕ` type in Lean 4 takes $0$ as the least natural number. This does not significantly impact most proofs, and for theorems that depend directly on $\mathbb{N}$ (such as Bernoulli's inequality), including $0$ yields a slightly stronger result.
