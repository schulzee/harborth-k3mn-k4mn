# Harborth's Conjecture for $K_{3,m,n}$, $K_{4,m,n}$, All-Odd $K_{5,2a+1,2b+1}$, and Five-Row Infinite Families via Characteristic-2 Exterior Squares

**Author:** Thomas Schulze · **Release:** `v1.0.4` (`2026-12-24`) · **Zenodo DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25142836.svg)](https://doi.org/10.5281/zenodo.25142836)  
[Read the Paper (PDF, 35 pp.)](paper/paper_k3mn_k4mn.pdf) · [LaTeX Source](paper/paper_k3mn_k4mn.tex) · [Research Program Hub](https://github.com/schulzee/harborth-research)

> [!NOTE]
> **Self-contained, computer-free lower-bound proofs (zero unrefereed external dependencies, zero computer certificates):** All four main theorems below are proved directly inside [`paper/paper_k3mn_k4mn.tex`](paper/paper_k3mn_k4mn.tex) (Sections 2–7 and Appendix A), combined with the published straight-line upper bound of Harborth (1971) and Gethner et al. (2017) and the standard fact that every crossing-minimal drawing is good.
> **Explicit scope:** The results of this paper alone do not cover the full families $K_{5,2d,2h+1}$ for $d \ge 6$ or $K_{5,2b,2c}$ for $\max(b, c) \ge 6$, or all tripartite graphs with $l \ge 5$. The full conjecture for all $K_{l,m,n}$ remains **open**. Moreover, all arguments here assume good drawings and therefore prove Harborth's bound for the ordinary and rectilinear crossing numbers $\mathrm{cr}$ and $\overline{\mathrm{cr}}$, not for the independent odd crossing number $\mathrm{iocr}$.
> **AI-provenance & review status:** This manuscript and its optional corroboration script were developed and audited with substantial AI assistance (the three-pencil exterior-square Condition I reduction, face-operator spectral bound, first-order spoke exclusion, strict order inequality, coupled grid identities, pole-free exclusion, and uniform four-column inversion were developed with GPT-based Astra 6.3, independently audited by Claude Fable 5.2, Claude Opus 5.5, and Gemini-based Neon, and strengthened with Neon's three-line $a = 2$ base closure, computer-free $K_{5,2d,2h+1}$ ($d \le 5$) and all-$d$ convex proofs, and $a = 0$ base closure). **No human mathematician has yet refereed this paper.** Independent human verification is warmly welcomed.

> [!NOTE]
> **Version 1.0.4 (2026-12-24), corrections and clarifications:** Further blind automated AI referee audits read the whole text line by line. No theorem changes, and no proof changes its method. The changes are:
> 1. *Lagrange interpolation (Section 2):* the identities are now stated for nonempty node sets only. The text now says that degrees refer to the free variable before evaluation and that the coefficients are fixed across the sum.
> 2. *Proposition 5.3, splitting $M_{ij} = A_i + B_j$:* the earlier text called the two parts independent of all column labels, which was too broad. The text now states exactly which indices each part does not depend on, for a fixed base column.
> 3. *Tests with variable coefficients (Propositions 5.2, 5.3 and 7.3, Theorem 6.2):* leading coefficients are now taken for monomial tests first, and the identities are then extended by bilinearity.
> 4. *Small cases:* $N = 3$ in Theorem 2.2, $m = 0$ and $d = 2$ in Lemma 2.3, and vertices of degree 0 or 1 in Lemma 2.1 are now explicit.
> 5. *Order statements:* several terms were said to start at a given order where the proof gives only a lower bound for the order.
> 6. *Remarks on scope:* these now describe what this paper covers, and no longer serve as a list of open problems, because later papers settle some of those cases.
> 7. *Optional corroboration script:* the paper now defines the exterior-cut check exactly as the script performs it. The script is unchanged.

> [!NOTE]
> **Version 1.0.3 (2026-12-24), corrections:** A further round of blind automated AI referee audits found four general statements that were false or too broad as written. No theorem changes, and every case used in the proofs satisfies the corrected conditions.
> 1. *Section 3.1, injectivity of edge evaluation:* the conditions were stated for $P$ only, but the sentence also claimed the result for $Q$. The conditions are now stated for each space.
> 2. *Section 3.3, set-up of the crossing pairing:* the balance condition $|p_v - q_v| \le 1$ is now part of the set-up, not only of the master lemma.
> 3. *Proposition 5.1, degree bounds:* the proof now reduces to monomial tests first, and an exact degree increase is replaced by the upper bound that the proof needs.
> 4. *Remark on the open cases $d \ge 6$ (Section 7):* degree caps were read as lower bounds on degrees. The remark now states only what the caps allow.
>
> The version also makes smaller clarifications: slot order in Lemma 4.1, symmetry of the two odd parts in Condition I, boundary conventions in Proposition 7.3, notation, and some references.

> [!NOTE]
> **Subsequent Program Updates (2026-12-22):** The proofs of the main theorems passed `[2-ref]` independent blind automated AI referee audits (distinct from independent human peer review, which remains pending). Building strictly on this foundation, subsequent `[2-ref]` computer-free, zero-Zarankiewicz follow-up manuscripts (good drawings only — proving ordinary $\mathrm{cr}$ and rectilinear $\overline{\mathrm{cr}}$, not $\mathrm{iocr}$; human peer review pending) settle all $K_{5,m,n}$, $K_{6,m,n}$, $K_{7,m,n}$, $K_{8,8,n}$, $K_{8,9,n}$, $K_{8,10,n}$, $K_{9,9,2h+1}$, and all-size 1-page (convex) drawings of every $K_{l,m,n}$, moving the unique smallest open complete tripartite graph to **$K_{9,9,10}$** ($N = 28$, $|E| = 261$, $H(9,9,10) = 3{,}136$). See the [Research Program Hub](https://github.com/schulzee/harborth-research) for current status.

---

## 1. Main Results

Let $z(k) := \lfloor k/2 \rfloor \lfloor (k-1)/2 \rfloor$, $Z(a,b) := z(a)\,z(b)$, and let $H(l,m,n)$ denote Harborth's six-term conjectured crossing number for complete tripartite graphs:

$$H(l,m,n) := z(l)z(m) + z(m)z(n) + z(n)z(l) + z(l)\left\lfloor \frac{mn}{2} \right\rfloor + z(m)\left\lfloor \frac{nl}{2} \right\rfloor + z(n)\left\lfloor \frac{lm}{2} \right\rfloor.$$

- **Theorem 1.1 (Condition I Reduction for All $K_{l,m,n}$, Section 3):** Using complementary exterior squares on a three-pencil projective model in characteristic 2 together with a face-operator spectral bound (removing any circuit-count hypothesis for all-odd graphs), Harborth's lower bound $\mathrm{cr}(D) \ge H(l,m,n)$ on every good drawing $D$ reduces across all four parity classes to a single injectivity statement (Condition I) on $K_{2a+1, 2b+1, 2c}$.

- **Theorem 1.2 (All $K_{3,m,n}$ and $K_{1,m,n}$, Section 4):** For all integers $m, n \ge 1$,

$$\mathrm{cr}(K_{3,m,n}) = \overline{\mathrm{cr}}(K_{3,m,n}) = H(3,m,n), \qquad \mathrm{cr}(K_{1,m,n}) = \overline{\mathrm{cr}}(K_{1,m,n}) = H(1,m,n).$$

- **Theorem 1.3 (All $K_{4,m,n}$ and All-Odd $K_{5,2a+1,2b+1}$, Sections 5–6):** For all integers $m, n \ge 1$ and all integers $a, b \ge 0$,

$$\mathrm{cr}(K_{4,m,n}) = \overline{\mathrm{cr}}(K_{4,m,n}) = H(4,m,n), \qquad \mathrm{cr}(K_{5,2a+1,2b+1}) = \overline{\mathrm{cr}}(K_{5,2a+1,2b+1}) = H(5,2a+1,2b+1).$$

- **Theorem 1.4 (Computer-Free Five-Row Infinite Families, Section 7):** For every integer $h \ge 1$:
  - **(a)** $\mathrm{cr}(K_{5,2d,2h+1}) = \overline{\mathrm{cr}}(K_{5,2d,2h+1}) = H(5, 2d, 2h+1)$ for all $d \in \{1, 2, 3, 4, 5\}$;
  - **(b)** $\mathrm{cr}(D) \ge H(5, 2d, 2h+1)$ for every $d \ge 1$ and every good drawing $D$ of $K_{5,2d,2h+1}$ whose induced $K_{5,2d}$ subdrawing is convex.

- **Corollary 1.5 (Even–Even $K_{5,2b,2c}$ for $b, c \le 5$ and Balanced $K_{6,6,6}$, Section 7):** For all integers $b, c \in \{1, 2, 3, 4, 5\}$, $\mathrm{cr}(K_{5,2b,2c}) = \overline{\mathrm{cr}}(K_{5,2b,2c}) = H(5, 2b, 2c)$ (in particular $\mathrm{cr}(K_{5,6,6}) = 336$), and hence $\mathrm{cr}(K_{6,6,6}) = \overline{\mathrm{cr}}(K_{6,6,6}) = H(6, 6, 6) = 432$.

### Methodological Attribution

The characteristic-2 crossing-parity pairing and Lagrange-weight polynomial method used here build directly on the polynomial method for complete and complete bipartite crossing numbers originated by **OpenAI (2026)**, on the edge-chain formulation and local-detector architecture developed by **Schaefer and Štefankovič (`arXiv:2611.21516v1`, November 2026)**, and on **Tutte (1970)**. Because all proofs here operate on good drawings (where adjacent edges never cross), every local tournament is transitive, and every foundational lemma—including the ribbon-perturbation pairing (Lemma 2.1), the universal transitive local detector (Theorem 2.2), the characteristic-2 variable-coefficient symmetric even-tournament detector (Lemma 2.3), and the $K_{2,m,n}$ boundary family (Appendix A)—is proved in full inside the manuscript.

### Proof Architecture (35 Pages, Computer-Free)

1. **Self-Contained Foundations (Section 2):** Ribbon-perturbation pairing $R_D$ with cycle-tensor orthogonality and exact symmetrization $R_D(c_1, c_2) + R_D(c_2, c_1) = \langle \partial c_1, \partial c_2 \rangle$ (Lemma 2.1); universal transitive local detector over every field (Theorem 2.2); characteristic-2 derivations $\mathcal{D}_{2i}, \mathcal{D}_{2k+1}$ and variable-coefficient interior/full-square symmetric even-tournament detectors (Lemma 2.3).
2. **Condition I Reduction (Section 3):** Three-pencil projective coordinates, complementary spaces $P + Q = (N-3; l-1, m-1, n-1)$, local star rank/kernel lemmas for even and odd degrees, mixed-parity crossing bounds, all-even vertex-deletion averaging, and the all-odd face-operator spectral bound $N_f = M + S_f F$ ($d' \le h$, yielding $w(D) \ge H - 2k$).
3. **First-Order Spoke Exclusion for $K_{3,m,n}$ (Section 4):** Triangular basis change for $K_{2a+1,2d,2h+1}$, odd-center diagonal descent (Lemma 4.1), $a = 0$ base closure for all $K_{1,m,n}$ (Proposition 4.2), and first-order spoke exclusion at $a = 1$ via grid chains $L(g, q)$ and asymmetric extreme-coefficient bounds $[Z^{h+1}]H, [z^{h+1}]H$ (Theorem 4.3, working uniformly for all $d \ge 1, h \ge 1$).
4. **General Odd-Center Machinery (Section 5):** Strict spoke-vs.-grid order inequality $m > n$ (Proposition 5.1), coupled highest-pole and moving-terminal grid identities (Proposition 5.2), and unconditional exclusion of the pole-free case $L = 0$ for all $a, d \ge 2$ (Proposition 5.3).
5. **Four-Column Uniform Inversion (Section 6):** Three-line $a = 2$ base closure for $K_{5,4,2h+1}$ (Corollary 6.1) and uniform column inversion $t_i = 1/(\delta u_i)$ for $K_{2a+1, 4, 2h+1}$ ($a \ge 3$) via unit-triangular basis rewrite, omitted-$c \ge 1$ restoration, and three-stage diagonal descent (Theorem 6.2).
6. **Five-Row Infinite Families (Section 7):** Six-line order-gap lemma $\lambda \ge n - 1$ killing $d = 2, 3$ (Proposition 7.1), row-transfer product moments $C(i, j) = 0$ ($i$ or $j \in \{1, 2, 3\}$) and characteristic-2 $\Phi(g)$ kill of $d = 4, 5$ (Proposition 7.2), and zero-basis-change five-row $\delta$-inversion with natural exterior cuts closing all-$d$ convex $K_{5,2d,2h+1}$ (Proposition 7.3).
7. **Boundary Recap (Appendix A):** Self-contained 1.5-page recap of $\mathrm{cr}(K_{2,m,n}) = H(2,m,n)$ from Lemma 2.1 and Theorem 2.2 so boundary cases $K_{2,3,n}, K_{2,4,n}, K_{2,5,2h+1}$ have zero unrefereed dependencies.

---

## 2. Repository Layout

- [`paper/paper_k3mn_k4mn.pdf`](paper/paper_k3mn_k4mn.pdf) & [`paper/paper_k3mn_k4mn.tex`](paper/paper_k3mn_k4mn.tex) — Self-contained 35-page paper (standard journal typography, Table of Contents, Notation Quick-Reference Table, TikZ dependency roadmap, zero TeX warnings).
- [`verifiers/verify_k3mn_k4mn_corroboration.py`](verifiers/verify_k3mn_k4mn_corroboration.py) — Optional ~11-second pure-Python 3.10+ standard-library corroboration suite (zero third-party packages, zero floats, zero `/` divisions, zero `assert` statements; includes AST self-compliance check) running exact finite-field sanity checks over $\mathbb{F}_{2^{16}}$ on fixed seeded instances (not exhaustive over all drawings or tournaments): Foundations (Lemma 2.1, Theorem 2.2 on one seeded node tuple per $3 \le N \le 10$, Lemma 2.3 on one seeded tournament per $d = 2 \dots 6$), all four Theorem 1.1 polynomial dimension/deletion identity families on domain-restricted grids $0 \le a, b, c \le 8$, Theorem 1.2 grid-chain boundary, asymmetric $[Z^{h+1}]H, [z^{h+1}]H$ identities on $K_{3,6,3}$, and 9 seeded Condition I full-rank checks ($K_{1,4,3}$ through $K_{3,4,5}$), Theorem 1.3 basis rewrite, moving-terminal boundary, 3-stage diagonal descent, residue identity, and 9 seeded Condition I full-rank checks ($K_{5,4,3}$ through $K_{9,4,3}$), and Theorem 1.4 / Appendix A checks ($d = 5$ $\Phi(g)$ identity across 20 trials, five-row $\delta$-inversion $d = 2 \dots 12$, convex $W_{ij} = W_{ii}$ on one seeded cyclic order per $d = 2 \dots 5$, and 900 dimension checks plus 2 evaluation-rank checks for $K_{2,m,n}$).
- `SHA256SUMS` — Exact SHA-256 manifest covering all other release files.
- [`LICENSE`](LICENSE), [`CITATION.cff`](CITATION.cff), `.gitignore` — Dual code/manuscript licensing (MIT for code, scripts, and metadata; CC BY 4.0 for `paper/`).

---

## 3. Integrity Check and Optional Sanity Check

```bash
# Verify file integrity
shasum -a 256 -c SHA256SUMS

# Optional pure-stdlib finite-field & exact-integer corroboration (Python 3.10+, ~12s)
OMP_NUM_THREADS=1 python3 -B -O -W error verifiers/verify_k3mn_k4mn_corroboration.py
```

---

## 4. License and Citation

MIT License for code and metadata; CC BY 4.0 for `paper/` (see [`LICENSE`](LICENSE) and [`CITATION.cff`](CITATION.cff)).
