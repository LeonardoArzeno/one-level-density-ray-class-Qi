# One-Level Density with Extended Support and Non-Vanishing Beyond 50% for Ray Class L-Functions over $\mathbb{Q}(i)$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25555106.svg)](https://doi.org/10.5281/zenodo.25555106)

**Author:** Leonardo Arzeno ([ORCID: 0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))
**Zenodo Preprint (v1.0.0):** [https://doi.org/10.5281/zenodo.25555106](https://doi.org/10.5281/zenodo.25555106) (Concept DOI: [10.5281/zenodo.25555105](https://doi.org/10.5281/zenodo.25555105))
**GitHub Release:** [v1.0.0](https://github.com/LeonardoArzeno/one-level-density-ray-class-Qi/releases/tag/v1.0.0)

## Main Results

- **Theorem 1.1 (Unconditional extended one-level density over $\mathbb{Q}(i)$):**
  For primitive ray class $L$-functions $L(s, \chi)$ over $\mathbb{Q}(i)$ averaged over conductors $\mathfrak{f} \subseteq \mathbb{Z}[i]$ with $\mathrm{N}(\mathfrak{f}) \in [Q/2, Q]$, the one-level density matches the Katz–Sarnak unitary prediction unconditionally for all smooth test functions with
  $$\operatorname{supp}\widehat{\phi} \subset \left(-2 - \frac{50}{1093},\; 2 + \frac{50}{1093}\right) \approx (-2.045746,\; 2.045746),$$
  providing the first unconditional extension beyond the $(-2, 2)$ diagonal range for a family of $L$-functions over a number field other than $\mathbb{Q}$ (extending Drappeau–Pratt–Radziwiłł `arXiv:2002.11968v2` via radial parity killing all odd characters $\chi(-1)=-1$, Atkin–Lehner unitary reduction $W_r = \sigma_{1/s}$ of cusp $1/s$ to $\infty$, Lokvenec-Guleska's nebentypus Kuznetsov sum formula, explicit unweighted and weighted spectral large sieves for even nebentypus over $\mathrm{SL}_2(\mathbb{Z}[i])$, and Blomer–Brumley's $\theta = 7/64$ spectral gap).

- **Corollary 1.2 (Non-vanishing beyond $50\%$ under GRH):**
  Assuming GRH for ray class $L$-functions over $\mathbb{Q}(i)$ (see Remark 1.4 regarding the December 2026 Lean 4 ERH/GRH formalization in `openai/math`), at least
  $$\frac{1143}{2236} - o(1) = 0.51118068\ldots - o(1) > 51.1\%$$
  of primitive ray class characters $\chi \pmod{\mathfrak{f}}$ with $\mathrm{N}(\mathfrak{f}) \in [Q/2, Q]$ satisfy $L(\frac12, \chi) \neq 0$, breaking the $50\%$ diagonal non-vanishing barrier for ray class $L$-functions for the first time.

- **Theorem 1.5 (Quintilinear Kloosterman-fraction estimate with congruence conditions over $\mathbb{Z}[i]$):**
  Gaussian-integer analogue of Drappeau (`Proc. LMS` 2017, Theorem 2.1) and Drappeau–Pratt–Radziwiłł (Proposition 3.1) for jointly even test functions and coupled coefficients $b_{n, r, s}$, proved self-containedly in Section 3 (via radial odd-character vanishing, Atkin–Lehner cusp reduction, and a 2D Gaussian theta majorant on $\mathrm{SL}_2(\mathbb{Z}[i])$) with exact regular and exceptional kernel equivalence to Watt (`Funct. Approx.` 2013, Theorem 10).

### Spectral-Gap Sensitivity Table

| Spectral gap input | $\theta = \vartheta/2$ | Support extension $\kappa$ | GRH non-vanishing $\ge 1 - (2+\kappa)^{-1}$ |
|---|---|---|---|
| Kim–Shahidi (2002) | `1/9` | `14/307` (`0.045603`) | `321/628` (`0.5111465`) |
| **Blomer–Brumley (2011, unconditional)** | **`7/64`** | **`50/1093` (`0.045746`)** | **`1143/2236` (`0.5111807`)** |
| Generalized Selberg Conjecture | `0` | `2/41` (`0.048780`) | `43/84` (`0.5119048`) |

## Repository Contents

- `paper/one_level_density_ray_class_Qi.tex` & `.pdf` — Complete self-contained manuscript.
- `scripts/verify_one_level_density_Qi.py` & `_output.txt` — Independent Python/SymPy + Gaussian-integer verification (exact symbolic ratio `= 1` for Watt Theorem 10 $\leftrightarrow$ DPR Proposition 3.1; all three spectral-gap exponent optimizations; radial evenness vanishing of all odd characters $\chi(-1)=-1$ mod $3$; Atkin–Lehner identity $S_{1/s,1/s}^{(\chi)} = S_{\infty,\infty}^{(\overline{\chi})}$; twisted cusp-switching identity; Watt's range hypotheses `(1.4.6)`–`(1.4.7)`, level-swapping induction $a_n \to 2$ ($1-\vartheta a_n > 5/9$), and exact $Q_0$-cancellation; Gaussian-integer CRT reciprocity; and ray class orthogonality mod $(2+i)(3+2i)$).
- `lean/OneLevelDensityQi.lean` & `_compile.log` — Lean 4 + Mathlib formal certification (zero `sorry`, zero warnings, standard axioms only) of Heath-Brown's combinatorial trichotomy for arbitrary finite $J$ (`combinatorial_trichotomy`), exact Watt $\leftrightarrow$ DPR spectral kernel equivalence (`watt_dpr_spectral_equivalence`), simultaneous existence of $(\lambda, \delta, \sigma, \rho)$ satisfying all 16 inequalities of `AdmissibleExponents` for all three spectral-gap regimes (`exponents_blomer_brumley`, `exponents_kim_shahidi`, `exponents_selberg`), and the rational GRH non-vanishing bounds (`grh_nonvanishing_certificates`).

## Reproduction

```bash
python scripts/verify_one_level_density_Qi.py
pdflatex -interaction=nonstopmode paper/one_level_density_ray_class_Qi.tex
lake env lean lean/OneLevelDensityQi.lean
```
