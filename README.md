# Prophet Inequalities with Conservative Predictions of Unknown Quality

**Yuanhongde Wang · 2026** · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)  
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24922336.svg)](https://doi.org/10.5281/zenodo.24922336)

A predictor observes the realized maximum $M$ and sends a value between $\alpha M$ and $M$ before the stopping policy draws its private coins. The policy knows the arrival laws. For the three-quarter welfare threshold, the exact worst-case ratio at each finite horizon $n\ge2$ is $(2+\alpha)/4$. The result includes independent laws with atoms. [Preprint PDF](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Original model of Brüstle, Cohen, and Leonardi](https://arxiv.org/abs/2602.17358v1)

## Results

| Model and information | Guarantee or bound | Scope |
| --- | --- | --- |
| Fixed-order three-quarter welfare threshold, hidden $\alpha$ | Exact $(2+\alpha)/4$ | Every $n\ge2$. At $\alpha=1/2$ a two-arrival law with tie-pass probability $1/2$ attains $5/8$, sharpening the earlier $3/(4\sqrt[3]{2})$ lower bound. |
| Fixed order, hidden $\alpha$, $1/2$ robustness | Sharp simultaneous curve $G(\alpha)=\min\{1/(2-\alpha),3/4\}$ | Two arrivals. One policy attains the whole curve. |
| Three arrivals, hidden $\alpha$ | All 37 tested laws admit $G$ throughout $[0,1]$ | Matching rational LP certificates for 36 Bernoulli variations and one game with three ternary marginals. The smallest optimal multiplier of $G$ is $1638/1591$. |
| Prophet Secretary, exact consistency | Sharp $\alpha+(1-\alpha)/n$ | Each fixed horizon, including when the predictor sees the random order. |
| i.i.d., hidden $\alpha$, exact or relaxed consistency | Sharp uniform curve $\alpha$ at consistency one. For each interior $\alpha$, the optimal guarantee tends to $\alpha$ as the required consistency tends to one. | Uniform over horizons. Equation (2) gives an explicit upper bound for each ternary witness. At fixed $n$, exact consistency permits sharp robustness $1/n$. |
| i.i.d., known $\alpha$ | $\Gamma'(1^-)=1$ and $\Gamma(1/2)<0.86332078$ | Uniform over horizons. The half-quality upper bound comes from a 400-draw rational Bellman recurrence. |

The unrestricted simultaneous fixed-order curve under $1/2$ robustness remains open for $n\ge3$. At half quality it lies between $5/8$ and $2/3$. The exact interior values of the known-quality i.i.d. curve $\Gamma$ also remain open.

## Reproduction

Run the commands from the repository root. The [build record](BUILD_STATUS.txt) gives the verified tool versions and outcomes.

### PDF

```sh
(cd paper && pdflatex -halt-on-error main.tex && bibtex main && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

### Rational certificates and experiments

The [exact checker](scripts/verify.py) uses only the Python standard library. It rebuilds the LPs and checks every primal row, dual column, and objective equality in the [saved vectors](scripts/lp_certificates.json). It also checks the half-quality threshold witness, the 400-draw bound, and a relaxed-consistency example.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B scripts/verify.py
```

The full [transcript](scripts/results.txt) starts with these exact checks and continues with the [six-quality LPs and horizon sweeps](scripts/probe.py). For a byte-for-byte comparison, use Python 3.12 with NumPy 2.5.5 and SciPy 1.18.1. With these packages available, run

```sh
export OPENBLAS_NUM_THREADS=1
probe_output=$(mktemp)
(python3 -B scripts/verify.py && python3 -B scripts/probe.py) > "$probe_output" &&
  diff -u scripts/results.txt "$probe_output"
```

If needed, install the two packages in a temporary directory first.

```sh
export OPENBLAS_NUM_THREADS=1
probe_deps=$(mktemp -d)
python3 -m pip install --target "$probe_deps" 'numpy==2.5.5' 'scipy==1.18.1'
export PYTHONPATH="$probe_deps"
```

To regenerate the saved LP vectors, run `OPENBLAS_NUM_THREADS=1 python3 -B scripts/finite_game.py` with SciPy installed. The [source audit](scripts/audit_sources.py) is a separate online check.

### Lean

The [Lean file](lean/ProphetConservative.lean) formalizes the two-arrival minimax theorem on independent finite supports, threshold inequalities, and random-arrival recurrences and limits. For the exact off-lattice theorem it verifies the quadratic identities and both lattice-pair inequalities. The paper proves the probabilistic reductions, shared rounding argument, and i.i.d. limits. Generative AI assisted with proof development, drafting, experiments, and formalization.

With the matching Lean 4.33.1 and Mathlib checkout available, run

```sh
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean lean/ProphetConservative.lean
```

The [verification log](lean/verification.log) records the axioms for all 32 public theorems.

## Citation and license

DOI: [`10.5281/zenodo.24922336`](https://doi.org/10.5281/zenodo.24922336). [Citation metadata](CITATION.cff) · [Zenodo metadata](.zenodo.json) · [Bibliography](paper/references.bib) · [Author email draft](docs/author_email_draft.md)

Code and scripts are licensed under the [MIT License](LICENSE). The manuscript, LaTeX source, bibliography, and PDF in `paper/` are licensed under [CC BY 4.0](paper/LICENSE).
