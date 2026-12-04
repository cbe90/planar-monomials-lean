# Planar monomials in large characteristic

This is a Lean 4 formalization of the Dembowski–Ostrom conjecture for planar monomials in sufficiently large characteristic.

## Main theorem

**Theorem.** There exists an integer $k$ so that for all primes $p \ge k$ and all positive integers $n,d$, the map $x \mapsto x^d$ is planar on $\mathbb F_{p^n}$ if and only if there are integers $0\le i\le j<n$ such that

$$
d \equiv p^i+p^j \pmod{p^n-1}
\qquad\text{and}\qquad
\frac{n}{\gcd(j-i,n)}\ \text{is odd}.
$$

A function $f$ on a finite field is planar if $x\mapsto f(x+a)-f(x)$ is a bijection for every nonzero $a$. By a theorem of Coulter and Matthews, all monomial functions with exponents of the above form are planar for every odd prime $p$. The content of the theorem is that, for $p\ge k$, there are no others. The construction and optimization of an actual upper bound on $k$ is beyond the scope of this proof.

[Challenge.lean](Challenge.lean) states the theorem in Lean:

```lean
def IsPlanar {F : Type*} [Field F] (f : F → F) : Prop :=
  ∀ a ≠ (0 : F), Function.Bijective (fun x : F ↦ f (x + a) - f x)

theorem planar_monomial_exponent_of_large_characteristic :
    ∃ k : ℕ, ∀ p ≥ k, ∀ [Fact p.Prime], ∀ n > 0, ∀ d > 0,
      IsPlanar (fun x : GaloisField p n ↦ x ^ d) ↔
        ∃ i j : ℕ, i ≤ j ∧ j < n ∧
          d ≡ p ^ i + p ^ j [MOD p ^ n - 1] ∧
          Odd (n / Nat.gcd (j - i) n)
```

## Building and checking

[Solution.lean](Solution.lean) restates the theorem and proves it from the library [DembowskiOstrom/](DembowskiOstrom/). The library builds on [PlanarDegreeBound/](PlanarDegreeBound/), a formalization of the degree bound for planar functions of Beierle and Beyne. It follows the informal proof in [write-up/](write-up/), and its docstrings cite the labels of the write-up (`lem:…`, `prop:…`, `thm:…`).

From the repository root with [Elan](https://lean-lang.org/install/) installed, run

```sh
lake exe cache get
lake build
```

Lean and Mathlib are pinned to v4.36.0. The default targets are `Challenge`, `Solution` and `DembowskiOstrom`. The only `sorry` is the one in `Challenge.lean`, which marks the statement of record. The proved theorem depends only on the standard axioms:

```
#print axioms DembowskiOstrom.planar_monomial_exponent_of_large_characteristic
-- [propext, Classical.choice, Quot.sound]
```

On Linux with Bubblewrap installed, the following command compares the proved theorem with the statement of record:

```sh
lake comparator --config comparator.json
```

## Overview

| Directory | Write-up | Content |
|---|---|---|
| `DembowskiOstrom/Basic` | `overview.tex` | exponents, admissibility (A1)–(A3), DO exponents, digit sums, the ring `ℛ_n` |
| `DembowskiOstrom/Planarity` | `introduction.tex`, `overview.tex` | planar functions, admissibility of planar exponents, Coulter–Matthews |
| `DembowskiOstrom/Overview` | `overview.tex` | minimal counterexamples, restriction, digit sums, dilation |
| `DembowskiOstrom/Configurations` | `digits.tex` | configurations, digits, heights, cyclic configurations |
| `DembowskiOstrom/Circulants` | `circulants.tex` | the circulant theorem |
| `DembowskiOstrom/Lifting` | `lifting.tex` | the lifting theorem and the cancellation lemma |
| `DembowskiOstrom/Fourier` | `fourier.tex` | the Fourier inequality, including Vaaler's approximation of the sawtooth |
| `DembowskiOstrom/Sparse` | `sparse.tex` | sparse relations |
| `DembowskiOstrom/Strip` | `strip.tex` | the strip model |
| `DembowskiOstrom/Criterion` | `criterion.tex` | the criterion for DO exponents |
| `DembowskiOstrom/PrimeFactors` | `primefactors.tex` | the prime factors of the degree |
| `DembowskiOstrom/Localization` | `localization.tex` | localization |
| `DembowskiOstrom/SmallRadical` | `smallradical.tex` | degrees with small radical |
| `DembowskiOstrom/Main` | `overview.tex` | assembly of the main theorem |
| `PlanarDegreeBound` | — | the degree bound for planar functions of Beierle and Beyne (2025) |


## Resources that went into the proof

The proof was developed with AI agents in a research campaign on three open problems about planar functions, P1, P2 and P3, which are stated below. The work was split into runs. In each run, a chat model in ChatGPT or Claude received a shared research folder and coordinated researcher, verifier and auditor agents working in parallel. At the end of the run, it returned the updated folder for the next run. A time ledger in the folder recorded when each agent was working. The numbers below come from these ledgers.

This project ran on monthly subscriptions. With the available usage resets, its cost is below 400 USD.

### The three problems

The agents were given the following problems.

**P1.** For every finite abelian group $G$: if some function $f\colon G\to G$ is planar, then $G$ is elementary abelian.

Here $f$ is planar if for every nonzero $a\in G$ and every $b\in G$ the equation $f(x+a)-f(x)=b$ has exactly one solution $x\in G$. For the additive group of a finite field, this is the definition used above. The group $G$ is elementary abelian if $G\cong(\mathbb Z/p\mathbb Z)^r$ for a prime $p$ and an integer $r\ge0$.

**P2.** There is an integer $k\ge3$ such that the following holds for every prime $p\ge k$, all integers $n\ge1$ and $d\ge1$, and every $c\in\mathbb F_{p^n}^\times$. If $x\mapsto cx^d$ is planar on $\mathbb F_{p^n}$, then $d\equiv p^i+p^j\pmod{p^n-1}$ for some $0\le i\le j<n$.

**P3.** There are an infinite set $\mathcal S$ of odd prime powers and, for each $q\in\mathcal S$, a planar function $f_q\colon\mathbb F_q\to\mathbb F_q$ that is CCZ-equivalent neither to a Dembowski–Ostrom function on $\mathbb F_q$ nor to a Coulter–Matthews monomial on $\mathbb F_q$.

For $q=p^n$ with $p$ an odd prime, the Dembowski–Ostrom functions on $\mathbb F_q$ are the functions given by polynomials of the form

$$
\sum_{0\le i\le j<n} a_{ij}X^{p^i+p^j},\qquad a_{ij}\in\mathbb F_q .
$$

Two functions $f,g\colon\mathbb F_q\to\mathbb F_q$ are CCZ-equivalent if an affine bijection of $\mathbb F_q\times\mathbb F_q$ over $\mathbb F_p$ maps the graph $\lbrace(x,f(x)) : x\in\mathbb F_q\rbrace$ of $f$ onto the graph of $g$. The Coulter–Matthews monomials are the functions $x\mapsto x^{(3^t+1)/2}$ on $\mathbb F_{3^n}$ with $t\ge1$ and $\gcd(t,2n)=1$.

Together with the theorem of Coulter and Matthews, P2 gives the main theorem of this repository. P1 and P3 were not solved.

### Research on P1, P2 and P3

From 18 to 26 November 2026, there were 14 runs, 12 in ChatGPT and 2 in Claude. They took about 36.7 hours of run time and **229.6 agent-hours** in total. In a ChatGPT run, seven agents worked in parallel; in a Claude run, four. P2 was solved in the last run. The hours include the work on P1 and P3.

| Model | Roles | Agent-hours | Share |
| --- | --- | ---: | ---: |
| GPT-6.2 Astra | coordinator of the ChatGPT runs, primary researchers, final auditor | 111.0 | 48.3% |
| GPT-6.2 Sol | secondary researchers, verifier | 106.2 | 46.3% |
| Claude Fable 5.2 | coordinator of the Claude runs, primary researcher | 6.9 | 3.0% |
| Claude Opus 5.5 | secondary researcher, verifier | 5.5 | 2.4% |
| **Total** | | **229.6** | **100%** |

All models ran at maximum reasoning effort. Every run started in a new chat, which inherited only the shared folder: the research records, the status and the handoff notes of the previous run. Every few runs, the prompts were updated slightly. The updates concerned the wording of the research and handoff protocols, the number of researchers per model and the priorities of the three problems. Project maintenance and post-run evaluations consumed a few additional agent-hours that were not counted in the table above.

### Simplification and write-up

After P2 was solved, several runs from 26 to 29 November worked on simplifying the proof. Together, the runs took about 13.0 hours of run time and **30.5 agent-hours**.

| Model | Agent-hours | Share |
| --- | ---: | ---: |
| GPT-6.2 Astra | 17.0 | 55.6% |
| GPT-6.2 Sol | 7.3 | 24.1% |
| Claude Fable 5.2 | 3.8 | 12.5% |
| Claude Opus 5.5 | 1.7 | 5.5% |
| GPT-6 Astra Pro (coordinator of one run, in chat mode) | 0.7 | 2.3% |
| **Total** | **30.5** | **100%** |

The write-up was then generated with Claude Fable 5.2 (Max), using about **9 hours** of thinking and working time.

### Formalization

The Lean formalization was done with Claude Opus 5.5 (Extra High) in about **13 agent-hours**. The agents only received the .tex files of the write-up, not the original repository with the proof development.

**Notes on the numbers.** An agent-hour is one hour during which one agent was assigned to a task. The hours of agents working in parallel add up, and time spent waiting for tools counts. All numbers in the above tables are rounded, so the columns may not add up exactly.

## Maintainers

- *Christof Beierle (christof.beierle@rub.de) and Tim Beyne (tim.beyne@esat.kuleuven.be)*

## Disclaimer

We only claim correctness of the main statement, which the Lean formalization verifies. The proof given in the write-up has not yet been verified by humans. We are in the process of forming a working group to get a collective understanding of the full proof.
