# Local transfer to a prescribed ray in Lean 4

The entry point is `AngleProof.lean`. The main results are `Ray.local_comparison` and `Ray.local_ray` in `AngleLocal.lean`, and `Ray.gain` in `AngleGain.lean`. They are conditional implications for a function \(z:\mathbb R\to\mathbb C\). The intended application is \(z(v)=\zeta(1/2+iv)\). The analytic hypotheses for that function remain open in this formalization.

## Main statements

Write \(L=\log t\), \(M=\lVert z(t)\rVert\), and fix a common nonnegative error constant \(c\). Define
\[
  \Omega=\tfrac12\log(t/(2\pi)),\quad h=\pi/\Omega,\quad
  H=\log(L/B)/\pi,\quad I=[t-H,t+H],\quad K=565c+16 .
\]
The condition `Ray.Range` is \(t>0,\ L\ge\max(500,4c),\ c\ge0,\ 1\le B\le L/10\). The threshold 500 is a sufficient condition for the elementary estimates. It gives no effective starting height for the analytic inputs.

* **Comparison.** Assume `Ray.Range` and `Ray.Estimates` at \(t,B,c\). If \(R\ge0\) bounds every positive \(r\) for which \(z(v)=r e^{i\theta}\) at some \(v\in I\), then
  \[
       M\le 8(L/B) R + K e^{4B} L .
  \]
  The cap formulation applies to an empty ray and permits taking the paper's maximum whenever it exists.
* **Positive ray.** Under the same range and analytic inputs, if \(M>2K e^{4B}L\), then for every real \(\theta\) some \(v\in I\) and \(r>0\) satisfy
  \[
        z(v)=r e^{i\theta},\qquad r> BM/(16L).
  \]
  The Lean conclusion uses complex equality and a strictly positive real scalar.
* **Optimized gain.** Assume the range at \(B=1\) and the estimates for every admissible \(B\) with the same \(c\). If \(M/L\ge e^8\) and \(M/L>(2K)^2\), the choice \(B=\log(M/L)/8\) lies in range. For every angle the proof produces a positive sample with
  \[
       |v-t|\le \frac{1}{\pi}\log\frac{8L}{\log(M/L)},\qquad
       r>\frac{M\log(M/L)}{128L}.
  \]
  The proof gets the required upper bound on \(M\) from the model at \(B=1\).

## Exact analytic assumptions

The two fields of `Ray.Estimates` have the following content.

1. For a real phase \(V\) continuous on \(I\) and a real function \(Z\), assume for \(|u|\le H\)
   \[
   e^{iV(t+u)}z(t+u)=Z(t+u),\qquad
   |V(t+u)-V(t)-\Omega u|\le c(1+H^2)/t,\qquad
   |Z(t+u)-P(u)|\le c e^{-L/4}.
   \]
   Here \(N=\lfloor e^\Omega\rfloor\) and
   \[
    P(y)=2\Re\sum_{n=1}^{N}e^{iV(t)}n^{-1/2} e^{-it\log n}
                             e^{i(\Omega-\log n)y}.
   \]
   Lean sums over `range N` and offsets the index by one. The phase tolerance in `Ray.Hardy` is written as \(\Omega d\), with \(d=c(1+H^2)/(t\Omega)\).
2. For every \(|\delta|\le 1/2\) and \(|\lambda|\le\Omega\), with \(y_j=h(j+\delta)\), assume convergence and both single-frequency estimates
   \[
   \left|\sum_{j\in\mathbb Z}w(y_j)e^{i\lambda y_j}\right|
      \le c\Omega e^{4B} E(|\lambda|),\qquad
   \left|\sum_{j\in\mathbb Z}w(y_j)\operatorname{sinc}(\Omega y_j)e^{i\lambda y_j}-1\right|
      \le c e^{4B} E(\Omega-|\lambda|).
   \]
   Here \(E(x)=e^{-x/2}/(1+x)^2\) and \(w(y)=e^{B(1-\cosh(\pi y))-y^2}\operatorname{sinc}(By)^2\), with \(\operatorname{sinc}(0)=1\). `Ray.Approx` uses `HasSum`, so the hypothesis requires actual convergence over finite subsets of the integer lattice.

The Lean proofs do not establish the functional equation, the Hardy function model via Riemann–Siegel and Stirling, the Fourier decay, Poisson summation or the resulting single-frequency estimates for this weight. They also leave the global large-value theorem, the limiting corollary and the shrinking-interval and repeated-hit results of Sections 4–5 outside the formalization. No zeta-specific analytic fact is added as a Lean axiom.

## Proof map

All names below belong to `Ray`.

* `AngleBase`, `AngleMass`. The translated grid, integer phase and sign, sinc and weight bounds. With \(D(x)=1/(1+x^2)\), telescoping \(x/(1+|x|)\) bounds \(\sum_j D(h(j+\delta))\) on every finite subset by \(8/h\). The weight mass is at most \(16/(Bh)\). On \(|y|\ge H-h\) the weight is at most \(e^{-3L/10}D(y)\).
* `AngleSpectrum`, `AngleSampling`. Telescoping the reciprocal \(1/(1+\log n)\) gives \(\sum_{n\le N}n^{-1/2}E(\log n)\le4\). Finite linear combinations of infinite sums give signed and interpolated errors at most \(8c\Omega e^{4B}\) and \(8c e^{4B}\). Alternation by \((-1)^{k+j}\) changes the frequencies to \(-\log n\).
* `AnglePoly`, `AngleGram`. \(|P|\le4\sqrt N\) and a Lipschitz bound \(4\Omega\sqrt N\). The intermediate value theorem on a bracket of radius \(d\) produces an exact Gram point. The phase identity gives a real signed radius there.
* `AngleUnsigned`, `AngleTransfer`. The inequality \(|wsp|+wbp\le 2w\max(bp,0)\) for \(w\ge0, |s|\le1, |b|=1\) accounts for the signed correction. The proof bounds both discarded tails in a single inequality on arbitrary finite subsets, then passes to the limit. The resulting comparison keeps the two sampling errors, model error, phase displacement and tail separate in `budget`.
* `AngleParameters`, `AngleLocal`, `AngleGain`. Specialization to the frequencies, coefficients, cutoff and radius above. The tail contribution is bounded by \((8/h)\,8e^{-L/20}\). The proofs then derive the local comparison, strict positive sample and optimized gain.

## Replay

The project pins Lean 4.34.1 and mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. With Git, Python 3 and elan installed, run the following from this directory using a clean prebuilt mathlib checkout with its cached dependencies.

```text
python replay.py --mathlib /path/to/clean/prebuilt/mathlib --jobs 3
```

Alternatively, initialize the included Lake project in this directory.

```text
lake update
lake exe cache get
python replay.py
```

The replay uses a fresh temporary directory, prints SHA-256 digests of the source files, rebuilds with warnings treated as errors and checks each named theorem and lemma with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. It runs the toolchain's `leanchecker` on every project module. The mathlib build is an external dependency. The optional `--compile-only` flag skips kernel replay. The full verification record is in `replay.txt`.
