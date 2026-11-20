# Files from TauCeti

These files are copied from [TauCeti](https://github.com/TauCetiProject/TauCeti) (Apache-2.0, see
[LICENSE](LICENSE)), with their paths, module names and copyright headers unchanged. TauCeti builds
against a different Mathlib, so it cannot be a dependency here; when it shares our Mathlib, this
folder can be replaced by it.

* `TauCeti.Probability.Distributions.Gaussian.Moments`, at commit
  `86e4f6bb08bff4f2abd612594e77b8beb27049e3`, unchanged (it imports only Mathlib): the moments of
  the real Gaussian distribution, `∫ (x - m)^{2n} dN(m, v) = vⁿ (2n - 1)!!` and the vanishing of the
  odd centered moments. It is used to identify the algebraic Gaussian expectation of the toolkit
  with the integral against Mathlib's `gaussianReal`
  (`SumOfSquares/Toolkit/Gaussian/Integral.lean`), for Gaussian rounding
  (`SumOfSquares/GaussianRounding.lean`) and for the expected maximum of Gaussians
  (`SumOfSquares/GaussianComparison/GaussianMax.lean`).
* `TauCeti.Probability.Distributions.Gaussian.IntegrationByParts`, with its dependencies
  `TauCeti.Probability.Distributions.Gaussian.Basic` and
  `TauCeti.MeasureTheory.Function.L1Space.CenteredMoment`, at the same commit, unchanged (they
  import only Mathlib and each other): Gaussian integration by parts (Stein's identity)
  `∫ (x - m) f(x) dN(m, v) = v ∫ f'(x) dN(m, v)`. It is used for the Sudakov–Fernique inequality
  (`SumOfSquares/GaussianComparison/SudakovFernique.lean`); `Gaussian.Basic` also for the expected
  maximum of Gaussians (`SumOfSquares/GaussianComparison/GaussianMax.lean`).
