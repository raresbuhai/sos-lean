# A file from OpenAI's library

This file is copied from OpenAI's [`openai/math`](https://github.com/openai/math)
(Apache-2.0, see [LICENSE](LICENSE)), at commit `4eaee87548250b2682affda7d05d947c05554bae`. That
library is on its own Lean and Mathlib, so it cannot be a dependency here. The paths, module names
and namespaces are OpenAI's.

* `OAI/Computability/MaxCut/Estimates/Density.lean` (here it imports only Mathlib): the standard
  Gaussian density, distribution function and quantile, and Borell's function
  `kernel t x y = x y + ∫₀ᵗ φ_r(Φ⁻¹(x), Φ⁻¹(y)) dr` (`φ_r` the density of a pair of standard
  Gaussians with correlation `r`), with its first and second derivatives and the identity for its
  Hessian. Changes: the module header (`module`, `public import`, `@[expose] public section`);
  imports of the needed parts of Mathlib instead of all of it, and no import of
  `OAI.Computability.MaxCut.Games.Identities` (unused here); three binders `hp` in `kernel_deriv_x`
  are given their type, for our Mathlib's `ContinuousOn.comp`.

It is used by the sum-of-squares proof of Majority is Stablest
(`SumOfSquares/Toolkit/Hypercube/MajorityIsStablest.lean`).
