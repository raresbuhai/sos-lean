module

public import SumOfSquares.Calculus
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The toolkit

The toolkit states its facts as sum-of-squares proofs `SoS.Derives A k q Z g` over indeterminates
(`SumOfSquares/Proof.lean`), which are used by substitution (`SoS.Derives.apply`,
`SumOfSquares/Calculus.lean`) and give exact and approximate soundness
(`SumOfSquares/Soundness.lean`). This file only gathers the imports the toolkit files share.
-/
