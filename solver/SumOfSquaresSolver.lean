module

public import SumOfSquaresSolver.Encoding
public import SumOfSquaresSolver.PolyTime.Rat
public import SumOfSquaresSolver.Ellipsoid
public import SumOfSquaresSolver.ListSystem
public import SumOfSquaresSolver.Moments
public import SumOfSquaresSolver.GridMoments
public import SumOfSquaresSolver.Lifted
public import SumOfSquaresSolver.PDTest
public import SumOfSquaresSolver.Separation
public import SumOfSquaresSolver.Algorithm.Padding
public import SumOfSquaresSolver.Algorithm.PDTestRows
public import SumOfSquaresSolver.Algorithm.PDTestRat
public import SumOfSquaresSolver.Algorithm.Monomials
public import SumOfSquaresSolver.Algorithm.RawPoly
public import SumOfSquaresSolver.Algorithm.Coords
public import SumOfSquaresSolver.Algorithm.Oracle
public import SumOfSquaresSolver.Algorithm.Loop
public import SumOfSquaresSolver.Algorithm.Core
public import SumOfSquaresSolver.Algorithm.PolyTime.Coords
public import SumOfSquaresSolver.Algorithm.PolyTime.Oracle
public import SumOfSquaresSolver.Algorithm.PolyTime.Loop
public import SumOfSquaresSolver.Algorithm.PolyTime
public import SumOfSquaresSolver.Algorithm.Budget
public import SumOfSquaresSolver.Algorithm.Parameters
public import SumOfSquaresSolver.Algorithm.Sizes
public import SumOfSquaresSolver.Algorithm.Correct
public import SumOfSquaresSolver.Main
public import SumOfSquaresSolver.Spec
public import SumOfSquaresSolver.Soundness
public import SumOfSquaresSolver.ProverSpec
public import SumOfSquaresSolver.ProverDecode
public import SumOfSquaresSolver.Prover.Defs
public import SumOfSquaresSolver.Prover.Semantics
public import SumOfSquaresSolver.Prover.Valid
public import SumOfSquaresSolver.Prover.Ball
public import SumOfSquaresSolver.Prover.Gram
public import SumOfSquaresSolver.Prover.Lift
public import SumOfSquaresSolver.Prover.Spread
public import SumOfSquaresSolver.Prover.Extract
public import SumOfSquaresSolver.Prover.Correct
public import SumOfSquaresSolver.Prover.PolyTime
public import SumOfSquaresSolver.ProverMain

/-!
# The sum-of-squares algorithm

The sum-of-squares algorithm on multitape Turing machines, specified in
`SumOfSquaresSolver/Spec.lean` and proved as `SoS.Solver.exists_solver`
(`SumOfSquaresSolver/Main.lean`); sum-of-squares proofs apply to its output
(`SumOfSquaresSolver/Soundness.lean`). The algorithm that finds sum-of-squares proofs, by the
solver in degree `2` on their Gram matrices, is specified in `SumOfSquaresSolver/ProverSpec.lean`
and proved as `SoS.Solver.exists_prover` (`SumOfSquaresSolver/ProverMain.lean`). See `README.md`
in this package for the design and a map of the files.
-/
