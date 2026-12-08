import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.MvPolynomial.Eval

abbrev PeriodicMpsCore := Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
abbrev PeriodicMpsTensor (N : ℕ) := (Fin N → Fin 2) → ℂ

/-- Equation (1) with both bond dimensions equal to two.
The list product preserves the order of the sites. -/
noncomputable def periodicMpsTensor (N : ℕ) (A : PeriodicMpsCore) : PeriodicMpsTensor N :=
  fun word => Matrix.trace (List.ofFn (fun i => A (word i))).prod

/-- The five generators of the trace algebra in §3.1. -/
noncomputable def periodicMpsTraceCoordinates (A : PeriodicMpsCore) : Fin 5 → ℂ :=
  ![Matrix.trace (A 0), Matrix.trace (A 1), Matrix.trace (A 0 * A 0),
    Matrix.trace (A 0 * A 1), Matrix.trace (A 1 * A 1)]

/-- The affine Zariski closure of the image, cut out by all polynomials
that vanish on the tensors of matrix pairs. -/
def periodicMpsVariety (N : ℕ) : Set (PeriodicMpsTensor N) :=
  {T | ∀ f : MvPolynomial (Fin N → Fin 2) ℂ,
    (∀ A : PeriodicMpsCore, MvPolynomial.eval (periodicMpsTensor N A) f = 0) →
      MvPolynomial.eval T f = 0}

/-- A point in a fiber of the trace parametrization is a trace tuple
realized by some matrix pair producing T. -/
def periodicMpsTraceFiber (N : ℕ) (T : PeriodicMpsTensor N) : Set (Fin 5 → ℂ) :=
  {t | ∃ A : PeriodicMpsCore, periodicMpsTraceCoordinates A = t ∧ periodicMpsTensor N A = T}

/-- On a nonempty principal open in the image closure, every trace fiber
has exactly N points. -/
def wishpool_target_prop : Prop :=
  ∀ N : ℕ, 5 ≤ N →
    ∃ f : MvPolynomial (Fin N → Fin 2) ℂ,
      (∃ A : PeriodicMpsCore, MvPolynomial.eval (periodicMpsTensor N A) f ≠ 0) ∧
      ∀ T ∈ periodicMpsVariety N, MvPolynomial.eval T f ≠ 0 →
        Nonempty (periodicMpsTraceFiber N T ≃ Fin N)
