import Mathlib
import Target

private lemma cayley_hamilton_2x2 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X * X = X.trace • X - X.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply] <;> ring

private lemma polar_2x2 (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    X * Y + Y * X = X.trace • Y + Y.trace • X +
      ((X * Y).trace - X.trace * Y.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.mul_apply] <;> ring

private lemma trace_sq_2x2 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (X * X).trace = X.trace ^ 2 - 2 * X.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply]
  ring

private lemma comm_trace_zero (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (X * Y - Y * X).trace = 0 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply]
  ring

private lemma comm_mul_right_trace_zero (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ((X * Y - Y * X) * Y).trace = 0 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply]
  ring

private lemma comm_sq_eq (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (X * Y - Y * X) * (X * Y - Y * X) =
      (-(X * Y - Y * X).det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := cayley_hamilton_2x2 (X * Y - Y * X)
  rw [comm_trace_zero, zero_smul, zero_sub, ← neg_smul] at h
  exact h

private lemma trace_X_comm_Y (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (X * (X * Y - Y * X) * Y).trace = (X * Y - Y * X).det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply]
  ring

private lemma trace_X_comm_X_Y (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (X * (X * Y - Y * X) * (X * Y + Y * X)).trace = X.trace * (X * Y - Y * X).det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply]
  ring

private lemma trace_X_comm_Y_sq (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (X * (X * Y - Y * X) * (Y * Y)).trace = Y.trace * (X * Y - Y * X).det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply]
  ring

private lemma trace_comm_X_Y_sym (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ((X * Y - Y * X) * (X * Y + Y * X)).trace = 0 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply]
  ring

private lemma trace_comm_Y_sq (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ((X * Y - Y * X) * (Y * Y)).trace = 0 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply]
  ring

private lemma traceless_sq (B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.trace = 0) :
    B * B = (-B.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := cayley_hamilton_2x2 B
  rw [hB, zero_smul, zero_sub, ← neg_smul] at h
  exact h

private lemma traceless_B_A_B (A B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.trace = 0) :
    B * A * B = (A.trace * (-B.det)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (A * B).trace • B - (-B.det) • A := by
  have h1 : B * A = A.trace • B + (A * B).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A * B := by
    have hp := polar_2x2 A B
    rw [hB, zero_smul, add_zero, mul_zero, sub_zero] at hp
    exact eq_sub_of_add_eq' hp
  calc B * A * B
      = (A.trace • B + (A * B).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A * B) * B := by rw [h1]
    _ = A.trace • (B * B) + (A * B).trace • B - A * (B * B) := by
        simp [sub_mul, add_mul, Matrix.mul_assoc]
    _ = A.trace • ((-B.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) + (A * B).trace • B -
          A * ((-B.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [traceless_sq B hB]
    _ = (A.trace * (-B.det)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (A * B).trace • B - (-B.det) • A := by
        simp [smul_smul]

private lemma comm_det_traceless (A B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.trace = 0) :
    (A * B - B * A).det = (-B.det) * (A.trace ^ 2 - 4 * A.det) - (A * B).trace ^ 2 := by
  have hB' : B 0 0 + B 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hB
  have hB11 : B 1 1 = -B 0 0 := eq_neg_of_add_eq_zero_right hB'
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, hB11]
  ring

private lemma comm_scale_B (A0 A1 : Matrix (Fin 2) (Fin 2) ℂ) (c0 c1 : ℂ) :
    A0 * (c1 • A1 - c0 • A0) - (c1 • A1 - c0 • A0) * A0 = c1 • (A0 * A1 - A1 * A0) := by
  ext i j
  simp [Matrix.mul_sub, Matrix.sub_mul]
  ring

private def uSeq (t d : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | k + 2 => t * uSeq t d (k + 1) - d * uSeq t d k

private def pSeq (t d : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => t
  | k + 2 => t * pSeq t d (k + 1) - d * pSeq t d k

private lemma mat_pow_eq (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ k : ℕ, X ^ (k + 1) =
      uSeq X.trace X.det (k + 1) • X - (X.det * uSeq X.trace X.det k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | 0 => by simp [uSeq]
  | k + 1 => by
    rw [pow_succ, mat_pow_eq X k, sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      cayley_hamilton_2x2 X]
    ext i j
    simp [uSeq]
    ring

private lemma trace_mat_pow (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ k : ℕ, (X ^ k).trace = pSeq X.trace X.det k
  | 0 => by simp [pSeq]
  | 1 => by simp [pSeq]
  | k + 2 => by
    have hpow : X ^ (k + 2) = X ^ k * (X * X) := by
      rw [pow_succ, pow_succ, Matrix.mul_assoc]
    rw [hpow, cayley_hamilton_2x2 X, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul]
    have h1 : X ^ k * X = X ^ (k + 1) := by rw [pow_succ]
    rw [h1, trace_mat_pow X (k + 1), trace_mat_pow X k]
    simp [pSeq, smul_eq_mul]

private lemma pSeq_scale (s t d : ℂ) :
    ∀ k : ℕ, pSeq (s * t) (s ^ 2 * d) k = s ^ k * pSeq t d k
  | 0 => by simp [pSeq]
  | 1 => by simp [pSeq]
  | k + 2 => by
    simp only [pSeq, pSeq_scale s t d (k + 1), pSeq_scale s t d k]
    ring

private lemma trace_pow_mul_K_mul_A1 (A0 A1 : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    (A0 ^ k * (A0 * A1 - A1 * A0) * A1).trace =
      uSeq A0.trace A0.det k * (A0 * A1 - A1 * A0).det := by
  cases k with
  | zero =>
    simp [uSeq, comm_mul_right_trace_zero]
  | succ m =>
    rw [mat_pow_eq A0 m]
    rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      trace_X_comm_Y, comm_mul_right_trace_zero]
    simp

private lemma trace_pow_mul_K_mul_A1sq (A0 A1 : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    (A0 ^ k * (A0 * A1 - A1 * A0) * (A1 * A1)).trace =
      uSeq A0.trace A0.det k * A1.trace * (A0 * A1 - A1 * A0).det := by
  cases k with
  | zero =>
    simp [uSeq, trace_comm_Y_sq]
  | succ m =>
    rw [mat_pow_eq A0 m]
    rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      trace_X_comm_Y_sq, trace_comm_Y_sq]
    simp [mul_assoc]

private lemma trace_pow_mul_K_mul_sym (A0 A1 : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    (A0 ^ k * (A0 * A1 - A1 * A0) * (A0 * A1 + A1 * A0)).trace =
      uSeq A0.trace A0.det k * A0.trace * (A0 * A1 - A1 * A0).det := by
  cases k with
  | zero =>
    simp [uSeq, trace_comm_X_Y_sym]
  | succ m =>
    rw [mat_pow_eq A0 m]
    rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      trace_X_comm_X_Y, trace_comm_X_Y_sym]
    simp [mul_assoc]

private lemma trace_pow_mul_K_sq (A0 A1 : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    (A0 ^ k * ((A0 * A1 - A1 * A0) * (A0 * A1 - A1 * A0))).trace =
      (-(A0 * A1 - A1 * A0).det) * pSeq A0.trace A0.det k := by
  rw [comm_sq_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, trace_mat_pow]
  simp [smul_eq_mul]

private lemma trace_pow_mul_traceless (A0 B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.trace = 0)
    (k : ℕ) : (A0 ^ k * B).trace = (A0 * B).trace * uSeq A0.trace A0.det k := by
  cases k with
  | zero => simp [uSeq, hB]
  | succ m =>
    rw [mat_pow_eq A0 m]
    simp only [sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hB, smul_eq_mul]
    ring

private lemma trace_pow_mul_B4 (A0 B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.trace = 0) (k : ℕ) :
    (A0 ^ k * (B * B * B * B)).trace = (-B.det) ^ 2 * pSeq A0.trace A0.det k := by
  have hB4 : B * B * B * B = ((-B.det) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc B * B * B * B = (B * B) * (B * B) := by simp [Matrix.mul_assoc]
      _ = ((-B.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            ((-B.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [traceless_sq B hB]
      _ = ((-B.det) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          simp [smul_smul, sq]
  rw [hB4, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, trace_mat_pow]
  simp [smul_eq_mul]

private lemma trace_pow_mul_B3 (A0 B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.trace = 0) (k : ℕ) :
    (A0 ^ k * (B * B * B)).trace = (-B.det) * (A0 * B).trace * uSeq A0.trace A0.det k := by
  have hB3 : B * B * B = (-B.det) • B := by
    rw [traceless_sq B hB, smul_mul_assoc, Matrix.one_mul]
  rw [hB3, Matrix.mul_smul, Matrix.trace_smul, trace_pow_mul_traceless A0 B hB k]
  simp [smul_eq_mul, mul_assoc]

private lemma trace_pow_mul_B_A0_B (A0 B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.trace = 0) (k : ℕ) :
    (A0 ^ (k + 1) * (B * A0 * B)).trace =
      (-B.det) * A0.det * pSeq A0.trace A0.det k +
        (A0 * B).trace ^ 2 * uSeq A0.trace A0.det (k + 1) := by
  rw [traceless_B_A_B A0 B hB, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul]
  have hA : A0 ^ (k + 1) * A0 = A0 ^ (k + 2) := (pow_succ A0 (k + 1)).symm
  rw [hA, trace_mat_pow, trace_mat_pow, trace_pow_mul_traceless A0 B hB (k + 1)]
  simp only [pSeq, smul_eq_mul]
  ring

private lemma prod_ofFn_linear {N : ℕ} (A : PeriodicMpsCore) (c : Fin N → Fin 2 → ℂ) :
    (List.ofFn (fun i : Fin N => c i 0 • A 0 + c i 1 • A 1)).prod =
      ∑ w : Fin N → Fin 2, (∏ i : Fin N, c i (w i)) •
        (List.ofFn (fun i : Fin N => A (w i))).prod := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => c i.succ)]
    rw [Matrix.mul_sum]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    have hsplit : ∀ f : (Fin (n + 1) → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
        (∑ w : Fin (n + 1) → Fin 2, f w) =
          (∑ w : Fin n → Fin 2, f (Fin.cons 0 w)) +
          (∑ w : Fin n → Fin 2, f (Fin.cons 1 w)) := by
      intro f
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2))]
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.consEquiv]
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
      simp [smul_smul, mul_comm]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
      simp [smul_smul, mul_comm]

private noncomputable def sitePoly (N : ℕ)
    (coeffs : Fin N → Fin 2 → MvPolynomial (Fin N → Fin 2) ℂ) :
    MvPolynomial (Fin N → Fin 2) ℂ :=
  ∑ w : Fin N → Fin 2, (∏ i : Fin N, coeffs i (w i)) * MvPolynomial.X w

private lemma eval_sitePoly (N : ℕ) (A : PeriodicMpsCore)
    (coeffs : Fin N → Fin 2 → MvPolynomial (Fin N → Fin 2) ℂ) :
    MvPolynomial.eval (periodicMpsTensor N A) (sitePoly N coeffs) =
      Matrix.trace (List.ofFn (fun i : Fin N =>
        (MvPolynomial.eval (periodicMpsTensor N A) (coeffs i 0)) • A 0 +
        (MvPolynomial.eval (periodicMpsTensor N A) (coeffs i 1)) • A 1)).prod := by
  rw [prod_ofFn_linear A (fun i b => MvPolynomial.eval (periodicMpsTensor N A) (coeffs i b)),
    Matrix.trace_sum]
  simp only [sitePoly, map_sum, map_mul, map_prod, MvPolynomial.eval_X,
    periodicMpsTensor, Matrix.trace_smul, smul_eq_mul]

private noncomputable def listPoly (N : ℕ)
    (L : List (MvPolynomial (Fin N → Fin 2) ℂ × MvPolynomial (Fin N → Fin 2) ℂ))
    (hL : L.length = N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  sitePoly N (fun i b =>
    let p := L.get (i.cast hL.symm)
    if b = 0 then p.1 else p.2)

private lemma eval_listPoly (N : ℕ) (A : PeriodicMpsCore)
    (L : List (MvPolynomial (Fin N → Fin 2) ℂ × MvPolynomial (Fin N → Fin 2) ℂ))
    (hL : L.length = N) :
    MvPolynomial.eval (periodicMpsTensor N A) (listPoly N L hL) =
      Matrix.trace (L.map (fun p =>
        (MvPolynomial.eval (periodicMpsTensor N A) p.1) • A 0 +
        (MvPolynomial.eval (periodicMpsTensor N A) p.2) • A 1)).prod := by
  rw [listPoly, eval_sitePoly]
  congr 2
  apply List.ext_getElem
  · simp [hL]
  · intro i h1 h2
    simp

private lemma prod_replicate_mat (M : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    (List.replicate k M).prod = M ^ k := by
  induction k with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, pow_succ', ih]

private lemma list_map_append_prod {α : Type*} (f : α → Matrix (Fin 2) (Fin 2) ℂ)
    (L1 L2 : List α) :
    ((L1 ++ L2).map f).prod = (L1.map f).prod * (L2.map f).prod := by
  simp [List.map_append, List.prod_append]

private noncomputable def pE0 (N : ℕ) :
    MvPolynomial (Fin N → Fin 2) ℂ × MvPolynomial (Fin N → Fin 2) ℂ := (1, 0)

private noncomputable def pE1 (N : ℕ) :
    MvPolynomial (Fin N → Fin 2) ℂ × MvPolynomial (Fin N → Fin 2) ℂ := (0, 1)

private noncomputable def pP0 (N : ℕ) : MvPolynomial (Fin N → Fin 2) ℂ :=
  MvPolynomial.X (fun _ => 0)

private lemma eval_pP0 (N : ℕ) (A : PeriodicMpsCore) :
    MvPolynomial.eval (periodicMpsTensor N A) (pP0 N) = (A 0 ^ N).trace := by
  simp only [pP0, MvPolynomial.eval_X, periodicMpsTensor]
  have h : List.ofFn (fun _ : Fin N => A 0) = List.replicate N (A 0) := by
    apply List.ext_getElem <;> simp
  rw [h, prod_replicate_mat]

private noncomputable def pN1 (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  listPoly N (List.replicate (N - 4) (pE0 N) ++ [pE0 N, pE1 N, pE1 N, pE1 N]) (by simp; omega) -
  listPoly N (List.replicate (N - 4) (pE0 N) ++ [pE1 N, pE0 N, pE1 N, pE1 N]) (by simp; omega)

private noncomputable def pD1 (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  listPoly N (List.replicate (N - 4) (pE0 N) ++ [pE0 N, pE1 N, pE0 N, pE1 N]) (by simp; omega) +
  listPoly N (List.replicate (N - 4) (pE0 N) ++ [pE0 N, pE1 N, pE1 N, pE0 N]) (by simp; omega) -
  listPoly N (List.replicate (N - 4) (pE0 N) ++ [pE1 N, pE0 N, pE0 N, pE1 N]) (by simp; omega) -
  listPoly N (List.replicate (N - 4) (pE0 N) ++ [pE1 N, pE0 N, pE1 N, pE0 N]) (by simp; omega)

private lemma eval_pN1 (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    MvPolynomial.eval (periodicMpsTensor N A) (pN1 N hN) =
      uSeq (A 0).trace (A 0).det (N - 4) * (A 1).trace * (A 0 * A 1 - A 1 * A 0).det := by
  simp only [pN1, map_sub, eval_listPoly, list_map_append_prod, List.map_replicate,
    prod_replicate_mat, pE0, pE1, map_one, map_zero, one_smul, zero_smul, add_zero, zero_add,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [← Matrix.trace_sub]
  have h : A 0 ^ (N - 4) * (A 0 * (A 1 * (A 1 * A 1))) -
      A 0 ^ (N - 4) * (A 1 * (A 0 * (A 1 * A 1))) =
      A 0 ^ (N - 4) * (A 0 * A 1 - A 1 * A 0) * (A 1 * A 1) := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h, trace_pow_mul_K_mul_A1sq]

private lemma eval_pD1 (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN) =
      uSeq (A 0).trace (A 0).det (N - 4) * (A 0).trace * (A 0 * A 1 - A 1 * A 0).det := by
  simp only [pD1, map_sub, map_add, eval_listPoly, list_map_append_prod, List.map_replicate,
    prod_replicate_mat, pE0, pE1, map_one, map_zero, one_smul, zero_smul, add_zero, zero_add,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [← Matrix.trace_add, ← Matrix.trace_sub, ← Matrix.trace_sub]
  have h : A 0 ^ (N - 4) * (A 0 * (A 1 * (A 0 * A 1))) +
      A 0 ^ (N - 4) * (A 0 * (A 1 * (A 1 * A 0))) -
      A 0 ^ (N - 4) * (A 1 * (A 0 * (A 0 * A 1))) -
      A 0 ^ (N - 4) * (A 1 * (A 0 * (A 1 * A 0))) =
      A 0 ^ (N - 4) * (A 0 * A 1 - A 1 * A 0) * (A 0 * A 1 + A 1 * A 0) := by
    simp [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [h, trace_pow_mul_K_mul_sym]

private noncomputable def pB (N : ℕ) (hN : 5 ≤ N) :
    MvPolynomial (Fin N → Fin 2) ℂ × MvPolynomial (Fin N → Fin 2) ℂ :=
  (-pN1 N hN, pD1 N hN)

private noncomputable def matB (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN) • A 1 -
    MvPolynomial.eval (periodicMpsTensor N A) (pN1 N hN) • A 0

private lemma matB_trace_zero (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    (matB N hN A).trace = 0 := by
  simp only [matB, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    eval_pD1, eval_pN1]
  ring

private noncomputable def pP4 (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  listPoly N (List.replicate (N - 4) (pE0 N) ++ [pB N hN, pB N hN, pB N hN, pB N hN])
    (by simp; omega)

private noncomputable def pQ3 (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  listPoly N (List.replicate (N - 3) (pE0 N) ++ [pB N hN, pB N hN, pB N hN])
    (by simp; omega)

private noncomputable def pR1 (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  listPoly N (List.replicate (N - 3) (pE0 N) ++ [pB N hN, pE0 N, pB N hN])
    (by simp; omega)

private noncomputable def pC1 (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  listPoly N (List.replicate (N - 3) (pE0 N) ++ [pE0 N, pE1 N, pE1 N]) (by simp; omega) -
  listPoly N (List.replicate (N - 3) (pE0 N) ++ [pE1 N, pE0 N, pE1 N]) (by simp; omega)

private noncomputable def pK4Neg (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  -(listPoly N (List.replicate (N - 4) (pE0 N) ++ [pE0 N, pE1 N, pE0 N, pE1 N]) (by simp; omega) -
    listPoly N (List.replicate (N - 4) (pE0 N) ++ [pE0 N, pE1 N, pE1 N, pE0 N]) (by simp; omega) -
    listPoly N (List.replicate (N - 4) (pE0 N) ++ [pE1 N, pE0 N, pE0 N, pE1 N]) (by simp; omega) +
    listPoly N (List.replicate (N - 4) (pE0 N) ++ [pE1 N, pE0 N, pE1 N, pE0 N]) (by simp; omega))

private lemma eval_pB_eq (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    MvPolynomial.eval (periodicMpsTensor N A) (pB N hN).1 • A 0 +
      MvPolynomial.eval (periodicMpsTensor N A) (pB N hN).2 • A 1 = matB N hN A := by
  simp [pB, matB, sub_eq_add_neg, add_comm]

private lemma eval_pP4 (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    MvPolynomial.eval (periodicMpsTensor N A) (pP4 N hN) =
      (-(matB N hN A).det) ^ 2 * pSeq (A 0).trace (A 0).det (N - 4) := by
  simp only [pP4, eval_listPoly, list_map_append_prod, List.map_replicate, prod_replicate_mat,
    pE0, map_one, map_zero, one_smul, zero_smul, add_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Matrix.mul_one, eval_pB_eq]
  have h : matB N hN A * (matB N hN A * (matB N hN A * matB N hN A)) =
      matB N hN A * matB N hN A * matB N hN A * matB N hN A := by simp [Matrix.mul_assoc]
  rw [h, trace_pow_mul_B4 (A 0) (matB N hN A) (matB_trace_zero N hN A)]

private lemma eval_pQ3 (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    MvPolynomial.eval (periodicMpsTensor N A) (pQ3 N hN) =
      (-(matB N hN A).det) * (A 0 * matB N hN A).trace * uSeq (A 0).trace (A 0).det (N - 3) := by
  simp only [pQ3, eval_listPoly, list_map_append_prod, List.map_replicate, prod_replicate_mat,
    pE0, map_one, map_zero, one_smul, zero_smul, add_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Matrix.mul_one, eval_pB_eq]
  have h : matB N hN A * (matB N hN A * matB N hN A) =
      matB N hN A * matB N hN A * matB N hN A := by simp [Matrix.mul_assoc]
  rw [h, trace_pow_mul_B3 (A 0) (matB N hN A) (matB_trace_zero N hN A)]

private lemma eval_pR1 (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    MvPolynomial.eval (periodicMpsTensor N A) (pR1 N hN) =
      (-(matB N hN A).det) * (A 0).det * pSeq (A 0).trace (A 0).det (N - 4) +
        (A 0 * matB N hN A).trace ^ 2 * uSeq (A 0).trace (A 0).det (N - 3) := by
  simp only [pR1, eval_listPoly, list_map_append_prod, List.map_replicate, prod_replicate_mat,
    pE0, map_one, map_zero, one_smul, zero_smul, add_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Matrix.mul_one, eval_pB_eq]
  have hN3 : N - 3 = (N - 4) + 1 := by omega
  have h : matB N hN A * (A 0 * matB N hN A) = matB N hN A * A 0 * matB N hN A := by
    simp [Matrix.mul_assoc]
  rw [h, hN3, trace_pow_mul_B_A0_B (A 0) (matB N hN A) (matB_trace_zero N hN A)]

private lemma eval_pC1 (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    MvPolynomial.eval (periodicMpsTensor N A) (pC1 N hN) =
      uSeq (A 0).trace (A 0).det (N - 3) * (A 0 * A 1 - A 1 * A 0).det := by
  simp only [pC1, map_sub, eval_listPoly, list_map_append_prod, List.map_replicate,
    prod_replicate_mat, pE0, pE1, map_one, map_zero, one_smul, zero_smul, add_zero, zero_add,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [← Matrix.trace_sub]
  have h : A 0 ^ (N - 3) * (A 0 * (A 1 * A 1)) - A 0 ^ (N - 3) * (A 1 * (A 0 * A 1)) =
      A 0 ^ (N - 3) * (A 0 * A 1 - A 1 * A 0) * A 1 := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h, trace_pow_mul_K_mul_A1]

private lemma eval_pK4Neg (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    MvPolynomial.eval (periodicMpsTensor N A) (pK4Neg N hN) =
      (A 0 * A 1 - A 1 * A 0).det * pSeq (A 0).trace (A 0).det (N - 4) := by
  simp only [pK4Neg, map_neg, map_add, map_sub, eval_listPoly, list_map_append_prod,
    List.map_replicate, prod_replicate_mat, pE0, pE1, map_one, map_zero, one_smul, zero_smul,
    add_zero, zero_add, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [← Matrix.trace_sub, ← Matrix.trace_sub, ← Matrix.trace_add]
  have h : A 0 ^ (N - 4) * (A 0 * (A 1 * (A 0 * A 1))) -
      A 0 ^ (N - 4) * (A 0 * (A 1 * (A 1 * A 0))) -
      A 0 ^ (N - 4) * (A 1 * (A 0 * (A 0 * A 1))) +
      A 0 ^ (N - 4) * (A 1 * (A 0 * (A 1 * A 0))) =
      A 0 ^ (N - 4) * ((A 0 * A 1 - A 1 * A 0) * (A 0 * A 1 - A 1 * A 0)) := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [h, trace_pow_mul_K_sq]
  ring

private noncomputable def pNumT0sqB (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  (pD1 N hN) ^ 2 * pK4Neg N hN * pP4 N hN * (pC1 N hN) ^ 2 +
    4 * (pR1 N hN * pP4 N hN * pC1 N hN - pK4Neg N hN * (pQ3 N hN) ^ 2) * pC1 N hN +
    (pK4Neg N hN * pQ3 N hN) ^ 2

private noncomputable def pNumD0 (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  (pR1 N hN * pP4 N hN * pC1 N hN - pK4Neg N hN * (pQ3 N hN) ^ 2) * pC1 N hN

private noncomputable def pNumS (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  pK4Neg N hN * pQ3 N hN * pP4 N hN * pC1 N hN

private noncomputable def pSeqHomog {σ : Type*} (a b : MvPolynomial σ ℂ) : ℕ → MvPolynomial σ ℂ
  | 0 => 2
  | 1 => b
  | k + 2 => b * pSeqHomog a b (k + 1) - a * b * pSeqHomog a b k

private lemma eval_pSeqHomog {σ : Type*} (T : σ → ℂ) (a b : MvPolynomial σ ℂ)
    (hb : MvPolynomial.eval T b ≠ 0) :
    ∀ k : ℕ, MvPolynomial.eval T (pSeqHomog a b k) =
      (MvPolynomial.eval T b) ^ k * pSeq 1 (MvPolynomial.eval T a / MvPolynomial.eval T b) k
  | 0 => by simp [pSeqHomog, pSeq]
  | 1 => by simp [pSeqHomog, pSeq]
  | k + 2 => by
    simp only [pSeqHomog, map_sub, map_mul, eval_pSeqHomog T a b hb (k + 1),
      eval_pSeqHomog T a b hb k, pSeq]
    field_simp [hb]
    ring

private noncomputable def pNumPN (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  pSeqHomog (pNumD0 N hN) (pNumT0sqB N hN) N

private noncomputable def pOpenF (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  pD1 N hN * pP4 N hN * pC1 N hN * pNumT0sqB N hN * pNumPN N hN * pP0 N

private noncomputable def pDCommon (N : ℕ) (hN : 5 ≤ N) : MvPolynomial (Fin N → Fin 2) ℂ :=
  (pD1 N hN) ^ 2 * pNumT0sqB N hN

private noncomputable def pNumCoord (N : ℕ) (hN : 5 ≤ N) :
    Fin 5 → MvPolynomial (Fin N → Fin 2) ℂ
  | 0 => pDCommon N hN
  | 1 => pN1 N hN * pD1 N hN * pNumT0sqB N hN
  | 2 => (pD1 N hN) ^ 2 * (pNumT0sqB N hN - 2 * pNumD0 N hN)
  | 3 => pD1 N hN * (pNumS N hN + pN1 N hN * (pNumT0sqB N hN - 2 * pNumD0 N hN))
  | 4 => 2 * (pP4 N hN) ^ 2 * (pC1 N hN) ^ 2 +
      2 * pN1 N hN * (pNumS N hN + pN1 N hN * (pNumT0sqB N hN - 2 * pNumD0 N hN)) -
      (pN1 N hN) ^ 2 * (pNumT0sqB N hN - 2 * pNumD0 N hN)

private lemma eval_pNumT0sqB (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN) =
      (A 0).trace ^ 2 * (-(matB N hN A).det) ^ 3 *
        (pSeq (A 0).trace (A 0).det (N - 4)) ^ 2 *
        (uSeq (A 0).trace (A 0).det (N - 3)) ^ 2 *
        ((A 0 * A 1 - A 1 * A 0).det) ^ 2 := by
  have hK : (A 0 * matB N hN A - matB N hN A * A 0).det =
      (MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN)) ^ 2 *
        (A 0 * A 1 - A 1 * A 0).det := by
    rw [matB, comm_scale_B, Matrix.det_smul, Fintype.card_fin]
  have hK2 := comm_det_traceless (A 0) (matB N hN A) (matB_trace_zero N hN A)
  have hRel : (MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN)) ^ 2 *
        (A 0 * A 1 - A 1 * A 0).det =
      (-(matB N hN A).det) * ((A 0).trace ^ 2 - 4 * (A 0).det) -
        (A 0 * matB N hN A).trace ^ 2 := hK.symm.trans hK2
  simp only [pNumT0sqB, map_add, map_sub, map_mul, map_pow, map_ofNat,
    eval_pK4Neg, eval_pP4, eval_pC1, eval_pR1, eval_pQ3]
  linear_combination
    (-(matB N hN A).det) ^ 2 * (pSeq (A 0).trace (A 0).det (N - 4)) ^ 2 *
      (uSeq (A 0).trace (A 0).det (N - 3)) ^ 2 * ((A 0 * A 1 - A 1 * A 0).det) ^ 2 * hRel

private lemma eval_pNumD0 (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    MvPolynomial.eval (periodicMpsTensor N A) (pNumD0 N hN) =
      (A 0).det * (-(matB N hN A).det) ^ 3 *
        (pSeq (A 0).trace (A 0).det (N - 4)) ^ 2 *
        (uSeq (A 0).trace (A 0).det (N - 3)) ^ 2 *
        ((A 0 * A 1 - A 1 * A 0).det) ^ 2 := by
  simp only [pNumD0, map_sub, map_mul, map_pow,
    eval_pR1, eval_pP4, eval_pC1, eval_pK4Neg, eval_pQ3]
  ring

private lemma eval_pNumS (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore) :
    MvPolynomial.eval (periodicMpsTensor N A) (pNumS N hN) =
      (A 0 * matB N hN A).trace * (-(matB N hN A).det) ^ 3 *
        (pSeq (A 0).trace (A 0).det (N - 4)) ^ 2 *
        (uSeq (A 0).trace (A 0).det (N - 3)) ^ 2 *
        ((A 0 * A 1 - A 1 * A 0).det) ^ 2 := by
  simp only [pNumS, map_mul, eval_pK4Neg, eval_pQ3, eval_pP4, eval_pC1]
  ring

private lemma recover_coords_from_A (N : ℕ) (hN : 5 ≤ N) (A : PeriodicMpsCore)
    (hf : MvPolynomial.eval (periodicMpsTensor N A) (pOpenF N hN) ≠ 0) :
    (A 0).trace ≠ 0 ∧
    MvPolynomial.eval (periodicMpsTensor N A) (pDCommon N hN) ≠ 0 ∧
    MvPolynomial.eval (periodicMpsTensor N A) (pNumPN N hN) ≠ 0 ∧
    (A 0).trace ^ N =
      MvPolynomial.eval (periodicMpsTensor N A) (pP0 N) *
        (MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN)) ^ N /
        MvPolynomial.eval (periodicMpsTensor N A) (pNumPN N hN) ∧
    (∀ i : Fin 5,
      periodicMpsTraceCoordinates A i =
        (if i.val < 2 then (A 0).trace else (A 0).trace ^ 2) *
          (MvPolynomial.eval (periodicMpsTensor N A) (pNumCoord N hN i) /
            MvPolynomial.eval (periodicMpsTensor N A) (pDCommon N hN))) := by
  have hf' : MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN) ≠ 0 ∧
      MvPolynomial.eval (periodicMpsTensor N A) (pP4 N hN) ≠ 0 ∧
      MvPolynomial.eval (periodicMpsTensor N A) (pC1 N hN) ≠ 0 ∧
      MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN) ≠ 0 ∧
      MvPolynomial.eval (periodicMpsTensor N A) (pNumPN N hN) ≠ 0 ∧
      MvPolynomial.eval (periodicMpsTensor N A) (pP0 N) ≠ 0 := by
    simp only [pOpenF, map_mul, mul_ne_zero_iff] at hf
    exact ⟨hf.1.1.1.1.1, hf.1.1.1.1.2, hf.1.1.1.2, hf.1.1.2, hf.1.2, hf.2⟩
  rcases hf' with ⟨hD1, _, _, hT0sqB, hPN, _⟩
  have ht0 : (A 0).trace ≠ 0 := by
    intro h0
    apply hD1
    rw [eval_pD1, h0]
    ring
  have hDCom : MvPolynomial.eval (periodicMpsTensor N A) (pDCommon N hN) ≠ 0 := by
    simp only [pDCommon, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero 2 hD1) hT0sqB
  have h1 : MvPolynomial.eval (periodicMpsTensor N A) (pNumD0 N hN) * (A 0).trace ^ 2 =
      (A 0).det * MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN) := by
    rw [eval_pNumD0, eval_pNumT0sqB]; ring
  have h2 : MvPolynomial.eval (periodicMpsTensor N A) (pNumS N hN) * (A 0).trace ^ 2 =
      (A 0 * matB N hN A).trace * MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN) := by
    rw [eval_pNumS, eval_pNumT0sqB]; ring
  have h3 : (MvPolynomial.eval (periodicMpsTensor N A) (pP4 N hN)) ^ 2 *
      (MvPolynomial.eval (periodicMpsTensor N A) (pC1 N hN)) ^ 2 * (A 0).trace ^ 2 =
      (-(matB N hN A).det) * MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN) := by
    rw [eval_pP4, eval_pC1, eval_pNumT0sqB]; ring
  have hd0_ratio : MvPolynomial.eval (periodicMpsTensor N A) (pNumD0 N hN) /
      MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN) =
      (A 0).det / (A 0).trace ^ 2 := by
    rw [div_eq_div_iff hT0sqB (pow_ne_zero 2 ht0)]
    exact h1
  have ht0N : (A 0).trace ^ N =
      MvPolynomial.eval (periodicMpsTensor N A) (pP0 N) *
        (MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN)) ^ N /
        MvPolynomial.eval (periodicMpsTensor N A) (pNumPN N hN) := by
    have hPN_eq : MvPolynomial.eval (periodicMpsTensor N A) (pNumPN N hN) =
        (MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN)) ^ N *
          pSeq 1 ((A 0).det / (A 0).trace ^ 2) N := by
      rw [pNumPN, eval_pSeqHomog (periodicMpsTensor N A) _ _ hT0sqB N, hd0_ratio]
    have hpN_eq : MvPolynomial.eval (periodicMpsTensor N A) (pP0 N) =
        (A 0).trace ^ N * pSeq 1 ((A 0).det / (A 0).trace ^ 2) N := by
      rw [eval_pP0, trace_mat_pow]
      have hsc := pSeq_scale (A 0).trace 1 ((A 0).det / (A 0).trace ^ 2) N
      rw [mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 ht0)] at hsc
      exact hsc
    rw [eq_div_iff hPN, hPN_eq, hpN_eq]
    ring
  refine ⟨ht0, hDCom, hPN, ht0N, ?_⟩
  intro i
  have hr1 : MvPolynomial.eval (periodicMpsTensor N A) (pN1 N hN) * (A 0).trace =
      MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN) * (A 1).trace := by
    rw [eval_pN1, eval_pD1]
    ring
  have hs_exp : (A 0 * matB N hN A).trace =
      MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN) * (A 0 * A 1).trace -
        MvPolynomial.eval (periodicMpsTensor N A) (pN1 N hN) * (A 0 * A 0).trace := by
    simp [matB, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul]
  have hb_exp : 2 * (-(matB N hN A).det) =
      (MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN)) ^ 2 * (A 1 * A 1).trace -
        2 * MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN) *
          MvPolynomial.eval (periodicMpsTensor N A) (pN1 N hN) * (A 0 * A 1).trace +
        (MvPolynomial.eval (periodicMpsTensor N A) (pN1 N hN)) ^ 2 * (A 0 * A 0).trace := by
    have hsq := trace_sq_2x2 (matB N hN A)
    rw [matB_trace_zero N hN A] at hsq
    have h2b : 2 * (-(matB N hN A).det) = (matB N hN A * matB N hN A).trace := by
      linear_combination -hsq
    rw [h2b]
    have hmul : matB N hN A * matB N hN A =
        (MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN)) ^ 2 • (A 1 * A 1) -
        (MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN) *
          MvPolynomial.eval (periodicMpsTensor N A) (pN1 N hN)) • (A 1 * A 0) -
        (MvPolynomial.eval (periodicMpsTensor N A) (pN1 N hN) *
          MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN)) • (A 0 * A 1) +
        (MvPolynomial.eval (periodicMpsTensor N A) (pN1 N hN)) ^ 2 • (A 0 * A 0) := by
      ext r c
      simp [matB, Matrix.mul_sub, Matrix.sub_mul, sq]
      ring
    rw [hmul]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have htr : (A 1 * A 0).trace = (A 0 * A 1).trace := Matrix.trace_mul_comm (A 1) (A 0)
    rw [htr]
    ring
  have ht2_eq : (A 0 * A 0).trace = (A 0).trace ^ 2 - 2 * (A 0).det := trace_sq_2x2 (A 0)
  rw [← mul_div_assoc, eq_div_iff hDCom]
  have hc1 : periodicMpsTraceCoordinates A 1 = (A 1).trace := rfl
  have hc2 : periodicMpsTraceCoordinates A 2 = (A 0 * A 0).trace := rfl
  have hc3 : periodicMpsTraceCoordinates A 3 = (A 0 * A 1).trace := rfl
  have hc4 : periodicMpsTraceCoordinates A 4 = (A 1 * A 1).trace := rfl
  fin_cases i
  · simp [periodicMpsTraceCoordinates, pNumCoord]
  · change periodicMpsTraceCoordinates A 1 * _ = _
    rw [hc1]
    simp only [Nat.one_lt_ofNat, ↓reduceIte,
      pNumCoord, pDCommon, map_mul, map_pow]
    linear_combination -hr1 * MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN) *
      MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN)
  · change periodicMpsTraceCoordinates A 2 * _ = _
    rw [hc2]
    simp only [lt_self_iff_false, ↓reduceIte,
      pNumCoord, pDCommon, map_mul, map_sub, map_pow, map_ofNat]
    linear_combination MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN) ^ 2 *
      (MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN) * ht2_eq + 2 * h1)
  · change periodicMpsTraceCoordinates A 3 * _ = _
    rw [hc3]
    simp only [Nat.not_lt.mpr (by omega : 2 ≤ 3), ↓reduceIte,
      pNumCoord, pDCommon, map_mul, map_add, map_sub, map_pow, map_ofNat]
    linear_combination MvPolynomial.eval (periodicMpsTensor N A) (pD1 N hN) *
      (-MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN) * hs_exp - h2 +
        MvPolynomial.eval (periodicMpsTensor N A) (pN1 N hN) *
          (MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN) * ht2_eq + 2 * h1))
  · change periodicMpsTraceCoordinates A 4 * _ = _
    rw [hc4]
    simp only [Nat.not_lt.mpr (by omega : 2 ≤ 4), ↓reduceIte,
      pNumCoord, pDCommon, map_mul, map_add, map_sub, map_pow, map_ofNat]
    linear_combination -MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN) * hb_exp -
      2 * h3 -
      2 * MvPolynomial.eval (periodicMpsTensor N A) (pN1 N hN) *
        (MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN) * hs_exp + h2) +
      MvPolynomial.eval (periodicMpsTensor N A) (pN1 N hN) ^ 2 *
        (MvPolynomial.eval (periodicMpsTensor N A) (pNumT0sqB N hN) * ht2_eq + 2 * h1)

private def witnessCore : PeriodicMpsCore
  | 0 => Matrix.of ![![2, 0], ![0, 1]]
  | 1 => Matrix.of ![![1, 1], ![1, -1]]

private lemma uSeq_witness : ∀ k : ℕ, uSeq 3 2 k = (2 : ℂ) ^ k - 1
  | 0 => by simp [uSeq]
  | 1 => by simp [uSeq]; norm_num
  | k + 2 => by
    simp only [uSeq, uSeq_witness (k + 1), uSeq_witness k]
    ring

private lemma pSeq_witness : ∀ k : ℕ, pSeq 3 2 k = (2 : ℂ) ^ k + 1
  | 0 => by simp [pSeq]; norm_num
  | 1 => by simp [pSeq]; norm_num
  | k + 2 => by
    simp only [pSeq, pSeq_witness (k + 1), pSeq_witness k]
    ring

private lemma two_pow_sub_one_ne_zero (k : ℕ) (hk : 1 ≤ k) : ((2 : ℂ) ^ k - 1) ≠ 0 := by
  have h : (2 : ℝ) ^ k - 1 > 0 := by
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hcast : ((2 : ℂ) ^ k - 1) = (((2 : ℝ) ^ k - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt h)

private lemma two_pow_add_one_ne_zero (k : ℕ) : ((2 : ℂ) ^ k + 1) ≠ 0 := by
  have h : (2 : ℝ) ^ k + 1 > 0 := by positivity
  have hcast : ((2 : ℂ) ^ k + 1) = (((2 : ℝ) ^ k + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt h)

private lemma eval_pOpenF_witness (N : ℕ) (hN : 5 ≤ N) :
    MvPolynomial.eval (periodicMpsTensor N witnessCore) (pOpenF N hN) ≠ 0 := by
  have htr0 : (witnessCore 0).trace = 3 := by
    simp [witnessCore, Matrix.trace_fin_two]; norm_num
  have hdet0 : (witnessCore 0).det = 2 := by
    simp [witnessCore, Matrix.det_fin_two]
  have htr1 : (witnessCore 1).trace = 0 := by
    simp [witnessCore, Matrix.trace_fin_two]
  have hdet1 : (witnessCore 1).det = -2 := by
    simp [witnessCore, Matrix.det_fin_two]; norm_num
  have hdetK : (witnessCore 0 * witnessCore 1 - witnessCore 1 * witnessCore 0).det = 1 := by
    simp [witnessCore, Matrix.det_fin_two]; norm_num
  have hN1 : MvPolynomial.eval (periodicMpsTensor N witnessCore) (pN1 N hN) = 0 := by
    rw [eval_pN1, htr1]; ring
  have hD1_val : MvPolynomial.eval (periodicMpsTensor N witnessCore) (pD1 N hN) =
      3 * ((2 : ℂ) ^ (N - 4) - 1) := by
    rw [eval_pD1, htr0, hdet0, hdetK, uSeq_witness]; ring
  have hD1 : MvPolynomial.eval (periodicMpsTensor N witnessCore) (pD1 N hN) ≠ 0 := by
    rw [hD1_val]
    exact mul_ne_zero (by norm_num) (two_pow_sub_one_ne_zero (N - 4) (by omega))
  have hdetB : -(matB N hN witnessCore).det =
      2 * (MvPolynomial.eval (periodicMpsTensor N witnessCore) (pD1 N hN)) ^ 2 := by
    rw [matB, hN1, zero_smul, sub_zero, Matrix.det_smul, Fintype.card_fin, hdet1]
    ring
  have hdetB_ne : -(matB N hN witnessCore).det ≠ 0 := by
    rw [hdetB]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hD1)
  have hp4_ne : pSeq 3 2 (N - 4) ≠ 0 := by
    rw [pSeq_witness]
    exact two_pow_add_one_ne_zero (N - 4)
  have hu3_ne : uSeq 3 2 (N - 3) ≠ 0 := by
    rw [uSeq_witness]
    exact two_pow_sub_one_ne_zero (N - 3) (by omega)
  have hP4 : MvPolynomial.eval (periodicMpsTensor N witnessCore) (pP4 N hN) ≠ 0 := by
    rw [eval_pP4, htr0, hdet0]
    exact mul_ne_zero (pow_ne_zero 2 hdetB_ne) hp4_ne
  have hC1 : MvPolynomial.eval (periodicMpsTensor N witnessCore) (pC1 N hN) ≠ 0 := by
    rw [eval_pC1, htr0, hdet0, hdetK, mul_one]
    exact hu3_ne
  have hT0sqB : MvPolynomial.eval (periodicMpsTensor N witnessCore) (pNumT0sqB N hN) ≠ 0 := by
    rw [eval_pNumT0sqB, htr0, hdet0, hdetK]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
    · norm_num
    · exact pow_ne_zero 3 hdetB_ne
    · exact pow_ne_zero 2 hp4_ne
    · exact pow_ne_zero 2 hu3_ne
    · norm_num
  have hP0 : MvPolynomial.eval (periodicMpsTensor N witnessCore) (pP0 N) ≠ 0 := by
    rw [eval_pP0, trace_mat_pow, htr0, hdet0, pSeq_witness]
    exact two_pow_add_one_ne_zero N
  have hPN : MvPolynomial.eval (periodicMpsTensor N witnessCore) (pNumPN N hN) ≠ 0 := by
    rw [pNumPN, eval_pSeqHomog _ _ _ hT0sqB N]
    have hd0_r : MvPolynomial.eval (periodicMpsTensor N witnessCore) (pNumD0 N hN) /
        MvPolynomial.eval (periodicMpsTensor N witnessCore) (pNumT0sqB N hN) = 2 / 9 := by
      rw [div_eq_div_iff hT0sqB (by norm_num), eval_pNumD0, eval_pNumT0sqB, htr0, hdet0, hdetK]
      ring
    rw [hd0_r]
    have hsc : pSeq 1 (2 / 9 : ℂ) N ≠ 0 := by
      have h1 := pSeq_scale (3 : ℂ) 1 (2 / 9 : ℂ) N
      have h2 : (3 : ℂ) * 1 = 3 := by norm_num
      have h3 : (3 : ℂ) ^ 2 * (2 / 9 : ℂ) = 2 := by norm_num
      rw [h2, h3, pSeq_witness] at h1
      intro hz
      rw [hz, mul_zero] at h1
      exact two_pow_add_one_ne_zero N h1
    exact mul_ne_zero (pow_ne_zero N hT0sqB) hsc
  simp only [pOpenF, map_mul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hP4) hC1) hT0sqB) hPN) hP0

private noncomputable def tracePolyMat :
    List (Fin 2) →
      MvPolynomial (Fin 5) ℂ × MvPolynomial (Fin 5) ℂ ×
      MvPolynomial (Fin 5) ℂ × MvPolynomial (Fin 5) ℂ
  | [] => (1, 0, 0, 0)
  | 0 :: L =>
    let r := tracePolyMat L
    let cI := r.1; let c0 := r.2.1; let c1 := r.2.2.1; let c01 := r.2.2.2
    let t0 : MvPolynomial (Fin 5) ℂ := MvPolynomial.X 0
    let t1 : MvPolynomial (Fin 5) ℂ := MvPolynomial.X 1
    let t2 : MvPolynomial (Fin 5) ℂ := MvPolynomial.X 2
    let t3 : MvPolynomial (Fin 5) ℂ := MvPolynomial.X 3
    let d0 : MvPolynomial (Fin 5) ℂ := MvPolynomial.C (1 / 2 : ℂ) * (t0 ^ 2 - t2)
    (-d0 * c0 + (t3 - t0 * t1) * c1 - t1 * d0 * c01,
     cI + t0 * c0 + t1 * c1 + t3 * c01,
     t0 * c1 + d0 * c01,
     -c1)
  | 1 :: L =>
    let r := tracePolyMat L
    let cI := r.1; let c0 := r.2.1; let c1 := r.2.2.1; let c01 := r.2.2.2
    let t1 : MvPolynomial (Fin 5) ℂ := MvPolynomial.X 1
    let t4 : MvPolynomial (Fin 5) ℂ := MvPolynomial.X 4
    let d1 : MvPolynomial (Fin 5) ℂ := MvPolynomial.C (1 / 2 : ℂ) * (t1 ^ 2 - t4)
    (-d1 * c1,
     -d1 * c01,
     cI + t1 * c1,
     c0 + t1 * c01)

private noncomputable def tracePolyWord (L : List (Fin 2)) : MvPolynomial (Fin 5) ℂ :=
  let r := tracePolyMat L
  2 * r.1 + MvPolynomial.X 0 * r.2.1 + MvPolynomial.X 1 * r.2.2.1 + MvPolynomial.X 3 * r.2.2.2

private lemma eval_tracePolyMat (A : PeriodicMpsCore) :
    ∀ L : List (Fin 2),
      (L.reverse.map A).prod =
        MvPolynomial.eval (periodicMpsTraceCoordinates A) (tracePolyMat L).1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        MvPolynomial.eval (periodicMpsTraceCoordinates A) (tracePolyMat L).2.1 • A 0 +
        MvPolynomial.eval (periodicMpsTraceCoordinates A) (tracePolyMat L).2.2.1 • A 1 +
        MvPolynomial.eval (periodicMpsTraceCoordinates A) (tracePolyMat L).2.2.2 • (A 0 * A 1)
  | [] => by simp [tracePolyMat]
  | b :: L => by
    rw [List.reverse_cons, List.map_append, List.prod_append, eval_tracePolyMat A L]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    have hd0 : (1 / 2 : ℂ) * ((A 0).trace ^ 2 - (A 0 * A 0).trace) = (A 0).det := by
      rw [trace_sq_2x2]; ring
    have hd1 : (1 / 2 : ℂ) * ((A 1).trace ^ 2 - (A 1 * A 1).trace) = (A 1).det := by
      rw [trace_sq_2x2]; ring
    have hA0sq : A 0 * A 0 = (A 0).trace • A 0 - (A 0).det • 1 := cayley_hamilton_2x2 (A 0)
    have hA1sq : A 1 * A 1 = (A 1).trace • A 1 - (A 1).det • 1 := cayley_hamilton_2x2 (A 1)
    have hA1A0 : A 1 * A 0 = (A 0).trace • A 1 + (A 1).trace • A 0 +
        ((A 0 * A 1).trace - (A 0).trace * (A 1).trace) • 1 - A 0 * A 1 :=
      eq_sub_of_add_eq' (polar_2x2 (A 0) (A 1))
    have hA0A1A0 : A 0 * A 1 * A 0 = (-(A 1).trace * (A 0).det) • 1 +
        (A 0 * A 1).trace • A 0 + (A 0).det • A 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply] <;> ring
    have hA0A1A1 : A 0 * A 1 * A 1 = (-(A 1).det) • A 0 + (A 1).trace • (A 0 * A 1) := by
      rw [Matrix.mul_assoc, hA1sq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, sub_eq_add_neg, ← neg_smul, add_comm]
    have hc0 : periodicMpsTraceCoordinates A 0 = (A 0).trace := rfl
    have hc1 : periodicMpsTraceCoordinates A 1 = (A 1).trace := rfl
    have hc2 : periodicMpsTraceCoordinates A 2 = (A 0 * A 0).trace := rfl
    have hc3 : periodicMpsTraceCoordinates A 3 = (A 0 * A 1).trace := rfl
    have hc4 : periodicMpsTraceCoordinates A 4 = (A 1 * A 1).trace := rfl
    fin_cases b
    · simp only [Fin.zero_eta, tracePolyMat, map_add, map_sub, map_mul, map_neg, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, hc0, hc1, hc2, hc3, hd0]
      simp only [add_mul, smul_mul_assoc, Matrix.one_mul, hA0sq, hA1A0, hA0A1A0]
      ext i j
      simp
      ring
    · simp only [Fin.mk_one, tracePolyMat, map_add, map_sub, map_mul,
        map_neg, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, hc1, hc4, hd1]
      simp only [add_mul, smul_mul_assoc, Matrix.one_mul, hA1sq, hA0A1A1]
      ext i j
      simp
      ring

private lemma eval_tracePolyWord (N : ℕ) (A : PeriodicMpsCore) (w : Fin N → Fin 2) :
    MvPolynomial.eval (periodicMpsTraceCoordinates A) (tracePolyWord (List.ofFn w).reverse) =
      periodicMpsTensor N A w := by
  have h := eval_tracePolyMat A (List.ofFn w).reverse
  rw [List.reverse_reverse, List.map_ofFn] at h
  have htr := congrArg Matrix.trace h
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Function.comp_def] at htr
  have h1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
    simp
  rw [h1] at htr
  have hc0 : periodicMpsTraceCoordinates A 0 = (A 0).trace := rfl
  have hc1 : periodicMpsTraceCoordinates A 1 = (A 1).trace := rfl
  have hc3 : periodicMpsTraceCoordinates A 3 = (A 0 * A 1).trace := rfl
  simp only [tracePolyWord, map_add, map_mul, map_ofNat, MvPolynomial.eval_X,
    hc0, hc1, hc3, periodicMpsTensor]
  rw [htr]
  ring

private def scaleTrace (s : ℂ) (t : Fin 5 → ℂ) : Fin 5 → ℂ :=
  fun i => (if i.val < 2 then s else s ^ 2) * t i

private lemma eval_tracePolyMat_scale (s : ℂ) (t : Fin 5 → ℂ) :
    ∀ L : List (Fin 2),
      MvPolynomial.eval (scaleTrace s t) (tracePolyMat L).1 =
        s ^ L.length * MvPolynomial.eval t (tracePolyMat L).1 ∧
      s * MvPolynomial.eval (scaleTrace s t) (tracePolyMat L).2.1 =
        s ^ L.length * MvPolynomial.eval t (tracePolyMat L).2.1 ∧
      s * MvPolynomial.eval (scaleTrace s t) (tracePolyMat L).2.2.1 =
        s ^ L.length * MvPolynomial.eval t (tracePolyMat L).2.2.1 ∧
      s ^ 2 * MvPolynomial.eval (scaleTrace s t) (tracePolyMat L).2.2.2 =
        s ^ L.length * MvPolynomial.eval t (tracePolyMat L).2.2.2
  | [] => by simp [tracePolyMat]
  | b :: L => by
    rcases eval_tracePolyMat_scale s t L with ⟨hI, h0, h1, h01⟩
    have hs0 : scaleTrace s t 0 = s * t 0 := by simp [scaleTrace]
    have hs1 : scaleTrace s t 1 = s * t 1 := by simp [scaleTrace]
    have hs2 : scaleTrace s t 2 = s ^ 2 * t 2 := by simp [scaleTrace]
    have hs3 : scaleTrace s t 3 = s ^ 2 * t 3 := by simp [scaleTrace]
    have hs4 : scaleTrace s t 4 = s ^ 2 * t 4 := by simp [scaleTrace]
    fin_cases b
    · simp only [Fin.zero_eta, tracePolyMat, List.length_cons, pow_succ,
        map_add, map_sub, map_mul, map_neg, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        hs0, hs1, hs2, hs3]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination
          -(1 / 2 : ℂ) * (t 0 ^ 2 - t 2) * s * h0 +
          (t 3 - t 0 * t 1) * s * h1 -
          t 1 * ((1 / 2 : ℂ) * (t 0 ^ 2 - t 2)) * s * h01
      · linear_combination s * hI + t 0 * s * h0 + t 1 * s * h1 + t 3 * s * h01
      · linear_combination t 0 * s * h1 + (1 / 2 : ℂ) * (t 0 ^ 2 - t 2) * s * h01
      · linear_combination -s * h1
    · simp only [Fin.mk_one, tracePolyMat, List.length_cons, pow_succ,
        map_add, map_sub, map_mul, map_neg, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        hs1, hs4]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination -(1 / 2 : ℂ) * (t 1 ^ 2 - t 4) * s * h1
      · linear_combination -(1 / 2 : ℂ) * (t 1 ^ 2 - t 4) * s * h01
      · linear_combination s * hI + t 1 * s * h1
      · linear_combination s * h0 + t 1 * s * h01

private lemma eval_tracePolyWord_scale (s : ℂ) (t : Fin 5 → ℂ) (L : List (Fin 2)) :
    MvPolynomial.eval (scaleTrace s t) (tracePolyWord L) =
      s ^ L.length * MvPolynomial.eval t (tracePolyWord L) := by
  rcases eval_tracePolyMat_scale s t L with ⟨hI, h0, h1, h01⟩
  have hs0 : scaleTrace s t 0 = s * t 0 := by simp [scaleTrace]
  have hs1 : scaleTrace s t 1 = s * t 1 := by simp [scaleTrace]
  have hs3 : scaleTrace s t 3 = s ^ 2 * t 3 := by simp [scaleTrace]
  simp only [tracePolyWord, map_add, map_mul, map_ofNat, MvPolynomial.eval_X, hs0, hs1, hs3]
  linear_combination 2 * hI + t 0 * h0 + t 1 * h1 + t 3 * h01

private noncomputable def homogSubst {σ : Type*} (d : ℕ) (num : Fin 5 → MvPolynomial σ ℂ)
    (D : MvPolynomial σ ℂ) (p : MvPolynomial (Fin 5) ℂ) : MvPolynomial σ ℂ :=
  p.support.sum fun m =>
    MvPolynomial.C (p.coeff m) * (∏ i : Fin 5, (num i) ^ (m i)) *
      D ^ (d - m.sum fun _ k => k)

private lemma eval_homogSubst {σ : Type*} (T : σ → ℂ) (d : ℕ)
    (num : Fin 5 → MvPolynomial σ ℂ) (D : MvPolynomial σ ℂ) (p : MvPolynomial (Fin 5) ℂ)
    (hd : p.totalDegree ≤ d) (hD : MvPolynomial.eval T D ≠ 0) :
    MvPolynomial.eval T (homogSubst d num D p) =
      (MvPolynomial.eval T D) ^ d *
        MvPolynomial.eval (fun i => MvPolynomial.eval T (num i) / MvPolynomial.eval T D) p := by
  rw [homogSubst, map_sum]
  conv_rhs => arg 2; rw [MvPolynomial.eval_eq']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : (m.sum fun _ k => k) ≤ d := le_trans (MvPolynomial.le_totalDegree hm) hd
  have hsum : (m.sum fun _ k => k) = ∑ i : Fin 5, m i := by
    rw [Finsupp.sum_fintype]
    intro _; rfl
  simp only [map_mul, map_prod, map_pow, MvPolynomial.eval_C, div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← hsum]
  have hpow : (MvPolynomial.eval T D) ^ (d - m.sum fun _ k => k) *
      (MvPolynomial.eval T D) ^ (m.sum fun _ k => k) = (MvPolynomial.eval T D) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hDpow : (MvPolynomial.eval T D) ^ (m.sum fun _ k => k) ≠ 0 := pow_ne_zero _ hD
  field_simp [hDpow]
  rw [mul_assoc, hpow]

private lemma traceCoords_surjective (t : Fin 5 → ℂ) :
    ∃ A : PeriodicMpsCore, periodicMpsTraceCoordinates A = t := by
  by_cases h : 2 * t 2 = t 0 ^ 2
  · let lam : ℂ := t 0 / 2
    let z : ℂ := t 3 - lam * t 1
    by_cases hz : z = 0
    · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (2 * t 4 - t 1 ^ 2) (by norm_num : 0 < 2)
      let x : ℂ := (t 1 + d) / 2
      let y : ℂ := (t 1 - d) / 2
      refine ⟨fun b => if b = 0 then Matrix.of ![![lam, 1], ![0, lam]]
          else Matrix.of ![![x, 0], ![0, y]], ?_⟩
      ext i
      fin_cases i
      · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, lam]
      · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, x, y]; ring
      · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, lam]
        linear_combination -h / 2
      · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, x, y]
        have hz' : t 3 = lam * t 1 := sub_eq_zero.mp hz
        rw [hz']; ring
      · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, x, y]
        linear_combination hd / 2
    · let w : ℂ := (t 4 - t 1 ^ 2) / (2 * z)
      refine ⟨fun b => if b = 0 then Matrix.of ![![lam, 1], ![0, lam]]
          else Matrix.of ![![t 1, w], ![z, 0]], ?_⟩
      ext i
      fin_cases i
      · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, lam]
      · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two]
      · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, lam]
        linear_combination -h / 2
      · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, z]
      · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, w]
        field_simp [hz]; ring
  · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (2 * t 2 - t 0 ^ 2) (by norm_num : 0 < 2)
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0] at hd
      apply h
      linear_combination -hd
    let l1 : ℂ := (t 0 + d) / 2
    let l2 : ℂ := (t 0 - d) / 2
    let x : ℂ := (t 3 - l2 * t 1) / d
    let y : ℂ := (l1 * t 1 - t 3) / d
    let z : ℂ := (t 4 - x ^ 2 - y ^ 2) / 2
    refine ⟨fun b => if b = 0 then Matrix.of ![![l1, 0], ![0, l2]]
        else Matrix.of ![![x, 1], ![z, y]], ?_⟩
    ext i
    fin_cases i
    · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, l1, l2]; ring
    · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, x, y, l1, l2]
      field_simp [hd0]; ring
    · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, l1, l2]
      linear_combination hd / 2
    · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, x, y, l1, l2]
      field_simp [hd0]; ring
    · simp [periodicMpsTraceCoordinates, Matrix.trace_fin_two, z]; ring

private lemma roots_equiv_fin (N : ℕ) (hN : 1 ≤ N) (c : ℂ) (hc : c ≠ 0) :
    Nonempty ({s : ℂ // s ^ N = c} ≃ Fin N) := by
  obtain ⟨s0, hs0⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < N)
  have hs0_ne : s0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : N ≠ 0)] at hs0
    exact hc hs0.symm
  let zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hzetaN : zeta ^ N = 1 := by
    rw [← Complex.exp_nat_mul]
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hN']
    rw [harg, Complex.exp_two_pi_mul_I]
  have hfn : ∀ k : Fin N, (s0 * zeta ^ (k : ℕ)) ^ N = c := by
    intro k
    rw [mul_pow, hs0, ← pow_mul, mul_comm (k : ℕ) N, pow_mul, hzetaN, one_pow, mul_one]
  let f : Fin N → {s : ℂ // s ^ N = c} := fun k => ⟨s0 * zeta ^ (k : ℕ), hfn k⟩
  have hinj : Function.Injective f := by
    intro j k hjk
    have hval : s0 * zeta ^ (j : ℕ) = s0 * zeta ^ (k : ℕ) := congrArg Subtype.val hjk
    have hpow : zeta ^ (j : ℕ) = zeta ^ (k : ℕ) := mul_left_cancel₀ hs0_ne hval
    have harg : Complex.exp (((j : ℂ) - (k : ℂ)) * (2 * Real.pi * Complex.I / (N : ℂ))) = 1 := by
      rw [sub_mul, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul, hpow,
        div_self (pow_ne_zero _ (Complex.exp_ne_zero _))]
    rw [Complex.exp_eq_one_iff] at harg
    rcases harg with ⟨m, hm⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiff : ((j : ℂ) - (k : ℂ)) = (m : ℂ) * (N : ℂ) := by
      have h1 : ((j : ℂ) - (k : ℂ)) / (N : ℂ) = (m : ℂ) := by
        apply mul_right_cancel₀ hpi
        calc ((j : ℂ) - (k : ℂ)) / (N : ℂ) * (2 * Real.pi * Complex.I)
            = ((j : ℂ) - (k : ℂ)) * (2 * Real.pi * Complex.I / (N : ℂ)) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
      rw [div_eq_iff hN'] at h1
      exact h1
    have hdiffZ : ((j : ℤ) - (k : ℤ)) = m * (N : ℤ) := by
      exact_mod_cast hdiff
    have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
    have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg _
    have hj : (j : ℤ) < N := Int.ofNat_lt.mpr j.isLt
    have hk : (k : ℤ) < N := Int.ofNat_lt.mpr k.isLt
    have hm0 : m = 0 := by
      by_contra hm
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · have hle : m ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ m := by omega
        nlinarith
    have hjkZ : (j : ℤ) = (k : ℤ) := by rw [hm0, zero_mul] at hdiffZ; linarith
    exact Fin.ext (by omega)
  have hsurj : Function.Surjective f := by
    intro ⟨s, hs⟩
    let P : Polynomial ℂ := Polynomial.X ^ N - Polynomial.C c
    have hPdeg : P.natDegree = N := by
      have hlt : (Polynomial.C c).natDegree < (Polynomial.X ^ N : Polynomial ℂ).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        omega
      calc P.natDegree = (Polynomial.X ^ N - Polynomial.C c).natDegree := rfl
        _ = (Polynomial.X ^ N : Polynomial ℂ).natDegree :=
            Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
        _ = N := Polynomial.natDegree_X_pow N
    have hPne : P ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [hPdeg, Polynomial.natDegree_zero] at hdeg
      omega
    let S : Finset ℂ := Finset.univ.image (fun k : Fin N => (f k).1)
    have hScard : S.card = N := by
      rw [Finset.card_image_of_injective _ (fun a b hab => hinj (Subtype.ext hab)),
        Finset.card_fin]
    have hSsub : S.val ⊆ P.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      rcases hx with ⟨k, _, rfl⟩
      rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simp [P, (f k).2]
    by_contra hnot
    have hs_not : s ∉ S := by
      intro hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨k, _, hk⟩
      exact hnot ⟨k, Subtype.ext hk⟩
    let S' : Finset ℂ := insert s S
    have hS'sub : S'.val ⊆ P.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
        simp [P, hs]
      · exact hSsub hx
    have hle : S'.card ≤ P.natDegree := by
      have h1 : S'.val.card ≤ P.roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset S'.nodup).mpr hS'sub)
      have h2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
      exact le_trans h1 h2
    rw [Finset.card_insert_of_notMem hs_not, hScard, hPdeg] at hle
    omega
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro N hN
  refine ⟨pOpenF N hN, ⟨witnessCore, eval_pOpenF_witness N hN⟩, ?_⟩
  intro T hT hfT
  have hfT' : MvPolynomial.eval T (pD1 N hN) ≠ 0 ∧
      MvPolynomial.eval T (pP4 N hN) ≠ 0 ∧
      MvPolynomial.eval T (pC1 N hN) ≠ 0 ∧
      MvPolynomial.eval T (pNumT0sqB N hN) ≠ 0 ∧
      MvPolynomial.eval T (pNumPN N hN) ≠ 0 ∧
      MvPolynomial.eval T (pP0 N) ≠ 0 := by
    simp only [pOpenF, map_mul, mul_ne_zero_iff] at hfT
    exact ⟨hfT.1.1.1.1.1, hfT.1.1.1.1.2, hfT.1.1.1.2, hfT.1.1.2, hfT.1.2, hfT.2⟩
  rcases hfT' with ⟨hD1T, _, _, hT0sqBT, hPNT, hP0T⟩
  have hDComT : MvPolynomial.eval T (pDCommon N hN) ≠ 0 := by
    simp only [pDCommon, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero 2 hD1T) hT0sqBT
  let c : ℂ :=
    MvPolynomial.eval T (pP0 N) * (MvPolynomial.eval T (pNumT0sqB N hN)) ^ N /
      MvPolynomial.eval T (pNumPN N hN)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hP0T (pow_ne_zero N hT0sqBT)) hPNT
  let baseCoord : Fin 5 → ℂ :=
    fun i => MvPolynomial.eval T (pNumCoord N hN i) / MvPolynomial.eval T (pDCommon N hN)
  have hbase0 : baseCoord 0 = 1 := by
    simp [baseCoord, pNumCoord, div_self hDComT]
  have hfiber_eq : periodicMpsTraceFiber N T =
      {t : Fin 5 → ℂ | ∃ s : ℂ, s ^ N = c ∧ t = scaleTrace s baseCoord} := by
    ext t
    constructor
    · rintro ⟨A, rfl, rfl⟩
      rcases recover_coords_from_A N hN A hfT with ⟨_, _, _, ht0N, hcoords⟩
      refine ⟨(A 0).trace, ht0N, ?_⟩
      ext i
      exact hcoords i
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨A, hA⟩ := traceCoords_surjective (scaleTrace s baseCoord)
      refine ⟨A, hA, ?_⟩
      funext w
      rw [← eval_tracePolyWord N A w, hA, eval_tracePolyWord_scale, List.length_reverse,
        List.length_ofFn, hs]
      let pW : MvPolynomial (Fin 5) ℂ := tracePolyWord (List.ofFn w).reverse
      let d : ℕ := pW.totalDegree
      let Hw : MvPolynomial (Fin N → Fin 2) ℂ :=
        pP0 N * (pNumT0sqB N hN) ^ N * homogSubst d (pNumCoord N hN) (pDCommon N hN) pW -
          pNumPN N hN * (pDCommon N hN) ^ d * MvPolynomial.X w
      have hvanish : ∀ A' : PeriodicMpsCore,
          MvPolynomial.eval (periodicMpsTensor N A') (pOpenF N hN * Hw) = 0 := by
        intro A'
        rw [map_mul]
        by_cases hA' : MvPolynomial.eval (periodicMpsTensor N A') (pOpenF N hN) = 0
        · rw [hA', zero_mul]
        · rcases recover_coords_from_A N hN A' hA' with ⟨_, hDCom', hPN', ht0N', hcoords'⟩
          have hsub : MvPolynomial.eval (periodicMpsTensor N A') Hw = 0 := by
            simp only [Hw, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
              eval_homogSubst (periodicMpsTensor N A') d _ _ pW le_rfl hDCom']
            have htw : MvPolynomial.eval (periodicMpsTraceCoordinates A') pW =
                periodicMpsTensor N A' w := eval_tracePolyWord N A' w
            have hsc' : MvPolynomial.eval (periodicMpsTraceCoordinates A') pW =
                (A' 0).trace ^ N *
                  MvPolynomial.eval
                    (fun i => MvPolynomial.eval (periodicMpsTensor N A') (pNumCoord N hN i) /
                      MvPolynomial.eval (periodicMpsTensor N A') (pDCommon N hN)) pW := by
              have hceq : periodicMpsTraceCoordinates A' =
                  scaleTrace (A' 0).trace
                    (fun i => MvPolynomial.eval (periodicMpsTensor N A') (pNumCoord N hN i) /
                      MvPolynomial.eval (periodicMpsTensor N A') (pDCommon N hN)) := by
                ext i
                exact hcoords' i
              rw [hceq, eval_tracePolyWord_scale, List.length_reverse, List.length_ofFn]
            have hmul : (A' 0).trace ^ N * MvPolynomial.eval (periodicMpsTensor N A') (pNumPN N hN) =
                MvPolynomial.eval (periodicMpsTensor N A') (pP0 N) *
                  (MvPolynomial.eval (periodicMpsTensor N A') (pNumT0sqB N hN)) ^ N := by
              rw [ht0N', div_mul_cancel₀ _ hPN']
            linear_combination
              -(MvPolynomial.eval (periodicMpsTensor N A') (pDCommon N hN)) ^ d *
                MvPolynomial.eval (periodicMpsTensor N A') (pNumPN N hN) * (htw.symm.trans hsc') -
              (MvPolynomial.eval (periodicMpsTensor N A') (pDCommon N hN)) ^ d *
                MvPolynomial.eval
                  (fun i => MvPolynomial.eval (periodicMpsTensor N A') (pNumCoord N hN i) /
                    MvPolynomial.eval (periodicMpsTensor N A') (pDCommon N hN)) pW * hmul
          rw [hsub, mul_zero]
      have hTHw : MvPolynomial.eval T (pOpenF N hN * Hw) = 0 := hT (pOpenF N hN * Hw) hvanish
      rw [map_mul] at hTHw
      have hHw0 : MvPolynomial.eval T Hw = 0 := (mul_eq_zero.mp hTHw).resolve_left hfT
      simp only [Hw, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
        eval_homogSubst T d _ _ pW le_rfl hDComT] at hHw0
      have hden : MvPolynomial.eval T (pNumPN N hN) * (MvPolynomial.eval T (pDCommon N hN)) ^ d ≠ 0 :=
        mul_ne_zero hPNT (pow_ne_zero d hDComT)
      have hgoal : c * MvPolynomial.eval baseCoord pW - T w = 0 := by
        apply mul_left_cancel₀ hden
        rw [mul_zero]
        dsimp only [c, baseCoord]
        field_simp [hPNT]
        linear_combination hHw0
      exact sub_eq_zero.mp hgoal
  obtain ⟨eRoots⟩ := roots_equiv_fin N (by omega) c hc
  let g : {s : ℂ // s ^ N = c} → periodicMpsTraceFiber N T :=
    fun s => ⟨scaleTrace s.1 baseCoord, by rw [hfiber_eq]; exact ⟨s.1, s.2, rfl⟩⟩
  have hginj : Function.Injective g := by
    intro a b hab
    have h0 := congrFun (congrArg Subtype.val hab) 0
    simp only [g, scaleTrace, Fin.val_zero, Nat.zero_lt_two, ↓reduceIte, hbase0, mul_one] at h0
    exact Subtype.ext h0
  have hgsurj : Function.Surjective g := by
    rintro ⟨t, ht⟩
    rw [hfiber_eq] at ht
    rcases ht with ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  exact ⟨(Equiv.ofBijective g ⟨hginj, hgsurj⟩).symm.trans eRoots⟩
