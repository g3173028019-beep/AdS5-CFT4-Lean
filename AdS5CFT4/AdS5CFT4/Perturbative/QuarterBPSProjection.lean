import AdS5CFT4.Perturbative.QuarterBPSNorm

/-! # The actual traceless Gaussian observable, not a U(N) trace ansatz.
P is exactly Q(X₀,Z₀)−2K(X₀,Z₀)/N with X₀=X−Tr(X)I/N (similarly Z).
The independently normalized Gaussian on all original U(N) coordinates
pushes forward to the usual traceless covariance. This theorem identifies
the actual observable whose measured norm was computed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Quarter
open Matrix MvPolynomial
set_option linter.unusedSimpArgs false

def centered {N : ℕ} (A : Mat (Fin N) ℂ) :=
  A-Matrix.scalar (Fin N) (A.trace/(N:ℂ))

def rawK {N : ℕ} (X Z : Mat (Fin N) ℂ) :=
  (X*X*Z*Z).trace-(X*Z*X*Z).trace

def rawQ {N : ℕ} (X Z : Mat (Fin N) ℂ) :=
  (X*X).trace*(Z*Z).trace-((X*Z).trace)^2

theorem centered_pair {N : ℕ} (hN : N≠0) (A B : Mat (Fin N) ℂ) :
    (centered A*centered B).trace=(A*B).trace-A.trace*B.trace/(N:ℂ) := by
  have hn : (N:ℂ)≠0:=by exact_mod_cast hN
  have left (c : ℂ) (M : Mat (Fin N) ℂ) :
    (Matrix.scalar (Fin N) c*M).trace=c*M.trace := by
    simp [Matrix.scalar_apply,Matrix.diagonal_mul,Matrix.trace,Finset.mul_sum]
  have right (c : ℂ) (M : Mat (Fin N) ℂ) :
    (M*Matrix.scalar (Fin N) c).trace=M.trace*c := by
    rw [Matrix.trace_mul_comm,left,mul_comm]
  simp only [centered,sub_mul,mul_sub,Matrix.trace_sub,left,right,
    Matrix.scalar_apply,Matrix.trace_diagonal,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem rawK_comm {N : ℕ} (X Z : Mat (Fin N) ℂ) :
    ((X*Z-Z*X)*(X*Z-Z*X)).trace = -2*rawK X Z := by
  have h1 : (X*Z*(Z*X)).trace=(X*X*Z*Z).trace := by
    rw [←Matrix.mul_assoc,Matrix.trace_mul_comm _ X]
    simp [Matrix.mul_assoc]
  have h2 : (Z*X*(X*Z)).trace=(X*X*Z*Z).trace := by
    rw [Matrix.trace_mul_comm]
    simpa [Matrix.mul_assoc] using h1
  have h3 : (Z*X*(Z*X)).trace=(X*Z*X*Z).trace := by
    rw [←Matrix.mul_assoc,Matrix.trace_mul_comm _ X] -- can also rotate last X
    simp [Matrix.mul_assoc]
  simp only [sub_mul,mul_sub,Matrix.trace_sub]
  rw [h1,h2,h3]
  simp [rawK,Matrix.mul_assoc]
  ring

theorem centered_K {N : ℕ} (X Z : Mat (Fin N) ℂ) :
    rawK (centered X) (centered Z)=rawK X Z := by
  have h:=bracket_sub_scalar X Z (X.trace/(N:ℂ)) (Z.trace/(N:ℂ))
    (fun i j=>mul_comm _ _) (fun i j=>mul_comm _ _) (mul_comm _ _)
  have e:= congrArg (fun A : Mat (Fin N) ℂ => (A*A).trace) h
  change ((centered X*centered Z-centered Z*centered X)*
    (centered X*centered Z-centered Z*centered X)).trace=_ at e
  rw [rawK_comm,rawK_comm] at e
  linear_combination -e/2

theorem actual_centered_readout {N : ℕ} (hN : N≠0) (X Z : Mat (Fin N) ℂ) :
    readAt X Z (P N)=rawQ (centered X) (centered Z)-
      2/(N:ℂ)*rawK (centered X) (centered Z) := by
  have hn : (N:ℂ)≠0:=by exact_mod_cast hN
  rw [P_trace,Q_trace,K_trace]
  simp only [map_sub,map_add,map_mul,blockFour,alternatingFour,obs_at,
    valueWord,Matrix.mul_one,map_ofNat]
  simp only [readAt,MvPolynomial.eval_C]
  rw [rawQ,centered_pair hN,centered_pair hN,centered_pair hN,centered_K]
  simp [rawK,Matrix.mul_assoc]
  field_simp
  ring

end AdS5CFT4.Perturbative.Quarter
#print axioms AdS5CFT4.Perturbative.Quarter.actual_centered_readout
