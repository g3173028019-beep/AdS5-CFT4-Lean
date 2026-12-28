import AdS5CFT4.Moduli.LLMRadialTraceRing
/-! # Radial part of the holomorphic matrix Laplacian, at finite rank
The equality is polynomial, including at coinciding eigenvalues.
The Vandermonde is never divided out. The simultaneous construction
of an invariant representative is stronger than checking eigenvalue
substitution only on a list of single traces. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open Matrix MvPolynomial Finset Edge
open AdS4CFT3.D4FluxActualSchurQuotient (sea)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open AdS4CFT3.M2ActualProtectedDiagonalTraceSpace (diagonalRestrict eval_diagonalRestrict)
open AdS5CFT4.Protected.TraceSplit (tr lap)
open scoped BigOperators
@[simp] theorem matrix_letter(N n:ℕ):M N (X n)=tr N n:=aeval_X _ _
@[simp] theorem cartan_letter(N n:ℕ):E N (X n)=monomialTrace N n:=aeval_X _ _
theorem trace_zero_cartan(N:ℕ):monomialTrace N 0=(N:P N):=by simp [monomialTrace]
theorem mc(N:ℕ)(z:ℂ):M N (C z)=C z:=by simp [M]
theorem ec(N:ℕ)(z:ℂ):E N (C z)=C z:=by simp [E]
theorem mscale {N:ℕ}(F:AdS5CFT4.Protected.TraceSplit.P N)(c:ℂ):
    lap (F*C c)=lap F*C c:=by simp [lap,pderiv_mul,sum_mul,mul_comm (C c)]
theorem escale {N:ℕ}(F:P N)(c:ℂ):L (F*C c)=L F*C c:=by simp [L,pderiv_mul,sum_mul,mul_comm (C c)]
theorem lap_add {N:ℕ}(F G:AdS5CFT4.Protected.TraceSplit.P N):lap (F+G)=lap F+lap G:=by simp [lap,sum_add_distrib]

theorem trace_closure(N:ℕ)(Q:Letters):∃q:Letters,
    lap (M N Q)=M N q ∧ L (sea N*E N Q)=sea N*E N q:=by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,?_,?_⟩
    · simp [mc,lap]
    · rw [ec,escale,show L (sea N)=0 from sea_lap N];simp
  | add f g hf hg =>
    obtain ⟨r,mr,er⟩:=hf;obtain ⟨s,ms,es⟩:=hg
    exact ⟨r+s,by simp [lap_add,mr,ms],by simp [mul_add,cartan_add,er,es]⟩
  | mul_X f n hf =>
    obtain ⟨r,mr,er⟩:=hf
    cases n with
    | zero =>
      refine ⟨r*X 0,?_,?_⟩
      · simp only [map_mul,matrix_letter,trace_zero,show (N:AdS5CFT4.Protected.TraceSplit.P N)=C (N:ℂ) by simp,mscale,mr]
      · simp only [map_mul,cartan_letter,trace_zero_cartan,show (N:P N)=C (N:ℂ) by simp,←mul_assoc,escale,er]
    | succ k =>
      refine ⟨r*X (k+1)+(f*cutWord k+(2*(k+1):ℕ) • J k f),?_,?_⟩
      · simp only [map_mul,matrix_letter,map_add,map_nsmul,matrix_lap_product,mr,matrix_cut,paired_trace,matrix_direction]
        simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat];ring
      · simp only [map_mul,cartan_letter,map_add,map_nsmul,←mul_assoc (sea N) _ (monomialTrace N _)]
        rw [derivative_wrapped,er,cartan_direction,cartan_cut];ring

theorem restrict_trace(N n:ℕ):diagonalRestrict (tr N n)=monomialTrace N n:=by
  apply MvPolynomial.funext;intro v
  rw [eval_diagonalRestrict,eval_trace]
  simp [monomialTrace,Matrix.diagonal_pow,Matrix.trace,Matrix.diag]
theorem restrict_realization(N:ℕ)(Q:Letters):diagonalRestrict (M N Q)=E N Q:=by
  induction Q using MvPolynomial.induction_on with
  | C c=>rw [ec,mc];simp [diagonalRestrict]
  | add f g hf hg=>simp [hf,hg]
  | mul_X f n hf=>simp [hf,restrict_trace]

theorem radial_part(N:ℕ)(Q:Letters):
    L (sea N*diagonalRestrict (M N Q))=sea N*diagonalRestrict (lap (M N Q)):=by
  obtain ⟨q,m,e⟩:=trace_closure N Q
  rw [m,restrict_realization,restrict_realization];exact e
#print axioms trace_closure
#print axioms radial_part
end AdS5CFT4.Moduli.LLM.Radial
