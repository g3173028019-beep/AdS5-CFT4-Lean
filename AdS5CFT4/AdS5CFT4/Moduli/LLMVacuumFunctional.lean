import AdS5CFT4.Moduli.LLMRadialReduction
/-! The two vacuum functionals on the *entire* trace algebra.
Every positive winding annihilates the actual filled sea by the
measured Pauli-blocked downward norm. Only rank constants survive. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open Matrix MvPolynomial Finset Edge Ginibre AdS5CFT4.Perturbative.BargmannTransport
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurQuotient (sea)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (readMatrix Mat)
open AdS5CFT4.Protected
open TraceSplit (tr)
open scoped BigOperators ComplexConjugate
theorem filled_lower(N d:ℕ)(hd:0<d):lower d (sea N)=0:=by
  let m:GNO N:=⟨fun _↦0,monotone_const⟩
  have f:(fill m).val=fun i:Fin N↦i.val:=by funext i;simp [fill,m]
  have vac:univ.image (fill m).val=range N:=by
    rw [f];ext i;constructor
    · rintro h;obtain ⟨j,_,rfl⟩:=mem_image.mp h;exact mem_range.mpr j.isLt
    · intro h;exact mem_image.mpr ⟨⟨i,mem_range.mp h⟩,mem_univ _,rfl⟩
  have h:=complete_down m hd
  dsimp only at h;have z:minusStrength (range N) d=0:=by simpa using disk_down N d
  rw [vac,f,z,Complex.ofReal_zero,mul_zero] at h
  exact (Gaussian.inner_self_zero_iff _).mp h
theorem vacuum_winding {N:ℕ}(F:P N)(k:ℕ):Gaussian.inner (sea N) (monomialTrace N (k+1)*F)=0:=by
  rw [←inner_conj,measured_lower,filled_lower N _ (by omega)];simp [Gaussian.inner]
theorem vacuum_constant {α:Type*}[Fintype α](f:MvPolynomial α ℂ):
    Gaussian.inner 1 f=constantCoeff f:=by
  rw [Gaussian.inner_coeff,support_one];simp [Gaussian.multiplicity];rfl
theorem rank_trace_constant(N k:ℕ):constantCoeff (tr N (k+1))=0:=by
  rw [←eval_zero'];change eval (readMatrix (0:Mat N)) (tr N (k+1))=0
  rw [eval_trace];simp
theorem coeff_scalar {α:Type*}[Fintype α](F G:MvPolynomial α ℂ)(c:ℂ):
    Gaussian.inner (C c*F) G=conj c*Gaussian.inner F G:=by
  unfold Gaussian.inner;simp only [map_mul,eval_C,mul_assoc,MeasureTheory.integral_const_mul]
theorem coef_right {α:Type*}[Fintype α](F G:MvPolynomial α ℂ)(c:ℂ):
    Gaussian.inner F (C c*G)=c*Gaussian.inner F G:=by
  rw [←inner_conj,coeff_scalar,map_mul,starRingEnd_self_apply,inner_conj]
theorem vacuum_match(N:ℕ)(p:Letters):
    Gaussian.inner 1 (M N p)*Gaussian.inner (sea N) (sea N)=Gaussian.inner (sea N) (sea N*E N p):=by
  rw [vacuum_constant]
  induction p using MvPolynomial.induction_on with
  | C c=>
    simp only [mc,ec,constantCoeff_C]
    rw [mul_comm (sea N),coef_right]
  | add f h a b=>
    simp only [map_add,mul_add,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,add_mul] at *
    rw [a,b]
  | mul_X f n a=>
    cases n with
    | zero=>
      rw [map_mul,map_mul,matrix_letter,trace_zero,map_natCast]
      rw [map_mul,cartan_letter,trace_zero_cartan,show (N:P N)=C (N:ℂ) by simp]
      rw [show sea N*(E N f*C (N:ℂ))=C (N:ℂ)*(sea N*E N f) by ring,coef_right,←a];ring
    | succ k=>
      rw [map_mul,map_mul,matrix_letter,rank_trace_constant,mul_zero,zero_mul,map_mul,cartan_letter]
      rw [show sea N*(E N f*monomialTrace N (k+1))=monomialTrace N (k+1)*(sea N*E N f) by ring,vacuum_winding]
#print axioms vacuum_match
end AdS5CFT4.Moduli.LLM.Radial
