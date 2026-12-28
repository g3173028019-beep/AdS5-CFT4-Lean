import AdS5CFT4.Moduli.LLMTraceAdjointTransfer
import AdS5CFT4.Moduli.LLMVacuumFunctional
/-! # Exact matrix-to-fermion isometry on every finite-rank multitrace
Multiplication by the first trace and a single velocity field generate
every positive trace by a commutator. Both operators and their actual
measured adjoints lift on both sides, so the already-fixed vacuum
functional uniquely fixes the polarized Gram, not merely the norms. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open MvPolynomial Edge AdS5CFT4.Protected
open AdS4CFT3.D4FluxActualSchurQuotient (sea)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
def Good(N:ℕ)(p:Letters):Prop:=∀q:Letters,
    Gaussian.inner (M N p) (M N q)*Gaussian.inner (sea N) (sea N)=Gaussian.inner (T N p) (T N q)
theorem good_one(N:ℕ):Good N 1:=by intro q;rw [map_one,tunit];exact vacuum_match N q
theorem good_add {N:ℕ}{p q:Letters}(hp:Good N p)(hq:Good N q):Good N (p+q):=by
  intro r;rw [map_add,tadd,Perturbative.BargmannTransport.inner_add_left,
    Perturbative.BargmannTransport.inner_add_left,add_mul,hp,hq]
theorem good_sub {N:ℕ}{p q:Letters}(hp:Good N p)(hq:Good N q):Good N (p-q):=by
  intro r;rw [map_sub,tsub,Perturbative.BargmannTransport.inner_sub_left,
    Perturbative.BargmannTransport.inner_sub_left,sub_mul,hp,hq]
theorem good_scale {N:ℕ}{p:Letters}(c:ℂ)(hp:Good N p):Good N (C c*p):=by
  intro r;rw [map_mul,mc,tsca,coeff_scalar,coeff_scalar,mul_assoc,hp]
theorem good_direction {N:ℕ}{p:Letters}(hp:Good N p):Good N (J 2 p):=by
  intro r;obtain ⟨s,m,e⟩:=actual_lowering N r
  rw [←mW,←tW,W_adjoint,cart_W_adjoint,m,e,hp]
theorem good_first {N:ℕ}{p:Letters}(hp:Good N p):Good N (p*X 1):=by
  intro r
  rw [map_mul,matrix_letter,mul_comm (M N p),tletter,center_adjoint,cartan_p_adjoint,mD,tD,hp]
theorem generate(k:ℕ)(p:Letters):
    J 2 (p*X (k+1))-J 2 p*X (k+1)=C ((k+1:ℕ):ℂ)*(p*X (k+2)):=by
  rw [Derivation.leibniz];simp only [smul_eq_mul,J,mkDerivation_X,letterShift,nsmul_eq_mul,map_natCast]
  rw [show 2+k=k+2 by omega];ring
theorem good_traces(N:ℕ)(k:ℕ):∀p:Letters,Good N p→Good N (p*X (k+1)):=by
  induction k with
  | zero=>intro p h;exact good_first h
  | succ k ih=>
    intro p h
    have d:=good_sub (good_direction (ih p h)) (ih _ (good_direction h))
    rw [generate] at d
    have s:=good_scale (((k+1:ℕ):ℂ)⁻¹) d
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k),map_one,one_mul] at s
    exact s
theorem measured_isometry(N:ℕ)(p q:Letters):
    Gaussian.inner (M N p) (M N q)*Gaussian.inner (sea N) (sea N)=Gaussian.inner (T N p) (T N q):=by
  suffices Good N p from this q
  induction p using MvPolynomial.induction_on with
  | C c=>simpa using good_scale c (good_one N)
  | add f g hf hg=>exact good_add hf hg
  | mul_X f n hf=>
    cases n with
    | zero=>
      have h:=good_scale (N:ℂ) hf
      intro q;specialize h q
      rw [map_mul,mc,tsca] at h
      rw [map_mul,matrix_letter,trace_zero,tletter,trace_zero_cartan]
      simpa [mul_comm (M N f) (N:_)] using h
    | succ k=>exact good_traces N k f hf
#print axioms measured_isometry
end AdS5CFT4.Moduli.LLM.Radial
