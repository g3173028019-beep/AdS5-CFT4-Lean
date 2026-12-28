import AdS5CFT4.Protected.Mixed22ppAllChargeFree
import AdS5CFT4.SUSY.MixedWardInhomogeneous

/-! Actual protected boundary functions obtained from the NEW
finite-rank SPO free 22pp Wick coefficients. The two twists at
alpha=1/z and alpha=1/w are explicit degree-two polynomials of
the other internal root and carry the genuine external-source
normalization. Quantum equality to these boundary data is NOT
assumed or proved here; the following Ward reconstruction is
conditional on those measured data being the protected input. -/
noncomputable section
open Polynomial
open scoped Polynomial.Bivariate
namespace AdS5CFT4.Protected.OneBridge
open AdS5CFT4.SUSY.MixedWard

def ringCoeff(N p:ℕ):ℂ:=2*(p:ℂ)/((N:ℂ)^2-1)
def mixedCoeff(N p:ℕ):ℂ:=2*(p:ℂ)*(p-1)/((N:ℂ)^2-1)
def spU(z w:ℂ):ℂ:=z*w
def spV(z w:ℂ):ℂ:=(1-z)*(1-w)
def crossA(z w a b:ℂ):ℂ:=spU z w*(a*b)
def crossB(z w a b:ℂ):ℂ:=spU z w/spV z w*((1-a)*(1-b))

def fiberCoeff(N p:ℕ)(z w:ℂ)(i j:Fin 3):ℂ:=
 if i=0 ∧ j=0 then 1 else if i=1 ∧ j=0 then ringCoeff N p*spU z w else
 if i=0 ∧ j=1 then ringCoeff N p*(spU z w/spV z w) else
 if i=1 ∧ j=1 then mixedCoeff N p*spU z w*(spU z w/spV z w) else 0

def spoFiber(N p:ℕ)(z w:ℂ):ℂ[X][Y]:=triangular 2 (fiberCoeff N p z w)

theorem free_fiber_eval(N p:ℕ)(z w a b:ℂ):
 (spoFiber N p z w).evalEval a b=
 1+ringCoeff N p*(crossA z w a b+crossB z w a b)+mixedCoeff N p*crossA z w a b*crossB z w a b:=by
 unfold spoFiber triangular fiberCoeff
 norm_num [Fin.sum_univ_succ,evalEval_add,evalEval_mul,evalEval_pow,evalEval_CC,sig_eval,tau_eval,crossA,crossB]
 ring

theorem free_fiber_degree(N p:ℕ)(z w:ℂ):bidegLE (spoFiber N p z w) 2:=triangular_degree _ _

theorem actual_measured_fiber{N p:ℕ}(hN:p≤N)(hp:3≤p)(g:WickWeights)
 (h12:g.g12≠0)(h34:g.g34≠0)(z w a b:ℂ)
 (hA:sigmaU g=crossA z w a b)(hB:tauUV g=crossB z w a b):
 measuredFree22p p (AdS5CFT4.Protected.SingleParticle.projectedSingle N p) g/(g.g12^2*g.g34^p)=
 (spoFiber N p z w).evalEval a b:=by
 rw [actual_spo_reduced_free hN hp g h12 h34,hA,hB,free_fiber_eval]
 unfold ringCoeff mixedCoeff
 ring

def twistPoly(N p:ℕ)(w:ℂ):ℂ[X]:=
 1+C (ringCoeff N p)*(C w*X-C (w/(1-w))*(1-X))-
 C (mixedCoeff N p)*(C w*X)*(C (w/(1-w))*(1-X))
lemma twist_eval(N p:ℕ)(w b:ℂ):(twistPoly N p w).eval b=
 1+ringCoeff N p*(w*b-w/(1-w)*(1-b))-mixedCoeff N p*(w*b)*(w/(1-w)*(1-b)):=by
 unfold twistPoly
 simp only [eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_one]

lemma fiber_swap_root(N p:ℕ)(z w a b:ℂ):
 (spoFiber N p z w).evalEval a b=(spoFiber N p z w).evalEval b a:=by
 rw [free_fiber_eval,free_fiber_eval]
 unfold crossA crossB
 ring
lemma fiber_swap_space(N p:ℕ)(z w a b:ℂ):
 (spoFiber N p z w).evalEval a b=(spoFiber N p w z).evalEval a b:=by
 rw [free_fiber_eval,free_fiber_eval]
 unfold crossA crossB spU spV
 ring

theorem actual_twisted_value(N p:ℕ){z w:ℂ}(hz:z≠0)(hz1:z≠1)(hw1:w≠1)(b:ℂ):
 (spoFiber N p z w).evalEval z⁻¹ b=(twistPoly N p w).eval b:=by
 rw [free_fiber_eval,twist_eval]
 have A:crossA z w z⁻¹ b=w*b:=by unfold crossA spU;field_simp [hz] <;>ring
 have B:crossB z w z⁻¹ b= -(w/(1-w)*(1-b)):=by
  unfold crossB spU spV
  field_simp [hz,sub_ne_zero.mpr (Ne.symm hz1),sub_ne_zero.mpr (Ne.symm hw1)] <;>ring
 rw [A,B];ring

theorem actual_double_twist(N p:ℕ){w:ℂ}(hw:w≠0)(hw1:w≠1):
 (twistPoly N p w).eval w⁻¹=1+2*ringCoeff N p+mixedCoeff N p:=by
 rw [twist_eval]
 have A:w*w⁻¹=1:=mul_inv_cancel₀ hw
 have B:w/(1-w)*(1-w⁻¹)=-1:=by field_simp [hw,sub_ne_zero.mpr (Ne.symm hw1)] <;>ring
 rw [A,B];ring

theorem actual_four_boundaries(N p:ℕ){z w:ℂ}(hz:z≠0)(hw:w≠0)(hz1:z≠1)(hw1:w≠1):
 Boundary (spoFiber N p z w) z⁻¹ w⁻¹ (twistPoly N p w) (twistPoly N p z):=by
 intro b
 refine ⟨actual_twisted_value N p hz hz1 hw1 b,?_,?_,?_⟩
 · rw [fiber_swap_space];exact actual_twisted_value N p hw hw1 hz1 b
 · rw [fiber_swap_root];exact actual_twisted_value N p hz hz1 hw1 b
 · rw [fiber_swap_root,fiber_swap_space];exact actual_twisted_value N p hw hw1 hz1 b

theorem actual_twisted_compatibility(N p:ℕ){z w:ℂ}(hz:z≠0)(hw:w≠0)(hz1:z≠1)(hw1:w≠1):
 (twistPoly N p w).eval w⁻¹=(twistPoly N p z).eval z⁻¹:=by
 rw [actual_double_twist N p hw hw1,actual_double_twist N p hz hz1]

#print axioms actual_measured_fiber
#print axioms actual_four_boundaries
#print axioms actual_double_twist
end AdS5CFT4.Protected.OneBridge
