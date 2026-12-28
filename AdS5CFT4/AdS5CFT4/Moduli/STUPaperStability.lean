import AdS5CFT4.Moduli.STUThermoHessian
/-! Precise domain qualification of Son–Starinets hep-th/0601157
v3 eqs.(2.16)–(2.18). Their determinant-sign polynomial is necessary
in the positive definite domain but is NOT sufficient globally.
This is an independent reproduction of a known qualification, not
a claim to overturn their viscosity result or original discovery.
Later arXiv:2412.12353 and JHEP12(2025)173 discuss multi-charge
instabilities. Retain the physical positive-temperature condition. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real
def detPolynomial(κ:Charge):ℝ:=2-κ 0-κ 1-κ 2+κ 0*κ 1*κ 2
theorem equal_polynomial(k:ℝ):
    detPolynomial (fun _=>k)=(k-1)^2*(k+2):=by unfold detPolynomial;ring
def redistribution : Charge:=fun i=>if i=0 then 1 else if i=1 then -1 else 0
theorem redistribution_sum:redistribution 0+redistribution 1+redistribution 2=0:=by norm_num [redistribution]
theorem redistribution_nonzero:0<redistribution 0^2+redistribution 1^2+redistribution 2^2:=by
  norm_num [redistribution]
theorem original_polynomial_counterexample {L:ℝ}(lp:0<L):
    let Q:Charge:=fun _=>3/2
    let h:ℝ:=1
    detPolynomial (fun i=>(j0 Q h i/entropy0 Q h)^2)=7/8 ∧
    0<Temp Q L h ∧
    deriv (deriv (energyPath (entropy0 Q h) (j0 Q h 0) redistribution)) 0<0:=by
  dsimp only
  have h:0<(1:ℝ):=by norm_num
  have qp:∀i:Fin 3,0≤((fun _:Fin 3=>(3:ℝ)/2):Charge) i:=by intro i;norm_num
  have eq:(fun i:Fin 3=>(j0 (fun _=>3/2) 1 i/entropy0 (fun _=>3/2) 1)^2)=(fun _=>3/2):=by
    funext i
    rw [charge_ratio h qp i]
    norm_num
  rw [eq,equal_polynomial]
  refine ⟨by norm_num,?_⟩
  exact equal_instability h lp (by norm_num) (by norm_num) redistribution redistribution_sum redistribution_nonzero
#print axioms original_polynomial_counterexample
end AdS5CFT4.Moduli.STU
