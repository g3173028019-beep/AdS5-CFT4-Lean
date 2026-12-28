import AdS5CFT4.Localization.AGTModular
import AdS5CFT4.Localization.SphereComplexGaussian
/-! Genuine complex tilted Gaussian first and second moments for
the actual AGT holomorphic shift operator, not a formal shift of
the real electric measurement. Real y>0 ensures convergence;
the existing actual complex MGF derivative theorem applies at
every complex source. -/
noncomputable section
open Complex MeasureTheory ProbabilityTheory
namespace AdS5CFT4.Localization.AGT
open SphereComplexGaussian

lemma atom_first_D(z:ℂ):HasDerivAt atom (z*Complex.exp (z^2/2)) z:=by
  have E:atom=fun z↦Complex.exp (z^2/2):=funext atom_value
  rw [E]
  convert (((hasDerivAt_id' z).pow 2).div_const 2).cexp using 1
  simp only [Pi.pow_apply]
  ring
lemma first_atom(z:ℂ):(∫u:ℝ,(u:ℂ)*Complex.exp (z*(u:ℂ)) ∂stdGaussian)=z*Complex.exp (z^2/2):=by
  rw [show (∫u:ℝ,(u:ℂ)*Complex.exp (z*(u:ℂ)) ∂stdGaussian)=iteratedDeriv 1 atom z by simpa using (atom_deriv z 1).symm,iteratedDeriv_one]
  exact (atom_first_D z).deriv
lemma second_atom(z:ℂ):(∫u:ℝ,(u:ℂ)^2*Complex.exp (z*(u:ℂ)) ∂stdGaussian)=(1+z^2)*Complex.exp (z^2/2):=by
  rw [←atom_deriv z 2,iteratedDeriv_succ,iteratedDeriv_one]
  have E:deriv atom=fun z↦z*Complex.exp (z^2/2):=funext fun z↦(atom_first_D z).deriv
  rw [E]
  have D:= (hasDerivAt_id' z).mul (((hasDerivAt_id' z).pow 2).div_const 2).cexp
  convert D.deriv using 1 <;> simp only [Pi.pow_apply] <;> ring
def stdShift(c:ℝ)(B A:ℂ):ℂ:=∫u:ℝ,(((c:ℂ)*(u:ℂ))^2+A*((c:ℂ)*(u:ℂ)))*
      Complex.exp (B*((c:ℂ)*(u:ℂ))) ∂stdGaussian
theorem actual_shift_moment(c:ℝ)(B A:ℂ):
    stdShift c B A=((c:ℂ)^2+(c:ℂ)^4*B^2+A*(c:ℂ)^2*B)*
      Complex.exp ((c:ℂ)^2*B^2/2):=by
  unfold stdShift
  let z:=B*(c:ℂ)
  have E(u:ℝ):(((c:ℂ)*(u:ℂ))^2+A*((c:ℂ)*(u:ℂ)))*Complex.exp (B*((c:ℂ)*(u:ℂ)))=
      (c:ℂ)^2*((u:ℂ)^2*Complex.exp (z*(u:ℂ)))+(A*(c:ℂ))*((u:ℂ)*Complex.exp (z*(u:ℂ))):=by
    unfold z
    rw [mul_assoc B]
    ring
  simp_rw [E]
  rw [integral_add ((atom_i z 2).const_mul _) (by simpa using (atom_i z 1).const_mul (A*(c:ℂ))),
    integral_const_mul,integral_const_mul,second_atom,first_atom]
  unfold z
  rw [show (B*(c:ℂ))^2=(c:ℂ)^2*B^2 by ring]
  ring
#print axioms first_atom
#print axioms second_atom
#print axioms actual_shift_moment
end AdS5CFT4.Localization.AGT
