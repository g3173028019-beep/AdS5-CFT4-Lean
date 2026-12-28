import AdS5CFT4.Localization.DefectSU2MomentMeasure
import AdS5CFT4.Localization.SphereComplexGaussian
/-! The actual complex characteristic source, not merely analytic
continuation of a formal series. Real physical equatorial area a
corresponds to w=i a/(2π), so the positive measure reconstructs
the original finite-rank loop throughout its physical domain. -/
noncomputable section
open Real Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.DefectSU2Measure
open SphereComplexGaussian
open DefectFiniteLoop

theorem atom_second(q:ℂ):iteratedDeriv 2 atom q=(1+q^2)*Complex.exp (q^2/2):=by
  have D(t:ℂ):HasDerivAt atom (t*Complex.exp (t^2/2)) t:=by
    rw [show atom=(fun t:ℂ↦Complex.exp (t^2/2)) from funext atom_value]
    convert (((hasDerivAt_id' t).pow 2).div_const 2).cexp using 1
    simp;ring
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,show deriv atom=fun t↦t*Complex.exp (t^2/2) from funext (fun t↦(D t).deriv)]
  have E:=((hasDerivAt_id' q).mul (D q))
  rw [show atom=(fun t:ℂ↦Complex.exp (t^2/2)) from funext atom_value] at E
  convert E.deriv using 1
  simp [id];ring
def actualSource(z:ℝ)(w:ℂ):ℂ:=∫x:ℝ,Complex.exp (w*(scale z*x:ℝ))*(weight z x:ℝ) ∂stdGaussian
def closedSource(z:ℝ)(w:ℂ):ℂ:=Complex.exp ((z:ℂ)*w^2/4)*(1+(z:ℂ)*(1+w^2)/2)/(1+(z:ℂ)/2)
theorem source_actual{z:ℝ}(Z:0<z)(w:ℂ):actualSource z w=closedSource z w:=by
  let q:ℂ:=w*(scale z:ℂ)
  have A(x:ℝ):Complex.exp (w*(scale z*x:ℝ))*(weight z x:ℝ)=
      (((z:ℂ)/2)*Complex.exp (q*(x:ℂ))+(x:ℂ)^2*Complex.exp (q*(x:ℂ)))/(1+(z:ℂ)/2):=by
    unfold weight q
    push_cast
    rw [show w*((scale z:ℂ)*(x:ℂ))=w*(scale z:ℂ)*(x:ℂ) by ring]
    ring
  unfold actualSource
  simp_rw [A,integral_div,integral_add ((by simpa using atom_i q 0:Integrable (fun x:ℝ↦Complex.exp (q*(x:ℂ))) stdGaussian).const_mul _) (atom_i q 2),integral_const_mul]
  change (((z:ℂ)/2)*atom q+(∫x:ℝ,(x:ℂ)^2*Complex.exp (q*x) ∂stdGaussian))/(1+(z:ℂ)/2)=_
  rw [←atom_deriv,atom_value,atom_second]
  unfold closedSource q
  have S:((scale z:ℝ):ℂ)^2=(z:ℂ)/2:=by exact_mod_cast (sq_sqrt (show 0≤z/2 by positivity))
  rw [mul_pow,S,show w^2*((z:ℂ)/2)/2=z*w^2/4 by ring]
  ring

/-- Equality to the literal real area function, before any interpretation
of higher-degree insertions or finite-rank multitrace mixing. -/
theorem area_source{z:ℝ}(Z:0<z)(a:ℝ):
    actualSource z (Complex.I*(a:ℂ)/(2*Real.pi))=(DefectFiniteArea.area 2 z a/W 2 0 z:ℝ):=by
  rw [source_actual Z]
  unfold DefectFiniteArea.area DefectFiniteArea.Z closedSource
  rw [loop2,loop2,show z*(1-a^2/(4*Real.pi^2))/4= -z*a^2/(16*Real.pi^2)+z/4 by ring,Real.exp_add]
  push_cast
  rw [show (Complex.I*(a:ℂ)/(2*(Real.pi:ℂ)))^2= -((a:ℂ)^2)/(4*(Real.pi:ℂ)^2) by rw [div_pow,mul_pow,Complex.I_sq];ring]
  rw [show (z:ℂ)*(-(a:ℂ)^2/(4*(Real.pi:ℂ)^2))/4= -(z:ℂ)*(a:ℂ)^2/(16*(Real.pi:ℂ)^2) by ring]
  field_simp [Complex.exp_ne_zero,show (1+(z:ℂ)/2)≠0 by exact_mod_cast (show (1:ℝ)+z/2≠0 by positivity)]
  ring
#print axioms source_actual
#print axioms area_source
end AdS5CFT4.Localization.DefectSU2Measure
