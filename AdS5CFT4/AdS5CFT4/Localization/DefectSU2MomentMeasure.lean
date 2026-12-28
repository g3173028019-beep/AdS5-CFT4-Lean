import AdS5CFT4.Localization.DefectFiniteArea
import AdS5CFT4.Localization.Hermite
/-! Genuine all-source positive SU(2) scalar-insertion measure for
the analytically continued equatorial area source. At z=λ/8>0,
one standard real Gaussian η, physical insertion x=√(z/2) η,
and density ratio (z/2+η²)/(1+z/2). This ratio is derived from
the literal finite-rank central-subtracted Wilson Laguerre,
not from imposing positivity of a putative all-rank measure. -/
noncomputable section
open Real MeasureTheory Polynomial Filter
open scoped Topology
namespace AdS5CFT4.Localization.DefectSU2Measure
open DefectFiniteLoop

def scale(z:ℝ):ℝ:=sqrt (z/2)
def weight(z x:ℝ):ℝ:=(z/2+x^2)/(1+z/2)
theorem weight_pos{z:ℝ}(Z:0<z)(x:ℝ):0<weight z x:=by unfold weight;positivity
theorem loop2(z:ℝ):W 2 0 z=exp (z/4)*(1+z/2):=by
  unfold W D c P
  norm_num [Finset.sum_range_succ]
  ring
theorem normalized_loop{z:ℝ}(Z:0<z)(t:ℝ):
    W 2 0 (z*(1+t^2))/W 2 0 z=exp (z*t^2/4)*(1+z*(1+t^2)/2)/(1+z/2):=by
  rw [loop2,loop2,show z*(1+t^2)/4=z*t^2/4+z/4 by ring,exp_add]
  field_simp [exp_ne_zero,show 1+z/2≠0 by positivity]

def jet(z:ℝ)(n:ℕ)(t:ℝ):ℝ:=(scale z)^n*((z/2)*tiltedMoment n (scale z*t)+tiltedMoment (n+2) (scale z*t))/(1+z/2)
theorem jet_integrable(z:ℝ)(n:ℕ)(t:ℝ):
    Integrable (fun x:ℝ↦(scale z*x)^n*exp (t*(scale z*x))*weight z x) stdGaussian:=by
  have A:=((integrable_tiltedMoment n (scale z*t)).const_mul (z/2)).add (integrable_tiltedMoment (n+2) (scale z*t))
  apply ((A.const_mul ((scale z)^n)).div_const (1+z/2)).congr
  filter_upwards with x
  unfold weight
  simp only [Pi.add_apply]
  rw [mul_pow,pow_add,show t*(scale z*x)=scale z*t*x by ring]
  ring
theorem jet_actual(z:ℝ)(n:ℕ)(t:ℝ):
    jet z n t=∫x:ℝ,(scale z*x)^n*exp (t*(scale z*x))*weight z x ∂stdGaussian:=by
  have A(x:ℝ):(scale z*x)^n*exp (t*(scale z*x))*weight z x=
      (scale z)^n*((z/2)*(x^n*exp (scale z*t*x))+x^(n+2)*exp (scale z*t*x))/(1+z/2):=by
    unfold weight
    rw [mul_pow,pow_add,show t*(scale z*x)=scale z*t*x by ring];ring
  simp_rw [A,integral_div,integral_const_mul,integral_add ((integrable_tiltedMoment n (scale z*t)).const_mul _) (integrable_tiltedMoment (n+2) (scale z*t)),integral_const_mul]
  rfl
theorem actual_mgf{z:ℝ}(Z:0<z)(t:ℝ):jet z 0 t=W 2 0 (z*(1+t^2))/W 2 0 z:=by
  have A:(scale z)^2=z/2:=sq_sqrt (by positivity)
  unfold jet
  rw [tiltedMoment_recurrence 0,tiltedMoment_one,tiltedMoment_zero,normalized_loop Z]
  norm_num only [pow_zero,one_mul,Nat.cast_one,Nat.reduceAdd]
  rw [mul_pow,A,show z/2*t^2/2=z*t^2/4 by ring]
  ring_nf
  rw [A]
  ring
theorem jets_D(z:ℝ)(n:ℕ)(t:ℝ):HasDerivAt (jet z n) (jet z (n+1) t) t:=by
  have A:HasDerivAt (fun u↦scale z*u) (scale z) t:=by simpa using (hasDerivAt_id' t).const_mul (scale z)
  have B:=(tiltedMoment_hasDerivAt n (scale z*t)).comp t A
  have C:=(tiltedMoment_hasDerivAt (n+2) (scale z*t)).comp t A
  convert ((((B.const_mul (z/2)).add C).const_mul ((scale z)^n)).div_const (1+z/2)) using 1
  · rfl
  · unfold jet
    simp only [Function.comp_apply,pow_succ,show n+2+1=n+1+2 by omega]
    ring
theorem all_source_jets(z:ℝ)(n:ℕ):iteratedDeriv n (jet z 0)=jet z n:=by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ,ih];exact funext (fun t↦(jets_D z n t).deriv)
theorem measured_all_jets{z:ℝ}(Z:0<z)(n:ℕ)(t:ℝ):
    iteratedDeriv n (fun t↦W 2 0 (z*(1+t^2))/W 2 0 z) t=
      ∫x:ℝ,(scale z*x)^n*exp (t*(scale z*x))*weight z x ∂stdGaussian:=by
  rw [←show jet z 0=fun t↦W 2 0 (z*(1+t^2))/W 2 0 z from funext (actual_mgf Z),all_source_jets,jet_actual]
theorem weight_mass{z:ℝ}(Z:0<z):(∫x:ℝ,weight z x ∂stdGaussian)=1:=by
  have A:=actual_mgf Z (0:ℝ)
  rw [jet_actual] at A
  simp only [pow_zero,zero_mul,exp_zero,one_mul,zero_pow (by decide : (2:ℕ)≠0),add_zero,mul_one] at A
  exact A.trans (div_self (by rw [loop2];positivity))
#print axioms measured_all_jets
#print axioms weight_mass
end AdS5CFT4.Localization.DefectSU2Measure
