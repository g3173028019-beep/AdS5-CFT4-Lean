import AdS5CFT4.Moduli.LLMBargmannProbeAffine
import AdS5CFT4.Moduli.LLMBargmannProbeMean
import AdS5CFT4.Moduli.LLMDisplacementGeometry
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! Literal LLM positive-height linear scalar probe of points
sampled from the actual occupied complex Fermi sea. Its empirical
readout uses dimensionless radius sqrt N and has the existing
coherent geometry as its mean. No nonlinear quantum metric claim. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open MeasureTheory Real Finset
open scoped BigOperators
def scalePoint(N:ℕ)(z:ℂ):ℂ:=(sqrt (N:ℝ))⁻¹ • z
def localProbe(N:ℕ)(w:ℂ)(y:ℝ)(z:ℂ):ℝ:=π*K y (w-scalePoint N z)
lemma physical_probe_cont(N:ℕ)(w:ℂ){y:ℝ}(hy:0<y):Continuous (localProbe N w y):=by
 have H:Continuous (fun z:ℂ=>π*(‖w-scalePoint N z‖^2+y^2)^2):=by unfold scalePoint;fun_prop
 have Z(z:ℂ):π*(‖w-scalePoint N z‖^2+y^2)^2≠0:=by positivity
 unfold localProbe K rad
 exact (continuous_const.div H Z).const_mul π
lemma physical_probe_value(N:ℕ)(w:ℂ){y:ℝ}(hy:0<y)(z:ℂ):
 localProbe N w y z=y^2/(‖w-scalePoint N z‖^2+y^2)^2:=by
 unfold localProbe K rad
 field_simp [Real.pi_ne_zero]
lemma physical_probe_bound(N:ℕ)(w:ℂ){y:ℝ}(hy:0<y)(z:ℂ):
 |localProbe N w y z|≤1/y^2:=by
 rw [physical_probe_value N w hy,abs_of_nonneg (by positivity)]
 calc
  _≤y^2/(y^2)^2:=div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
    (pow_le_pow_left₀ (sq_nonneg y) (by linarith [sq_nonneg ‖w-scalePoint N z‖]) 2)
  _=_:=by field_simp [hy.ne']
def empiricalZ(N:ℕ)(w:ℂ)(y:ℝ)(x:Fin N→ℂ):ℂ:=
 affine (1/2) (-((1/(N:ℝ):ℝ):ℂ)) (stat (realTest (localProbe N w y))) x
theorem actual_empirical_variance{n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u)(w:ℂ){y:ℝ}(hy:0<y):
 (variance u (empiricalZ (n+2) w y)).re≤1/((n+2:ℕ):ℝ)/y^4:=by
 let N:=n+2
 let f:=localProbe N w y
 have C:Continuous f:=physical_probe_cont N w hy
 have B:∀z,|f z|≤1/y^2:=physical_probe_bound N w hy
 have hF:=realTest_good u f C B
 have hFF:=realTest_product_good u f C (by positivity:0≤1/y^2) B
 unfold empiricalZ
 rw [affine_variance hu (actual_stat_int hF) (actual_product_int hF hF hFF),variance_stat]
 have E:=actual_variance_bound hu f C (by positivity:0≤1/y^2) B
 change (((-((1/(N:ℝ):ℝ):ℂ))^2)*connected u (realTest f) (realTest f)).re≤_
 rw [←Complex.ofReal_neg,←Complex.ofReal_pow,Complex.mul_re]
 simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 have H:((-(1/(N:ℝ)))^2)≥0:=sq_nonneg _
 calc
  _≤(-(1/(N:ℝ)))^2*((N:ℝ)*(1/y^2)^2):=mul_le_mul_of_nonneg_left E H
  _=_:=by
   change (-(1/(N:ℝ)))^2*((N:ℝ)*(1/y^2)^2)=1/(N:ℝ)/y^4
   field_simp [show (N:ℝ)≠0 by unfold N;positivity,hy.ne']
   <;>ring
lemma inverse_scale_point{N:ℕ}(Np:0<N)(z:ℂ):
 scalePoint N ((sqrt (N:ℝ)) • z)=z:=by
 unfold scalePoint
 rw [smul_smul,inv_mul_cancel₀ (by positivity:sqrt (N:ℝ)≠0),one_smul]
def scaledOccupation{N:ℕ}(u:Fin N→ℕ)(z:ℂ):ℝ:=
 coherentFill (occupiedSet u) ((sqrt (N:ℝ)) • z)
theorem actual_probe_scaling{N:ℕ}(Np:0<N)(u:Fin N→ℕ)(w:ℂ)(y:ℝ):
 (∫z:ℂ,localProbe N w y z*coherentFill (occupiedSet u) z)/(π*(N:ℝ))=
 ∫p:ℂ,K y (w-p)*scaledOccupation u p:=by
 let f:=fun z:ℂ=>localProbe N w y z*coherentFill (occupiedSet u) z
 have E:=Measure.integral_comp_smul_of_nonneg (volume:Measure ℂ) f (sqrt (N:ℝ)) (hR:=sqrt_nonneg _)
 simp only [Complex.finrank_real_complex,sq_sqrt (by positivity:(0:ℝ)≤N),smul_eq_mul] at E
 have P(p:ℂ):f ((sqrt (N:ℝ)) • p)=π*(K y (w-p)*scaledOccupation u p):=by
   unfold f localProbe scaledOccupation
   rw [inverse_scale_point Np]
   ring
 simp_rw [P] at E
 rw [integral_const_mul] at E
 change π*(∫p:ℂ,K y (w-p)*scaledOccupation u p)=(N:ℝ)⁻¹*(∫z:ℂ,localProbe N w y z*coherentFill (occupiedSet u) z) at E
 apply (div_eq_iff (by positivity:π*(N:ℝ)≠0)).mpr
 have H:=congrArg (fun a:ℝ=>(N:ℝ)*a) E
 field_simp [show (N:ℝ)≠0 by positivity] at H
 linarith only [H]
theorem actual_empirical_mean{n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u)(w:ℂ){y:ℝ}(hy:0<y):
 (expect u (empiricalZ (n+2) w y)).re=
 Displacement.softZ (scaledOccupation u) w y:=by
 let N:=n+2
 let f:=localProbe N w y
 have C:=physical_probe_cont N w hy
 have B:=physical_probe_bound N w hy
 change (expect u (affine (1/2) (-((1/(N:ℝ):ℝ):ℂ)) (stat (realTest f)))).re=_
 rw [expect_affine hu (actual_stat_int (realTest_good u f C B))]
 have R:((1/2:ℂ)).re=1/2:=by norm_num
 rw [Complex.add_re,R,←Complex.ofReal_neg,Complex.mul_re]
 simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 rw [actual_expect_Husimi hu f (realTest_good u f C B)]
 have E:=actual_probe_scaling (N:=N) (by unfold N;omega) u w y
 change (1/2:ℝ)+(-(1/(N:ℝ)))*((∫z:ℂ,localProbe N w y z*coherentFill (occupiedSet u) z)/π)=_
 have J:(1/2:ℝ)+(-(1/(N:ℝ)))*((∫z:ℂ,localProbe N w y z*coherentFill (occupiedSet u) z)/π)=
   1/2-(∫z:ℂ,localProbe N w y z*coherentFill (occupiedSet u) z)/(π*(N:ℝ)):=by ring
 rw [J,E]
 unfold Displacement.softZ
 have H:=integral_sub_left_eq_self (fun p:ℂ=>K y (w-p)*scaledOccupation u p) volume w
 change (∫p:ℂ,K y (w-(w-p))*scaledOccupation u (w-p))=
     ∫p:ℂ,K y (w-p)*scaledOccupation u p at H
 simp_rw [show ∀p:ℂ,w-(w-p)=p by intro p;ring] at H
 rw [H]
#print axioms actual_empirical_variance
#print axioms actual_empirical_mean
end AdS5CFT4.Moduli.LLM.Probe
