import AdS5CFT4.Gauge.NonlinearFGSL2Norm
import AdS5CFT4.Protected.PBHMetric
/-! Actual local complex scalar source jets in a curved-boundary
normal orthonormal frame. Every source derivative transforms
through the independently proved literal real-path Möbius
derivative and second derivative. Stress and target tension
norm therefore remain unchanged, giving finite classical
SL(2,R) invariance of the selected nonlinear FG log coefficient.
No quantum modular completion is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG.SL2
open Real Complex Finset
open AdS5CFT4.Gauge.GravitonCubic (I M)
open AdS5CFT4.Gauge.MarginalFG (dot)
open AdS5CFT4.Protected.PBH (X B shift)
open scoped BigOperators ComplexConjugate
structure TauJet where
  f:X→ℂ
  df:X→I→ℂ
  ddf:X→I→I→ℂ
  pos:∀x,0<(f x).im
  first:∀x i,HasDerivAt (fun t=>f (shift x i t)) (df x i) 0
  second:∀x i j,HasDerivAt (fun t=>df (shift x i t) j) (ddf x i j) 0
theorem shift_zero_local(x:X)(i:I):shift x i 0=x:=by ext j;simp [shift]
def mobJet(g:GroupElt)(u:TauJet):TauJet where
  f x:=mob g (u.f x)
  df x i:=J1 g (u.f x)*u.df x i
  ddf x i j:=J1 g (u.f x)*u.ddf x i j+J2 g (u.f x)*u.df x i*u.df x j
  pos x:=mob_im_pos g (u.pos x)
  first:=fun x i=>by
    have P:0<(u.f (shift x i 0)).im:=u.pos _
    simpa only [shift_zero_local] using actual_mob_jet g (u.first x i) P
  second:=fun x i j=>by
    have P:0<(u.f (shift x i 0)).im:=u.pos _
    simpa only [shift_zero_local] using actual_mob_second_product g (u.first x i) P (u.second x i j)
def lap(u:TauJet)(x:X):ℂ:=∑i:I,u.ddf x i i
def grad2(u:TauJet)(x:X):ℂ:=∑i:I,(u.df x i)^2
def tension(u:TauJet)(x:X):ℂ:=lap u x+Complex.I/((u.f x).im:ℂ)*grad2 u x
theorem true_mob_lap(g:GroupElt)(u:TauJet)(x:X):
    lap (mobJet g u) x=J1 g (u.f x)*lap u x+J2 g (u.f x)*grad2 u x:=by
  unfold lap grad2
  simp only [mobJet,Fin.sum_univ_four]
  ring
theorem true_mob_grad2(g:GroupElt)(u:TauJet)(x:X):
    grad2 (mobJet g u) x=(J1 g (u.f x))^2*grad2 u x:=by
  unfold grad2
  simp only [mobJet,Fin.sum_univ_four]
  ring
theorem true_mob_tension(g:GroupElt)(u:TauJet)(x:X):
    tension (mobJet g u) x=J1 g (u.f x)*tension u x:=by
  unfold tension
  rw [true_mob_lap,true_mob_grad2]
  exact actual_tension_covariance g (u.pos x) (lap u x) (grad2 u x)
def pRe(u:TauJet)(x:X)(i:I):ℝ:=(u.df x i).re
def pIm(u:TauJet)(x:X)(i:I):ℝ:=(u.df x i).im
def aStress(u:TauJet)(x:X):M:=sourceStress (u.f x).im (pRe u x) (pIm u x)
theorem stress_hermitian(u:TauJet)(x:X)(i j:I):
    aStress u x i j=(conj (u.df x i)*u.df x j).re/(u.f x).im^2:=by
  simp [aStress,sourceStress,pRe,pIm,Complex.mul_re,Complex.conj_re,Complex.conj_im]
theorem true_stress_covariance(g:GroupElt)(u:TauJet)(x:X):aStress (mobJet g u) x=aStress u x:=by
  ext i j
  rw [stress_hermitian,stress_hermitian]
  exact actual_target_metric_isometry g (u.pos x) (u.df x i) (u.df x j)
theorem actual_tension_re(u:TauJet)(x:X):
    (tension u x).re=tensionA (u.f x).im (lap u x).re (pRe u x) (pIm u x):=by
  unfold tension tensionA grad2 dot pRe pIm
  simp [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
    Complex.normSq_ofReal,pow_two,Fin.sum_univ_four]
  field_simp [(u.pos x).ne'];ring
theorem actual_tension_im(u:TauJet)(x:X):
    (tension u x).im=tensionB (u.f x).im (lap u x).im (pRe u x) (pIm u x):=by
  unfold tension tensionB grad2 dot pRe pIm
  simp [Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
    Complex.normSq_ofReal,pow_two,Fin.sum_univ_four]
  field_simp [(u.pos x).ne'];ring
theorem tension_norm_measured(u:TauJet)(x:X):
    tensionNorm (u.f x).im (lap u x).re (lap u x).im (pRe u x) (pIm u x)=
      normSq (tension u x)/(u.f x).im^2:=by
  unfold tensionNorm
  rw [←actual_tension_re,←actual_tension_im]
  rw [Complex.normSq_apply];ring
def physicalLog(u:TauJet)(x:X)(Ric:M):ℝ:=
    logEnergy Ric (u.f x).im (lap u x).re (lap u x).im (pRe u x) (pIm u x)
theorem actual_classical_anomaly_invariant(g:GroupElt)(u:TauJet)(x:X)(Ric:M):
    physicalLog (mobJet g u) x Ric=physicalLog u x Ric:=by
  unfold physicalLog logEnergy effectiveRic
  rw [tension_norm_measured,tension_norm_measured]
  change curvatureSq (Ric-(1/2:ℝ)•aStress (mobJet g u) x)+normSq (tension (mobJet g u) x)/((mobJet g u).f x).im^2/2=
    curvatureSq (Ric-(1/2:ℝ)•aStress u x)+normSq (tension u x)/(u.f x).im^2/2
  rw [true_stress_covariance,true_mob_tension]
  exact congrArg (fun r=>curvatureSq (Ric-(1/2:ℝ)•aStress u x)+r/2)
    (actual_tension_norm g (u.pos x) (tension u x))
#print axioms true_mob_tension
#print axioms true_stress_covariance
#print axioms actual_classical_anomaly_invariant
end AdS5CFT4.Gauge.NonlinearFG.SL2
