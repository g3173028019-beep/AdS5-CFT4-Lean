import AdS5CFT4.Gauge.STUTensorMode
import AdS5CFT4.Gauge.STUTensorNormalization
/-! Genuine real mode on the original time/radial Einstein equation,
rather than merely the compact complex auxiliary ODE. The actual
coordinate divergence is zero by independently verified EF momentum
and its ordinary radial derivative. The selected original Ricci row
then vanishes whenever its ordinary second connection jets are used. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUTensor
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.MagneticShear.Compact
open scoped Topology

def fourier(C:MagneticShear.Compact.Coeff)(s:ℂ)(h t r:ℝ):ℝ:=(Complex.exp (s*(t:ℂ))*radialField C s h r).re

theorem actual_fourier_time(C:MagneticShear.Compact.Coeff)(s:ℂ)(h t r:ℝ):
    HasDerivAt (fun v=>fourier C s h v r)
      (Complex.exp (s*(t:ℂ))*s*radialField C s h r).re t:=by
  have T:=(((hasDerivAt_id' t).ofReal_comp).const_mul s).cexp
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (T.mul_const (radialField C s h r))).congr_deriv
  simp <;>ring

theorem actual_fourier_radial(C:MagneticShear.Compact.Coeff)(s:ℂ)(h t:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (fourier C s h t)
      (Complex.exp (s*(t:ℂ))*deriv (radialField C s h) r).re r:=by
  have R:HasDerivAt (radialField C s h) (deriv (radialField C s h) r) r:=
    ((actual_radial_mode_jet C s h rp).differentiableAt).hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (R.const_mul _)

theorem actual_real_wave_divergence {Q:Charge}{L h r:ℝ}(lp:0<L)(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h){s:ℂ}(small:Near (coeff Q L h lp hp qp th) s)(t:ℝ):
    let C:=coeff Q L h lp hp qp th
    deriv (fun v=>area Q L r*deriv (fourier C s h v) r) t+
      deriv (fun y=>area Q L y*(deriv (fun v=>fourier C s h v y) t+
        fEF Q (horizonM Q h) L y/cEF Q y*deriv (fourier C s h t) y)) r=0:=by
  intro C
  have rp:=hp.trans hr
  have T:(fun v=>area Q L r*deriv (fourier C s h v) r)=
      (fun v:ℝ=>(Complex.exp (s*(v:ℂ))*(area Q L r:ℂ)*deriv (radialField C s h) r).re):=by
    funext v;rw [(actual_fourier_radial C s h v rp).deriv]
    simp [mul_re];ring
  have R:(fun y=>area Q L y*(deriv (fun v=>fourier C s h v y) t+
        fEF Q (horizonM Q h) L y/cEF Q y*deriv (fourier C s h t) y))=ᶠ[𝓝 r]
    (fun y=>(Complex.exp (s*(t:ℂ))*radialMom C s h y).re):=by
    filter_upwards [eventually_gt_nhds hr] with y hy
    rw [(actual_fourier_time C s h t y).deriv,(actual_fourier_radial C s h t (hp.trans hy)).deriv]
    rw [←actual_EF_momentum lp hp hy qp th small]
    unfold Pflux
    push_cast
    simp [mul_re,mul_im];ring
  rw [T,R.deriv_eq]
  have TD:=((((hasDerivAt_id' t).ofReal_comp).const_mul s).cexp.const_mul
    ((area Q L r:ℂ)*deriv (radialField C s h) r))
  have RD:=(actual_radial_momentum_jet lp hp hr qp th s).const_mul (Complex.exp (s*(t:ℂ)))
  have T2:HasDerivAt (fun v:ℝ=>(Complex.exp (s*(v:ℂ))*(area Q L r:ℂ)*deriv (radialField C s h) r).re)
      (Complex.exp (s*(t:ℂ))*s*(area Q L r:ℂ)*deriv (radialField C s h) r).re t:=by
    convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt t TD using 1
    · funext v;change _ = ((area Q L r:ℂ)*deriv (radialField C s h) r*Complex.exp (s*(v:ℂ))).re
      congr 1;ring
    · simp [mul_re,mul_im];ring
  have R2:HasDerivAt (fun y=>(Complex.exp (s*(t:ℂ))*radialMom C s h y).re)
      (Complex.exp (s*(t:ℂ))*(-s*(area Q L r:ℂ)*deriv (radialField C s h) r)).re r:=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r RD
  rw [T2.deriv,R2.deriv]
  simp [mul_re,mul_im];ring

#print axioms actual_fourier_time
#print axioms actual_fourier_radial
#print axioms actual_real_wave_divergence
end AdS5CFT4.Gauge.STUTensor
