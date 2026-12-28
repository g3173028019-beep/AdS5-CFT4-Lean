import AdS5CFT4.Gauge.BulkSoundEFGauge
/-! The exact radial-gauge Lie equations admit actual quadratures
on every positive regular EF chart, including a horizon point if
the original perturbation is continuous there. Auxiliary clamping
below the selected chart serves only to use whole-real primitives;
it changes no physical point. No assertion that a singular input
at the horizon already has a convergent gauge transformation. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Complex MeasureTheory Filter Set
open scoped Topology

def safeR(a t:ℝ):ℝ:=max t (a/2)
theorem safeR_pos {a:ℝ}(ap:0<a)(t:ℝ):0<safeR a t:=
  (show 0<a/2 by positivity).trans_le (le_max_right t (a/2))
theorem safeR_eq {a t:ℝ}(ap:0<a)(ht:a≤t):safeR a t=t:=
  max_eq_left (by linarith)

def gaugeV(a:ℝ)(rr:ℝ→ℂ)(ξ:Xi)(t:ℝ):ℂ:=
  ξ.v+∫r in a..t,-rr r/2

theorem gaugeV_jet {rr:ℝ→ℂ}(C:Continuous rr)(a:ℝ)(ξ:Xi)(t:ℝ):
    HasDerivAt (gaugeV a rr ξ) (-rr t/2) t:=by
  have Q:Continuous (fun r=>-rr r/2):=C.neg.div_const 2
  exact (intervalIntegral.integral_hasDerivAt_right (Q.intervalIntegrable a t)
    (Q.stronglyMeasurableAtFilter ..) Q.continuousAt).const_add ξ.v

def gaugeR(a:ℝ)(s:ℂ)(rr vr:ℝ→ℂ)(ξ:Xi)(t:ℝ):ℂ:=
  ξ.r+∫r in a..t,-vr r+F (safeR a r)*(-rr r/2)-s*gaugeV a rr ξ r

def gaugeZ(a:ℝ)(p:ℂ)(rr rz:ℝ→ℂ)(ξ:Xi)(t:ℝ):ℂ:=
  ξ.z+∫r in a..t,(-rz r-p*gaugeV a rr ξ r)/(safeR a r:ℂ)^2

theorem actual_gaugeR_jet {a:ℝ}(ap:0<a){rr vr:ℝ→ℂ}(C:Continuous rr)(D:Continuous vr)
    (s:ℂ)(ξ:Xi){t:ℝ}(ht:a≤t):
    HasDerivAt (gaugeR a s rr vr ξ) (-vr t+F t*(-rr t/2)-s*gaugeV a rr ξ t) t:=by
  have Q:Continuous (gaugeV a rr ξ):=continuous_iff_continuousAt.mpr
    (fun t=>(gaugeV_jet C a ξ t).continuousAt)
  have SR:Continuous (fun r:ℝ=>(safeR a r:ℂ)):=continuous_ofReal.comp (continuous_id.max continuous_const)
  have Fcont:Continuous (fun r:ℝ=>F (safeR a r)):=by
    unfold F
    exact (SR.pow 2).sub (continuous_const.div (SR.pow 2)
      (fun r=>pow_ne_zero _ (ofReal_ne_zero.mpr (safeR_pos ap r).ne')))
  have H:Continuous (fun r=>-vr r+F (safeR a r)*(-rr r/2)-s*gaugeV a rr ξ r):=
    (D.neg.add (Fcont.mul (C.neg.div_const 2))).sub (Q.const_mul s)
  have G:HasDerivAt (gaugeR a s rr vr ξ) (-vr t+F (safeR a t)*(-rr t/2)-s*gaugeV a rr ξ t) t:=
    (intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable a t)
      (H.stronglyMeasurableAtFilter ..) H.continuousAt).const_add ξ.r
  simpa [safeR_eq ap ht] using G

theorem actual_gaugeZ_jet {a:ℝ}(ap:0<a){rr rz:ℝ→ℂ}(C:Continuous rr)(D:Continuous rz)
    (p:ℂ)(ξ:Xi){t:ℝ}(ht:a≤t):
    HasDerivAt (gaugeZ a p rr rz ξ) ((-rz t-p*gaugeV a rr ξ t)/(t:ℂ)^2) t:=by
  have Q:Continuous (gaugeV a rr ξ):=continuous_iff_continuousAt.mpr
    (fun t=>(gaugeV_jet C a ξ t).continuousAt)
  have SR:Continuous (fun r:ℝ=>(safeR a r:ℂ)):=continuous_ofReal.comp (continuous_id.max continuous_const)
  have H:Continuous (fun r=>(-rz r-p*gaugeV a rr ξ r)/(safeR a r:ℂ)^2):=
    (D.neg.sub (Q.const_mul p)).div (SR.pow 2) (fun r=>pow_ne_zero _ (ofReal_ne_zero.mpr (safeR_pos ap r).ne'))
  have G:HasDerivAt (gaugeZ a p rr rz ξ) ((-rz t-p*gaugeV a rr ξ t)/(safeR a t:ℂ)^2) t:=
    (intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable a t)
      (H.stronglyMeasurableAtFilter ..) H.continuousAt).const_add ξ.z
  simpa [safeR_eq ap ht] using G

def gaugeField(a:ℝ)(s p:ℂ)(rr vr rz:ℝ→ℂ)(ξ:Xi)(t:ℝ):Xi:=
  ⟨gaugeV a rr ξ t,gaugeR a s rr vr ξ t,gaugeZ a p rr rz ξ t⟩

theorem actual_gauge_quadratures {a:ℝ}(ap:0<a){rr vr rz:ℝ→ℂ}
    (C:Continuous rr)(D:Continuous vr)(E:Continuous rz)
    (s p:ℂ)(ξ:Xi){t:ℝ}(ht:a≤t):
    let g:=gaugeField a s p rr vr rz ξ
    let d:=radialGaugeSlope t s p (rr t) (vr t) (rz t) (g t)
    HasDerivAt (fun r=>(g r).v) d.v t∧
    HasDerivAt (fun r=>(g r).r) d.r t∧
    HasDerivAt (fun r=>(g r).z) d.z t∧
    rr t+lie t s p (g t) d 1 1=0∧
    vr t+lie t s p (g t) d 1 0=0∧
    rz t+lie t s p (g t) d 1 2=0:=by
  dsimp only
  exact ⟨gaugeV_jet C a ξ t,actual_gaugeR_jet ap C D s ξ ht,actual_gaugeZ_jet ap C E p ξ ht,
    actual_gauge_cancels_radial (ofReal_ne_zero.mpr (ap.trans_le ht).ne') _ _ _ _ _ _⟩

#print axioms actual_gauge_quadratures
end AdS5CFT4.Gauge.BulkSound.EF
