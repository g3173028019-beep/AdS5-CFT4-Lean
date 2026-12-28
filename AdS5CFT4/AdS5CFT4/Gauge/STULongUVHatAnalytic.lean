import AdS5CFT4.Gauge.STULongUVHatBackground
import AdS5CFT4.Gauge.STULongFuchsAnalyticBG
/-! Genuine analytic weighted UV operator at t=0 for the
physical unequal-charge finite-frequency system. Both scalar
BF pairs and the breathing mode use the true t² rescaling;
the denominator remains nonzero on the complex right half-plane. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
theorem physical_uv_zero(Q:Charge)(M:ℝ):
    physicalUV Q M 0=
      {A:=1,C:=1,D:=1,α:=6,γ:=6,Bp:=1,xp:=fun _=>0,q:=fun i=> -2*(sqrt (M*Q i):ℝ),
        Y0:=fun _=>1,U0:=fun _=>4,ell:=5,ellq:=fun _=>1}:=by
  norm_num [physicalUV,αUV,γUV,aUV,pUV,bUV,pairUV,cUV]
theorem uv_zero_nonzero(Q:Charge)(M:ℝ){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0):
    horDet (physicalUV Q M 0) s (Complex.I*(k:ℂ))≠0:=by
  rw [physical_uv_zero]
  unfold horDet
  norm_num
  have H:=complex_quadratic_nozero (x:=6*k^2) (y:=6) (by positivity [sq_pos_of_ne_zero hk]) (by norm_num) hs
  convert H using 1
  push_cast
  rw [mul_pow,Complex.I_sq]
  ring
theorem physical_uv_analytic(Q:Charge)(M:ℝ):HorAnalytic (physicalUV Q M) 0:=by
  have B(i:N):AnalyticAt ℝ (fun t=>bUV Q t i) 0:=by unfold bUV;fun_prop
  have BP(i:N):bUV Q 0 i≠0:=by norm_num [bUV]
  have P:AnalyticAt ℝ (pUV Q) 0:=((B 0).mul (B 1)).mul (B 2)
  have C:AnalyticAt ℝ (pairUV Q) 0:=(((B 0).mul (B 1)).add ((B 0).mul (B 2))).add ((B 1).mul (B 2))
  have T:AnalyticAt ℝ (fun t:ℝ=>M*t^4) 0:=by fun_prop
  have A:AnalyticAt ℝ (aUV Q M) 0:=P.sub T
  have AP:aUV Q M 0≠0:=by norm_num [aUV,pUV,bUV]
  have CP:pUV Q 0≠0:=by norm_num [pUV,bUV]
  have W(i:N):AnalyticAt ℝ (fun t=>1/bUV Q t i) 0:=analyticAt_const.div (B i) (BP i)
  have V:AnalyticAt ℝ (cUV Q) 0:=((W 0).add (W 1)).add (W 2)
  have R:AnalyticAt ℝ (αUV Q M) 0:=(analyticAt_const.mul (C.sub T)).div A AP
  have G:AnalyticAt ℝ (γUV Q) 0:=(analyticAt_const.mul C).div P CP
  have E:RCLike.ofReal (K:=ℂ) (aUV Q M 0)≠0:=ofReal_ne_zero.mpr AP
  refine ⟨real_analytic_complex A,real_analytic_complex P,real_analytic_complex (P.div A AP),
    real_analytic_complex R,real_analytic_complex G,real_analytic_complex (V.div analyticAt_const (by norm_num: (3:ℝ)≠0)),
    fun i=>real_analytic_complex ?_,fun _=>analyticAt_const,fun i=>real_analytic_complex ?_,
    fun i=>real_analytic_complex ?_,real_analytic_complex (R.sub analyticAt_const),fun i=>real_analytic_complex ?_⟩
  · exact analyticAt_const.mul ((V.div analyticAt_const (by norm_num: (3:ℝ)≠0)).sub (W i))
  · have J:AnalyticAt ℝ (fun t=>1/(bUV Q t i)^2) 0:=analyticAt_const.div ((B i).pow 2) (by change bUV Q 0 i ^ 2≠0; exact pow_ne_zero 2 (BP i))
    exact J
  · exact (analyticAt_const.mul (B i)).div P CP
  · exact (R.sub analyticAt_const).sub (analyticAt_const.div (B i) (BP i))
theorem uv_hats_analytic(Q:Charge)(M:ℝ):
    AnalyticAt ℝ (fun t=>(aHatUV Q M t:ℂ)) 0∧AnalyticAt ℝ (fun t=>(gHatUV Q t:ℂ)) 0:=by
  have P:AnalyticAt ℝ (pUV Q) 0:=by unfold pUV bUV;fun_prop
  have A:AnalyticAt ℝ (aUV Q M) 0:=by unfold aUV;fun_prop
  refine ⟨real_analytic_complex ?_,real_analytic_complex ?_⟩
  · unfold aHatUV
    apply AnalyticAt.div _ A (by norm_num [aUV,pUV,bUV])
    fun_prop
  · unfold gHatUV
    apply AnalyticAt.div _ P (by norm_num [pUV,bUV])
    fun_prop
#print axioms physical_uv_zero
#print axioms physical_uv_analytic
#print axioms uv_hats_analytic
end AdS5CFT4.Gauge.STULongDual
