import AdS5CFT4.Gauge.RNScalarHardy
/-! Rigorous high-temperature side of the same static 20′
quadratic form. On x=H/r∈(0,1), the neutral BF-saturated scalar
has weighted form p=x(1−x⁴), V=4x³. A genuine square completion
with b=x/2 and integration-by-parts boundary flux gives the
strict weighted L² bound ∫x Y². In weak RN charge e≤1/8, the
actual derivative and potential coefficients dominate a positive
multiple of this neutral form; the electric term is controlled.
Only real C¹ Dirichlet compact-support tests are claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real Set MeasureTheory Filter
open scoped Interval Topology
def neutralP (x:ℝ):ℝ:=x*(1-x^4)
def squareB (x:ℝ):ℝ:=x/2
def fluxB (x:ℝ):ℝ:=neutralP x*squareB x
def fluxBD (x:ℝ):ℝ:=x-3*x^5
theorem fluxB_jet(x:ℝ):HasDerivAt fluxB (fluxBD x) x:=by
  unfold fluxB neutralP squareB fluxBD
  have P:=((hasDerivAt_id' x).fun_mul ((hasDerivAt_pow 4 x).const_sub 1))
  apply (P.fun_mul ((hasDerivAt_id' x).div_const 2)).congr_deriv
  ring
def neutralDensity(x y dy:ℝ):ℝ:=neutralP x*dy^2+4*x^3*y^2
def remainder(x:ℝ):ℝ:=4*x^3+fluxBD x-neutralP x*(squareB x)^2
def squareDensity(x y dy:ℝ):ℝ:=neutralP x*(dy+squareB x*y)^2
theorem square_identity(x y dy:ℝ):
    neutralDensity x y dy=squareDensity x y dy+remainder x*y^2-
      (fluxBD x*y^2+fluxB x*(2*y*dy)):=by
  unfold neutralDensity squareDensity remainder fluxB
  ring
theorem neutralP_nonneg {x:ℝ} (h:x∈Icc (0:ℝ) 1):0≤neutralP x:=by
  unfold neutralP
  exact mul_nonneg h.1 (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ h.1 h.2 4))
theorem remainder_bound {x:ℝ} (h:x∈Icc (0:ℝ) 1):x≤remainder x:=by
  have x2:x^2≤1:=by simpa using pow_le_pow_left₀ h.1 h.2 2
  unfold remainder fluxBD neutralP squareB
  have A:0≤x^3*(1-x^2):=mul_nonneg (pow_nonneg h.1 _) (sub_nonneg.mpr x2)
  nlinarith [A,pow_nonneg h.1 3,pow_nonneg h.1 7]
theorem boundaryWork_jet {Y:ℝ→ℝ} {x dy:ℝ} (D:HasDerivAt Y dy x):
    HasDerivAt (fun t=>fluxB t*(Y t)^2) (fluxBD x*(Y x)^2+fluxB x*(2*Y x*dy)) x:=by
  apply ((fluxB_jet x).fun_mul (D.pow 2)).congr_deriv
  simp only [Pi.pow_apply]
  ring
theorem neutral_coercive {l r:ℝ} (h0:0≤l) (hl:l≤r) (h1:r≤1)
    {Y DY:ℝ→ℝ} (yl:Y l=0) (yr:Y r=0) (C:ContinuousOn Y (Icc l r))
    (CD:ContinuousOn DY (Icc l r)) (D:∀x∈Ioo l r,HasDerivAt Y (DY x) x):
    (∫x in l..r,x*(Y x)^2)≤∫x in l..r,neutralDensity x (Y x) (DY x):=by
  let S:=fun x=>squareDensity x (Y x) (DY x)
  let R:=fun x=>remainder x*(Y x)^2
  let F:=fun x=>fluxBD x*(Y x)^2+fluxB x*(2*Y x*DY x)
  have PC:ContinuousOn neutralP (Icc l r):=by unfold neutralP;fun_prop
  have BC:ContinuousOn squareB (Icc l r):=by unfold squareB;fun_prop
  have FC:ContinuousOn fluxB (Icc l r):=PC.mul BC
  have FD:ContinuousOn fluxBD (Icc l r):=by unfold fluxBD;fun_prop
  have RC:ContinuousOn remainder (Icc l r):=by unfold remainder fluxBD neutralP squareB;fun_prop
  have Scont:ContinuousOn S (Icc l r):=PC.mul ((CD.add (BC.mul C)).pow 2)
  have Rcont:ContinuousOn R (Icc l r):=RC.mul (C.pow 2)
  have Fcont:ContinuousOn F (Icc l r):=(FD.mul (C.pow 2)).add (FC.mul ((C.const_mul 2).mul CD))
  have Xcont:ContinuousOn (fun x=>x*(Y x)^2) (Icc l r):=continuous_id.continuousOn.mul (C.pow 2)
  have H:ContinuousOn (fun x=>fluxB x*(Y x)^2) (Icc l r):=by
    unfold fluxB neutralP squareB
    exact (show ContinuousOn (fun x:ℝ=>x*(1-x^4)*(x/2)) (Icc l r) by fun_prop).mul (C.pow 2)
  have I(c:ℝ→ℝ)(hc:ContinuousOn c (Icc l r)):IntervalIntegrable c volume l r:=by
    rw [←uIcc_of_le hl] at hc;exact hc.intervalIntegrable
  have F0:(∫x in l..r,F x)=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl H
      (fun x hx=>boundaryWork_jet (D x hx)) (I F Fcont),yl,yr]
    ring
  have E:(∫x in l..r,neutralDensity x (Y x) (DY x))=(∫x in l..r,S x)+(∫x in l..r,R x):=by
    calc _=∫x in l..r,S x+R x-F x:=intervalIntegral.integral_congr (fun x _=>square_identity x _ _)
         _=_:=by rw [intervalIntegral.integral_sub ((I S Scont).add (I R Rcont)) (I F Fcont),
           intervalIntegral.integral_add (I S Scont) (I R Rcont),F0,sub_zero]
  have S0:0≤∫x in l..r,S x:=by
    apply intervalIntegral.integral_nonneg hl
    intro x hx
    exact mul_nonneg (neutralP_nonneg ⟨h0.trans hx.1,hx.2.trans h1⟩) (sq_nonneg _)
  have G:(∫x in l..r,x*(Y x)^2)≤∫x in l..r,R x:=by
    apply intervalIntegral.integral_mono_on hl (I _ Xcont) (I R Rcont)
    intro x hx
    exact mul_le_mul_of_nonneg_right (remainder_bound ⟨h0.trans hx.1,hx.2.trans h1⟩) (sq_nonneg _)
  rw [E]
  linarith
def blackWeight(e x:ℝ):ℝ:=1-(1+e)*x^4+e*x^6
def chargeDensity(e q x y dy:ℝ):ℝ:=
  x*blackWeight e x*dy^2+
  (4*(1+e)*x^3-8*e*x^5-3*e*q^2*x*(1-x^2)^2/blackWeight e x)*y^2
def lowerCoefficient (e q:ℝ):ℝ:=(1-e)-3*e*q^2/(1-e)
theorem blackWeight_bound {e x:ℝ} (e0:0≤e) (h:x∈Icc (0:ℝ) 1):
    (1-e)*(1-x^4)≤blackWeight e x:=by
  have A:0≤1-x^2:=sub_nonneg.mpr (by simpa using pow_le_pow_left₀ h.1 h.2 2)
  have B:x^4≤1:=by simpa using pow_le_pow_left₀ h.1 h.2 4
  have C:0≤1+x^2-x^4:=by linarith [sq_nonneg x]
  unfold blackWeight
  nlinarith [mul_nonneg e0 (mul_nonneg A C)]
theorem blackWeight_pos {e x:ℝ} (e0:0≤e) (e1:e<1) (h:x∈Ioo (0:ℝ) 1):0<blackWeight e x:=by
  have A:0<1-x^4:=sub_pos.mpr (by simpa using pow_lt_pow_left₀ h.2 h.1.le (by decide:4≠0))
  exact (mul_pos (sub_pos.mpr e1) A).trans_le (blackWeight_bound e0 ⟨h.1.le,h.2.le⟩)
theorem electric_bound {e x:ℝ} (e0:0≤e) (e1:e<1) (h:x∈Ioo (0:ℝ) 1):
    (1-x^2)^2/blackWeight e x≤1/(1-e):=by
  have A:0<blackWeight e x:=blackWeight_pos e0 e1 h
  have B:=blackWeight_bound e0 ⟨h.1.le,h.2.le⟩
  have C:0≤1-x^2:=sub_nonneg.mpr (by simpa using pow_le_pow_left₀ h.1.le h.2.le 2)
  apply (div_le_div_iff₀ A (sub_pos.mpr e1)).mpr
  have D:0≤2*x^2*(1-x^2)*(1-e):=by positivity [C,sub_nonneg.mpr e1.le]
  nlinarith
theorem actual_density_bound {e x:ℝ} (e0:0≤e) (e1:e<1) (h:x∈Ioo (0:ℝ) 1) (q y dy:ℝ):
    (1-e)*neutralDensity x y dy-3*e*q^2/(1-e)*x*y^2≤chargeDensity e q x y dy:=by
  have A:=blackWeight_bound e0 ⟨h.1.le,h.2.le⟩
  have X:0≤1-x^2:=sub_nonneg.mpr (by simpa using pow_le_pow_left₀ h.1.le h.2.le 2)
  have B:0≤8*e*x^3*(1-x^2):=by positivity [h.1]
  have C:0≤3*e*q^2*x*y^2*(1/(1-e)-(1-x^2)^2/blackWeight e x):=
    mul_nonneg (by positivity [h.1]) (sub_nonneg.mpr (electric_bound e0 e1 h))
  have D:0≤(blackWeight e x-(1-e)*(1-x^4))*(x*dy^2):=
    mul_nonneg (sub_nonneg.mpr A) (by positivity [h.1])
  apply sub_nonneg.mp
  have E:chargeDensity e q x y dy-((1-e)*neutralDensity x y dy-3*e*q^2/(1-e)*x*y^2)=
      (blackWeight e x-(1-e)*(1-x^4))*(x*dy^2)+8*e*x^3*(1-x^2)*y^2+
      3*e*q^2*x*y^2*(1/(1-e)-(1-x^2)^2/blackWeight e x):=by
    unfold chargeDensity neutralDensity neutralP
    ring
  rw [E]
  exact add_nonneg (add_nonneg D (mul_nonneg B (sq_nonneg y))) C
theorem charged_coercive {e q l r:ℝ} (e0:0≤e) (e1:e<1) (l0:0<l) (hl:l≤r) (r1:r<1)
    {Y DY:ℝ→ℝ} (yl:Y l=0) (yr:Y r=0) (C:ContinuousOn Y (Icc l r))
    (CD:ContinuousOn DY (Icc l r)) (D:∀x∈Ioo l r,HasDerivAt Y (DY x) x):
    lowerCoefficient e q*(∫x in l..r,x*(Y x)^2)≤∫x in l..r,chargeDensity e q x (Y x) (DY x):=by
  let N:=fun x=>neutralDensity x (Y x) (DY x)
  let M:=fun x=>x*(Y x)^2
  let Q:=fun x=>chargeDensity e q x (Y x) (DY x)
  have NC:ContinuousOn N (Icc l r):=by unfold N neutralDensity neutralP;fun_prop
  have MC:ContinuousOn M (Icc l r):=continuous_id.continuousOn.mul (C.pow 2)
  have QC:ContinuousOn Q (Icc l r):=by
    have P:ContinuousOn (blackWeight e) (Icc l r):=by unfold blackWeight;fun_prop
    have X:ContinuousOn (fun x:ℝ=>x) (Icc l r):=continuous_id.continuousOn
    have V:ContinuousOn (fun x:ℝ=>(1-x^2)^2) (Icc l r):=(continuousOn_const.sub (X.pow 2)).pow 2
    have Z:ContinuousOn (fun x:ℝ=>3*e*q^2*x*(1-x^2)^2/blackWeight e x) (Icc l r):=
      ((X.const_mul (3*e*q^2)).mul V).div P (fun x hx=>(blackWeight_pos e0 e1 ⟨l0.trans_le hx.1,hx.2.trans_lt r1⟩).ne')
    unfold Q chargeDensity
    exact ((X.mul P).mul (CD.pow 2)).add ((((X.pow 3).const_mul (4*(1+e))).sub ((X.pow 5).const_mul (8*e))).sub Z |>.mul (C.pow 2))
  have I(c:ℝ→ℝ)(hc:ContinuousOn c (Icc l r)):IntervalIntegrable c volume l r:=by
    rw [←uIcc_of_le hl] at hc;exact hc.intervalIntegrable
  have A:(∫x in l..r,(1-e)*N x-(3*e*q^2/(1-e))*M x)≤∫x in l..r,Q x:=by
    apply intervalIntegral.integral_mono_on hl (((I N NC).const_mul (1-e)).sub ((I M MC).const_mul (3*e*q^2/(1-e)))) (I Q QC)
    intro x hx
    have C:=actual_density_bound e0 e1 ⟨l0.trans_le hx.1,hx.2.trans_lt r1⟩ q (Y x) (DY x)
    convert C using 1 <;>ring
  rw [intervalIntegral.integral_sub ((I N NC).const_mul (1-e)) ((I M MC).const_mul (3*e*q^2/(1-e))),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at A
  have B:=mul_le_mul_of_nonneg_left (neutral_coercive l0.le hl r1.le yl yr C CD D) (sub_nonneg.mpr e1.le)
  calc lowerCoefficient e q*(∫x in l..r,x*(Y x)^2)=
      (1-e)*(∫x in l..r,M x)-(3*e*q^2/(1-e))*(∫x in l..r,M x):=by unfold lowerCoefficient M;ring
    _≤(1-e)*(∫x in l..r,N x)-(3*e*q^2/(1-e))*(∫x in l..r,M x):=sub_le_sub_right B _
    _≤_:=A
theorem highT_lower_positive {e q:ℝ} (e0:0≤e) (e8:e≤1/8) (q2:q^2=4/3):0<lowerCoefficient e q:=by
  have A:0<1-e:=by linarith
  unfold lowerCoefficient
  rw [q2,show 3*e*(4/3)=4*e by ring,sub_pos]
  apply (div_lt_iff₀ A).mpr
  nlinarith [sq_nonneg e]
theorem positive_mass_norm {l r:ℝ} (l0:0<l) (hl:l≤r) {Y:ℝ→ℝ} (C:ContinuousOn Y (Icc l r))
    (nonzero:∃s∈Ioo l r,Y s≠0):
    0<∫x in l..r,x*(Y x)^2:=by
  let f:=fun x:ℝ=>x*(Y x)^2
  have FC:ContinuousOn f (Icc l r):=continuous_id.continuousOn.mul (C.pow 2)
  have I:IntegrableOn f (Ioo l r):=(FC.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have NN:0≤ᵐ[volume.restrict (Ioo l r)] f:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    exact mul_nonneg (l0.trans hx.1).le (sq_nonneg _)
  obtain ⟨s,hs,N⟩:=nonzero
  have G:0<f s:=mul_pos (l0.trans hs.1) (sq_pos_of_ne_zero N)
  have FA:ContinuousAt f s:=FC.continuousAt (Icc_mem_nhds hs.1 hs.2)
  have O:{x:ℝ|0<f x}∩Ioo l r∈𝓝 s:=inter_mem (FA.tendsto.eventually (Ioi_mem_nhds G)) (Ioo_mem_nhds hs.1 hs.2)
  have V:0<volume (Function.support f∩Ioo l r):=by
    apply (Measure.measure_pos_of_mem_nhds volume O).trans_le
    apply measure_mono
    intro x hx
    exact ⟨ne_of_gt hx.1,hx.2⟩
  rw [intervalIntegral.integral_of_le hl,integral_Ioc_eq_integral_Ioo]
  exact (setIntegral_pos_iff_support_of_nonneg_ae NN I).mpr V
theorem strict_highT_coercive {e q l r:ℝ} (e0:0≤e) (e8:e≤1/8) (q2:q^2=4/3)
    (l0:0<l) (hl:l≤r) (r1:r<1) {Y DY:ℝ→ℝ} (yl:Y l=0) (yr:Y r=0)
    (C:ContinuousOn Y (Icc l r)) (CD:ContinuousOn DY (Icc l r)) (D:∀x∈Ioo l r,HasDerivAt Y (DY x) x)
    (nonzero:∃s∈Ioo l r,Y s≠0):
    0<∫x in l..r,chargeDensity e q x (Y x) (DY x):=
  (mul_pos (highT_lower_positive e0 e8 q2) (positive_mass_norm l0 hl C nonzero)).trans_le
    (charged_coercive e0 (by linarith) l0 hl r1 yl yr C CD D)
#print axioms strict_highT_coercive
#print axioms neutral_coercive
#print axioms charged_coercive
#print axioms highT_lower_positive
end AdS5CFT4.Gauge.RNScalar

