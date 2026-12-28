import AdS5CFT4.Gauge.ShearComplexUVSource
import AdS5CFT4.Gauge.ShearRealUVData
/-! Polynomial complex-frequency dependence: isolate the actual real
radial coefficient functions so their continuity is proved over the
same real band, without a large mixed real/complex coercion closure.
This also exposes the exact q²,q⁴,q⁶ structure for later local
holomorphic parameter estimates. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Set Complex RealFrequency
open AdS5CFT4.Gauge.ShearVolterra (Seg)
def C0 (B:Band) (t:Seg):ℝ:=16*B.a^2*(uvR B t)^2/uvF B t
def C2 (B:Band) (t:Seg):ℝ:=B.a^2/(uvF B t)^2
def H2 (B:Band) (t:Seg):ℝ:=2*(t:ℝ)/uvF B t-(t:ℝ)*(2-(uvR B t)^4)/(uvF B t)^2
def H4 (B:Band) (t:Seg):ℝ:=(t:ℝ)/(4*uvF B t)*uvR B t*(4*rlog (uvR B t)+uvR B t)+
  (t:ℝ)*(2-(uvR B t)^4)/(uvF B t)^2*(uvR B t)^2/4
def H6 (B:Band) (t:Seg):ℝ:=rlog (uvR B t)/(16*B.a)+(t:ℝ)*(2-(uvR B t)^4)/(uvF B t)^2*(uvR B t)^3*rlog (uvR B t)/16
theorem C0_cont (B:Band):Continuous (C0 B):=
  (continuous_const.mul ((uvR_cont B).pow 2)).div (uvF_cont B) (fun t=>(uvF_pos B t).ne')
theorem C2_cont (B:Band):Continuous (C2 B):=
  continuous_const.div ((uvF_cont B).pow 2) (fun t=>pow_ne_zero 2 (uvF_pos B t).ne')
theorem H2_cont (B:Band):Continuous (H2 B):=by
  have X:Continuous (fun t:Seg=>(t:ℝ)):=continuous_subtypeVal
  have F:=uvF_cont B;have R:=uvR_cont B
  have A:Continuous (fun t:Seg=>2*(t:ℝ)/uvF B t):=(continuous_const.mul X).div F (fun t=>(uvF_pos B t).ne')
  have K:Continuous (fun t:Seg=>(t:ℝ)*(2-(uvR B t)^4)/(uvF B t)^2):=
    (X.mul (continuous_const.sub (R.pow 4))).div (F.pow 2) (fun t=>pow_ne_zero _ (uvF_pos B t).ne')
  exact A.sub K
theorem H4_cont (B:Band):Continuous (H4 B):=by
  have X:Continuous (fun t:Seg=>(t:ℝ)):=continuous_subtypeVal
  have F:=uvF_cont B;have R:=uvR_cont B;have L:=rlog_cont.comp R
  have A:Continuous (fun t:Seg=>(t:ℝ)/(4*uvF B t)*uvR B t*(4*rlog (uvR B t)+uvR B t)):=
    ((X.div (continuous_const.mul F) (fun t=>mul_ne_zero (by norm_num) (uvF_pos B t).ne')).mul R).mul ((continuous_const.mul L).add R)
  have K:Continuous (fun t:Seg=>(t:ℝ)*(2-(uvR B t)^4)/(uvF B t)^2):=
    (X.mul (continuous_const.sub (R.pow 4))).div (F.pow 2) (fun t=>pow_ne_zero _ (uvF_pos B t).ne')
  exact A.add ((K.mul (R.pow 2)).div_const 4)
theorem H6_cont (B:Band):Continuous (H6 B):=by
  have X:Continuous (fun t:Seg=>(t:ℝ)):=continuous_subtypeVal
  have F:=uvF_cont B;have R:=uvR_cont B;have L:=rlog_cont.comp R
  have K:Continuous (fun t:Seg=>(t:ℝ)*(2-(uvR B t)^4)/(uvF B t)^2):=
    (X.mul (continuous_const.sub (R.pow 4))).div (F.pow 2) (fun t=>pow_ne_zero _ (uvF_pos B t).ne')
  exact (L.div_const (16*B.a)).add (((K.mul (R.pow 3)).mul L).div_const 16)
#print axioms H4_cont
#print axioms H6_cont
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

