import AdS5CFT4.Gauge.KIScalarPotential
/-! Source map of the actual d=5 scalar master, from the
original RWZ–KS relation (Morgan et al., arXiv:0907.5011v2,
eqs. 4.7–4.9 and 4.11). Independently specialize the
polynomial coefficients and show that the leading *metric*
source is minus twice the logarithmic coefficient of
Φ=√u R, not the ordinary value of Φ.
Controlled first derivative of the log expansion is explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIScalar
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral (black bpos)
open AdS5CFT4.Gauge.TensorMomentum (df)
open scoped Topology
def hUV(w:ℂ)(u:ℝ):ℂ:=2+12*(u:ℂ)^4+2*(u:ℂ)^8-2*(u:ℂ)^2*w^2
def gUV(w:ℂ)(u:ℝ):ℂ:=128*(u:ℂ)^4-16*(u:ℂ)^8-8*(6+4*(u:ℂ)^2*w^2)
def coeffP(m:ℝ)(w:ℂ)(u:ℝ):ℂ:=
  -54*(df u:ℂ)^2*w^2+(9*gUV w u*(u:ℂ)^2+12*hUV w u*m)*m+
    4*(6-2*(u:ℂ)^4)*(u:ℂ)^2*(m:ℂ)^3
def coeffQ(u:ℝ):ℝ:=4*(1-black u)-24*black u^2
def AUV(m:ℝ)(w:ℂ)(u:ℝ):ℂ:=
  -8*(m:ℂ)^3*(u:ℂ)^4+24*(m:ℂ)^3+196*(m:ℂ)^2*(u:ℂ)^2-24*(m:ℂ)^2*w^2-
    288*(m:ℂ)*(u:ℂ)^8+1464*(m:ℂ)*(u:ℂ)^4-288*(m:ℂ)*(u:ℂ)^2*w^2-
    576*(m:ℂ)-864*(u:ℂ)^4*w^2
theorem actual_cancel_source(m:ℝ)(w:ℂ)(u:ℝ):
    coeffP m w u+(H m u:ℂ)*(m:ℂ)*(coeffQ u:ℂ)=(u:ℂ)^2*AUV m w u:=by
  unfold coeffP coeffQ hUV gUV AUV H black df
  push_cast;ring
def sourceOriginal(m:ℝ)(w:ℂ)(u:ℝ)(Phi D:ℂ):ℂ:=
    (coeffP m w u*(u:ℂ)*(Real.sqrt u:ℂ)*Phi+
      (2*(m:ℂ)*(u:ℂ)-3*(df u:ℂ))*(coeffQ u:ℂ)*(m:ℂ)*(u:ℂ)*(Real.sqrt u:ℂ)*D)/
        (6*(2*(m:ℂ)*(u:ℂ)-3*(df u:ℂ))^2)
theorem actual_master_source {m u:ℝ}(hm:0<m)(hu:0<u)(w R DR:ℂ):
    sourceOriginal m w u ((Real.sqrt u:ℂ)*R)
      (R/(2*(Real.sqrt u:ℂ))+(Real.sqrt u:ℂ)*DR)=
    AUV m w u/(24*(H m u:ℂ)^2)*((u:ℂ)^2*R)+
      (m:ℂ)*(coeffQ u:ℂ)/(12*(H m u:ℂ))*((u:ℂ)*DR):=by
  have E:2*(m:ℂ)*(u:ℂ)-3*(df u:ℂ)=2*(u:ℂ)*(H m u:ℂ):=by
    unfold H df;push_cast;ring
  have S:(Real.sqrt u:ℂ)^2=(u:ℂ):=by exact_mod_cast Real.sq_sqrt hu.le
  have nz:(Real.sqrt u:ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne'
  have U:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu.ne'
  have M:(H m u:ℂ)≠0:=ofReal_ne_zero.mpr (H_pos (u:=u) hm).ne'
  have P1: (Real.sqrt u:ℂ)*(R/(2*(Real.sqrt u:ℂ))+(Real.sqrt u:ℂ)*DR)=R/2+(u:ℂ)*DR:=by
    rw [←S]
    field_simp [nz]
  have A1:coeffP m w u*(u:ℂ)*(Real.sqrt u:ℂ)*((Real.sqrt u:ℂ)*R)=
      (u:ℂ)^2*coeffP m w u*R:=by rw [←S];ring
  have B1:(2*(u:ℂ)*(H m u:ℂ))*(coeffQ u:ℂ)*(m:ℂ)*(u:ℂ)*(Real.sqrt u:ℂ)*
      (R/(2*(Real.sqrt u:ℂ))+(Real.sqrt u:ℂ)*DR)=
      (2*(u:ℂ)*(H m u:ℂ))*(coeffQ u:ℂ)*(m:ℂ)*(u:ℂ)*(R/2+(u:ℂ)*DR):=by
    rw [mul_assoc (2*(u:ℂ)*(H m u:ℂ)*(coeffQ u:ℂ)*(m:ℂ)*(u:ℂ)),P1]
  unfold sourceOriginal
  rw [E,A1,B1]
  have C:=actual_cancel_source m w u
  have Z:(u:ℂ)^2*coeffP m w u*R+2*(u:ℂ)*(H m u:ℂ)*(coeffQ u:ℂ)*(m:ℂ)*(u:ℂ)*(R/2+(u:ℂ)*DR)=
      (u:ℂ)^2*((u:ℂ)^2*AUV m w u*R+2*(H m u:ℂ)*(m:ℂ)*(coeffQ u:ℂ)*(u:ℂ)*DR):=by
    linear_combination (u:ℂ)^2*R*C
  rw [Z]
  field_simp [U,M];ring
theorem actual_RS_jet {u:ℝ}(hu:0<u){R:ℝ→ℂ}{D:ℂ}(J:HasDerivAt R D u):
    HasDerivAt (fun t=>(Real.sqrt t:ℂ)*R t) (R u/(2*(Real.sqrt u:ℂ))+(Real.sqrt u:ℂ)*D) u:=by
  apply (((Real.hasDerivAt_sqrt hu.ne').ofReal_comp).fun_mul J).congr_deriv
  push_cast;ring
def sourceReduced(m:ℝ)(w:ℂ)(R DR:ℝ→ℂ)(u:ℝ):ℂ:=
    AUV m w u/(24*(H m u:ℂ)^2)*((u:ℂ)^2*R u)+
      (m:ℂ)*(coeffQ u:ℂ)/(12*(H m u:ℂ))*((u:ℂ)*DR u)
theorem actual_source_limit {m:ℝ}(hm:0<m)(w:ℂ){R DR:ℝ→ℂ}{B:ℂ}
    (A:Tendsto (fun u:ℝ=>(u:ℂ)^2*R u) (𝓝[>] (0:ℝ)) (𝓝 0))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] (0:ℝ)) (𝓝 B)):
    Tendsto (sourceReduced m w R DR) (𝓝[>] (0:ℝ)) (𝓝 (-2*B)):=by
  have N:(H m 0:ℂ)≠0:=ofReal_ne_zero.mpr (H_pos hm).ne'
  have CE:Continuous (fun u:ℝ=>(H m u:ℂ)):=by unfold H;fun_prop
  have CF:Continuous (fun u:ℝ=>(coeffQ u:ℂ)):=by unfold coeffQ black;fun_prop
  have CA:Continuous (AUV m w):=by
    have E: AUV m w=fun u:ℝ=>
        (24*(m:ℂ)^3-24*(m:ℂ)^2*w^2-576*(m:ℂ))+
        (u:ℂ)^2*((196*(m:ℂ)^2-288*(m:ℂ)*w^2)+
        (u:ℂ)^2*((-8*(m:ℂ)^3+1464*(m:ℂ)-864*w^2)+(u:ℂ)^4*(-288*(m:ℂ)))):=by
      funext u
      unfold AUV
      ring
    rw [E]
    let c0:ℂ:=24*(m:ℂ)^3-24*(m:ℂ)^2*w^2-576*(m:ℂ)
    let c1:ℂ:=196*(m:ℂ)^2-288*(m:ℂ)*w^2
    let c2:ℂ:= -8*(m:ℂ)^3+1464*(m:ℂ)-864*w^2
    let c3:ℂ:= -288*(m:ℂ)
    change Continuous (fun u:ℝ=>c0+(u:ℂ)^2*(c1+(u:ℂ)^2*(c2+(u:ℂ)^4*c3)))
    have U:Continuous (fun u:ℝ=>(u:ℂ)):=Complex.continuous_ofReal
    have C2:Continuous (fun u:ℝ=>c2+(u:ℂ)^4*c3):=continuous_const.add ((U.pow 4).mul continuous_const)
    have C1:Continuous (fun u:ℝ=>c1+(u:ℂ)^2*(c2+(u:ℂ)^4*c3)):=continuous_const.add ((U.pow 2).mul C2)
    exact continuous_const.add ((U.pow 2).mul C1)
  have P:ContinuousAt (fun u:ℝ=>AUV m w u/(24*(H m u:ℂ)^2)) 0:=
    CA.continuousAt.div ((CE.pow 2).const_mul 24).continuousAt (mul_ne_zero (by norm_num) (pow_ne_zero _ N))
  have Q:ContinuousAt (fun u:ℝ=>(m:ℂ)*(coeffQ u:ℂ)/(12*(H m u:ℂ))) 0:=
    (CF.const_mul m).continuousAt.div (CE.const_mul 12).continuousAt (mul_ne_zero (by norm_num) N)
  have F: (m:ℂ)*(coeffQ 0:ℂ)/(12*(H m 0:ℂ)) = -2:=by
    unfold coeffQ H black
    simp
    field_simp [ofReal_ne_zero.mpr hm.ne']
    <;>ring
  have B1:=P.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have B2:=Q.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have Z: Tendsto (sourceReduced m w R DR) (𝓝[>] (0:ℝ)) (𝓝 (AUV m w 0/(24*(H m 0:ℂ)^2)*0+
       ((m:ℂ)*(coeffQ 0:ℂ)/(12*(H m 0:ℂ)))*B)):= (B1.mul A).add (B2.mul D)
  simpa only [F,mul_zero,zero_add] using Z
theorem actual_no_log_source {m:ℝ}(hm:0<m)(w:ℂ){R DR:ℝ→ℂ}{B:ℂ}
    (A:Tendsto (fun u:ℝ=>(u:ℂ)^2*R u) (𝓝[>] (0:ℝ)) (𝓝 0))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] (0:ℝ)) (𝓝 B))
    (S:Tendsto (sourceReduced m w R DR) (𝓝[>] (0:ℝ)) (𝓝 0)):B=0:=by
  have E:=tendsto_nhds_unique (actual_source_limit hm w A D) S
  exact (mul_eq_zero.mp E).resolve_left (by norm_num)
#print axioms actual_master_source
#print axioms actual_RS_jet
#print axioms actual_source_limit
#print axioms actual_no_log_source
end AdS5CFT4.Gauge.KIScalar
