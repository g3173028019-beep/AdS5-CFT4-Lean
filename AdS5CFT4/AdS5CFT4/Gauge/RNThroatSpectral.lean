import AdS5CFT4.Gauge.RNThroatOperator
import AdS5CFT4.Gauge.RNVectorAbsorption

/-! # The exact absorptive inner correlator and its static UV overlap
For every positive inner frequency the regular normalized AdS₂ solution
has conserved spectral power ω L₂⁴[(2πT_IR)²+ω²]. The outer zero-frequency
gauge solution separately fixes the unit-source overlap 2/H. This
reproduces the actual leading low-temperature UV conductivity at fixed
charge. Full finite-ω outer/inner matching at T=0 is not asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.IR
open Complex Filter Set AdS5CFT4.Moduli Black Charge
open scoped Topology
def momentum (L b w y:ℝ):= -((y^2-b^2)/radius2 L:ℝ)*deriv (ingoing L (-I*w)) y - (-I*(w:ℂ))*ingoing L (-I*w) y
def absorbed (L b w y:ℝ):=(star (ingoing L (-I*w) y)*momentum L b w y).im
theorem inner_power {L:ℝ} (hL:0<L) (b w y:ℝ):
    absorbed L b w y=w*radius2 L^2*((2*Real.pi*temperature L b)^2+w^2):=by
  have r:radius2 L≠0:=by unfold radius2;positivity
  have d:deriv (ingoing L (-I*w)) y=1:=(ingoing_solution L b (-I*w) y).1.deriv
  unfold absorbed momentum;rw [d];unfold ingoing temperature
  simp [mul_im,mul_re,Complex.ofReal_re,Complex.ofReal_im];field_simp [r,Real.pi_ne_zero] <;> simp only [←Complex.ofReal_pow,Complex.ofReal_im,Complex.ofReal_re] <;>ring

theorem exterior_static_overlap {L H a:ℝ} (hL:0<L) (hH:0<H) (ha:a^2*L^2=6*H^6) (b y:ℝ):
    Tendsto (fun ε:ℝ=>zeroGauge (horizonM L (coord H ε b) a) a (coord H ε y)/ε) (𝓝[>] 0) (𝓝 (2*y/H)):=by
  let M:=horizonM L H a
  have fromext:a^2=6*H^6/L^2:=(eq_div_iff (pow_ne_zero _ hL.ne')).mpr ha
  have mpos:0<M:=by unfold M horizonM;positivity
  have mq:2*M*H^2=a^2:=by unfold M horizonM;rw [fromext];field_simp [hL.ne',hH.ne'] <;>ring
  have x:=chart_limit H y;have q:=chart_limit H b
  have mh:ContinuousAt (fun q:ℝ=>horizonM L q a) H:=by unfold horizonM;fun_prop (disch:=positivity)
  have bg:ContinuousAt (bend L H) H:=by unfold bend;fun_prop (disch:=positivity)
  have eps:Tendsto (fun ε:ℝ=>ε) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  let r:=fun ε:ℝ=>coord H ε y;let v:=fun ε:ℝ=>coord H ε b
  let δ:=fun ε:ℝ=> b^2*(v ε)^2*bend L H (v ε)
  have dl:Tendsto δ (𝓝[>] 0) (𝓝 (b^2*H^2*bend L H H)):=((q.pow 2).const_mul (b^2)).mul (bg.tendsto.comp q)
  have s:=((x.add_const H).const_mul (M*y)).add ((eps.mul dl).mul (x.pow 2))
  have den:=(mh.tendsto.comp q).mul (x.pow 2)
  have o:=s.div den (mul_ne_zero mpos.ne' (pow_ne_zero _ hH.ne'))
  rw [show M*y*(H+H)+(0*(b^2*H^2*bend L H H))*H^2=M*(2*y*H) by ring] at o
  rw [show M*(2*y*H)/(M*H^2)=2*y/H by field_simp [hH.ne',mpos.ne'] <;>ring] at o
  apply o.congr';filter_upwards [self_mem_nhdsWithin,x.eventually (Ioi_mem_nhds hH),q.eventually (Ioi_mem_nhds hH)] with ε pp pr pv
  change 0<ε at pp
  let mm:=horizonM L (v ε) a
  have pm:0<mm:=by unfold mm horizonM;change 0<v ε at pv;positivity
  have d:mm-M=ε^2*δ ε:=by rw [mass_split hL hH pv ha];unfold δ v coord;ring
  change (M*y*(r ε+H)+ε*δ ε*(r ε)^2)/(mm*(r ε)^2)=zeroGauge mm a (r ε)/ε
  change 0<r ε at pr
  unfold zeroGauge screen;field_simp [pm.ne',pp.ne',pr.ne']
  have r2:r ε-H=ε*y:=by unfold r coord;ring
  linear_combination (norm:=ring_nf) -mq - 2*(r ε)^2*d-2*M*(r ε+H)*r2

def sigmaHot (L H G a:ℝ):=H*L/(16*Real.pi*G)*(Tcharged L H a*horizonEntropy L H G/(energyR L G H a+pressR L G H a))^2
theorem exact_heat_scaling {L q G a:ℝ} (hL:0<L) (hq:0<q) (hG:0<G) (ht:Tcharged L q a≠0):
    sigmaHot L q G a/(Tcharged L q a)^2= q*L/(16*Real.pi*G)*(Real.pi*q^3/horizonM L q a)^2:=by
  unfold sigmaHot;rw [horizon_entropy_exact hL hq]
  have pm:0<horizonM L q a:=by unfold horizonM;positivity
  unfold energyR pressR;field_simp [hL.ne',hq.ne',hG.ne',Real.pi_ne_zero,pm.ne',ht] <;>ring
theorem dc_Tsq_fixed_charge {L H G a:ℝ} (hL:0<L) (hH:0<H) (hG:0<G) (ha:a^2*L^2=6*H^6) {b:ℝ} (pb:0<b):
    Tendsto (fun ε:ℝ=>sigmaHot L (coord H ε b) G a/(Tcharged L (coord H ε b) a)^2)
      (𝓝[>] 0) (𝓝 (Real.pi*L^5/(144*G*H))):=by
  have t:=chart_limit H b
  let f:=fun q:ℝ=>q*L/(16*Real.pi*G)*(Real.pi*q^3/horizonM L q a)^2
  have pm:0<horizonM L H a:=by unfold horizonM;positivity
  have c:ContinuousAt f H:=by unfold f horizonM;fun_prop (disch:=positivity)
  have m:horizonM L H a=3*H^4/L^2:=by
    have e:a^2=6*H^6/L^2:=(eq_div_iff (pow_ne_zero _ hL.ne')).mpr ha
    unfold horizonM;rw [e];field_simp [hH.ne',hL.ne'] <;>ring
  have v:f H=Real.pi*L^5/(144*G*H):=by unfold f;rw [m];field_simp [hH.ne',hL.ne',hG.ne',Real.pi_ne_zero] <;>ring
  rw [←v];apply (c.tendsto.comp t).congr'
  have temp:0<temperature L b:=by unfold temperature radius2;positivity
  filter_upwards [self_mem_nhdsWithin,(temperature_limit hL hH ha b).eventually (Ioi_mem_nhds temp),t.eventually (Ioi_mem_nhds hH)] with ε ep hs q
  have ts:Tcharged L (coord H ε b) a≠0:=by intro e;rw [e,zero_div] at hs;exact lt_irrefl _ hs
  exact (exact_heat_scaling hL q hG ts).symm
#print axioms inner_power
#print axioms exterior_static_overlap
#print axioms dc_Tsq_fixed_charge
end AdS5CFT4.Gauge.RNVector.IR
