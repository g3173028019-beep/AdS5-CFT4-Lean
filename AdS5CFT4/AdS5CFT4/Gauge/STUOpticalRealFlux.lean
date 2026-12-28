import AdS5CFT4.Gauge.STUOpticalAllIngoing
import AdS5CFT4.Gauge.STUOpticalAllRawRead
import AdS5CFT4.Gauge.STUOpticalMatrixFlux
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter Finset AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology BigOperators ComplexConjugate

def optRealPower{Q:Charge}{h ω:ℝ}(m:EFMode Q h (STUOptical.freq ω))(u:ℝ):ℝ:=
  (∑i:Fin 3,conj (m.a u i)*efMomentum Q h (STUOptical.freq ω) m.a m.da u i).im
def optHorizonAbs(Q:Charge)(h:ℝ)(c:CVec):ℝ:=∑i:Fin 3,α Q h 1 i*Complex.normSq (c i)
theorem opt_real_power_const{Q:Charge}{h ω:ℝ}(m:EFMode Q h (STUOptical.freq ω))(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){u v:ℝ}(hu:u∈exterior)(hv:v∈exterior):optRealPower m u=optRealPower m v:=by
  let P:STUOptical.Params:=⟨Q,h,hp,qp,temp⟩
  exact STUOptical.power_constant (P:=P) m hu hv

theorem opt_real_horizon_power{Q:Charge}{h ω:ℝ}{c:CVec}(U:Ingoing Q h (STUOptical.freq ω) c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    Tendsto (optRealPower (ingoingEF U hp qp temp)) (𝓝[<] (1:ℝ)) (𝓝 (-ω*optHorizonAbs Q h c)):=by
  let m:=ingoingEF U hp qp temp
  have C (i:Fin 3):Tendsto (fun u=>conj (m.a u i)*efMomentum Q h (STUOptical.freq ω) m.a m.da u i)
      (𝓝[<] (1:ℝ)) (𝓝 (conj (c i)*(-STUOptical.freq ω*(α Q h 1 i:ℂ)*c i))):=
    (Complex.continuous_conj.continuousAt.tendsto.comp (ingoing_horizon_a U hp qp temp i)).mul (ingoing_horizon_momentum U hp qp temp i)
  have E:=continuous_im.continuousAt.tendsto.comp (((C 0).add (C 1)).add (C 2))
  have F:((conj (c 0)*(-STUOptical.freq ω*(α Q h 1 0:ℂ)*c 0)+conj (c 1)*(-STUOptical.freq ω*(α Q h 1 1:ℂ)*c 1))+
      conj (c 2)*(-STUOptical.freq ω*(α Q h 1 2:ℂ)*c 2)).im= -ω*optHorizonAbs Q h c:=by
    unfold optHorizonAbs STUOptical.freq
    simp [Fin.sum_univ_three,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [←F]
  unfold optRealPower
  simpa only [Fin.sum_univ_three,Function.comp_def,Pi.add_apply] using E

theorem opt_horizon_abs_nonneg{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(c:CVec):0≤optHorizonAbs Q h c:=
  Finset.sum_nonneg (fun i _=>mul_nonneg (optAlpha_pos hp qp zero_lt_one i).le (Complex.normSq_nonneg _))
theorem opt_horizon_abs_zero{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i){c:CVec}(H:optHorizonAbs Q h c=0):c=0:=by
  funext i
  have L:α Q h 1 i*Complex.normSq (c i)≤optHorizonAbs Q h c:=
    Finset.single_le_sum (fun j _=>mul_nonneg (optAlpha_pos hp qp zero_lt_one j).le (Complex.normSq_nonneg _)) (mem_univ i)
  rw [H] at L
  have E:=le_antisymm L (mul_nonneg (optAlpha_pos hp qp zero_lt_one i).le (Complex.normSq_nonneg _))
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (optAlpha_pos hp qp zero_lt_one i).ne')

theorem opt_real_sourcefree_seed_zero{Q:Charge}{h ω:ℝ}{c:CVec}(U:Ingoing Q h (STUOptical.freq ω) c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(wn:ω≠0)
    (D:OpticalUVData (canonical (ingoingEF U hp qp temp) hp qp temp))(S:D.src=0):c=0:=by
  let m:=ingoingEF U hp qp temp
  have C (i:Fin 3):Tendsto (fun u=>conj (m.a u i)*efMomentum Q h (STUOptical.freq ω) m.a m.da u i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have A:=optical_actual_ef_source m hp qp temp D i
    have J:=optical_actual_ef_finite m hp qp temp D i
    rw [S] at A J
    simp only [Pi.zero_apply,mul_zero,smul_zero,sub_zero] at J
    simpa only [Pi.zero_apply,map_zero,zero_mul,Function.comp_apply] using (Complex.continuous_conj.continuousAt.tendsto.comp A).mul J
  have L:=continuous_im.continuousAt.tendsto.comp (((C 0).add (C 1)).add (C 2))
  simp only [add_zero,Complex.zero_im] at L
  have T:Tendsto (optRealPower m) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply L.congr
    intro u;unfold optRealPower;norm_num [Fin.sum_univ_three]
  have Z(u:ℝ)(hu:u∈exterior):optRealPower m u=0:=by
    have E:Tendsto (optRealPower m) (𝓝[>] (0:ℝ)) (𝓝 (optRealPower m u)):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with v hv
      exact opt_real_power_const m hp qp temp hu hv
    exact tendsto_nhds_unique E T
  have R:Tendsto (optRealPower m) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u hu
    exact (Z u hu).symm
  have H: -ω*optHorizonAbs Q h c=0:=tendsto_nhds_unique (opt_real_horizon_power U hp qp temp) R
  exact opt_horizon_abs_zero hp qp ((mul_eq_zero.mp H).resolve_left (neg_ne_zero.mpr wn))
#print axioms opt_real_horizon_power
#print axioms opt_real_sourcefree_seed_zero
end AdS5CFT4.Gauge.STUOpticalAll
