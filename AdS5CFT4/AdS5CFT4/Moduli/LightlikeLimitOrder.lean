import AdS5CFT4.Moduli.LightlikeWilson
import AdS5CFT4.Moduli.TrailingKMS
import AdS5CFT4.Moduli.EndpointDBI
/-! Two different experimental/field-theory definitions, not a disagreement.
With an infinitely heavy UV endpoint taken first, the transverse KMS
coefficient diverges in the light-speed limit; the geometric lightlike
two-line coefficient remains finite. At a fixed endpoint the same limit
is outside the actual DBI causal domain, with an explicit boost ceiling. -/
noncomputable section
namespace AdS5CFT4.Moduli.Lightlike
open Real Filter Set Trailing Trailing.Response Black
open scoped Topology
theorem finite_boost {L H r β T:ℝ}(hL:0<L)(hH:0<H)(hr:H<r)(ht:0<T)(v:β^2<1):
    (0< -(EndpointDBI.block (lapse L H r) (B L r) T (drag T L H β)).det) ↔
      (c β)⁻¹ < (r/H)^2:=by
  rw [EndpointDBI.thermal_speed_limit ht hL hH hr v]
  have rr:=hH.trans hr;have cp:=c_pos v
  have ratio:lapse L H r/B L r=1-H^4/r^4:=by unfold lapse B;field_simp [hL.ne',rr.ne'] <;> ring
  have M:0<(r/H)^2:=by positivity
  have D:0<(H/r)^2:=by positivity
  rw [ratio,inv_lt_iff_one_lt_mul₀ cp]
  have eq:1<(r/H)^2*c β ↔ (H/r)^2<c β:=by
    rw [←div_lt_iff₀' M,show 1/(r/H)^2=(H/r)^2 by field_simp [hH.ne',rr.ne']]
  rw [eq,←sq_lt_sq₀ D.le cp.le,c_sq v];rw [show ((H/r)^2)^2=H^4/r^4 by ring];constructor <;> intro h <;> linarith
theorem divergent_kick {L H T:ℝ}(hL:0<L)(hH:0<H)(ht:0<T):
    Tendsto (fun β=>2*wsT L H β*eta false T L H β) (𝓝[<] (1:ℝ)) atTop:=by
  have E:∀ᶠ β in 𝓝[<] (1:ℝ),0<β ∧ β<1:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:0<(1:ℝ)))] with β a b;exact ⟨b,a⟩
  have pos(β:ℝ)(hp:0<β)(h:β<1):β^2<1:=by nlinarith [mul_pos (sub_pos.mpr h) (add_pos hp zero_lt_one)]
  have dc:Continuous (fun β=>sqrt (c β)):=by unfold c;fun_prop
  have dc0:Tendsto (fun β=>sqrt (c β)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa [c] using (dc.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have st:Tendsto (fun β=>sqrt (c β)) (𝓝[<] (1:ℝ)) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ dc0
    filter_upwards [E] with β e;exact sqrt_pos_of_pos (c_pos (pos _ e.1 e.2))
  have A:0<2*hawkingT L H*T*H^2/L^2:=by unfold hawkingT;positivity
  apply ((tendsto_inv_nhdsGT_zero.comp st).const_mul_atTop A).congr'
  filter_upwards [E] with β e
  have v:=pos _ e.1 e.2;have cp:=c_pos v
  change (2*hawkingT L H*T*H^2/L^2)*(sqrt (c β))⁻¹=_
  rw [wsT,genuine_temperature hL hH v,eta_value hL hH v,radialQ,B,rs_sq v]
  simp [scale];field_simp [cp.ne',(sqrt_pos_of_pos cp).ne',hL.ne'];rw [sq_sqrt cp.le] <;>ring
theorem distinct_observables {L H T:ℝ}(hL:0<L)(hH:0<H)(ht:0<T):
    (Tendsto (fun β=>2*wsT L H β*eta false T L H β) (𝓝[<] (1:ℝ)) atTop) ∧
    0<qhat T L H ∧ qhat T L H=2*T*H^3/(L^4*opticalI):=by
  refine ⟨divergent_kick hL hH ht,?_,qhat_value hL hH T⟩;rw [qhat_value hL hH];positivity [optical_pos]
#print axioms finite_boost
#print axioms distinct_observables
end AdS5CFT4.Moduli.Lightlike
