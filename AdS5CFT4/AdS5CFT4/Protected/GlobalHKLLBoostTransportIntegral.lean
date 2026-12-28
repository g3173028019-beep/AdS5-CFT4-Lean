import AdS5CFT4.Protected.GlobalHKLLBoostFinitePacket
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKHKLL
open Real MeasureTheory Finset Set
open AdS5CFT4.Moduli.GlobalKG.HKLL (lo hi)
open AdS5CFT4.Protected.GlobalCylinder (gegenOne gegenOne_cont sine_identity sin_pair)
open scoped Interval

def axis:Fin 3→ℝ:=![1,0,0]
def sourcePoint(t θ:ℝ):V6:=boundaryPoint t θ axis
def lambda(a t θ:ℝ):ℝ:=scale a (sourcePoint t θ)
def image(a t θ:ℝ):V6:=project a (sourcePoint t θ)
lemma lambda_pos(a t θ:ℝ):0<lambda a t θ:=scale_pos _ _ (actual_boundary_null t θ axis (by simp [axis])) (boundary_time_norm t θ axis)
lemma lambda_read(a t θ:ℝ):lambda a t θ=boostLambda a t θ:=actual_scale_log_binding a t θ axis
def invariantKernel(k:ℕ)(a:ℝ)(q:V6):ℝ:=kernelScale k*(-bil (boost a center) q)^k*log (-bil (boost a center) q)
lemma invariant_read(k:ℕ)(a t θ:ℝ):invariantKernel k a (image a t θ)=kernelScale k*(cos t/lambda a t θ)^k*log (cos t/lambda a t θ):=by
 change kernelScale k*(chord a (sourcePoint t θ))^k*log (chord a (sourcePoint t θ))=_
 rw [actual_chord];rfl
/-- True local transported scalar density: λ^Δ UV weight and λ^-4 boundary measure. -/
theorem actual_transport_density(k:ℕ)(a t θ g:ℝ)(f:V6→ℝ)(ht:t∈Ioo lo hi)(UV:f (image a t θ)=lambda a t θ^(k+4)*g):
 invariantKernel k a (image a t θ)*f (image a t θ)/lambda a t θ^4=
 kernelScale k*cos t^k*(log (cos t)-log (boostLambda a t θ))*g:=by
 have C:0<cos t:=cos_pos_of_mem_Ioo (by simpa [lo,hi,neg_div] using ht)
 have L:=lambda_pos a t θ
 rw [invariant_read,UV,div_pow,pow_add,Real.log_div C.ne' L.ne',←lambda_read]
 field_simp [L.ne'] <;>ring
/-- Normalized S³ mean from the actual sine-pair zonal chart. -/
lemma actual_zonal_mean(l:ℕ):angularMean (fun θ=>gegenOne l (cos θ))=if l=0 then 1 else 0:=by
 unfold angularMean
 have E:(fun θ=>gegenOne l (cos θ)*sin θ^2)=fun θ=>sin ((l+1:ℝ)*θ)*sin ((((0:ℕ):ℝ)+1)*θ):=by
  funext θ
  rw [pow_two,←mul_assoc,sine_identity];norm_num
 rw [E,sin_pair l 0];split_ifs <;>field_simp [Real.pi_ne_zero] <;>ring
lemma angularMean_packet(k:ℕ)(s:Finset (ℕ×ℕ))(A B:ℕ×ℕ→ℝ)(t:ℝ):
 angularMean (zonalPacket k s A B t)=∑q∈s,modePhase k q.1 q.2 (A q) (B q) t*(if q.1=0 then 1 else 0):=by
 unfold angularMean zonalPacket
 have E0:(fun θ=>(∑q∈s,zonalMode k q.1 q.2 (A q) (B q) t θ)*sin θ^2)=fun θ=>∑q∈s,zonalMode k q.1 q.2 (A q) (B q) t θ*sin θ^2:=by funext θ;rw [sum_mul]
 rw [E0]
 have I0 (q:ℕ×ℕ):IntervalIntegrable (fun θ=>zonalMode k q.1 q.2 (A q) (B q) t θ*sin θ^2) volume 0 π:=((zonal_cont k q.1 q.2 (A q) (B q) t).mul (continuous_sin.pow 2)).intervalIntegrable _ _
 rw [intervalIntegral.integral_finsetSum (fun q _=>I0 q),mul_sum]
 apply sum_congr rfl;intro q _
 have E:(fun θ=>zonalMode k q.1 q.2 (A q) (B q) t θ*sin θ^2)=fun θ=>modePhase k q.1 q.2 (A q) (B q) t*(gegenOne q.1 (cos θ)*sin θ^2):=by funext θ;unfold zonalMode;ring
 rw [E,intervalIntegral.integral_const_mul]
 have H:=actual_zonal_mean q.1
 unfold angularMean at H
 calc
  _=modePhase k q.1 q.2 (A q) (B q) t*((2/π)*(∫θ in (0:ℝ)..π,gegenOne q.1 (cos θ)*sin θ^2)):=by ring
  _=_:=by rw [H]
def centerRead(k:ℕ)(g:ℝ→ℝ→ℝ):ℝ:=kernelScale k*(∫t in lo..hi,log (cos t)*(cos t^k*angularMean (g t)))
def targetRead(k:ℕ)(a:ℝ)(ν:Measure V6)(f:V6→ℝ):ℝ:=∫q,invariantKernel k a q*f q ∂ν
/-- Actual integral transport, conditional on the true scalar UV weight and geometric
change-of-variables formula for the selected spacelike patch. The log shift is zero for the actual finite zonal packet. -/
theorem actual_generic_finite_transport{a:ℝ}(ha:0≤a)(k:ℕ)(s:Finset (ℕ×ℕ))(A B:ℕ×ℕ→ℝ)(ν:Measure V6)(f:V6→ℝ)
 (UV:∀t θ:ℝ,f (image a t θ)=lambda a t θ^(k+4)*zonalPacket k s A B t θ)
 (COV:targetRead k a ν f=∫t in lo..hi,(2/π)*(∫θ in (0:ℝ)..π,invariantKernel k a (image a t θ)*f (image a t θ)/lambda a t θ^4*sin θ^2)):
 targetRead k a ν f=centerRead k (zonalPacket k s A B):=by
 let g:=zonalPacket k s A B
 have E (t:ℝ)(ht:t∈Ioo lo hi):(2/π)*(∫θ in (0:ℝ)..π,invariantKernel k a (image a t θ)*f (image a t θ)/lambda a t θ^4*sin θ^2)=
   kernelScale k*(log (cos t)*(cos t^k*angularMean (g t))-cos t^k*logMean a t (g t)):=by
  have D:(fun θ=>invariantKernel k a (image a t θ)*f (image a t θ)/lambda a t θ^4*sin θ^2)=fun θ=>(kernelScale k*cos t^k*log (cos t))*(g t θ*sin θ^2)-(kernelScale k*cos t^k)*(log (boostLambda a t θ)*g t θ*sin θ^2):=by
   funext θ;rw [actual_transport_density k a t θ (g t θ) f ht (UV t θ)];ring
  have I:IntervalIntegrable (fun θ=>g t θ*sin θ^2) volume 0 π:=((packet_cont k s A B t).mul (continuous_sin.pow 2)).intervalIntegrable _ _
  have J:IntervalIntegrable (fun θ=>log (boostLambda a t θ)*g t θ*sin θ^2) volume 0 π:=(((boost_log_cont ha t).mul (packet_cont k s A B t)).mul (continuous_sin.pow 2)).intervalIntegrable _ _
  rw [D,intervalIntegral.integral_sub (I.const_mul _) (J.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold logMean angularMean;ring
 have L:Continuous (fun t=>angularMean (g t)):=by
  have Q:(fun t=>angularMean (g t))=fun t=>∑q∈s,modePhase k q.1 q.2 (A q) (B q) t*(if q.1=0 then 1 else 0):=funext (angularMean_packet k s A B)
  rw [Q];apply continuous_finsetSum;intro q _;unfold modePhase;fun_prop
 have I:IntervalIntegrable (fun t=>log (cos t)*(cos t^k*angularMean (g t))) volume lo hi:=intervalIntegrable_log_cos.mul_continuousOn (((continuous_cos.pow k).mul L).continuousOn)
 have J:IntervalIntegrable (fun t=>cos t^k*logMean a t (g t)) volume lo hi:=((continuous_cos.pow k).mul (logMean_packet_cont ha k s A B)).intervalIntegrable _ _
 rw [COV,intervalIntegral.integral_congr_Ioo_of_le (by unfold lo hi;linarith [pi_pos]) E,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub I J,actual_finite_log_shift_zero ha k s A B,sub_zero]
 rfl
#print axioms actual_transport_density
#print axioms actual_zonal_mean
#print axioms actual_generic_finite_transport
end AdS5CFT4.Protected.GlobalKKHKLL
