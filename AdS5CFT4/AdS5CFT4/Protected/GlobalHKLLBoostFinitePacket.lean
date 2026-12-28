import AdS5CFT4.Protected.GlobalHKLLBoostPhysicalChart
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKHKLL
open Real MeasureTheory Finset
open AdS5CFT4.Protected.GlobalCylinder (gegenOne gegenOne_cont sine_identity)
open AdS5CFT4.Moduli.GlobalKG.HKLL (lo hi)
open scoped Interval

def angularMean(g:ℝ→ℝ):ℝ:=(2/π)*(∫θ in (0:ℝ)..π,g θ*sin θ^2)
def logMean(a t:ℝ)(g:ℝ→ℝ):ℝ:=angularMean (fun θ=>log (boostLambda a t θ)*g θ)
def modePhase(k l n:ℕ)(A B t:ℝ):ℝ:=A*cos (longFreq k l n*t)+B*sin (longFreq k l n*t)
def zonalMode(k l n:ℕ)(A B t θ:ℝ):ℝ:=modePhase k l n A B t*gegenOne l (cos θ)
lemma boost_log_cont{a:ℝ}(ha:0≤a)(t:ℝ):Continuous (fun θ=>log (boostLambda a t θ)):=by
 have E:(fun θ=>log (boostLambda a t θ))=fun θ=>log (boostA a)+pairLog (boostR a) t θ:=by funext θ;exact actual_boost_log ha t θ
 rw [E];exact continuous_const.add (pair_cont (boostR_range ha).1 (boostR_range ha).2 t)
lemma zonal_cont(k l n:ℕ)(A B t:ℝ):Continuous (zonalMode k l n A B t):=
 ((gegenOne_cont l).comp continuous_cos).const_mul _
lemma actual_logMean_mode(a t:ℝ)(k l n:ℕ)(A B:ℝ):logMean a t (zonalMode k l n A B t)=modePhase k l n A B t*logAngular a t l:=by
 unfold logMean angularMean zonalMode logAngular
 have E:(fun θ=>log (boostLambda a t θ)*(modePhase k l n A B t*gegenOne l (cos θ))*sin θ^2)=
   fun θ=>modePhase k l n A B t*(log (boostLambda a t θ)*sin θ*sin ((l+1:ℝ)*θ)):=by
  funext θ
  calc
   _=modePhase k l n A B t*(log (boostLambda a t θ)*sin θ*(gegenOne l (cos θ)*sin θ)):=by ring
   _=_:=by rw [sine_identity]
 rw [E,intervalIntegral.integral_const_mul];ring
lemma logAngular_cont{a:ℝ}(ha:0≤a)(l:ℕ):Continuous (fun t=>logAngular a t l):=by
 have E:(fun t=>logAngular a t l)=fun t=>logBand a l*cos ((l:ℝ)*t)+logBand₂ a l*cos ((l+2:ℕ)*t):=by funext t;exact actual_log_angular_band ha t l
 rw [E];fun_prop
lemma mode_shift_zero{a:ℝ}(ha:0≤a)(k l n:ℕ)(A B:ℝ):
 (∫t in lo..hi,cos t^k*(modePhase k l n A B t*logAngular a t l))=0:=by
 have E:(fun t=>cos t^k*(modePhase k l n A B t*logAngular a t l))=
  fun t=>A*(cos t^k*logAngular a t l*cos (longFreq k l n*t))+B*(cos t^k*logAngular a t l*sin (longFreq k l n*t)):=by funext t;unfold modePhase;ring
 have C:=logAngular_cont ha l
 rw [E,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,actual_log_shift_cos_zero ha,actual_log_shift_sin_zero ha,mul_zero,mul_zero,add_zero]
def zonalPacket(k:ℕ)(s:Finset (ℕ×ℕ))(A B:ℕ×ℕ→ℝ)(t θ:ℝ):ℝ:=∑q∈s,zonalMode k q.1 q.2 (A q) (B q) t θ
lemma packet_cont(k:ℕ)(s:Finset (ℕ×ℕ))(A B:ℕ×ℕ→ℝ)(t:ℝ):Continuous (zonalPacket k s A B t):=by unfold zonalPacket;exact continuous_finsetSum _ (fun q _=>zonal_cont _ _ _ _ _ _)
theorem actual_logMean_packet{a:ℝ}(ha:0≤a)(k:ℕ)(s:Finset (ℕ×ℕ))(A B:ℕ×ℕ→ℝ)(t:ℝ):
 logMean a t (zonalPacket k s A B t)=∑q∈s,modePhase k q.1 q.2 (A q) (B q) t*logAngular a t q.1:=by
 unfold logMean angularMean zonalPacket
 simp_rw [mul_sum,sum_mul]
 rw [intervalIntegral.integral_finsetSum (fun q _=>by
   have C:Continuous (fun θ=>log (boostLambda a t θ)*zonalMode k q.1 q.2 (A q) (B q) t θ*sin θ^2):=((boost_log_cont ha t).mul (zonal_cont _ _ _ _ _ _)).mul (continuous_sin.pow 2)
   exact C.intervalIntegrable _ _),mul_sum]
 apply sum_congr rfl;intro q _;exact actual_logMean_mode a t k q.1 q.2 (A q) (B q)
lemma logMean_packet_cont{a:ℝ}(ha:0≤a)(k:ℕ)(s:Finset (ℕ×ℕ))(A B:ℕ×ℕ→ℝ):Continuous (fun t=>logMean a t (zonalPacket k s A B t)):=by
 have E:(fun t=>logMean a t (zonalPacket k s A B t))=fun t=>∑q∈s,modePhase k q.1 q.2 (A q) (B q) t*logAngular a t q.1:=funext (actual_logMean_packet ha k s A B)
 rw [E];apply continuous_finsetSum;intro q _
 exact (show Continuous (modePhase k q.1 q.2 (A q) (B q)) by unfold modePhase;fun_prop).mul (logAngular_cont ha q.1)
theorem actual_finite_log_shift_zero{a:ℝ}(ha:0≤a)(k:ℕ)(s:Finset (ℕ×ℕ))(A B:ℕ×ℕ→ℝ):
 (∫t in lo..hi,cos t^k*logMean a t (zonalPacket k s A B t))=0:=by
 simp_rw [actual_logMean_packet ha k s A B,mul_sum]
 rw [intervalIntegral.integral_finsetSum (fun q _=>by
   have C:=logAngular_cont ha q.1
   apply Continuous.intervalIntegrable;unfold modePhase;fun_prop)]
 exact sum_eq_zero (fun q _=>mode_shift_zero ha k q.1 q.2 (A q) (B q))
#print axioms actual_logMean_mode
#print axioms actual_logMean_packet
#print axioms actual_finite_log_shift_zero
end AdS5CFT4.Protected.GlobalKKHKLL
