import AdS5CFT4.Moduli.FiniteMassQuark
import AdS5CFT4.Moduli.TrailingHorizon
/-! A different local physical test for a finite endpoint: the DBI
electric determinant on the probe parallel four-plane. In its rest
frame a unit fundamental string endpoint feels the electric field.
At T=0 the threshold agrees exactly with the nonlinear proper-force
bound. For the thermal steady string it is reached precisely at the
cutoff light cone. This is a local loss of DBI reality, not a derivation
of a pair-production rate or global flavored D7 embedding. -/
noncomputable section
namespace AdS5CFT4.Moduli.EndpointDBI
open Matrix Real RetardedString RetardedString.FiniteMass Trailing Black
def block(A B T E:ℝ):Matrix (Fin 2⊕Fin 2) (Fin 2⊕Fin 2) ℝ:=
  Matrix.fromBlocks (!![-A,E/T; -E/T,B]:Matrix (Fin 2) (Fin 2) ℝ) 0 0 (B • (1:Matrix (Fin 2) (Fin 2) ℝ))
theorem local_determinant(A B T E:ℝ):-(block A B T E).det=B^2*(A*B-(E/T)^2):=by
  rw [block,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_two_of,Matrix.det_smul,Fintype.card_fin,Matrix.det_one];ring
theorem subcritical {T B:ℝ}(ht:0<T)(hb:0<B)(A E:ℝ):
    0< -(block A B T E).det ↔ E^2<T^2*(A*B):=by
  rw [local_determinant,mul_pos_iff_of_pos_left (sq_pos_of_pos hb),sub_pos,div_pow,div_lt_iff₀ (sq_pos_of_pos ht),mul_comm]
theorem pure_threshold {T L z:ℝ}(ht:0<T)(hL:0<L)(hz:0<z)(Q:ℝ):
    0< -(block (f L z) (f L z) T Q).det ↔ Q^2<(mass T L z/z)^2:=by
  rw [subcritical ht (show 0<f L z by unfold f;positivity)];unfold mass f;ring_nf
theorem finite_force_subcritical {T L z:ℝ}(ht:0<T)(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ)(tim:z^2*acc2 X s<1):
    0< -(block (f L z) (f L z) T (sqrt (F2 T L z X s))).det:=by
  rw [pure_threshold ht hL hz,sq_sqrt (by rw [(endpoint_invariants T hL hz X s tim).2.2];exact mul_nonneg (sq_nonneg _) (positive_accel X s))]
  exact critical_force ht hL hz X s tim
/-- The DBI force threshold for a steady driven string is precisely the
causal endpoint threshold v²<F/B at any finite radius r>H. -/
theorem thermal_speed_limit {T L H r β:ℝ}(ht:0<T)(hL:0<L)(hH:0<H)(hr:H<r)(speed:β^2<1):
    (0< -(block (lapse L H r) (B L r) T (drag T L H β)).det) ↔ β^2<lapse L H r/B L r:=by
  have rp:0<r:=hH.trans hr
  have bp:0<B L r:=by unfold B;positivity
  have cp:=c_pos speed
  rw [subcritical ht bp,lt_div_iff₀ bp,drag]
  have z:((-(T)*(β*H^2/(L^2*c β)))^2)=T^2*(β^2*H^4/(L^4*c β^2)):=by ring
  rw [z,mul_lt_mul_iff_right₀ (sq_pos_of_pos ht),c_sq speed,lapse,B]
  have pos:0<1-β^2:=by linarith
  constructor
  · intro y; field_simp [hL.ne',rp.ne',pos.ne'] at y ⊢ <;>nlinarith
  · intro y; field_simp [hL.ne',rp.ne',pos.ne'] at y ⊢ <;>nlinarith
#print axioms pure_threshold
#print axioms finite_force_subcritical
#print axioms thermal_speed_limit
end AdS5CFT4.Moduli.EndpointDBI
