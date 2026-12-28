import AdS5CFT4.Protected.BalancedScalarExchangeNewton

/-! Polar disintegration of the genuine unit Green with the original
AdS5 volume measure z'^−5 for arbitrary balanced external weights.
This is independent of the previously fixed (2,p) source pair. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.Balanced
open Real MeasureTheory Set Filter Metric
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Shadow

def source(s t:ℝ)(a b:E 4)(P:Point 4):ℝ:=P.1^(-(5:ℝ))*Extreme.leg s a P.1 P.2*Extreme.leg t b P.1 P.2

lemma radial_balance(m:ℕ){s t:ℝ}(h:s+t=(charge m:ℝ)+2){r:ℝ}(hr:0<r):
 r^(-5:ℝ)*r^s*r^t*r^(charge m:ℝ)=r^(aux m-1):=by
 rw [←Real.rpow_add hr,←Real.rpow_add hr,←Real.rpow_add hr,←Real.rpow_natCast]
 congr 1
 have P:0<aux m:=by unfold aux;omega
 rw [Nat.cast_sub (by omega:1≤aux m),show -5+s+t+(charge m:ℝ)=2*(charge m:ℝ)-3 by linarith]
 unfold charge aux;push_cast;ring

lemma actual_density_fiber(m:ℕ){s t:ℝ}(h:s+t=(charge m:ℝ)+2){z r:ℝ}(hz:0<z)(hr:0<r)(u v a b:E 4)(q:Sphere m):
 z^(charge m:ℝ)*r^(aux m-1)*density m s t z u a b (joinM m (r • (q:E (aux m)),v))=
 (source s t a b (r,v)*(newtonCoeff m*(z*r)^(charge m:ℝ)))*(gap m z r u v q)^(-(charge m:ℝ)):=by
 unfold density tripleRiesz distRiesz
 rw [distance_pow_sq _ _ dist_nonneg,distance_pow_sq _ _ dist_nonneg,distance_pow_sq _ _ dist_nonneg,
   polar_dist m hr hz.le u v q,polar_dist m hr (by norm_num) a v q,polar_dist m hr (by norm_num) b v q]
 unfold source Extreme.leg Extreme.bulk genK gap at *
 simp only [zero_pow (by decide:2≠0),add_zero,mul_zero,zero_mul,sub_zero,one_mul]
 rw [mul_rpow hz.le hr.le,←radial_balance m h hr]
 rw [add_comm (r^2) (dist v a^2),add_comm (r^2) (dist v b^2)]
 ring

lemma angularized_response(m:ℕ){s t:ℝ}(h:s+t=(charge m:ℝ)+2){z r:ℝ}(hz:0<z)(hr:0<r)(u v a b:E 4):
 z^(charge m:ℝ)*angularized m (density m s t z u a b) v r=green m z r u v*source s t a b (r,v):=by
 have E:=integral_congr_ae (μ:=angular m) (Eventually.of_forall (actual_density_fiber m h hz hr u v a b))
 rw [integral_const_mul,integral_const_mul] at E
 unfold angularized radialWeight green
 rw [←mul_assoc,E];ring

lemma density_meas(m:ℕ)(s t z:ℝ)(u a b:E 4):Measurable (density m s t z u a b):=by unfold density tripleRiesz distRiesz;fun_prop
lemma density_nonneg(m:ℕ)(s t z:ℝ)(u a b:E 4)(Y:E (total m)):0≤density m s t z u a b Y:=by
 unfold density tripleRiesz distRiesz
 exact mul_nonneg (newton_pos m).le (mul_nonneg (mul_nonneg (rpow_nonneg dist_nonneg _) (rpow_nonneg dist_nonneg _)) (rpow_nonneg dist_nonneg _))

/-- Actual original AdS5 Green response with absolute integrability. -/
theorem actual_green(m:ℕ){s t:ℝ}(hs:1<s)(ht:1<t)(h:s+t=(charge m:ℝ)+2){z:ℝ}(hz:0<z)(u:E 4){a b:E 4}(hab:a≠b):
 Integrable (fun P:Point 4=>green m z P.1 u P.2*source s t a b P) (halfSpace 4) ∧
 (∫P:Point 4,green m z P.1 u P.2*source s t a b P ∂halfSpace 4)=reduced s t a b z u:=by
 have H:=actual_physical_polar_order m (density m s t z u a b) (density_meas m s t z u a b) (density_L1 m hs ht h hz u hab) (density_nonneg m s t z u a b)
 have E:∀ᵐ P:Point 4 ∂halfSpace 4,z^(charge m:ℝ)*angularized m (density m s t z u a b) P.2 P.1=green m z P.1 u P.2*source s t a b P:=by
  filter_upwards [Four.Derivative.positive_height] with P hp
  exact angularized_response m h hz hp u P.2 a b
 refine ⟨(H.1.const_mul _).congr E,?_⟩
 rw [←actual_balanced_response m hs ht h hz u hab]
 unfold response
 rw [H.2,←integral_const_mul];exact integral_congr_ae (E.mono fun _ eq=>eq.symm)

#print axioms actual_density_fiber
#print axioms actual_green
end AdS5CFT4.Protected.Witten.MixedExchange.Balanced
