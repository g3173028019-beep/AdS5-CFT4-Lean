import AdS5CFT4.Protected.BFWeightedInversion
import AdS5CFT4.Protected.BalancedScalarExchangeBulk

/-! Original charge-three pair response of the genuine unit BF scalar
Green. The two terms are consequences of the evaluated weighted
six-dimensional star integral, not an assumed contact ansatz or a
claim of general Green uniqueness. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted
open Real MeasureTheory Set Filter Metric
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.Witten.MixedExchange.Balanced (source)

def density(z:ℝ)(u a b:E 4)(Y:V):ℝ:=newtonCoeff 0*weightedStar (lift 0 z u) (lift 0 0 a) (lift 0 0 b) Y

def reduced33(a b:E 4)(z:ℝ)(u:E 4):ℝ:=Extreme.leg 1 a z u*Extreme.leg 1 b z u/(16*dist a b^4)+Extreme.leg 2 a z u*Extreme.leg 2 b z u/(16*dist a b^2)

def response(z:ℝ)(u a b:E 4):ℝ:=z^2*∫Y:V,density z u a b Y

lemma density_L1{z:ℝ}(hz:0<z)(u:E 4){a b:E 4}(hab:a≠b):Integrable (density z u a b):=by
 unfold density
 exact (weighted_star_L1 _ _ _ (by simp [rho_lift]) (by simp [rho_lift]) (boundary_distinct 0 hab) (lift_separate 0 z hz u a) (lift_separate 0 z hz u b)).const_mul _
lemma density_meas(z:ℝ)(u a b:E 4):Measurable (density z u a b):=by unfold density weightedStar rho Shadow.tripleRiesz Shadow.distRiesz;fun_prop
lemma density_nonneg(z:ℝ)(u a b:E 4)(Y:V):0≤density z u a b Y:=by
 unfold density weightedStar Shadow.tripleRiesz Shadow.distRiesz
 exact mul_nonneg (newton_pos 0).le (mul_nonneg (rho_nonneg Y) (mul_nonneg (mul_nonneg (rpow_nonneg dist_nonneg _) (rpow_nonneg dist_nonneg _)) (rpow_nonneg dist_nonneg _)))

lemma lifted_response{z:ℝ}(hz:0<z)(u:E 4){a b:E 4}(hab:a≠b):response z u a b=reduced33 a b z u:=by
 unfold response density
 rw [integral_const_mul,actual_weighted_star _ _ _ (by simp [rho_lift]) (by simp [rho_lift]) (boundary_distinct 0 hab) (lift_separate 0 z hz u a) (lift_separate 0 z hz u b),rho_lift]
 have HA:dist (lift 0 z u) (lift 0 0 a)^2=dist u a^2+z^2:=by rw [lift_dist];ring
 have HB:dist (lift 0 z u) (lift 0 0 b)^2=dist u b^2+z^2:=by rw [lift_dist];ring
 have HC:dist (lift 0 0 a) (lift 0 0 b)^2=dist a b^2:=by rw [lift_dist];ring
 rw [show dist (lift 0 z u) (lift 0 0 a)^4=(dist (lift 0 z u) (lift 0 0 a)^2)^2 by ring,
  show dist (lift 0 z u) (lift 0 0 b)^4=(dist (lift 0 z u) (lift 0 0 b)^2)^2 by ring,
  show dist (lift 0 0 a) (lift 0 0 b)^4=(dist (lift 0 0 a) (lift 0 0 b)^2)^2 by ring,HA,HB,HC]
 unfold reduced33 newtonCoeff charge Extreme.leg Extreme.bulk genK
 norm_num [Gamma_nat_eq_factorial,Real.rpow_neg_eq_inv_rpow,div_eq_mul_inv]
 have A:0<dist u a^2+z^2:=by positivity
 have B:0<dist u b^2+z^2:=by positivity
 have C:dist a b≠0:=(dist_pos.mpr hab).ne'
 field_simp [A.ne',B.ne',C,pi_ne_zero];ring

lemma rho_radial(r:ℝ)(hr:0<r)(s:Sphere 0)(v:E 4):rho (joinM 0 (r • (s:E (aux 0)),v))=r^2:=by
 rw [rho_join,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp s.property,mul_one]

lemma original_density_fiber{z r:ℝ}(hz:0<z)(hr:0<r)(u v a b:E 4)(s:Sphere 0):
 z^2*r^(aux 0-1)*density z u a b (joinM 0 (r • (s:E (aux 0)),v))=
 (source 3 3 a b (r,v)*(newtonCoeff 0*(z*r)^(charge 0:ℝ)))*(gap 0 z r u v s)^(-(charge 0:ℝ)):=by
 unfold density weightedStar Shadow.tripleRiesz Shadow.distRiesz
 rw [rho_radial r hr s v,distance_pow_sq _ _ dist_nonneg,distance_pow_sq _ _ dist_nonneg,distance_pow_sq _ _ dist_nonneg,
  polar_dist 0 hr hz.le u v s,polar_dist 0 hr (by norm_num) a v s,polar_dist 0 hr (by norm_num) b v s]
 unfold source Extreme.leg Extreme.bulk genK gap
 simp only [zero_pow (by decide:2≠0),zero_add,add_zero,mul_zero,zero_mul,sub_zero,one_mul,Prod.fst,Prod.snd]
 rw [add_comm (r^2) (dist v a^2),add_comm (r^2) (dist v b^2)]
 norm_num [aux,charge,rpow_neg_eq_inv_rpow,div_eq_mul_inv]
 field_simp [hr.ne'] <;>ring

lemma angularized_weighted{z r:ℝ}(hz:0<z)(hr:0<r)(u v a b:E 4):
 z^2*angularized 0 (density z u a b) v r=green 0 z r u v*source 3 3 a b (r,v):=by
 have E:=integral_congr_ae (μ:=angular 0) (Eventually.of_forall (original_density_fiber hz hr u v a b))
 rw [integral_const_mul,integral_const_mul] at E
 unfold angularized radialWeight green
 rw [←mul_assoc,E];ring

/-- The actual BF Green convolution, with absolute integrability and
both normalizable powers from the independent weighted integral. -/
theorem actual_green33{z:ℝ}(hz:0<z)(u:E 4){a b:E 4}(hab:a≠b):
 Integrable (fun P:Point 4=>green 0 z P.1 u P.2*source 3 3 a b P) (halfSpace 4) ∧
 (∫P:Point 4,green 0 z P.1 u P.2*source 3 3 a b P ∂halfSpace 4)=reduced33 a b z u:=by
 have H:=actual_physical_polar_order 0 (density z u a b) (density_meas z u a b) (density_L1 hz u hab) (density_nonneg z u a b)
 have E:∀ᵐ P:Point 4 ∂halfSpace 4,z^2*angularized 0 (density z u a b) P.2 P.1=green 0 z P.1 u P.2*source 3 3 a b P:=by
  filter_upwards [Four.Derivative.positive_height] with P hp
  exact angularized_weighted hz hp u P.2 a b
 refine ⟨(H.1.const_mul _).congr E,?_⟩
 rw [←lifted_response hz u hab]
 unfold response
 rw [H.2,←integral_const_mul];exact integral_congr_ae (E.mono fun _ eq=>eq.symm)

#print axioms lifted_response
#print axioms original_density_fiber
#print axioms actual_green33
end AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted
