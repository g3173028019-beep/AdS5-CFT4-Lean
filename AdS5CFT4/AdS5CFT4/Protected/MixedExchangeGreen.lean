import AdS5CFT4.Protected.MixedExchangePolarOrder

/-! Actual selected mixed scalar AdS5 Green convolution, p=m+2.
The auxiliary sphere average of the unit-flux Newton kernel is
a symmetric Euclidean AdS Green representative. Its convolution
with K2(a) Kp(b) uses the original AdS volume z'^−5 and equals
exactly the preceding independently solved KG particular solution
with ordinary response boundary branch. No global uniqueness or
full IIB interacting 22pp correlator asserted. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange
open Real MeasureTheory Set Filter Metric
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Shadow
open scoped RealInnerProductSpace

def gap(m:ℕ)(z r:ℝ)(u v:E 4)(s:Sphere m):ℝ:=r^2+z^2-2*r*z*(s.val (axisIdx m))+dist v u^2
lemma scalar_axis(m:ℕ)(z:ℝ):EuclideanSpace.single (axisIdx m) z=z • axis m:=by
 ext i;simp [axis,EuclideanSpace.single,PiLp.smul_apply,PiLp.single_apply]
lemma polar_dist(m:ℕ){r z:ℝ}(hr:0<r)(hz:0≤z)(u v:E 4)(s:Sphere m):
 dist (joinM m (r • (s:E (aux m)),v)) (lift m z u)^2=gap m z r u v s:=by
 unfold lift gap
 rw [actual_split_dist,scalar_axis,dist_eq_norm (r • (s:E (aux m))) (z • axis m),norm_sub_sq_real,norm_smul,norm_smul,
   Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_nonneg hz,mem_sphere_zero_iff_norm.mp s.property,axis_norm,
   real_inner_smul_left,real_inner_smul_right]
 have Q : inner ℝ (s:E (aux m)) (axis m) = s.val (axisIdx m) := by
   rw [real_inner_comm];simp [axis,EuclideanSpace.inner_single_left]
 rw [Q];ring
lemma gap_nonneg(m:ℕ){z r:ℝ}(hz:0<z)(hr:0<r)(u v:E 4)(s:Sphere m):0≤gap m z r u v s:=by rw [←polar_dist m hr hz.le u v s];positivity

def green(m:ℕ)(z r:ℝ)(u v:E 4):ℝ:=newtonCoeff m*(z*r)^(charge m:ℝ)*
  (∫s:Sphere m,(gap m z r u v s)^(-(charge m:ℝ)) ∂angular m)
def sourcePair(m:ℕ)(a b:E 4)(P:Point 4):ℝ:=P.1^(-(5:ℝ))*Extreme.leg 2 a P.1 P.2*Extreme.leg (charge m:ℝ) b P.1 P.2
lemma green_symmetric(m:ℕ)(z r:ℝ)(u v:E 4):green m z r u v=green m r z v u:=by
 have Q(s:Sphere m):gap m z r u v s=gap m r z v u s:=by unfold gap;rw [dist_comm v u];ring
 unfold green;simp_rw [Q,mul_comm z r]
lemma distance_pow_sq(d p:ℝ)(hd:0≤d):d^(-2*p)=(d^2)^(-p):=by rw [←Real.rpow_two,←Real.rpow_mul hd];congr 1;ring

lemma radial_powers(m:ℕ){r:ℝ}(hr:0<r):r^(-5:ℝ)*r^(2:ℝ)*r^(charge m:ℝ)*r^(charge m:ℝ)=r^(aux m-1):=by
 rw [←Real.rpow_add hr,←Real.rpow_add hr,←Real.rpow_add hr,←Real.rpow_natCast]
 congr 1
 have H:0<aux m:=by unfold aux;omega
 rw [Nat.cast_sub (by omega:1≤aux m)]
 unfold aux charge;push_cast;ring
lemma actual_density_fiber(m:ℕ){z r:ℝ}(hz:0<z)(hr:0<r)(u v a b:E 4)(s:Sphere m):
 z^(charge m:ℝ)*r^(aux m-1)*density m z u a b (joinM m (r • (s:E (aux m)),v))=
 (sourcePair m a b (r,v)* (newtonCoeff m*(z*r)^(charge m:ℝ)))*(gap m z r u v s)^(-(charge m:ℝ)):=by
 unfold density tripleRiesz distRiesz
 rw [distance_pow_sq _ _ dist_nonneg,distance_pow_sq _ _ dist_nonneg,distance_pow_sq _ _ dist_nonneg,
   polar_dist m hr hz.le u v s,polar_dist m hr (by norm_num) a v s,polar_dist m hr (by norm_num) b v s]
 unfold sourcePair Extreme.leg Extreme.bulk genK gap at *
 simp only [zero_pow (by decide:2≠0),add_zero,mul_zero,zero_mul,sub_zero,one_mul]
 rw [mul_rpow hz.le hr.le,←radial_powers m hr]
 rw [add_comm (r^2) (dist v a^2),add_comm (r^2) (dist v b^2)]
 ring

theorem angularized_green_read(m:ℕ){z r:ℝ}(hz:0<z)(hr:0<r)(u v a b:E 4):
 z^(charge m:ℝ)*angularized m (density m z u a b) v r=green m z r u v*sourcePair m a b (r,v):=by
 have E:=integral_congr_ae (μ:=angular m) (Eventually.of_forall (actual_density_fiber m hz hr u v a b))
 rw [integral_const_mul,integral_const_mul] at E
 unfold angularized radialWeight green
 rw [←mul_assoc,E];ring

lemma density_meas(m:ℕ)(z:ℝ)(u a b:E 4):Measurable (density m z u a b):=by unfold density tripleRiesz distRiesz;fun_prop
lemma density_nonneg(m:ℕ)(z:ℝ)(u a b:E 4)(Y:E (total m)):0≤density m z u a b Y:=by
 unfold density tripleRiesz distRiesz
 exact mul_nonneg (newton_pos m).le (mul_nonneg (mul_nonneg (rpow_nonneg dist_nonneg _) (rpow_nonneg dist_nonneg _)) (rpow_nonneg dist_nonneg _))
theorem actual_bulk_green_convolution(m:ℕ){z:ℝ}(hz:0<z)(u:E 4){a b:E 4}(hab:a≠b):
 Integrable (fun P:Point 4=>green m z P.1 u P.2*sourcePair m a b P) (halfSpace 4) ∧
 (∫P:Point 4,green m z P.1 u P.2*sourcePair m a b P ∂halfSpace 4)=
   AdS5CFT4.Protected.MixedExchange.Bulk.reduced (charge m:ℝ) a b z u:=by
 have H:=actual_physical_polar_order m (density m z u a b) (density_meas m z u a b) (density_L1 m hz u hab) (density_nonneg m z u a b)
 have E:∀ᵐ P:Point 4 ∂halfSpace 4,z^(charge m:ℝ)*angularized m (density m z u a b) P.2 P.1=green m z P.1 u P.2*sourcePair m a b P:=by
  filter_upwards [Four.Derivative.positive_height] with P hp
  exact angularized_green_read m hz hp u P.2 a b
 refine ⟨(H.1.const_mul _).congr E,?_⟩
 rw [←actual_lifted_solution m hz u hab]
 unfold liftedResponse
 rw [H.2,←integral_const_mul];exact integral_congr_ae (E.mono fun _ eq=>eq.symm)
#print axioms actual_density_fiber
#print axioms actual_bulk_green_convolution
end AdS5CFT4.Protected.Witten.MixedExchange
