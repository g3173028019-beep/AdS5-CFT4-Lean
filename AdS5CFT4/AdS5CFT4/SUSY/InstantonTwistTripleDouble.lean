import AdS5CFT4.SUSY.InstantonTwistTripleAtomic
import AdS5CFT4.SUSY.InstantonTwistTripleBinomial
/-! Actual two contour projection of Eq.(4.18) at fixed
instanton moduli. Expand the genuine numerator and use
the actual contour integrability of every Laurent atom,
not a formal contour deformation across singular moduli. -/
noncomputable section
namespace AdS5CFT4.SUSY.InstantonTwist
open Finset Metric Set Complex
open scoped Topology

def rayKernel(A B:ℂ)(S:ℕ)(z w:ℂ):ℂ:=
 (z-w)^(S+2)*z^(-((S+1:ℕ):ℤ))*w^(-((S+1:ℕ):ℤ))*tripleBase A B z*tripleBase A B w
lemma rayKernel_original(A B:ℂ)(S:ℕ)(z w:ℂ):
 rayKernel A B S z w=(z-w)^(S+2)/(z*w)^(S+1)*tripleBase A B z*tripleBase A B w:=by
 unfold rayKernel
 rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,mul_pow,div_eq_mul_inv,mul_inv_rev]
 ring
def rayNumerCoeff(S k:ℕ):ℂ:=(-1:ℂ)^k*((S+2).choose k:ℂ)
lemma ray_numer_expand(S:ℕ)(z w:ℂ):
 (z-w)^(S+2)=∑k∈range (S+3),rayNumerCoeff S k*z^(S+2-k)*w^k:=by
 rw [sub_eq_add_neg,add_comm z _,add_pow]
 apply sum_congr rfl
 intro k hk
 unfold rayNumerCoeff
 rw [←neg_one_mul w,mul_pow]
 ring
lemma ray_kernel_expand(A B:ℂ)(S:ℕ)(z w:ℂ)(hz:z≠0)(hw:w≠0):
 rayKernel A B S z w=∑k∈range (S+3),
   rayNumerCoeff S k*rayAtom A B (1-(k:ℤ)) z*rayAtom A B ((k:ℤ)-S-1) w:=by
 rw [rayKernel,ray_numer_expand]
 simp only [sum_mul]
 apply sum_congr rfl
 intro k hk
 have H:k≤S+2:=by simp at hk;omega
 have E:z^(S+2-k)*z^(-((S+1:ℕ):ℤ))=z^(1-(k:ℤ)):=by
   rw [←zpow_natCast,←zpow_add₀ hz]
   congr 1
   omega
 have F:w^k*w^(-((S+1:ℕ):ℤ))=w^((k:ℤ)-S-1):=by
   rw [←zpow_natCast,←zpow_add₀ hw]
   congr 1
   omega
 unfold rayAtom
 calc _=rayNumerCoeff S k*(z^(S+2-k)*z^(-((S+1:ℕ):ℤ)))*tripleBase A B z*
        (w^k*w^(-((S+1:ℕ):ℤ)))*tripleBase A B w:=by ring
      _=_:=by rw [E,F];ring

def rayRawIntegral(A B:ℂ)(R:ℝ)(k:ℤ):ℂ:=∮ z in C(0,R),rayAtom A B k z
def rayFolded(A B:ℂ)(R:ℝ)(S:ℕ):ℂ:=
 circleUnit⁻¹*circleUnit⁻¹*(∮ z in C(0,R),∮ w in C(0,R),rayKernel A B S z w)
theorem ray_folded_expand(A B:ℂ)(R:ℝ)(S:ℕ)(hR:0<R)
    (h:∀z∈closedBall (0:ℂ) R,A-B*z≠0):
 (∮ z in C(0,R),∮ w in C(0,R),rayKernel A B S z w)=
 ∑k∈range (S+3),rayNumerCoeff S k*rayRawIntegral A B R (1-(k:ℤ))*rayRawIntegral A B R ((k:ℤ)-S-1):=by
 have H(z:ℂ)(hz:z∈sphere (0:ℂ) R):
   (∮ w in C(0,R),rayKernel A B S z w)=
   ∑k∈range (S+3),rayNumerCoeff S k*rayAtom A B (1-(k:ℤ)) z*rayRawIntegral A B R ((k:ℤ)-S-1):=by
   have T:∀k∈range (S+3),CircleIntegrable
       (fun w=>rayNumerCoeff S k*rayAtom A B (1-(k:ℤ)) z*rayAtom A B ((k:ℤ)-S-1) w) 0 R:=by
     intro k hk
     exact (continuousOn_const.mul (rayAtom_cont A B R _ hR h)).circleIntegrable hR.le
   calc
    _=(∮ w in C(0,R),∑k∈range (S+3),rayNumerCoeff S k*rayAtom A B (1-(k:ℤ)) z*rayAtom A B ((k:ℤ)-S-1) w):=by
      apply circleIntegral.integral_congr hR.le
      intro w hw
      exact ray_kernel_expand A B S z w (ray_sphere_ne R hR z hz) (ray_sphere_ne R hR w hw)
    _=_:=by
      rw [circleIntegral.integral_fun_sum T]
      apply sum_congr rfl;intro k hk
      rw [circleIntegral.integral_const_mul]
      rfl
 have J:∀k∈range (S+3),CircleIntegrable
    (fun z=>rayNumerCoeff S k*rayRawIntegral A B R ((k:ℤ)-S-1)*rayAtom A B (1-(k:ℤ)) z) 0 R:=by
   intro k hk
   exact (continuousOn_const.mul (rayAtom_cont A B R _ hR h)).circleIntegrable hR.le
 calc
   _=(∮ z in C(0,R),∑k∈range (S+3),rayNumerCoeff S k*rayRawIntegral A B R ((k:ℤ)-S-1)*rayAtom A B (1-(k:ℤ)) z):=by
     apply circleIntegral.integral_congr hR.le
     intro z hz
     change (∮ w in C(0,R),rayKernel A B S z w)=
       ∑k∈range (S+3),rayNumerCoeff S k*rayRawIntegral A B R ((k:ℤ)-S-1)*rayAtom A B (1-(k:ℤ)) z
     rw [H z hz]
     apply sum_congr rfl;intro k hk;ring
   _=_:=by
     rw [circleIntegral.integral_fun_sum J]
     apply sum_congr rfl;intro k hk
     rw [circleIntegral.integral_const_mul]
     unfold rayRawIntegral
     ring

theorem actual_instanton_light_ray_projection(A B:ℂ)(R:ℝ)(S:ℕ)(hR:0<R)
    (h:∀z∈closedBall (0:ℂ) R,A-B*z≠0):
 rayFolded A B R S=if S=2 then 6/A^6 else 0:=by
 rw [rayFolded,ray_folded_expand A B R S hR h,mul_sum]
 have E(k:ℕ)(hk:k∈range (S+3)):
   circleUnit⁻¹*circleUnit⁻¹*(rayNumerCoeff S k*rayRawIntegral A B R (1-(k:ℤ))*rayRawIntegral A B R ((k:ℤ)-S-1))=
    atomCoeff S k*(B^(S-2)/A^(S+4)):=by
   rw [←rayAtom_pair A B R S k hR h]
   unfold rayNumerCoeff rayRawIntegral rayAtomIntegral rayAtom
   ring
 rw [sum_congr rfl E,←sum_mul]
 change tripleSpinCoeff S*(B^(S-2)/A^(S+4))=_
 rw [actual_triple_spin_coefficient]
 by_cases H:S=2
 · subst S;norm_num [div_eq_mul_inv]
 · simp [H]

#print axioms ray_kernel_expand
#print axioms ray_folded_expand
#print axioms actual_instanton_light_ray_projection
end AdS5CFT4.SUSY.InstantonTwist
