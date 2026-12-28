import AdS5CFT4.SUSY.ShortRecombineActions

/-! Actual positive radial Gram relations for the approaching
semishort wall. A nonzero normalized descendant becomes
highest in the norm sense as the excess weight tends to zero.
This does not claim a limiting Hilbert representation exists,
or infer the entire interacting N=4 recombination character. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open scoped InnerProductSpace
open Complex
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}{R:Rep side V}{v:V}{k j:ℝ}(p:Primary R v k j)
include p

theorem second_norm_general:‖secondDesc R v‖^2=(k+j)*gapEps k j*‖v‖^2:=by
 have E:=R.adjQ 0 (Q R 1 v) (secondDesc R v)
 change inner ℂ (secondDesc R v) (secondDesc R v)=
  inner ℂ (Q R 1 v) (S R 0 (secondDesc R v)) at E
 rw [second_s0 p,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
   inner_self_eq_norm_sq_to_K,cross_Q p] at E
 have H:=congrArg Complex.re E
 simp [Complex.mul_re,pow_two] at H
 change ‖Q R 0 (Q R 1 v)‖*‖Q R 0 (Q R 1 v)‖ = _ at H
 have Z:‖secondDesc R v‖^2=(k+j-1)*‖Q R 1 v‖^2-2*j*‖v‖^2:=by
  simpa [secondDesc,pow_two] using H
 rw [Z,norm_Q1 p,gapEps];ring

omit p
lemma norm_real_smul_sq(c:ℝ)(w:V):
 ‖(c:ℂ) • w‖^2=c^2*‖w‖^2:=by
 rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
include p

/-- Spinful case: exact lowering-charge strength of the
would-be secondary highest state, before any normalization. -/
theorem low_supernorm:
 ‖S R 0 (lowDesc R v j)‖^2+‖S R 1 (lowDesc R v j)‖^2=
 gapEps k j*‖lowDesc R v j‖^2:=by
 rw [low_s0 p,low_s1 p,←Complex.ofReal_neg,norm_real_smul_sq,norm_real_smul_sq,norm_L p,low_norm p,gapEps]
 ring
theorem low_Q0_norm:
 ‖Q R 0 (lowDesc R v j)‖^2=(2*j)^2*(k+j)*gapEps k j*‖v‖^2:=by
 rw [Q0_low,norm_real_smul_sq,second_norm_general p];ring

/-- Spin-zero case: the first non-BPS null is a second
descendant and the normalized strength is twice the
excess k−1. Both additional Q actions vanish identically. -/
theorem scalar_supernorm(hj:j=0):
 ‖S R 0 (secondDesc R v)‖^2+‖S R 1 (secondDesc R v)‖^2=
 2*(k-1)*‖secondDesc R v‖^2:=by
 rw [second_s0 p,L_scalar p hj,map_zero,sub_zero,second_s1 p]
 rw [←Complex.ofReal_neg,norm_real_smul_sq,norm_real_smul_sq,norm_Q1 p,norm_Q0 p,second_norm_general p,hj]
 unfold gapEps
 ring

lemma low_nonzero(hv:v≠0)(hj:0<j)(he:0<gapEps k j):lowDesc R v j≠0:=by
 have E:=low_norm p
 change ‖lowDesc R v j‖^2=2*j*(2*j+1)*gapEps k j*‖v‖^2 at E
 have H:0<2*j*(2*j+1)*gapEps k j*‖v‖^2:=by
  have P:=norm_pos_iff.mpr hv
  positivity
 intro Z
 rw [Z,norm_zero] at E
 nlinarith
lemma scalar_second_nonzero(hv:v≠0)(hj:j=0)(he:1<k):secondDesc R v≠0:=by
 have E:=second_norm_general p
 rw [hj,gapEps,add_zero,sub_zero] at E
 have H:0<k*(k-1)*‖v‖^2:=by
  have P:=norm_pos_iff.mpr hv
  have hk:0<k:=by linarith
  have e:0<k-1:=by linarith
  positivity
 intro Z
 rw [Z,norm_zero] at E
 nlinarith

omit p
/-- Unit-normalize a nonzero actual Hilbert vector, not a
formal basis element of a character. -/
def unitize(w:V):V:=((‖w‖⁻¹:ℝ):ℂ) • w
lemma unitized_norm {w:V}(h:w≠0):‖unitize w‖=1:=by
 unfold unitize
 rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
lemma unitized_action(F:Module.End ℂ V)(w:V):
 ‖F (unitize w)‖^2=(‖w‖^2)⁻¹*‖F w‖^2:=by
 unfold unitize
 rw [map_smul,norm_real_smul_sq,inv_pow]
include p

theorem low_unitized_SUP(hv:v≠0)(hj:0<j)(he:0<gapEps k j):
 ‖unitize (lowDesc R v j)‖=1∧
 ‖S R 0 (unitize (lowDesc R v j))‖^2+‖S R 1 (unitize (lowDesc R v j))‖^2=gapEps k j:=by
 have H:=low_nonzero p hv hj he
 refine ⟨unitized_norm H,?_⟩
 rw [unitized_action,unitized_action,←mul_add,low_supernorm p]
 field_simp [norm_ne_zero_iff.mpr H]

theorem scalar_unitized_SUP(hv:v≠0)(hj:j=0)(he:1<k):
 ‖unitize (secondDesc R v)‖=1∧
 ‖S R 0 (unitize (secondDesc R v))‖^2+‖S R 1 (unitize (secondDesc R v))‖^2=2*(k-1):=by
 have H:=scalar_second_nonzero p hv hj he
 refine ⟨unitized_norm H,?_⟩
 rw [unitized_action,unitized_action,←mul_add,scalar_supernorm p hj]
 field_simp [norm_ne_zero_iff.mpr H]

/-- Exact local threshold zero-vectors in the supplied
positive radial representation. They are not declared
nonzero at the threshold or divided by zero. -/
theorem all_second_threshold(h:k=j+1):
 secondDesc R v=0:=by
 have E:=second_norm_general p
 rw [h,gapEps] at E
 have Z:‖secondDesc R v‖^2=0:=by rw [E];ring
 exact norm_eq_zero.mp (by nlinarith [norm_nonneg (secondDesc R v),Z])

#print axioms second_norm_general
#print axioms low_supernorm
#print axioms low_Q0_norm
#print axioms low_unitized_SUP
#print axioms scalar_unitized_SUP
#print axioms all_second_threshold
end AdS5CFT4.SUSY.Super.Gap
