import AdS5CFT4.Protected.BFWeightedConvolution

/-! Actual six-dimensional weighted star inversion for the BF source
with two extra boundary weights. Inversion centered at a zero-
transverse boundary point cancels the entire moving Jacobian;
the resulting weighted pair is the independently evaluated integral.
No moving-singularity differentiation is used. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted
open Real MeasureTheory Set Filter Metric Finset EuclideanGeometry
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Shadow

lemma rho_join(r:E (aux 0))(u:E 4):rho (joinM 0 (r,u))=‖r‖^2:=by
 unfold rho;rw [EuclideanSpace.real_norm_sq_eq];simp only [join_left]
lemma rho_lift(z:ℝ)(u:E 4):rho (lift 0 z u)=z^2:=by
 unfold lift;rw [rho_join];simp

lemma rho_inversion(b y:V)(hb:rho b=0)(hy:y≠b):rho (inv b y)=rho y*(dist y b)^(-4:ℝ):=by
 unfold rho inv inversion
 simp only [vsub_eq_sub,vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
 simp_rw [rho_zero_coord b hb,sub_zero,add_zero,mul_pow,←mul_sum]
 have H:0<dist y b:=dist_pos.mpr hy
 rw [Real.rpow_neg H.le,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
 field_simp <;>ring

def weightedStar(x a b y:V):ℝ:=rho y*tripleRiesz 2 3 3 x a b y

lemma actual_inverted(x a b y:V)(hb:rho b=0)(hab:a≠b)(hxb:x≠b)(hy:y≠b):
 (1/dist y b^(2*total 0))*weightedStar x a b (inv b y)=
 ((dist x b)^(-4:ℝ)*(dist a b)^(-6:ℝ))*weightedPair (inv b a) (inv b x) y:=by
 have H:=dist_pos.mpr hy
 unfold weightedStar tripleRiesz
 rw [rho_inversion b y hb hy,external_riesz 2 hy hxb,external_riesz 3 hy hab,center_riesz 3 hy]
 have E:1/dist y b^(2*total 0)=(dist y b)^(-12:ℝ):=by
  rw [Real.rpow_neg H.le,show (12:ℝ)=((12:ℕ):ℝ) by norm_num,Real.rpow_natCast,one_div]
  rfl
 rw [E]
 norm_num only [show (-(2:ℝ)*2)=-4 by norm_num,show (2:ℝ)*2=4 by norm_num,show (-(2:ℝ)*3)=-6 by norm_num,show (2:ℝ)*3=6 by norm_num]
 unfold weightedPair pairRiesz
 rw [riesz_dist,riesz_dist]
 calc _=((dist x b)^(-4:ℝ)*(dist a b)^(-6:ℝ))*
     ((dist y b)^(-12:ℝ)*(dist y b)^(-4:ℝ)*(dist y b)^(4:ℝ)*(dist y b)^(6:ℝ)*(dist y b)^(6:ℝ))*
     (rho y*(distRiesz 3 (inv b a) y*distRiesz 2 (inv b x) y)):=by ring
      _=_:=by rw [←Real.rpow_add H,←Real.rpow_add H,←Real.rpow_add H,←Real.rpow_add H,show (-12:ℝ)+(-4)+4+6+6=0 by norm_num,rpow_zero,mul_one]

/-- True weighted six-dimensional star integral. This is the distinct
Δ=2, external (3,3) case, where simple unweighted uniqueness fails. -/
theorem actual_weighted_star(x a b:V)(ha:rho a=0)(hb:rho b=0)(hab:a≠b)(hxa:x≠a)(hxb:x≠b):
 (∫y:V,weightedStar x a b y)=π^3/4*(1/(dist a b^4*dist x a^2*dist x b^2)+rho x/(dist a b^2*dist x a^4*dist x b^4)):=by
 have Ha:rho (inv b a)=0:=by rw [rho_inversion b a hb hab,ha,zero_mul]
 have Hax:inv b a≠inv b x:=(inversion_injective b one_ne_zero).ne hxa.symm
 rw [inversion_pull b]
 have E:∀ᵐ y:V ∂volume,(1/dist y b^(2*total 0))*weightedStar x a b (inv b y)=((dist x b)^(-4:ℝ)*(dist a b)^(-6:ℝ))*weightedPair (inv b a) (inv b x) y:=by
  filter_upwards [volume.ae_ne b] with y hy using actual_inverted x a b y hb hab hxb hy
 rw [integral_congr_ae E,integral_const_mul,actual_weighted_pair Ha Hax,rho_inversion b x hb hxb,dist_inversion_inversion hab hxb]
 rw [dist_comm a x]
 norm_num [rpow_neg_eq_inv_rpow,div_eq_mul_inv]
 have A:dist a b≠0:=(dist_pos.mpr hab).ne'
 have B:dist x b≠0:=(dist_pos.mpr hxb).ne'
 have C:dist x a≠0:=(dist_pos.mpr hxa).ne'
 field_simp [A,B,C] <;>ring

lemma weighted_star_L1(x a b:V)(ha:rho a=0)(hb:rho b=0)(hab:a≠b)(hxa:x≠a)(hxb:x≠b):Integrable (weightedStar x a b):=by
 apply Integrable.of_integral_ne_zero
 rw [actual_weighted_star x a b ha hb hab hxa hxb]
 have A:=dist_pos.mpr hab;have B:=dist_pos.mpr hxb;have C:=dist_pos.mpr hxa
 have D:=rho_nonneg x
 positivity

#print axioms rho_inversion
#print axioms actual_inverted
#print axioms actual_weighted_star
#print axioms weighted_star_L1
end AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted
