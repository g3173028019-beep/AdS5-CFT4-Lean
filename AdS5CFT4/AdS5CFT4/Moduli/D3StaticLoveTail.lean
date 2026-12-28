import AdS5CFT4.Moduli.D3StaticLoveUnique
/-! Source/response readout: exact growing polynomial of degree
ℓ=4n in the asymptotically flat physical radius, with no
independent r^(−ℓ−4) branch. The normalization is its nonzero
leading coefficient, not a fitted response. Literature comparison:
Charalambous, Dubovsky, Ivanov arXiv:2502.02694,
eq. (4.42), section 4.3 and eq. (4.67) for p≥2 non-dilatonic branes. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.StaticLove
open Polynomial Filter Set
open scoped Topology

def radialCoordinate(B:ℝ):ℝ[X]:=C B⁻¹*X^4-1
def physicalPolynomial(n:ℕ)(B:ℝ):ℝ[X]:=(poly n).comp (radialCoordinate B)

theorem radial_coordinate_degree {B:ℝ}(bp:0<B):(radialCoordinate B).natDegree=4:=by
  unfold radialCoordinate
  have h:(C B⁻¹*X^4:ℝ[X]).natDegree=4:=natDegree_C_mul_X_pow 4 _ (inv_ne_zero bp.ne')
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h,natDegree_one];norm_num),h]

theorem actual_radial_coordinate {B:ℝ}(r:ℝ):
    (radialCoordinate B).eval r=z B r:=by
  rw [radialCoordinate,eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_one,z,div_eq_mul_inv]
  ring

theorem actual_radial_leading {B:ℝ}(bp:0<B):(radialCoordinate B).leadingCoeff=B⁻¹:=by
  unfold leadingCoeff
  rw [radial_coordinate_degree bp]
  rw [radialCoordinate,coeff_sub,coeff_C_mul_X_pow,if_pos rfl,coeff_one]
  norm_num

theorem actual_physical_degree(n:ℕ){B:ℝ}(bp:0<B):
    (physicalPolynomial n B).natDegree=4*n:=by
  rw [physicalPolynomial,natDegree_comp,poly_natDegree,radial_coordinate_degree bp]
  omega

def leadingAmplitude(n:ℕ)(B:ℝ):ℝ:=a n n*(B⁻¹)^n

theorem actual_leading_amplitude(n:ℕ){B:ℝ}(bp:0<B):
    (physicalPolynomial n B).leadingCoeff=leadingAmplitude n B:=by
  rw [physicalPolynomial,leadingCoeff_comp (by rw [radial_coordinate_degree bp];decide),
    actual_radial_leading bp,poly_natDegree,leadingCoeff,poly_natDegree,polyCoeff]
  rfl

theorem actual_amplitude_positive(n:ℕ){B:ℝ}(bp:0<B):0<leadingAmplitude n B:=by
  unfold leadingAmplitude
  positivity [a_positive n n le_rfl]

theorem actual_physical_mode(n:ℕ)(B r:ℝ):
    (physicalPolynomial n B).eval r=staticMode n B r:=by
  rw [physicalPolynomial,eval_comp,actual_radial_coordinate];rfl

def sourcePolynomial(n:ℕ)(B:ℝ):ℝ[X]:=C (leadingAmplitude n B)⁻¹*physicalPolynomial n B

theorem source_leading_one(n:ℕ){B:ℝ}(bp:0<B):(sourcePolynomial n B).leadingCoeff=1:=by
  have nz:leadingAmplitude n B≠0:=(actual_amplitude_positive n bp).ne'
  rw [sourcePolynomial,leadingCoeff_mul,leadingCoeff_C,actual_leading_amplitude n bp,inv_mul_cancel₀ nz]

theorem physical_source_degree(n:ℕ){B:ℝ}(bp:0<B):(sourcePolynomial n B).natDegree=4*n:=by
  rw [sourcePolynomial,natDegree_C_mul (inv_ne_zero (actual_amplitude_positive n bp).ne'),
    actual_physical_degree n bp]

theorem regular_static_no_response(n:ℕ){h:ℝ}(hp:0<h)(u v:ℝ→ℝ)
    (uc:ContinuousAt u h)(vc:ContinuousAt v h)
    (hu:∀r>h,HasDerivAt u (v r) r)
    (flux:∀r>h,HasDerivAt (fun r=>p (h^4) r*v r) (16*r^3*((n:ℝ)*(n+1))*u r) r)
    (normalized:u h*leadingAmplitude n (h^4)=1):
    Tendsto (fun r=>r^(4*n+4)*(u r-(sourcePolynomial n (h^4)).eval r)) atTop (𝓝 0):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop h] with r hr
  rw [regular_solution_unique n hp u v uc vc hu flux hr,sourcePolynomial,eval_mul,eval_C,
    actual_physical_mode]
  have H:u h=(leadingAmplitude n (h^4))⁻¹:=by
    field_simp [(actual_amplitude_positive n (pow_pos hp 4)).ne']
    exact normalized
  rw [H,sub_self,mul_zero]

#print axioms actual_physical_degree
#print axioms actual_leading_amplitude
#print axioms source_leading_one
#print axioms regular_static_no_response
end AdS5CFT4.Moduli.FullBlackD3.StaticLove
