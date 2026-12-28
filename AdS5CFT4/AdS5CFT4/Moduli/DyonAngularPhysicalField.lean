import AdS5CFT4.Moduli.DyonAngularRadialMoment
/-! Actual static Maxwell Coulomb fields in three Cartesian
coordinates. Both canonical E and B are the negative gradient
of the same normalized Coulomb Green potential with their own
source strength. All coordinate angular-momentum components
are computed from real vector cross products. -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonAngular
open Real Finset
open scoped BigOperators

def dot3(x y:V):ℝ:=∑i:I,x i*y i
def cross3(x y:V):V:=WithLp.toLp 2 ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]
def displacementAxis(d:ℝ):V:=WithLp.toLp 2 ![0,0,d]
def coulomb(q:ℝ)(p x:V):ℝ:=q/(4*π*‖x-p‖)
def radialField(q:ℝ)(p x:V):V:= (q/(4*π*‖x-p‖^3)) • (x-p)

theorem normSq_line_jet(w v:V):
    HasDerivAt (fun s:ℝ=>‖w+s • v‖^2) (2*dot3 w v) 0:=by
  have J(i:I):HasDerivAt (fun s:ℝ=>(w i+s*v i)^2) (2*w i*v i) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (w i)).fun_pow 2
  have H:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>J i)
  convert H using 1
  · funext s
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  · unfold dot3
    rw [mul_sum];apply sum_congr rfl;intro i _;ring

theorem actual_norm_jet(w v:V)(h:w≠0):
    HasDerivAt (fun s:ℝ=>‖w+s • v‖) (dot3 w v/‖w‖) 0:=by
  have p:0<‖w‖:=norm_pos_iff.mpr h
  have H:HasDerivAt (fun s:ℝ=>sqrt (‖w+s • v‖^2))
      ((2*dot3 w v)/(2*sqrt (‖w+(0:ℝ) • v‖^2))) 0:=
    (normSq_line_jet w v).sqrt (by simp [p.ne'])
  simp only [zero_smul,add_zero,sqrt_sq (norm_nonneg _)] at H
  convert H using 1
  field_simp [p.ne']

theorem actual_coulomb_gradient(q:ℝ)(p x v:V)(h:x≠p):
    HasDerivAt (fun s:ℝ=>coulomb q p (x+s • v)) (-dot3 (radialField q p x) v) 0:=by
  have nz:x-p≠0:=sub_ne_zero.mpr h
  have pp:0<‖x-p‖:=norm_pos_iff.mpr nz
  have J:HasDerivAt (fun s:ℝ=>‖x+s • v-p‖) (dot3 (x-p) v/‖x-p‖) 0:=by
    convert actual_norm_jet (x-p) v nz using 1
    funext s;congr 1;abel
  have K:= (hasDerivAt_const (0:ℝ) q).div (J.const_mul (4*π))
    (by simp;positivity:4*π*‖x+(0:ℝ) • v-p‖≠0)
  change HasDerivAt (fun s:ℝ=>q/(4*π*‖x+s • v-p‖)) _ 0
  apply K.congr_deriv
  have E:dot3 (radialField q p x) v=(q/(4*π*‖x-p‖^3))*dot3 (x-p) v:=by
    unfold dot3 radialField
    simp only [PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply sum_congr rfl;intro i _;ring
  rw [E]
  simp only [zero_smul,add_zero,zero_mul,zero_sub]
  field_simp [pp.ne',Real.pi_ne_zero]

def electric(e1 e2 d:ℝ)(x:V):V:=radialField e1 0 x+radialField e2 (displacementAxis d) x
def magnetic(g1 g2 d:ℝ)(x:V):V:=radialField g1 0 x+radialField g2 (displacementAxis d) x
def angularDensity(e1 e2 g1 g2 d:ℝ)(x:V):V:=cross3 x (cross3 (electric e1 e2 d x) (magnetic g1 g2 d x))

def denominator(d:ℝ)(x:V):ℝ:=‖x‖^3*‖x-displacementAxis d‖^3
def physicalPairFactor(e1 e2 g1 g2 d:ℝ)(x:V):ℝ:=
  d*(e1*g2-e2*g1)/((4*π)^2*denominator d x)

theorem actual_angular_density(e1 e2 g1 g2 d:ℝ)(x:V):
    angularDensity e1 e2 g1 g2 d x=
      physicalPairFactor e1 e2 g1 g2 d x • WithLp.toLp 2 ![-x 0*x 2,-x 1*x 2,rho x]:=by
  ext i
  fin_cases i <;>
    simp [angularDensity,cross3,electric,magnetic,radialField,physicalPairFactor,denominator,
      rho,displacementAxis,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul,
      div_eq_mul_inv] <;>
    ring

#print axioms actual_coulomb_gradient
#print axioms actual_angular_density
end AdS5CFT4.Moduli.DyonAngular
