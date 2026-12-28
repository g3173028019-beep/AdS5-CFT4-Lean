import AdS5CFT4.Perturbative.FluxTubeTwistorCrossRatios

/-! Selected real azimuth in BSV (156),(157). Rephase only the
two bottom twistors by e^{iφ/2}, which cancels in actual cross
ratios. Compute the four genuine u₃ brackets at arbitrary unit
phase, and use the source's u₁/u₂ relations to read the angular
Gram invariant. Not a full proof of general twistor geometry. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Heptagon
open Matrix Real
open scoped Matrix

def zPhase(φ:ℝ):ℂ:=Complex.exp (Complex.I*(φ:ℂ))
def azD(a b φ:ℝ):ℝ:=1+a^2+2*a*b*cos φ+b^2
def phaseZ(a b z:ℂ):Matrix (Fin 7) (Fin 4) ℂ:=
  !![0,0,0,0;a,0,z/b,b*z;1,0,0,0;-1,0,0,1;0,1,-1,1;0,1,0,0;0,a⁻¹,z/b,0]
def azBracket(a b z:ℂ)(i j k l:Fin 7):ℂ:=
  Matrix.det (fun r s:Fin 4=>![phaseZ a b z i,phaseZ a b z j,phaseZ a b z k,phaseZ a b z l] r s)

def halfPhase(φ:ℝ):ℂ:=Complex.exp (Complex.I*(φ:ℂ)/2)
def originalCharged(a b h:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
  !![0,a⁻¹*h⁻¹,h/b,0;a*h⁻¹,0,h/b,b*h;-1,0,0,1;0,1,-1,1]

theorem actual_half_phase(φ:ℝ):(halfPhase φ)^2=zPhase φ:=by
  unfold halfPhase zPhase;rw [pow_two,←Complex.exp_add];congr 1;ring

theorem actual_rephase_det {a b h:ℂ}(H:h≠0):
    azBracket a b (h^2) 6 1 3 4=h^2*(originalCharged a b h).det:=by
  have E:(fun r s:Fin 4=>![phaseZ a b (h^2) 6,phaseZ a b (h^2) 1,
      phaseZ a b (h^2) 3,phaseZ a b (h^2) 4] r s)=
      Matrix.diagonal ![h,h,1,1]*originalCharged a b h:=by
    ext i j;fin_cases i <;>fin_cases j <;>
      norm_num [phaseZ,originalCharged,Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_succ,H] <;>
      field_simp [H] <;>ring
  unfold azBracket;rw [E,Matrix.det_mul,Matrix.det_diagonal]
  simp [Fin.prod_univ_succ,pow_two]

theorem azB2361(a b z:ℂ):azBracket a b z 2 3 6 1=z/(a*b):=by
  change (!![1,0,0,0;-1,0,0,1;0,a⁻¹,z/b,0;a,0,z/b,b*z]:Matrix (Fin 4) (Fin 4) ℂ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;> ring

theorem azB3456(a b z:ℂ):azBracket a b z 3 4 5 6= -z/b:=by
  change (!![-1,0,0,1;0,1,-1,1;0,1,0,0;0,a⁻¹,z/b,0]:Matrix (Fin 4) (Fin 4) ℂ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;> ring

theorem azB2356(a b z:ℂ):azBracket a b z 2 3 5 6=z/b:=by
  change (!![1,0,0,0;-1,0,0,1;0,1,0,0;0,a⁻¹,z/b,0]:Matrix (Fin 4) (Fin 4) ℂ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;> ring

theorem azB6134 {a b z:ℂ}(A:a≠0)(B:b≠0)(Z:z≠0):
    azBracket a b z 6 1 3 4= -z*(1+a^2+a*b*(z+z⁻¹)+b^2)/(a*b):=by
  change (!![0,a⁻¹,z/b,0;a,0,z/b,b*z;-1,0,0,1;0,1,-1,1]:Matrix (Fin 4) (Fin 4) ℂ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply]
  field_simp [A,B,Z] <;>ring

theorem phase_pair(φ:ℝ):zPhase φ+(zPhase φ)⁻¹=(2*cos φ:ℝ):=by
  unfold zPhase
  rw [←Complex.exp_neg,show -(Complex.I*(φ:ℂ))=Complex.I*((-φ:ℝ):ℂ) by push_cast;ring,
    mul_comm Complex.I,Complex.exp_mul_I,mul_comm Complex.I,Complex.exp_mul_I]
  rw [←Complex.ofReal_cos,←Complex.ofReal_sin,←Complex.ofReal_cos,←Complex.ofReal_sin,cos_neg,sin_neg]
  push_cast;ring

theorem azD_pos(a b φ:ℝ):0<azD a b φ:=by
  unfold azD
  have H:0≤(a+b*cos φ)^2+(b*sin φ)^2:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith [sin_sq_add_cos_sq φ,congrArg (fun t:ℝ=>b^2*t) (sin_sq_add_cos_sq φ)]

theorem actual_azDet {a b:ℝ}(A:0<a)(B:0<b)(φ:ℝ):
    azBracket (a:ℂ) (b:ℂ) (zPhase φ) 6 1 3 4= -zPhase φ*(azD a b φ:ℂ)/((a:ℂ)*b):=by
  rw [azB6134 (z:=zPhase φ) (Complex.ofReal_ne_zero.mpr A.ne') (Complex.ofReal_ne_zero.mpr B.ne') (Complex.exp_ne_zero _),phase_pair]
  unfold azD;push_cast;ring

theorem actual_az_u3 {a b:ℝ}(A:0<a)(B:0<b)(φ:ℝ):
    azBracket a b (zPhase φ) 2 3 6 1*azBracket a b (zPhase φ) 3 4 5 6/
      (azBracket a b (zPhase φ) 2 3 5 6*azBracket a b (zPhase φ) 6 1 3 4)=(1/azD a b φ:ℝ):=by
  rw [azB2361,azB3456,azB2356,actual_azDet A B]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr A.ne',Complex.ofReal_ne_zero.mpr B.ne',
    show zPhase φ≠0 from Complex.exp_ne_zero _,Complex.ofReal_ne_zero.mpr (azD_pos a b φ).ne']
  <;>ring

theorem actual_az_tree_ratio {a b:ℝ}(A:0<a)(B:0<b)(φ:ℝ):
    -zPhase φ/azBracket a b (zPhase φ) 6 1 3 4=(a*b/azD a b φ:ℝ):=by
  rw [actual_azDet A B]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr A.ne',Complex.ofReal_ne_zero.mpr B.ne',
    show zPhase φ≠0 from Complex.exp_ne_zero _,Complex.ofReal_ne_zero.mpr (azD_pos a b φ).ne']
  <;>ring

/-- The source's two additional relations u₂=b²/(1+b²) and
u₁=a² u₃/(1+b²) are used in this selected readout. -/
theorem angular_Gram(a b φ:ℝ):
    let U3:=1/azD a b φ
    let U2:=b^2/(1+b^2)
    let U1:=a^2*U3/(1+b^2)
    (1-U1-U2-U3)^2-4*U1*U2*U3=
      -4*a^2*b^2*sin φ^2/((1+b^2)^2*(azD a b φ)^2):=by
  dsimp
  field_simp [show 1+b^2≠0 by positivity,(azD_pos a b φ).ne']
  unfold azD
  nlinarith only [congrArg (fun x:ℝ=>4*a^2*b^2*x) (sin_sq_add_cos_sq φ)]

#print axioms actual_az_u3
theorem original_az_tree_ratio {a b:ℝ}(A:0<a)(B:0<b)(φ:ℝ):
    (-(originalCharged a b (halfPhase φ)).det)⁻¹=(a*b/azD a b φ:ℝ):=by
  have E:=actual_az_tree_ratio A B φ
  rw [←actual_half_phase φ,actual_rephase_det (h:=halfPhase φ) (Complex.exp_ne_zero _)] at E
  have H:(halfPhase φ)^2≠0:=pow_ne_zero _ (Complex.exp_ne_zero _)
  have K:-(halfPhase φ)^2/((halfPhase φ)^2*(originalCharged (a:ℂ) (b:ℂ) (halfPhase φ)).det)=
      (-(originalCharged (a:ℂ) (b:ℂ) (halfPhase φ)).det)⁻¹:=by
    rw [div_eq_mul_inv,mul_inv,←mul_assoc,neg_mul,mul_inv_cancel₀ H,neg_one_mul,neg_inv]
  rw [K] at E
  exact E

#print axioms actual_az_tree_ratio
#print axioms original_az_tree_ratio
#print axioms angular_Gram
end AdS5CFT4.Perturbative.FluxTube.Heptagon
