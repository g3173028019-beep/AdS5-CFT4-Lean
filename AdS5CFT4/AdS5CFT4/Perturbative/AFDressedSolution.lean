import AdS5CFT4.Perturbative.AFDressedSource

/-! Actual small-g solution of the selected antiferromagnet
density equation in the nonperturbative-in-the-kernel BCF
class. The physical thermodynamic/no-hole equation is input,
not the discrete finite-chain convergence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AF
open Real MeasureTheory Set Filter BES BES.Cusp
open scoped Topology BoundedContinuousFunction

def afSolve(g:ℝ)(H:contraction g (afKernel g)<1):B:=
  (((inverseUnit g (afKernel g) H)⁻¹:Lˣ):L) (afSource g)

theorem af_equation(g:ℝ)(H:contraction g (afKernel g)<1):
    afSolve g H=afSource g-correction g (afKernel g) (afSolve g H):=by
  have E:(1+correction g (afKernel g))*(((inverseUnit g (afKernel g) H)⁻¹:Lˣ):L)=1:=by
    rw [←inverseUnit_val g (afKernel g) H]
    exact (inverseUnit g (afKernel g) H).mul_inv
  have J:=congrArg (fun A:L=>A (afSource g)) E
  simp only [mul_apply_eq_comp,add_apply,one_apply_eq_self] at J
  change afSolve g H+correction g (afKernel g) (afSolve g H)=afSource g at J
  exact eq_sub_iff_add_eq.mpr J

theorem af_unique(g:ℝ)(H:contraction g (afKernel g)<1)(f:B)
    (F:f=afSource g-correction g (afKernel g) f):f=afSolve g H:=by
  have S:=af_equation g H
  have D:f-afSolve g H= -(correction g (afKernel g) (f-afSolve g H)):=by
    calc f-afSolve g H=(afSource g-correction g (afKernel g) f)-(afSource g-correction g (afKernel g) (afSolve g H)):=by rw [←F,←S]
         _=-(correction g (afKernel g) (f-afSolve g H)):=by rw [map_sub];abel
  have N:‖f-afSolve g H‖≤contraction g (afKernel g)*‖f-afSolve g H‖:=by
    calc _=‖correction g (afKernel g) (f-afSolve g H)‖:=by simpa only [norm_neg] using congrArg norm D
         _≤‖correction g (afKernel g)‖*‖f-afSolve g H‖:=ContinuousLinearMap.le_opNorm _ _
         _≤_:=mul_le_mul_of_nonneg_right (correction_bound _ _) (norm_nonneg _)
  have Z:‖f-afSolve g H‖=0:=by
    by_contra C
    have P:0<‖f-afSolve g H‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm C)
    have W:=mul_lt_mul_of_pos_right H P
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp Z)

theorem af_solve_norm(g:ℝ)(H:contraction g (afKernel g)<1):
    ‖afSolve g H‖≤1/(1-contraction g (afKernel g)):=by
  have E:‖afSolve g H‖≤1+contraction g (afKernel g)*‖afSolve g H‖:=by
    calc _=‖afSource g-correction g (afKernel g) (afSolve g H)‖:=congrArg norm (af_equation g H)
         _≤‖afSource g‖+‖correction g (afKernel g) (afSolve g H)‖:=norm_sub_le _ _
         _≤_:=add_le_add (afSource_norm g) ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (correction_bound _ _) (norm_nonneg _)))
  apply (le_div_iff₀ (sub_pos.mpr H)).mpr
  nlinarith

theorem af_solve_delta(g:ℝ)(H:contraction g (afKernel g)<1):
    ‖afSolve g H-afSource g‖≤contraction g (afKernel g)/(1-contraction g (afKernel g)):=by
  have E:afSolve g H-afSource g= -(correction g (afKernel g) (afSolve g H)):=by
    calc
      afSolve g H-afSource g=(afSource g-correction g (afKernel g) (afSolve g H))-afSource g:=
        congrArg (fun f:B=>f-afSource g) (af_equation g H)
      _= _:=by abel
  rw [E,norm_neg]
  have C:0≤contraction g (afKernel g):=by rw [af_contraction];positivity
  calc _≤‖correction g (afKernel g)‖*‖afSolve g H‖:=ContinuousLinearMap.le_opNorm _ _
       _≤contraction g (afKernel g)*(1/(1-contraction g (afKernel g))):=
         mul_le_mul (correction_bound _ _) (af_solve_norm g H) (norm_nonneg _) C
       _=_:=by ring

def density(g:ℝ)(H:contraction g (afKernel g)<1)(t:ℝ):ℝ:=zbar t*afSolve g H t
def bareDensity(g t:ℝ):ℝ:=fermi t*bessel0 (g*t)

theorem density_L1(g:ℝ)(H:contraction g (afKernel g)<1):IntegrableOn (density g H) (Ioi (0:ℝ)):=by
  apply Integrable.congr (thermal_L1 (afSolve g H).continuous.measurable ‖afSolve g H‖ (fun t=>by
    simpa only [Real.norm_eq_abs] using (afSolve g H).norm_coe_le_norm t))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  unfold density
  rw [zbar_actual T]

theorem actual_AF_density(g:ℝ)(H:contraction g (afKernel g)<1)(t:ℝ):
    density g H t=fermi t*(bessel0 (g*t)-4*g^2*t*(∫s in Ioi (0:ℝ),Kd g t s*density g H s)):=by
  have E:=congrArg (fun f:B=>f t) (af_equation g H)
  simp only [afSource_eval,correction,smul_apply,sub_apply,smul_eq_mul,thermalOp_apply,
    thermalApply,afKernel] at E
  have J:(∫s in Ioi (0:ℝ),z s*(reflectF t*Kd g t s*afSolve g H s))=
      reflectF t*(∫s in Ioi (0:ℝ),Kd g t s*density g H s):=by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s S
    change z s*(reflectF t*Kd g t s*afSolve g H s)=reflectF t*(Kd g t s*(zbar s*afSolve g H s))
    rw [zbar_actual S]
    ring
  rw [J] at E
  change zbar t*afSolve g H t=_
  rw [E,←ratio_reflect]
  calc _=zbar t*ratioF t*(bessel0 (g*t)-4*g^2*t*(∫s in Ioi (0:ℝ),Kd g t s*density g H s)) :=by ring
       _=_:=by rw [actual_fermi_factor]

theorem actual_AF_half_filling(g:ℝ)(H:contraction g (afKernel g)<1):
    density g H 0=1/2:=by
  rw [actual_AF_density]
  simp [fermi,bessel0_zero]
  norm_num

theorem small_AF_neighborhood:∀ᶠ g:ℝ in 𝓝 0,contraction g (afKernel g)<1/2:=by
  simp_rw [af_contraction]
  have C:Continuous (fun g:ℝ=>8*g^4*(moment 1)^2):=by fun_prop
  have D:Tendsto (fun g:ℝ=>8*g^4*(moment 1)^2) (𝓝 0) (𝓝 0):=by simpa using C.tendsto 0
  exact D.eventually (Iio_mem_nhds (by norm_num))

#print axioms af_unique
#print axioms actual_AF_density
#print axioms actual_AF_half_filling
end AdS5CFT4.Perturbative.AF
