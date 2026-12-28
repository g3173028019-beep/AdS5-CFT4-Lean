import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic
/-! Coronado-Komatsu-Zarembo 2506.07222v2 App A.2: only the literal positively
oriented unit w-circle in the displayed Eq A.21 and Fig12. An altered
contour/extra continuation contribution is outside this calculation. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombBoundaryLiteral
open Complex Polynomial Metric MeasureTheory Set Real

def Z (x:ℂ):ℂ:=x+x⁻¹
lemma Z_inv (x:ℂ):Z x⁻¹=Z x:=by simp [Z,add_comm]
def num (g:ℝ)(x w:ℂ):ℂ:=1+I*(g:ℂ)*(Z x+Z w)
def den (g:ℝ)(x w:ℂ):ℂ:=1-I*(g:ℂ)*(Z x-Z w)
def G (g:ℝ)(x w:ℂ):ℂ:=Gamma (num g x w)/Gamma (den g x w)
def R (g:ℝ)(p m w:ℂ):ℂ:=(I*(g:ℂ))^2*(Z w+Z m)*(Z w-Z p)
lemma ig_gap {g:ℝ}{p m:ℂ}(gap:(g:ℂ)*(Z p-Z m)=I):I*(g:ℂ)*(Z p-Z m)= -1:=by
 calc _=I*((g:ℂ)*(Z p-Z m)):=by ring
      _=_:=by rw [gap,I_mul_I]
lemma actual_gamma_ratio {g:ℝ}{p m:ℂ}(w:ℂ)(gap:(g:ℂ)*(Z p-Z m)=I)
 (hp:0<(num g p w).re)(hm:0<(den g m w).re):G g m⁻¹ w/G g p⁻¹ w=R g p m w:=by
 have H:=ig_gap gap
 have N:num g m w=num g p w+1:=by unfold num;linear_combination -H
 have D:den g p w=den g m w+1:=by unfold den;linear_combination -H
 have A:num g p w=I*(g:ℂ)*(Z w+Z m):=by unfold num;linear_combination H
 have C:den g m w=I*(g:ℂ)*(Z w-Z p):=by unfold den;linear_combination H
 have an:num g p w≠0:=by intro e;simpa [e] using hp
 have cn:den g m w≠0:=by intro e;simpa [e] using hm
 have ga:=Gamma_ne_zero_of_re_pos hp
 have gc:=Gamma_ne_zero_of_re_pos hm
 have E (x:ℂ):G g x⁻¹ w=G g x w:=by simp [G,num,den,Z_inv]
 rw [E m,E p]
 unfold G
 rw [N,D,Gamma_add_one _ an,Gamma_add_one _ cn]
 calc
  _=num g p w*den g m w:=by field_simp [ga,gc,an,cn] <;>ring
  _=_:=by rw [A,C];unfold R;ring

def poly (g:ℝ)(p m:ℂ):ℂ[X]:=C ((I*(g:ℂ))^2)*(X+C m)*(X+C m⁻¹)*(X-C p)*(X-C p⁻¹)
lemma poly_ne {g:ℝ}(gp:0<g)(p m:ℂ):poly g p m≠0:=by
 have gn:(g:ℂ)≠0:=by exact_mod_cast gp.ne'
 simp [poly,mul_ne_zero,gn,I_ne_zero,X_add_C_ne_zero,X_sub_C_ne_zero]
theorem actual_factor (g:ℝ){p m w:ℂ}(pn:p≠0)(mn:m≠0)(wn:w≠0):
 (poly g p m).eval w=w^2*R g p m w:=by
 simp [poly,R,Z]
 field_simp [pn,mn,wn] <;>ring

def meanLog (g:ℝ)(p m:ℂ):ℝ:=circleAverage (fun w=>Real.log ‖R g p m w‖) 0 1
lemma actual_mean_poly {g:ℝ}{p m:ℂ}(hp:1<‖p‖)(hm:1<‖m‖):meanLog g p m=(poly g p m).logMahlerMeasure:=by
 have pn:p≠0:=by intro e;norm_num [e] at hp
 have mn:m≠0:=by intro e;norm_num [e] at hm
 rw [meanLog,logMahlerMeasure_def]
 apply circleAverage_congr_sphere
 intro w hw
 have W:‖w‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hw
 have wn:w≠0:=by intro e;simp [e] at W
 change Real.log ‖R g p m w‖=Real.log ‖(poly g p m).eval w‖
 rw [actual_factor g pn mn wn,norm_mul,norm_pow,W,one_pow,one_mul]
theorem actual_circle_modulus {g:ℝ}(gp:0<g){p m:ℂ}(hp:1<‖p‖)(hm:1<‖m‖):
 Real.exp (meanLog g p m)=g^2*‖p‖*‖m‖:=by
 rw [actual_mean_poly hp hm,logMahlerMeasure_eq_log_MahlerMeasure,Real.exp_log (mahlerMeasure_pos_of_ne_zero (poly_ne gp p m))]
 have pi:‖p⁻¹‖≤1:=by rw [norm_inv];exact inv_le_one_of_one_le₀ hp.le
 have mi:‖m⁻¹‖≤1:=by rw [norm_inv];exact inv_le_one_of_one_le₀ hm.le
 have pi':‖p‖⁻¹≤1:=by simpa [norm_inv] using pi
 have mi':‖m‖⁻¹≤1:=by simpa [norm_inv] using mi
 simp [poly,mahlerMeasure_mul,←map_mul,←map_pow,max_eq_right hp.le,max_eq_right hm.le,max_eq_left pi',max_eq_left mi',norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos gp,mul_comm] <;> ring
/-- The norm of the exponential of twice ANY continuous-branch logarithmic
circle average of the displayed rational ratio. This is not a choice of
analytic continuation on a different contour. -/
def literalCross (g:ℝ)(L:ℂ→ℂ):ℂ:=Complex.exp (2*circleAverage L 0 1)/(g:ℂ)^4
theorem actual_literal_cross_norm {g:ℝ}(gp:0<g){p m:ℂ}(hp:1<‖p‖)(hm:1<‖m‖)(L:ℂ→ℂ)
 (LI:CircleIntegrable L 0 1)(logR:∀w∈sphere (0:ℂ) 1,Complex.exp (L w)=R g p m w):
 ‖literalCross g L‖=(‖p‖*‖m‖)^2:=by
 have E:meanLog g p m=(circleAverage L 0 1).re:=by
  unfold meanLog
  change circleAverage (fun w=>Real.log ‖R g p m w‖) 0 1=Complex.reCLM (circleAverage L 0 1)
  rw [←Complex.reCLM.circleAverage_comp_comm LI]
  apply circleAverage_congr_sphere
  intro w hw
  have h:=logR w (by simpa using hw)
  change Real.log ‖R g p m w‖=(L w).re
  rw [←h,Complex.norm_exp,Real.log_exp]
 have F:((2:ℂ)*circleAverage L 0 1).re=2*meanLog g p m:=by rw [E];norm_num [Complex.mul_re]
 rw [literalCross,norm_div,Complex.norm_exp,F,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos gp,two_mul,Real.exp_add,actual_circle_modulus gp hp hm]
 field_simp [gp.ne'] <;> ring

def pW:ℂ:=2*I
def mW:ℂ:= -(2*I)
lemma Z_pW:Z pW=(3/2:ℂ)*I:=by unfold Z pW;rw [mul_inv_rev,inv_I];ring
lemma Z_mW:Z mW= -(3/2:ℂ)*I:=by
 unfold Z mW
 rw [inv_neg,mul_inv_rev,inv_I];ring
lemma normsW:‖pW‖=2 ∧ ‖mW‖=2:=by simp [pW,mW,norm_mul]
theorem actual_physical_shell:((1/3:ℝ):ℂ)*Z pW=I/2 ∧ ((1/3:ℝ):ℂ)*Z mW= -I/2:=by
 rw [Z_pW,Z_mW];constructor <;>push_cast <;>ring
lemma circle_Z_real {w:ℂ}(wu:‖w‖=1):(Z w).im=0:=by unfold Z;rw [Complex.inv_eq_conj wu];simp
theorem actual_witness_gamma {w:ℂ}(wu:‖w‖=1):G (1/3) mW⁻¹ w/G (1/3) pW⁻¹ w=R (1/3) pW mW w:=by
 have W:=circle_Z_real wu
 apply actual_gamma_ratio
 · rw [mul_sub,actual_physical_shell.1,actual_physical_shell.2];ring
 · unfold num;rw [Z_pW];simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,W] <;>norm_num
 · unfold den;rw [Z_mW];simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,W] <;>norm_num
/-- Exact physical shell witness. Claimed A.18 RHS norm is 1 since p/m=-1.
For the literal unit-circle A.21, every log branch gives modulus 16. -/
theorem actual_literal_witness (L:ℂ→ℂ)(LI:CircleIntegrable L 0 1)(logG:∀w∈sphere (0:ℂ) 1,Complex.exp (L w)=G (1/3) mW⁻¹ w/G (1/3) pW⁻¹ w):
 ‖literalCross (1/3) L‖=16 ∧ ‖(pW/mW)^2‖=1:=by
 have hp:1<‖pW‖:=by rw [normsW.1];norm_num
 have hm:1<‖mW‖:=by rw [normsW.2];norm_num
 have C:∀w∈sphere (0:ℂ) 1,Complex.exp (L w)=R (1/3) pW mW w:=by
  intro w hw;rw [logG w hw,actual_witness_gamma (by simpa [Metric.mem_sphere,dist_zero_right] using hw)]
 refine ⟨?_,?_⟩
 · rw [actual_literal_cross_norm (g:=1/3) (by norm_num) hp hm L LI C,normsW.1,normsW.2];norm_num
 · rw [norm_pow,norm_div,normsW.1,normsW.2];norm_num
def argW (w:ℂ):ℂ:=1/2+(I/3)*Z w
def Lw (w:ℂ):ℂ:=2*Complex.log (argW w)
lemma argW_re {w:ℂ}(wu:‖w‖=1):(argW w).re=1/2:=by
 have W:=circle_Z_real wu
 unfold argW
 norm_num [Complex.add_re,Complex.mul_re,Complex.div_re,Complex.div_im,W]
lemma argW_slit {w:ℂ}(wu:‖w‖=1):argW w∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [argW_re wu];norm_num))
lemma argW_C:ContinuousOn argW (sphere (0:ℂ) 1):=by
 have ZC:ContinuousOn Z (sphere (0:ℂ) 1):=by
  unfold Z
  have Wn : ∀ w∈sphere (0:ℂ) 1, id w ≠ 0 := by
   intro w hw
   have H:‖w‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hw
   change w≠0
   intro e
   norm_num [e] at H
  exact continuousOn_id.add (continuousOn_id.inv₀ Wn)
 unfold argW
 exact continuousOn_const.add (ZC.const_mul _)
lemma Lw_integrable:CircleIntegrable Lw 0 1:=by
 unfold Lw
 exact ((argW_C.clog (fun w hw=>argW_slit (by simpa [Metric.mem_sphere,dist_zero_right] using hw))).const_mul 2).circleIntegrable (by norm_num)
lemma actual_Lw {w:ℂ}(wu:‖w‖=1):Complex.exp (Lw w)=G (1/3) mW⁻¹ w/G (1/3) pW⁻¹ w:=by
 rw [actual_witness_gamma wu,Lw,two_mul,Complex.exp_add,Complex.exp_log (by intro e;have H:=argW_re wu;rw [e] at H;norm_num at H)]
 unfold argW R
 rw [Z_pW,Z_mW]
 push_cast
 ring_nf
 simp [Complex.I_sq] <;>ring
theorem actual_explicit_witness:‖literalCross (1/3) Lw‖=16 ∧ ‖(pW/mW)^2‖=1:=
 actual_literal_witness Lw Lw_integrable (fun w hw=>actual_Lw (by simpa [Metric.mem_sphere,dist_zero_right] using hw))
#print axioms actual_explicit_witness
#print axioms actual_gamma_ratio
#print axioms actual_factor
#print axioms actual_circle_modulus
#print axioms actual_literal_cross_norm
#print axioms actual_physical_shell
#print axioms actual_witness_gamma
#print axioms actual_literal_witness
end AdS5CFT4.Moduli.CoulombBoundaryLiteral
