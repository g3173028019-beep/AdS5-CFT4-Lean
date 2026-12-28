import AdS5CFT4.Localization.DefectKernel
/-! Actual four massive-shell Laplace moments, assembled before
taking the imaginary part. Reuse only the independently measured
general complex Laplace integral, not a defect observable or
a holographic normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local
open Real Complex MeasureTheory Set
open AdS5CFT4.Localization.WavyLine

def rate(σ η:ℝ):ℂ:= -(σ:ℂ)+(η:ℂ)*I
def complexShell(σ η p:ℝ):ℂ:=
 lap (rate σ η) 1 p-(rate σ η)*lap (rate σ η) 2 p-
  I*((σ*η:ℝ):ℂ)*lap (rate σ η) 3 p

def realShell(σ η p:ℝ):ℝ:=
 p*(1+σ*p)*Real.exp (-σ*p)*(Real.sin (η*p)-η*p*Real.cos (η*p))

lemma rate_negative{σ:ℝ}(hσ:0<σ)(η:ℝ):(rate σ η).re<0:=by
 simp [rate,Complex.mul_re,hσ]

lemma complex_integrable{σ:ℝ}(hσ:0<σ)(η:ℝ):
 IntegrableOn (complexShell σ η) (Ioi 0):=
 ((lap_integrable (rate_negative hσ η) 1).sub ((lap_integrable (rate_negative hσ η) 2).const_mul _)).sub
  ((lap_integrable (rate_negative hσ η) 3).const_mul _)

lemma actual_imaginary(σ η p:ℝ):(complexShell σ η p).im=realShell σ η p:=by
 unfold complexShell realShell rate lap
 simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,pow_succ]
 ring

lemma complex_integral{σ:ℝ}(hσ:0<σ)(η:ℝ):
 (∫p in Ioi (0:ℝ),complexShell σ η p)=
 3/((σ:ℂ)-(η:ℂ)*I)^2-6*I*((σ*η:ℝ):ℂ)/((σ:ℂ)-(η:ℂ)*I)^4:=by
 have H:=rate_negative hσ η
 have N:(-rate σ η)≠0:=by
   have A:rate σ η≠0:=by intro e;rw [e,Complex.zero_re] at H;linarith
   exact neg_ne_zero.mpr A
 unfold complexShell
 have I1:=lap_integrable H 1
 have I2:IntegrableOn (fun p=>rate σ η*lap (rate σ η) 2 p) (Ioi 0):=(lap_integrable H 2).const_mul _
 have I3:IntegrableOn (fun p=>I*((σ*η:ℝ):ℂ)*lap (rate σ η) 3 p) (Ioi 0):=(lap_integrable H 3).const_mul _
 have T:=integral_sub (I1.sub I2) I3
 simp only [Pi.sub_apply] at T
 rw [T,integral_sub I1 I2]
 rw [integral_const_mul,integral_const_mul]
 change laplace (rate σ η) 1-rate σ η*laplace (rate σ η) 2-
   I*((σ*η:ℝ):ℂ)*laplace (rate σ η) 3=_
 rw [lap_exact H,lap_exact H,lap_exact H]
 norm_num
 have E:((σ:ℂ)-(η:ℂ)*I)=-rate σ η:=by unfold rate;ring
 rw [E]
 field_simp [N] <;>ring

lemma complex_value{σ η:ℝ}(hσ:0<σ):
 (3/((σ:ℂ)-(η:ℂ)*I)^2-6*I*((σ*η:ℝ):ℂ)/((σ:ℂ)-(η:ℂ)*I)^4).im=
 48*σ^3*η^3/(σ^2+η^2)^4:=by
 let d:=σ^2+η^2
 have D:0<d:=by unfold d;positivity
 have E:((σ:ℂ)-(η:ℂ)*I)⁻¹=((σ:ℂ)+(η:ℂ)*I)/(d:ℂ):=by
   have B:((σ:ℂ)-(η:ℂ)*I)≠0:=by
     intro h;have hR:=congrArg Complex.re h
     simp [Complex.mul_re] at hR
     linarith
   apply (eq_div_iff (Complex.ofReal_ne_zero.mpr D.ne')).2
   apply mul_right_cancel₀ B
   rw [mul_comm (((σ:ℂ)-(η:ℂ)*I)⁻¹),mul_assoc,inv_mul_cancel₀ B,mul_one]
   unfold d
   push_cast
   ring_nf
   simp [I_sq]
 -- Direct actual complex inverse, then finite powers and imaginary contractions.
 simp only [div_eq_mul_inv,←inv_pow]
 rw [E]
 simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply,pow_succ]
 unfold d
 field_simp [show σ^2+η^2≠0 by positivity] <;>ring

theorem actual_shell_moments{σ:ℝ}(hσ:0<σ)(η:ℝ):
 IntegrableOn (realShell σ η) (Ioi 0) ∧
 (∫ p in Ioi (0:ℝ),realShell σ η p)=48*σ^3*η^3/(σ^2+η^2)^4:=by
 have H:=complex_integrable hσ η
 have E:(fun p:ℝ=>(complexShell σ η p).im)=realShell σ η:=funext (actual_imaginary σ η)
 refine ⟨?_,?_⟩
 · rw [←E]
   exact H.im
 · rw [←E]
   have J:=integral_im H
   simp only [RCLike.im_to_complex] at J
   rw [J,complex_integral hσ η,complex_value hσ]

#print axioms actual_shell_moments
end AdS5CFT4.Protected.TenGreen.Local
