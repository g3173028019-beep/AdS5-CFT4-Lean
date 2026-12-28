import AdS5CFT4.Perturbative.CoulombForwardBoxRow

/-! True lower-half-plane logarithm discontinuity of the actual selected
Feynman parameter row, including the other rational term. The cut is
not assumed or extracted by formally substituting a negative real log. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombForward
open Complex Real Set MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
abbrev rightZero:Filter ℝ:=𝓝[>] (0:ℝ)

theorem massA_limit(v:ℝ):Tendsto (massA v) rightZero (𝓝 (v:ℂ)):=by
  have C:Continuous (massA v):=by unfold massA;fun_prop
  have E:Tendsto (massA v) rightZero (𝓝 (massA v 0)):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [massA] using E

theorem arg_lower(v:ℝ)(V:v≠0):
    Tendsto (fun e:ℝ=>(massA v e).arg) rightZero (𝓝 (if 0<v then 0 else -Real.pi)):=by
  have N:‖(v:ℂ)‖≠0:=by rw [Complex.norm_real,Real.norm_eq_abs];exact abs_ne_zero.mpr V
  have Q: Tendsto (fun e:ℝ=>v/‖massA v e‖) rightZero (𝓝 (v/‖(v:ℂ)‖)):=
    tendsto_const_nhds.div (massA_limit v).norm N
  have H: Tendsto (fun e:ℝ=> -arccos (v/‖massA v e‖)) rightZero
      (𝓝 (-arccos (v/‖(v:ℂ)‖))):=
    (continuous_arccos.continuousAt.tendsto.comp Q).neg
  have J:-arccos (v/‖(v:ℂ)‖)=(if 0<v then 0 else -Real.pi):=by
    rw [Complex.norm_real,Real.norm_eq_abs]
    by_cases P:0<v
    · rw [if_pos P,abs_of_pos P,div_self V,arccos_one,neg_zero]
    · have R:v<0:=lt_of_le_of_ne (le_of_not_gt P) V
      rw [if_neg P,abs_of_neg R,div_neg,div_self V,arccos_neg_one]
  rw [J] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
  have I:(massA v e).im<0:=by
    simp [massA,neg_neg,show 0<e from E]
  rw [arg_of_im_neg I]
  simp [massA]

theorem row_im(M s e x:ℝ)(E:0<e)(S:0<s)(X:0<x):
    (row M s e x).im=-(1-x)/(s*x)*(e/(M^2+e^2))-
      ((massA (M-s*x*(1-x)) e).arg-(massA M e).arg)/(s*x)^2:=by
  rw [exact_row M s e x E S X]
  have A:D M e (s*x) (1-x)=massA (M-s*x*(1-x)) e:=by
    unfold D massA
    push_cast
    ring
  rw [A]
  have T:-(1-x:ℝ)/((s*x:ℝ):ℂ)/massA M e=
    ((-(1-x)/(s*x):ℝ):ℂ)*(massA M e)⁻¹:=by push_cast;ring
  rw [T,Complex.sub_im,Complex.mul_im,Complex.inv_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero]
  have N:normSq (massA M e)=M^2+e^2:=by simp [massA,normSq_apply];ring
  rw [N,show (massA M e).im= -e by simp [massA],neg_neg]
  rw [show ((s*x:ℝ):ℂ)^2=(((s*x)^2:ℝ):ℂ) by push_cast;rfl,Complex.div_ofReal_im,
    Complex.sub_im,Complex.log_im,Complex.log_im]

theorem physical_row_limit(M s x:ℝ)(P:0<M)(S:0<s)(X:0<x)
    (N:M-s*x*(1-x)≠0):
    Tendsto (fun e:ℝ=>(row M s e x).im) rightZero
      (𝓝 (if M-s*x*(1-x)<0 then Real.pi/(s*x)^2 else 0)):=by
  have A:=arg_lower (M-s*x*(1-x)) N
  have B:=arg_lower M P.ne'
  rw [if_pos P] at B
  have E:ContinuousAt (fun e:ℝ=>e/(M^2+e^2)) 0:=
    continuousAt_id.div ((continuous_id.pow 2).continuousAt.const_add _) (by change M^2+0^2≠0;positivity)
  have F:Tendsto (fun e:ℝ=>e/(M^2+e^2)) rightZero (𝓝 0):=by
    simpa using E.tendsto.mono_left nhdsWithin_le_nhds
  have H:=(F.const_mul (-(1-x)/(s*x))).sub ((A.sub B).div_const ((s*x)^2))
  have W:-(1-x)/(s*x)*0-((if 0<M-s*x*(1-x) then 0 else -Real.pi)-0)/(s*x)^2=
      (if M-s*x*(1-x)<0 then Real.pi/(s*x)^2 else 0):=by
    by_cases V:0<M-s*x*(1-x)
    · simp [V,not_lt_of_ge V.le]
    · have Y:M-s*x*(1-x)<0:=lt_of_le_of_ne (le_of_not_gt V) N
      simp [V,Y] <;>ring
  rw [W] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
  exact (row_im M s e x E S X).symm

#print axioms arg_lower
#print axioms row_im
#print axioms physical_row_limit
end AdS5CFT4.Perturbative.CoulombForward
