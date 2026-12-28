import AdS5CFT4.Perturbative.MirrorTBAUniversalJacobian
import Mathlib.Analysis.Complex.Norm

/-! Actual regulated local inverse s^{-1} on the universal convolution
kernel. Both complex shifted integrals are absolutely integrable
inside the physical strip. Their opposite boundary sum recovers a
bounded continuous test source, not a formal substitution at a pole. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorTBA
open Real Complex MeasureTheory Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem ridge_zero(G u:ℝ):ridge G 0 u=G/(2*Real.cosh (a G*u)):=by
  unfold ridge
  rw [Real.cos_zero,one_pow,mul_one,←Real.cosh_sq]
  have D:Real.cosh (a G*u)≠0:=(Real.cosh_pos _).ne'
  field_simp [D]

theorem shift_norm_bound {G b:ℝ}(H:0<G)(B:0<Real.cos b)(u:ℝ):
    ‖realShift G b u‖≤(1/(2*Real.cos b))*ridge G 0 u:=by
  have E:0<Real.cosh (a G*u)*Real.cos b:=mul_pos (Real.cosh_pos _) B
  have P:Real.cosh (a G*u)*Real.cos b≤‖Dplus G b u‖:=by
    have J:=Complex.abs_re_le_norm (Dplus G b u)
    unfold Dplus at J
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,abs_of_pos E] at J
    exact J
  unfold realShift
  rw [Dplus_actual,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H,
    show ‖(4:ℂ)‖=4 by norm_num,ridge_zero]
  calc
    _≤G/(4*(Real.cosh (a G*u)*Real.cos b)):=div_le_div_of_nonneg_left H.le (by positivity)
      (mul_le_mul_of_nonneg_left P (by norm_num))
    _=_:=by field_simp [(Real.cosh_pos (a G*u)).ne',B.ne'] <;>ring

theorem shift_product_L1 {G b:ℝ}(H:0<G)(B:0<Real.cos b)
    (f:ℝ→ℝ)(hf:Measurable f)(M:ℝ)(M0:0≤M)(F:∀u,‖f u‖≤M):
    Integrable (fun u=>(f u:ℂ)*realShift G b u):=by
  have Z:0<Real.cos (0:ℝ):=by norm_num
  apply ((ridge_L1 H Z).const_mul (M*(1/(2*Real.cos b)))).mono'
  · exact (show Measurable (fun u=>(f u:ℂ)*realShift G b u) from by
      unfold realShift
      exact (Complex.continuous_ofReal.measurable.comp hf).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards with u
    rw [norm_mul,Complex.norm_real]
    exact (mul_le_mul (F u) (shift_norm_bound H B u) (norm_nonneg _) M0).trans_eq (by ring)

def convolutionShift(G b v:ℝ)(f:ℝ→ℝ):ℂ:=∫u:ℝ,(f (v-u):ℂ)*realShift G b u

theorem convolution_pair {G b v:ℝ}(H:0<G)(B:0<Real.cos b)
    (f:ℝ→ℝ)(hf:Measurable f)(M:ℝ)(M0:0≤M)(F:∀u,‖f u‖≤M):
    convolutionShift G b v f+convolutionShift G (-b) v f=
      ((∫u:ℝ,f (v-u)*ridge G b u:ℝ):ℂ):=by
  let h(u:ℝ):ℝ:=f (v-u)
  have Mh:Measurable h:=hf.comp (show Measurable (fun u:ℝ=>v-u) from by fun_prop)
  have MhB:∀u,‖h u‖≤M:=fun u=>F _
  have BN:0<Real.cos (-b):=by rwa [Real.cos_neg]
  unfold convolutionShift
  rw [←integral_add (shift_product_L1 H B h Mh M M0 MhB)
    (shift_product_L1 H BN h Mh M M0 MhB),←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with u
  rw [←mul_add,actual_shift_pair G b u B,Complex.ofReal_mul]

theorem actual_inverse {G:ℝ}(H:0<G)(v:ℝ)(f:ℝ→ℝ)(hf:Measurable f)
    (C:ContinuousAt f v)(M:ℝ)(M0:0≤M)(F:∀u,‖f u‖≤M):
    Tendsto (fun δ:ℝ=>convolutionShift G (π/2-δ) v f+
      convolutionShift G (-(π/2-δ)) v f) (𝓝[>] 0) (𝓝 (f v:ℂ)):=by
  let h(u:ℝ):ℝ:=f (v-u)
  have Mh:Measurable h:=hf.comp (show Measurable (fun u:ℝ=>v-u) from by fun_prop)
  have Eh:h 0=f v:=by simp [h]
  have Ch:ContinuousAt h 0:=by
    unfold h
    exact C.comp_of_eq (show ContinuousAt (fun u:ℝ=>v-u) 0 by fun_prop) (sub_zero _)
  have J:=actual_ridge_limit H h M Mh Ch M0 (fun u=>F _)
  rw [Eh] at J
  have K:=Complex.continuous_ofReal.continuousAt.tendsto.comp J
  apply K.congr'
  have E:∀ᶠ δ:ℝ in (𝓝[>] (0:ℝ)),δ<π:=nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos)
  filter_upwards [E,self_mem_nhdsWithin] with δ D D0
  have P:0<Real.cos (π/2-δ):=by rw [Real.cos_pi_div_two_sub];exact Real.sin_pos_of_pos_of_lt_pi D0 D
  exact (convolution_pair H P f hf M M0 F).symm

/-- On a selected ordinary TBA source without additional pole terms,
the exponentiated sum of boundary pseudoenergies is exactly exp f.
This does not specify the AdS/CFT sheet-discontinuity data. -/
theorem exponentiated_inverse {G:ℝ}(H:0<G)(v:ℝ)(f:ℝ→ℝ)(hf:Measurable f)
    (C:ContinuousAt f v)(M:ℝ)(M0:0≤M)(F:∀u,‖f u‖≤M):
    Tendsto (fun δ:ℝ=>Complex.exp (convolutionShift G (π/2-δ) v f)*
      Complex.exp (convolutionShift G (-(π/2-δ)) v f)) (𝓝[>] 0) (𝓝 (Complex.exp (f v:ℂ))):=by
  simp_rw [←Complex.exp_add]
  exact Complex.continuous_exp.continuousAt.tendsto.comp (actual_inverse H v f hf C M M0 F)

#print axioms actual_inverse
#print axioms exponentiated_inverse
end AdS5CFT4.Perturbative.MirrorTBA
