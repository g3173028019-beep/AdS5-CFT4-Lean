import Mathlib
/-! Charge-conjugation twist on spacetime RP^4, independent of
the untwisted Z₂ holonomy sum. The sign Fourier series of the
pairing kernel in arXiv:2610.28725 Eq.(6.25) is not ordinarily
convergent. Its real-angle value is obtained by a genuine Abel
regularization of both positive and negative occupation sectors,
away from the cot/tan poles. The Dirac comb and zero-instanton
localization contour are separate physical/distributional inputs. -/
open Complex Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ProjectiveTwist
def abel(r:ℝ)(q:ℂ):ℂ:=∑'j:ℕ,(((r:ℂ)*q)^(j+1)-((r:ℂ)*q⁻¹)^(j+1))
def rational(r:ℝ)(q:ℂ):ℂ:=(r:ℂ)*q/(1-r*q)-(r:ℂ)*q⁻¹/(1-r*q⁻¹)
theorem geom_norm {q:ℂ}(Q:‖q‖=1){r:ℝ}(R:0≤r)(L:r<1):‖(r:ℂ)*q‖<1:=by
  rw [norm_mul,Q,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg R];exact L
theorem inv_norm {q:ℂ}(Q:‖q‖=1):‖q⁻¹‖=1:=by rw [norm_inv,Q,inv_one]
theorem positive_sum {p:ℂ}(P:‖p‖<1):HasSum (fun j:ℕ↦p^(j+1)) (p/(1-p)):=by
  have H:=hasSum_geometric_of_norm_lt_one P
  simpa [pow_succ',div_eq_mul_inv] using H.mul_left p
theorem abel_exact {q:ℂ}(Q:‖q‖=1){r:ℝ}(R:0≤r)(L:r<1):
    HasSum (fun j:ℕ↦((r:ℂ)*q)^(j+1)-((r:ℂ)*q⁻¹)^(j+1)) (rational r q):=
  (positive_sum (geom_norm Q R L)).sub (positive_sum (geom_norm (inv_norm Q) R L))
theorem unit_nezero {q:ℂ}(Q:‖q‖=1):q≠0:=by intro E;rw [E,norm_zero] at Q;norm_num at Q
theorem inv_neone {q:ℂ}(Q:q≠1):q⁻¹≠1:=by simp [Q]
theorem at_one {q:ℂ}(Q:‖q‖=1)(H:q≠1):rational 1 q=(q+1)/(1-q):=by
  have P:=unit_nezero Q
  have T:1-q≠0:=sub_ne_zero.mpr H.symm
  have U:1-q⁻¹≠0:=sub_ne_zero.mpr (inv_neone H).symm
  unfold rational
  simp only [ofReal_one,one_mul]
  field_simp [P,T,U] <;> ring
theorem abel_limit {q:ℂ}(Q:‖q‖=1)(H:q≠1):
    Tendsto (fun r:ℝ↦abel r q) (𝓝[<] (1:ℝ)) (𝓝 ((q+1)/(1-q))):=by
  have L(z:ℂ)(Z:z≠1):Continuous (fun r:ℝ↦(r:ℂ)*z) :=
    Complex.continuous_ofReal.mul continuous_const
  have K(z:ℂ)(Z:z≠1):ContinuousAt (fun r:ℝ↦(r:ℂ)*z/(1-(r:ℂ)*z)) (1:ℝ):=by
    apply ContinuousAt.div (L z Z).continuousAt (continuous_const.sub (L z Z)).continuousAt
    simpa using sub_ne_zero.mpr Z.symm
  have C:ContinuousAt (fun r:ℝ↦rational r q) (1:ℝ):=
    (K q H).sub (K q⁻¹ (inv_neone H))
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Iio (1:ℝ)))
  rw [at_one Q H] at T
  refine T.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with r L R
  unfold abel
  exact (abel_exact Q R.le L).tsum_eq.symm
def angleQ(t:ℝ):ℂ:=exp ((2:ℂ)*(t:ℂ)*I)
theorem angle_unit(t:ℝ):‖angleQ t‖=1:=by
  unfold angleQ
  rw [norm_exp]
  simp [Complex.mul_re]
theorem angle_sub(t:ℝ):1-angleQ t=
    (-2*I)*((Real.sin t:ℝ):ℂ)*exp ((t:ℂ)*I):=by
  have E:angleQ t=exp ((t:ℂ)*I)*exp ((t:ℂ)*I):=by
    unfold angleQ;rw [←exp_add];congr 1;ring
  have F:2*I*((Real.sin t:ℝ):ℂ)=exp ((t:ℂ)*I)-exp (-(t:ℂ)*I):=by
    rw [Complex.ofReal_sin,Complex.sin]
    field_simp [Complex.I_ne_zero]
    ring_nf
    simp [I_sq]
  have H:exp (-(t:ℂ)*I)*exp ((t:ℂ)*I)=1:=by rw [←exp_add,neg_mul,neg_add_cancel,exp_zero]
  rw [E,show (-2*I)*((Real.sin t:ℝ):ℂ)=-(2*I*((Real.sin t:ℝ):ℂ)) by ring,F,neg_sub,sub_mul,H]
theorem angle_add(t:ℝ):angleQ t+1=
    2*((Real.cos t:ℝ):ℂ)*exp ((t:ℂ)*I):=by
  have E:angleQ t=exp ((t:ℂ)*I)*exp ((t:ℂ)*I):=by
    unfold angleQ;rw [←exp_add];congr 1;ring
  rw [E,Complex.ofReal_cos,Complex.cos]
  have H:exp (-(t:ℂ)*I)*exp ((t:ℂ)*I)=1:=by rw [←exp_add,neg_mul,neg_add_cancel,exp_zero]
  calc
    _=exp ((t:ℂ)*I)*exp ((t:ℂ)*I)+exp (-(t:ℂ)*I)*exp ((t:ℂ)*I):=by rw [H]
    _=_:=by ring
theorem cot_core {t:ℝ}(T:Real.sin t≠0):
    Tendsto (fun r:ℝ↦abel r (angleQ t)) (𝓝[<] (1:ℝ))
      (𝓝 (I*((Real.cos t/Real.sin t:ℝ):ℂ))):=by
  have Q:angleQ t≠1:=by
    intro E
    have H:=angle_sub t
    rw [E,sub_self] at H
    apply T
    have A:((-2:ℂ)*I*↑(Real.sin t)*exp ((t:ℂ)*I))=0:=H.symm
    have B:((Real.sin t:ℝ):ℂ)=0:= (mul_eq_zero.mp ((mul_eq_zero.mp A).resolve_right (exp_ne_zero _))).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact Complex.ofReal_eq_zero.mp B
  have V:=abel_limit (angle_unit t) Q
  rw [angle_add,angle_sub] at V
  convert V using 2
  push_cast
  field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr T,exp_ne_zero]
  ring_nf
  simp [I_sq]
#print axioms cot_core
end AdS5CFT4.Localization.ProjectiveTwist
