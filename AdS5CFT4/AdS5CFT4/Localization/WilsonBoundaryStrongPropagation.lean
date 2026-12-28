import AdS5CFT4.Localization.WilsonBoundaryStrongFactorial
/-! Exact mirror propagation and uniform controlled moving length.
A leading exponential at fixed a has a joint-length restriction:
the error is bounded by O(L/g^3 + 1/g). No substitution of a
fixed-L expansion into an uncontrolled large-L regime. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

lemma B_ge(d:ℝ):1≤B d:=by unfold B;rw [Real.le_sqrt (by norm_num)] <;> nlinarith
lemma arsinh_error{d:ℝ}(D:0<d):0≤d-Real.arsinh d ∧ d-Real.arsinh d≤d^3/2:=by
  let f:ℝ→ℝ:=fun s=>s-Real.arsinh s
  have H(s:ℝ):HasDerivAt f (1-(B s)⁻¹) s:=(hasDerivAt_id s).sub (Real.hasDerivAt_arsinh s)
  obtain ⟨c,C,E⟩:=exists_deriv_eq_slope f D (fun s _=>(H s).continuousAt.continuousWithinAt) (fun s _=>(H s).differentiableAt.differentiableWithinAt)
  have F:f d-f 0=d-Real.arsinh d:=by simp [f,Real.arsinh_zero]
  rw [(H c).deriv,F,sub_zero] at E
  have P:0<B c:=zero_lt_one.trans_le (B_ge c)
  have U:0≤1-(B c)⁻¹:=sub_nonneg.mpr ((inv_le_one₀ P).mpr (B_ge c))
  have V:1-(B c)⁻¹≤B c-1:=by
    rw [show 1-(B c)⁻¹=(B c-1)/(B c) by field_simp [P.ne']]
    exact (div_le_iff₀ P).mpr (le_mul_of_one_le_right (sub_nonneg.mpr (B_ge c)) (B_ge c))
  have J:B c-1≤c^2/2:=by nlinarith [B_sq c,sq_nonneg (B c-1)]
  have K:c^2/2≤d^2/2:=by
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ C.1.le C.2.le 2) (by norm_num)
  have W:(d-Real.arsinh d)/d≤d^2/2:=by rw [←E];exact V.trans (J.trans K)
  have Z:0≤(d-Real.arsinh d)/d:=by rw [←E];exact U
  constructor
  · have W:=mul_nonneg Z D.le
    rwa [div_mul_cancel₀ _ D.ne'] at W
  · rw [div_le_iff₀ D] at W
    linarith

lemma prop_exp{g:ℝ}(G:0<g)(a:ℕ)(A:0<a):
    prop (g/a)=Real.exp (-2*Real.arsinh (delta g a)):=by
  rw [propagation_bind G a A,Y_delta,←Real.exp_arsinh,←Real.exp_neg,←Real.exp_natCast_mul]
  norm_num <;> ring

def movingExponent(g:ℝ)(a L:ℕ):ℝ:=
    (a:ℝ)*(L:ℝ)/(2*g)-2*((L:ℝ)+1)*Real.arsinh (delta g a)

lemma movingExponent_bound{g:ℝ}(G:0<g)(a L:ℕ)(A:0<a):
    |movingExponent g a L|≤(L:ℝ)*(delta g a)^3+2*delta g a:=by
  have D:=delta_pos G (by exact_mod_cast A:0<(a:ℝ))
  have H:=arsinh_error D
  have P:0≤Real.arsinh (delta g a):=by
    rw [←Real.arsinh_zero]
    exact Real.arsinh_le_arsinh.mpr D.le
  have N:Real.arsinh (delta g a)≤delta g a:=sub_nonneg.mp H.1
  have E:movingExponent g a L=2*(L:ℝ)*(delta g a-Real.arsinh (delta g a))-2*Real.arsinh (delta g a):=by
    unfold movingExponent delta
    field_simp [G.ne']
    <;> ring
  rw [E]
  have K:|2*(L:ℝ)*(delta g a-Real.arsinh (delta g a))-2*Real.arsinh (delta g a)|≤|2*(L:ℝ)*(delta g a-Real.arsinh (delta g a))|+|2*Real.arsinh (delta g a)|:=by
    simpa using abs_sub_le (2*(L:ℝ)*(delta g a-Real.arsinh (delta g a))) 0 (2*Real.arsinh (delta g a))
  apply K.trans
  rw [abs_of_nonneg (by positivity [H.1]),abs_of_nonneg (by positivity [P])]
  have U:2*(L:ℝ)*(delta g a-Real.arsinh (delta g a))≤(L:ℝ)*(delta g a)^3:=by
    have V:=mul_le_mul_of_nonneg_left H.2 (show 0≤2*(L:ℝ) by positivity)
    linarith
  linarith

lemma exponent_limit(a:ℕ)(A:0<a)(L:ℝ→ℕ)
    (H:Tendsto (fun g:ℝ=>(L g:ℝ)/g^3) atTop (𝓝 0)):
    Tendsto (fun g:ℝ=>movingExponent g a (L g)) atTop (𝓝 0):=by
  have D:Tendsto (fun g:ℝ=>delta g a) atTop (𝓝 0):=by
    have T:Tendsto (fun g:ℝ=>4*g) atTop atTop:=(tendsto_const_mul_atTop_of_pos (by norm_num:0<(4:ℝ))).mpr tendsto_id
    unfold delta
    simpa [div_eq_mul_inv] using T.inv_tendsto_atTop.const_mul (a:ℝ)
  have U:Tendsto (fun g:ℝ=>(L g:ℝ)*(delta g a)^3) atTop (𝓝 0):=by
    have J:=H.const_mul (((a:ℝ)/4)^3)
    rw [mul_zero] at J
    apply J.congr'
    exact Eventually.of_forall (fun g=>by unfold delta;ring)
  have V:=U.add (D.const_mul 2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [mul_zero,add_zero] at V
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds V
  · exact Eventually.of_forall (fun g=>norm_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
    change ‖movingExponent g a (L g)-0‖≤_
    rw [sub_zero,Real.norm_eq_abs]
    exact movingExponent_bound G a (L g) A

theorem true_propagation(a:ℕ)(A:0<a)(L:ℝ→ℕ)
    (H:Tendsto (fun g:ℝ=>(L g:ℝ)/g^3) atTop (𝓝 0)):
    Tendsto (fun g:ℝ=>prop (g/a)^(L g+1)*Real.exp ((a:ℝ)*(L g:ℝ)/(2*g))) atTop (𝓝 1):=by
  have T:=Real.continuous_exp.continuousAt.tendsto.comp (exponent_limit a A L H)
  rw [Real.exp_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  change Real.exp (movingExponent g a (L g))=prop (g/a)^(L g+1)*Real.exp ((a:ℝ)*(L g:ℝ)/(2*g))
  rw [prop_exp G a A,←Real.exp_natCast_mul,←Real.exp_add]
  unfold movingExponent
  congr 1
  push_cast
  ring

#print axioms movingExponent_bound
#print axioms true_propagation
end AdS5CFT4.Localization.BoundaryDressing
