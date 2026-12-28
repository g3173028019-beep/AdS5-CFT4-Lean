import AdS5CFT4.Localization.WallGaussianPair
/-! # Remove the finite source in the actual hemisphere integral
Uniform domination in the trace-free Cartan follows from the circular
chord estimate and positive real part of the complex hemisphere coupling.
No exchange of an unevaluated differential operator with an integral. -/
open Real Finset Matrix MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WallGaussianLimit
open WallCartan WallHyper WallRootLimit WallGaussianPair
theorem cont_coord {n:ℕ}(i:Fin n):Continuous (fun x:C n ↦coord x i):=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
theorem cont_poly {n:ℕ}:Continuous (poly (n:=n)):=by
  unfold poly rootProd;apply continuous_finsetProd;intro i _;apply continuous_finsetProd;intro j _
  exact (Complex.continuous_ofReal.comp (cont_coord j)).sub (Complex.continuous_ofReal.comp (cont_coord i))
theorem cont_scaled {n:ℕ}(k:ℂ){t:ℝ}(T:t≠0):Continuous (scaled (n:=n) k t):=by
  have E:scaled (n:=n) k t=fun x ↦((t:ℂ)^(n.choose 2))⁻¹*(Matrix.vandermonde (fun i ↦osc k (coord x i) t)).det:=by
    funext x;rw [vand];field_simp [show (t:ℂ)≠0 by exact_mod_cast T]
  rw [E];apply continuous_const.mul;apply Continuous.matrix_det;apply continuous_matrix;intro i j
  simp only [Matrix.vandermonde_apply,osc]
  exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (cont_coord i)))).pow _
def a (s:ℂ):ℝ:=π*s.re
theorem AP {s:ℂ}(S:0<s.re):0<a s:=mul_pos pi_pos S
theorem Wnorm {n:ℕ}(s:ℂ)(x:C n):‖W s x‖=Real.exp (-(a s)*‖x‖^2):=by
  unfold W a;rw [Complex.norm_exp];congr 1;simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im];ring
def cap {n:ℕ}(s:ℂ)(x:C n):ℝ:=(2*q)^(n.choose 2)*((n.choose 2).factorial:ℝ)*Real.exp (1/(2*a s))*Real.exp (-(a s/2)*‖x‖^2)
theorem cap_I {n:ℕ}{s:ℂ}(S:0<s.re):Integrable (cap (n:=n) s):=by
  have A:0<a s/2:=half_pos (AP S)
  have H:Integrable (fun x:C n ↦Real.exp (-(a s/2)*‖x‖^2)):=by
    by_contra K
    have Z:=integral_undef K
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm A] at Z
    exact (ne_of_gt (Real.rpow_pos_of_pos (div_pos pi_pos A) _)) Z
  exact H.const_mul _
theorem gauss_bound {n:ℕ}{s:ℂ}(S:0<s.re)(x:C n):
    Real.exp (-(a s)*‖x‖^2)*(2*q*‖x‖)^(n.choose 2)≤cap s x:=by
  let h:=n.choose 2
  have Q0:0≤q:=by unfold q;positivity
  have F:‖x‖^h≤(h.factorial:ℝ)*Real.exp ‖x‖:=by
    have K:=Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) h
    simpa [mul_comm] using (div_le_iff₀ (show 0<(h.factorial:ℝ) by positivity)).mp K
  have A:=AP S
  have SQ:‖x‖-a s*‖x‖^2≤1/(2*a s)-(a s/2)*‖x‖^2:=by
    have G:=sq_nonneg (a s*‖x‖-1)
    apply (le_of_mul_le_mul_left (a:=2*a s) _ (by positivity))
    field_simp [ne_of_gt A];nlinarith
  have E:Real.exp (-(a s)*‖x‖^2)*Real.exp ‖x‖≤Real.exp (1/(2*a s))*Real.exp (-(a s/2)*‖x‖^2):=by
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp];linarith
  change _≤(2*q)^h*(h.factorial:ℝ)*_ * _
  rw [mul_pow]
  calc _=(2*q)^h*(Real.exp (-(a s)*‖x‖^2)*‖x‖^h):=by ring
       _≤(2*q)^h*(Real.exp (-(a s)*‖x‖^2)*((h.factorial:ℝ)*Real.exp ‖x‖)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left F (Real.exp_pos _).le) (by positivity)
       _=(2*q)^h*(h.factorial:ℝ)*(Real.exp (-(a s)*‖x‖^2)*Real.exp ‖x‖):=by ring
       _≤_:=by rw [mul_assoc ((2*q)^h*_)];gcongr
def u(k:ℕ):ℝ:=1/((k:ℝ)+1)
theorem unz(k:ℕ):u k≠0:=by unfold u;positivity
theorem ulim:Tendsto u atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
theorem limit_integral {n:ℕ}{s:ℂ}(S:0<s.re)(m:C n):
    Tendsto (fun l ↦∫x:C n,chi x m*W s x*scaled iq (u l) x) atTop
      (𝓝 (∫ x:C n,chi x m*W s x*scaled iq 0 x)):=by
  apply tendsto_integral_of_dominated_convergence (cap s)
  · intro l;apply (Continuous.aestronglyMeasurable _)
    exact ((chi_cont m).mul (by unfold W;fun_prop)).mul (cont_scaled _ (unz _))
  · exact cap_I S
  · intro l;apply ae_of_all;intro x
    rw [norm_mul,norm_mul,chi_norm,one_mul,Wnorm]
    exact (mul_le_mul_of_nonneg_left (bound (unz _) x) (Real.exp_pos _).le).trans (gauss_bound S x)
  · apply ae_of_all;intro x
    exact tendsto_const_nhds.mul ((at_zero_cont _ _).tendsto.comp ulim)
theorem polynomial {n:ℕ}{s:ℂ}(S:0<s.re)(m:C n):
    (∫x:C n,chi x m*(W s x*poly x))=((Complex.I/s)^(n.choose 2)*z n s)*(W s⁻¹ m*poly m):=by
  have L:=limit_integral S m
  simp_rw [divided S m (unz _)] at L
  have R:Tendsto (fun l ↦z n s*W s⁻¹ m*spur n s (u l)*scaled (-(q:ℂ)/s) (u l) m) atTop
    (𝓝 (z n s*W s⁻¹ m*spur n s 0*scaled (-(q:ℂ)/s) 0 m)):=by
    exact (tendsto_const_nhds.mul ((show Continuous (spur n s) by unfold spur;fun_prop).continuousAt.tendsto.comp ulim)).mul ((at_zero_cont _ _).tendsto.comp ulim)
  have T:=tendsto_nhds_unique L R
  have X(x:C n):chi x m*W s x*scaled iq 0 x=iq^(n.choose 2)*(chi x m*(W s x*poly x)):=by rw [at_zero];ring
  simp_rw [X,integral_const_mul] at T
  rw [at_zero] at T;simp only [spur,Complex.ofReal_zero,zero_pow (by decide : 2≠0),mul_zero,zero_mul,Complex.exp_zero,mul_one] at T
  have Q:iq≠0:=mul_ne_zero (show (q:ℂ)≠0 by unfold q;push_cast;exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have J:iq*(Complex.I/s)= -(q:ℂ)/s:=by unfold iq;rw [mul_div_assoc',mul_assoc,Complex.I_mul_I];ring
  apply mul_left_cancel₀ (pow_ne_zero (n.choose 2) Q)
  rw [←J,mul_pow] at T;linear_combination T
#print axioms polynomial
end AdS5CFT4.Localization.WallGaussianLimit
