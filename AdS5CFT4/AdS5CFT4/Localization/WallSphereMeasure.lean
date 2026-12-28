import AdS5CFT4.Localization.WallHemisphere
/-! # Pure-imaginary hemispheres: positive traceless-Cartan sewing measure
The Weyl volume and the two class denominators leave the polynomial
Weyl-square, not a Gaussian in N²−1 unconstrained coordinates inserted
by hand. We need only its homogeneity and its strictly positive total mass. -/
open Real Finset MeasureTheory Matrix
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WallSphereMeasure
open WallCartan WallHyper WallRootLimit WallWeylSource WallGaussianPair WallGaussianLimit WallHemisphere
def d(n:ℕ):ℝ:=((n:ℝ)^2-1)/2
def f {n:ℕ}(b:ℝ)(x:C n):=Real.exp (-π*b*‖x‖^2)*‖poly x‖^2
def I(n:ℕ)(b:ℝ):=∫x:C n,f b x
theorem pscale {n:ℕ}(a:ℝ)(x:C n):poly (a•x)=(a:ℂ)^(n.choose 2)*poly x:=by
  have E(i:Fin n):coord (a•x) i=a*coord x i:=rfl
  unfold poly;simp_rw [E,Complex.ofReal_mul,←mul_sub];rw [product,WallRootLimit.const]
theorem pinj {n:ℕ}:Function.Injective (coord (ρ n)):=by
  intro i j H;rw [rho_at,rho_at] at H;apply Fin.ext
  have X:(i:ℝ)=(j:ℝ):=by linarith only [H]
  exact_mod_cast X
theorem p_ne {n:ℕ}{x:C n}(H:Function.Injective (coord x)):poly x≠0:=by
  unfold poly rootProd;apply prod_ne_zero_iff.mpr;intro i _;apply prod_ne_zero_iff.mpr;intro j J
  apply sub_ne_zero.mpr;intro K
  have Q:coord x j=coord x i:=Complex.ofReal_injective K
  exact (mem_filter.mp J).2.ne (H Q).symm
theorem p_zero {n:ℕ}{x:C n}(H:¬Function.Injective (coord x)):poly x=0:=by
  unfold Function.Injective at H;push Not at H;obtain ⟨i,j,E,D⟩:=H;rw [poly_det]
  apply Matrix.det_zero_of_row_eq D;funext k;simp [vandermonde_apply,E]
theorem norm_packet {n:ℕ}(a:ℝ)(x:C n):‖packet (a:ℂ) x‖=Real.exp (-π*a*‖x‖^2)*‖poly x‖:=by
  rw [packet,norm_mul,Wnorm];simp [WallGaussianLimit.a] <;> ring_nf
theorem bnd {n:ℕ}{a:ℝ}(A:0< a)(x:C n):‖packet (a:ℂ) x‖≤
    (2*q)^(n.choose 2)*((n.choose 2).factorial:ℝ)*Real.exp (1/(2*π*a)):=by
  have G:=gauss_bound (s:=(a:ℂ)) (by exact A) x
  have X:‖poly x‖≤(2*q*‖x‖)^(n.choose 2):=by
    apply (poly_bound x).trans;gcongr;have Q:1≤ q:=by unfold q;linarith [pi_gt_three]
    nlinarith [mul_nonneg (sub_nonneg.mpr Q) (norm_nonneg x)]
  rw [norm_packet];unfold cap WallGaussianLimit.a at G;simp only [Complex.ofReal_re] at G
  have Q:0≤ q:=by unfold q;positivity
  apply (mul_le_mul_of_nonneg_left X (exp_pos _).le).trans
  have E:1/(2*(π*a))=1/(2*π*a):=by ring
  rw [E,show -(π*a)= -π*a by ring] at G
  apply G.trans
  apply mul_le_of_le_one_right (by positivity)
  apply exp_le_one_iff.mpr
  linarith only [mul_nonneg (div_nonneg (mul_pos pi_pos A).le (by norm_num:0≤(2:ℝ))) (sq_nonneg ‖x‖)]
theorem halfsq {n:ℕ}(b:ℝ)(x:C n):f b x=‖packet ((b/2:ℝ):ℂ) x‖^2:=by
  rw [f,norm_packet,mul_pow,←Real.exp_natCast_mul];push_cast;congr 2;ring
theorem f_cont {n:ℕ}(b:ℝ):Continuous (f (n:=n) b):=by
  unfold f
  exact (show Continuous (fun x:C n ↦exp (-π*b*‖x‖^2)) by fun_prop).mul (cont_poly.norm.pow 2)
theorem fL1 {n:ℕ}{b:ℝ}(B:0< b):Integrable (f (n:=n) b):=by
  have A:=half_pos B
  let K:ℝ:=(2*q)^(n.choose 2)*((n.choose 2).factorial:ℝ)*Real.exp (1/(2*π*(b/2)))
  have H:Integrable (fun x:C n ↦‖packet ((b/2:ℝ):ℂ) x‖):=(packet_L1 (n:=n) (s:=((b/2:ℝ):ℂ)) A).norm
  apply (H.const_mul K).mono'
  · exact (f_cont (n:=n) b).aestronglyMeasurable
  · apply ae_of_all;intro x;rw [halfsq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
    exact mul_le_mul_of_nonneg_right (bnd A x) (norm_nonneg _)
theorem pos {n:ℕ}{b:ℝ}(B:0< b):0< I n b:=by
  apply (integral_pos_iff_support_of_nonneg (fun x ↦by unfold f;positivity) (fL1 (n:=n) B)).mpr
  apply (isOpen_ne_fun (f_cont (n:=n) b) continuous_const).measure_pos (μ:=volume)
  refine ⟨ρ n,?_⟩
  exact (mul_pos (exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr (p_ne pinj)))).ne'
theorem degree {n:ℕ}(N:0< n):(Module.finrank ℝ (C n):ℝ)/2+(n.choose 2:ℝ)=d n:=by
  unfold d;apply Complex.ofReal_injective;push_cast;exact WallHemisphere.dimension n N
theorem scaling {n:ℕ}(N:0< n){b:ℝ}(B:0< b):I n b=b^(-d n)*I n 1:=by
  let a:=sqrt b
  have A:0< a:=sqrt_pos.mpr B
  have X:a^2=b:=sq_sqrt B.le
  have E(x:C n):f 1 (a•x)= a^(2*(n.choose 2))*f b x:=by
    unfold f;rw [pscale,norm_smul,Real.norm_eq_abs,abs_of_pos A,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos A]
    simp only [mul_pow];rw [X];rw [mul_comm 2, pow_mul];ring
  have H:=Measure.integral_comp_smul_of_nonneg (volume:Measure (C n)) (f (n:=n) 1) (R:=a) (hR:=A.le)
  simp_rw [E,integral_const_mul] at H
  change a^(2*n.choose 2)*I n b=(a^Module.finrank ℝ (C n))⁻¹*I n 1 at H
  have P:(a^(2*n.choose 2))⁻¹*(a^Module.finrank ℝ (C n))⁻¹=b^(-d n):=by
    rw [←mul_inv,←pow_add,←rpow_natCast,←rpow_neg A.le]
    unfold a;rw [sqrt_eq_rpow,←rpow_mul B.le]
    congr 1;have D:=degree N;push_cast;linarith
  rw [←P];field_simp [A.ne'] at H ⊢;linear_combination H
#print axioms pos
#print axioms scaling
end AdS5CFT4.Localization.WallSphereMeasure
