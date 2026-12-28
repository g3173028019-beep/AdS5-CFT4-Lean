import AdS5CFT4.Localization.ResolventScaledLoop
import AdS5CFT4.Localization.ResolventBoundedCovariance
/-! Actual bounded-complex resolvent covariance. The real and imaginary
parts are true Hermite/Weyl bounded tests. The connected second moment
of the Wigner-normalized complex resolvent is O(1/N), without a formal
large-z moment expansion or Gaussian independence assumption. -/
open Complex Real MeasureTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.Resolvent
open Bounded JointHermite

theorem read_re{N:ℕ}(f:cartan N→ℂ)
    (F:Integrable (fun x↦(weylWeight x:ℂ)*f x) (gaussianCartan N)):
    (read f).re=(∫x:cartan N,(f x).re ∂weylMeasure N)/partition N:=by
  unfold read
  have L:(∫x:cartan N,((weylWeight x:ℂ)*f x).re ∂gaussianCartan N)=
      (∫x:cartan N,(weylWeight x:ℂ)*f x ∂gaussianCartan N).re:=
    Complex.reCLM.integral_comp_comm F
  rw [Complex.div_ofReal_re,←L,integral_weylMeasure]
  simp [Complex.mul_re]

theorem read_im{N:ℕ}(f:cartan N→ℂ)
    (F:Integrable (fun x↦(weylWeight x:ℂ)*f x) (gaussianCartan N)):
    (read f).im=(∫x:cartan N,(f x).im ∂weylMeasure N)/partition N:=by
  unfold read
  have L:(∫x:cartan N,((weylWeight x:ℂ)*f x).im ∂gaussianCartan N)=
      (∫x:cartan N,(weylWeight x:ℂ)*f x ∂gaussianCartan N).im:=
    Complex.imCLM.integral_comp_comm F
  rw [Complex.div_ofReal_im,←L,integral_weylMeasure]
  simp [Complex.mul_im]

def rr(z:ℂ)(x:ℝ):ℝ:=(R z x).re
def ri(z:ℂ)(x:ℝ):ℝ:=(R z x).im
def fr(N:ℕ)(z:ℂ)(x:ℝ):ℝ:=rr z (scale N*x)
def fi(N:ℕ)(z:ℂ)(x:ℝ):ℝ:=ri z (scale N*x)

theorem rr_bound{z:ℂ}(H:z.im≠0):bounded (rr z) |z.im|⁻¹:=
  fun x↦(Complex.abs_re_le_norm _).trans (R_bound H x)
theorem ri_bound{z:ℂ}(H:z.im≠0):bounded (ri z) |z.im|⁻¹:=
  fun x↦(Complex.abs_im_le_norm _).trans (R_bound H x)
theorem rr_cont{z:ℂ}(H:z.im≠0):Continuous (rr z):=Complex.continuous_re.comp (R_continuous H)
theorem ri_cont{z:ℂ}(H:z.im≠0):Continuous (ri z):=Complex.continuous_im.comp (R_continuous H)

theorem fr_bound(N:ℕ){z:ℂ}(H:z.im≠0):bounded (fr N z) |z.im|⁻¹:=fun _↦rr_bound H _
theorem fi_bound(N:ℕ){z:ℂ}(H:z.im≠0):bounded (fi N z) |z.im|⁻¹:=fun _↦ri_bound H _
theorem fr_meas(N:ℕ){z:ℂ}(H:z.im≠0):Measurable (fr N z):=(rr_cont H).measurable.comp (measurable_const.mul measurable_id)
theorem fi_meas(N:ℕ){z:ℂ}(H:z.im≠0):Measurable (fi N z):=(ri_cont H).measurable.comp (measurable_const.mul measurable_id)

theorem scaledTrace_re{N:ℕ}(z:ℂ)(x:cartan N):(scaledTrace z x).re=traceTest N (fr N z) x:=by
  unfold scaledTrace traceTest fr rr scale
  change Complex.reCLM (∑i:Fin N,R z ((Real.sqrt N)⁻¹*x i))=_
  rw [map_sum]
  rfl

theorem scaledTrace_im{N:ℕ}(z:ℂ)(x:cartan N):(scaledTrace z x).im=traceTest N (fi N z) x:=by
  unfold scaledTrace traceTest fi ri scale
  change Complex.imCLM (∑i:Fin N,R z ((Real.sqrt N)⁻¹*x i))=_
  rw [map_sum]
  rfl

theorem scaledTrace_bound{N:ℕ}{z:ℂ}(H:z.im≠0)(x:cartan N):
    ‖scaledTrace z x‖≤(N:ℝ)*|z.im|⁻¹:=by
  exact trace_bound H (fun i:Fin N↦(Real.sqrt N)⁻¹*x i)

theorem scaledTrace_cont{N:ℕ}{z:ℂ}(H:z.im≠0):Continuous (scaledTrace (N:=N) z):=by
  unfold scaledTrace
  exact continuous_finsetSum _ (fun i _↦(R_continuous H).comp (continuous_const.mul (continuous_apply i)))

theorem scaledTrace_int{N:ℕ}{z:ℂ}(H:z.im≠0)(k:ℕ):
    Integrable (fun x:cartan N↦(weylWeight x:ℂ)*(scaledTrace z x)^k) (gaussianCartan N):=
  read_int _ ((scaledTrace_cont H).pow k).measurable _ (fun x↦by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (scaledTrace_bound H x) k)

theorem mean_re(n:ℕ){z:ℂ}(H:z.im≠0):(read (scaledTrace (N:=n+2) z)).re=mean n (fr (n+2) z):=by
  rw [read_re _ (by simpa only [pow_one] using scaledTrace_int H 1)]
  simp_rw [scaledTrace_re]
  rfl

theorem mean_im(n:ℕ){z:ℂ}(H:z.im≠0):(read (scaledTrace (N:=n+2) z)).im=mean n (fi (n+2) z):=by
  rw [read_im _ (by simpa only [pow_one] using scaledTrace_int H 1)]
  simp_rw [scaledTrace_im]
  rfl

theorem traceProd_int(n:ℕ)(f g:ℝ→ℝ)(F:Measurable f)(G:Measurable g){C D:ℝ}
    (C0:0≤C)(D0:0≤D)(A:bounded f C)(B:bounded g D):
    Integrable (fun x:cartan (n+2)↦traceTest (n+2) f x*traceTest (n+2) g x) (weylMeasure (n+2)):=by
  let N:=n+2
  have I:=trace_int n f F C0 A
  have J:=trace_int n g G D0 B
  apply (I.norm.mul_const ((N:ℝ)*D)).mono' (I.aestronglyMeasurable.mul J.aestronglyMeasurable)
  filter_upwards with x
  change ‖traceTest N f x*traceTest N g x‖≤‖traceTest N f x‖*((N:ℝ)*D)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold traceTest
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum (fun i _↦by simpa only [Real.norm_eq_abs] using B (x i))).trans_eq (by simp [nsmul_eq_mul,N])

theorem square_re(n:ℕ){z:ℂ}(H:z.im≠0):
    (read (fun x:cartan (n+2)↦(scaledTrace z x)^2)).re=
      joint n (fr (n+2) z) (fr (n+2) z)-joint n (fi (n+2) z) (fi (n+2) z):=by
  rw [read_re _ (scaledTrace_int H 2)]
  simp_rw [pow_two,Complex.mul_re,scaledTrace_re,scaledTrace_im]
  rw [integral_sub
    (traceProd_int n _ _ (fr_meas _ H) (fr_meas _ H) (by positivity) (by positivity) (fr_bound _ H) (fr_bound _ H))
    (traceProd_int n _ _ (fi_meas _ H) (fi_meas _ H) (by positivity) (by positivity) (fi_bound _ H) (fi_bound _ H)),sub_div]
  rfl

theorem square_im(n:ℕ){z:ℂ}(H:z.im≠0):
    (read (fun x:cartan (n+2)↦(scaledTrace z x)^2)).im=
      2*joint n (fr (n+2) z) (fi (n+2) z):=by
  rw [read_im _ (scaledTrace_int H 2)]
  simp_rw [pow_two,Complex.mul_im,scaledTrace_re,scaledTrace_im]
  simp_rw [show ∀x:cartan (n+2),traceTest (n+2) (fr (n+2) z) x*traceTest (n+2) (fi (n+2) z) x+
      traceTest (n+2) (fi (n+2) z) x*traceTest (n+2) (fr (n+2) z) x=
      2*(traceTest (n+2) (fr (n+2) z) x*traceTest (n+2) (fi (n+2) z) x) by intro;ring]
  rw [integral_const_mul]
  unfold joint
  ring

def complexCov(n:ℕ)(z:ℂ):ℂ:=
  read (fun x:cartan (n+2)↦(scaledTrace z x)^2)-(read (scaledTrace (N:=n+2) z))^2

theorem complex_cov_bound(n:ℕ){z:ℂ}(H:z.im≠0):
    ‖complexCov n z‖≤8*(|z.im|⁻¹)^2*(n+2:ℝ):=by
  apply (norm_le_abs_re_add_abs_im _).trans
  have A:(complexCov n z).re=cov n (fr (n+2) z) (fr (n+2) z)-cov n (fi (n+2) z) (fi (n+2) z):=by
    unfold complexCov cov
    rw [Complex.sub_re,square_re n H,pow_two,Complex.mul_re,mean_re n H,mean_im n H];ring
  have B:(complexCov n z).im=2*cov n (fr (n+2) z) (fi (n+2) z):=by
    unfold complexCov cov
    rw [Complex.sub_im,square_im n H,pow_two,Complex.mul_im,mean_re n H,mean_im n H];ring
  rw [A,B,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
  have P:=cov_abs_bound n (fr (n+2) z) (fr (n+2) z) (fr_meas (n+2) H) (fr_meas (n+2) H) (by positivity) (by positivity) (fr_bound (n+2) H) (fr_bound (n+2) H)
  have Q:=cov_abs_bound n (fi (n+2) z) (fi (n+2) z) (fi_meas (n+2) H) (fi_meas (n+2) H) (by positivity) (by positivity) (fi_bound (n+2) H) (fi_bound (n+2) H)
  have L:=cov_abs_bound n (fr (n+2) z) (fi (n+2) z) (fr_meas (n+2) H) (fi_meas (n+2) H) (by positivity) (by positivity) (fr_bound (n+2) H) (fi_bound (n+2) H)
  exact (add_le_add (abs_sub _ _) (le_rfl)).trans (by nlinarith only [P,Q,L])

def normalizedCov(n:ℕ)(z:ℂ):ℂ:=
  read (fun x:cartan (n+2)↦(empirical z x)^2)-(read (empirical (N:=n+2) z))^2

theorem cov_normalization(n:ℕ)(z:ℂ):normalizedCov n z=((n+2:ℂ)⁻¹)^2*complexCov n z:=by
  unfold normalizedCov complexCov
  have E:(empirical (N:=n+2) z)=(fun x↦((n+2:ℂ)⁻¹)*scaledTrace z x):=by
    funext x;unfold empirical;push_cast;rw [div_eq_mul_inv,mul_comm]
  rw [E]
  simp_rw [mul_pow,read_mul_const]
  ring

theorem normalized_cov_bound(n:ℕ){z:ℂ}(H:z.im≠0):‖normalizedCov n z‖≤8*(|z.im|⁻¹)^2/(n+2:ℝ):=by
  rw [cov_normalization,norm_mul,norm_pow,norm_inv]
  have E:‖(n+2:ℂ)‖=(n+2:ℝ):=by exact_mod_cast Complex.norm_natCast (n+2)
  rw [E]
  apply (mul_le_mul_of_nonneg_left (complex_cov_bound n H) (sq_nonneg _)).trans_eq
  field_simp <;> ring

#print axioms complex_cov_bound
#print axioms normalized_cov_bound
end AdS5CFT4.Localization.Resolvent
