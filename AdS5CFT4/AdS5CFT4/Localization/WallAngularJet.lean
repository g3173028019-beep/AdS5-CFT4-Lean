import AdS5CFT4.Localization.WallRadialDerivative
/-! True nonradial derivatives of the finite-rank S-wall Fourier
transform. A real Cartan direction preserves the oscillatory modulus.
All polynomial directional jets are absolutely integrable under the
same original SU(N) Gaussian, not formal differentiation. -/
noncomputable section
open Real Complex MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace AdS5CFT4.Localization.WallAngular
open WallCartan WallHyper WallRootLimit WallGaussianPair WallGaussianLimit WallHemisphere

def along {n:ℕ}(v x:C n):ℂ:=iq*((inner ℝ v x):ℂ)
def jet {n:ℕ}(k:ℕ)(s:ℂ)(m v x:C n)(t:ℝ):ℂ:=
  (along v x)^k*(chi x m*packet s x)*Complex.exp ((t:ℂ)*along v x)
def moment {n:ℕ}(k:ℕ)(s:ℂ)(m v:C n)(t:ℝ):ℂ:=∫x:C n,jet k s m v x t

theorem exp_unit {n:ℕ}(v x:C n)(t:ℝ):‖Complex.exp ((t:ℂ)*along v x)‖=1:=by
  unfold along iq q
  rw [show (t:ℂ)*(((2*π:ℝ):ℂ)*I*↑(inner ℝ v x))=↑(2*π*t*inner ℝ v x)*I by push_cast;ring]
  exact norm_exp_ofReal_mul_I _

theorem along_bound{n:ℕ}(v x:C n):‖along v x‖≤(2*π*‖v‖)*‖x‖:=by
  unfold along iq q
  rw [norm_mul,norm_mul,Complex.norm_real,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v x) (by positivity)).trans_eq (by ring)

def env {n:ℕ}(k:ℕ)(s:ℂ)(v x:C n):ℝ:=
  (2*π*‖v‖)^k*2^(n.choose 2)*(‖x‖^(k+n.choose 2)*Real.exp (-π*s.re*‖x‖^2))
theorem env_i {n:ℕ}(k:ℕ){s:ℂ}(S:0<s.re)(v:C n):Integrable (env k s v):=by
  unfold env
  apply ((WallRadial.gaussian_poly_i (n:=n) (k+n.choose 2) (mul_pos pi_pos S)).const_mul ((2*π*‖v‖)^k*2^(n.choose 2))).congr
  filter_upwards with x;simp only [neg_mul]

theorem bound {n:ℕ}(k:ℕ)(s:ℂ)(m v x:C n)(t:ℝ):‖jet k s m v x t‖≤env k s v x:=by
  unfold jet env packet
  rw [norm_mul,exp_unit,mul_one,norm_mul,norm_pow,norm_mul,chi_norm,one_mul,norm_mul,Wnorm]
  calc
    _≤((2*π*‖v‖)*‖x‖)^k*(Real.exp (-(a s)*‖x‖^2)*(2*‖x‖)^(n.choose 2)):=by
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (along_bound v x) _) (mul_le_mul_of_nonneg_left (poly_bound x) (Real.exp_pos _).le) (by positivity) (by positivity)
    _=_:=by unfold a;rw [mul_pow,mul_pow,pow_add];ring

theorem continuous_jet {n:ℕ}(k:ℕ)(s:ℂ)(m v:C n)(t:ℝ):Continuous (fun x↦jet k s m v x t):=by
  have A:Continuous (along v):=by unfold along;fun_prop
  unfold jet packet
  exact (A.pow k |>.mul ((chi_cont m).mul ((show Continuous (W s) by unfold W;fun_prop).mul cont_poly))).mul (Complex.continuous_exp.comp (continuous_const.mul A))
theorem jet_i{n:ℕ}(k:ℕ){s:ℂ}(S:0<s.re)(m v:C n)(t:ℝ):Integrable (jet k s m v · t):=by
  apply (env_i k S v).mono' (continuous_jet k s m v t).aestronglyMeasurable
  exact Eventually.of_forall (fun x↦bound k s m v x t)

theorem jet_D {n:ℕ}(k:ℕ)(s:ℂ)(m v x:C n)(t:ℝ):
    HasDerivAt (jet k s m v x) (jet (k+1) s m v x t) t:=by
  have H:HasDerivAt (fun u:ℝ↦Complex.exp ((u:ℂ)*along v x))
      (Complex.exp ((t:ℂ)*along v x)*along v x) t:=by
    simpa only [id_eq,Complex.ofReal_one,one_mul] using ((hasDerivAt_id' t).ofReal_comp.mul_const (along v x)).cexp
  have J:=H.const_mul ((along v x)^k*(chi x m*packet s x))
  change HasDerivAt (fun u:ℝ↦((along v x)^k*(chi x m*packet s x))*Complex.exp ((u:ℂ)*along v x))
    (jet (k+1) s m v x t) t
  rw [show jet (k+1) s m v x t=((along v x)^k*(chi x m*packet s x))*(Complex.exp ((t:ℂ)*along v x)*along v x) by unfold jet;rw [pow_succ];ring]
  exact J

theorem moment_D {n:ℕ}(k:ℕ){s:ℂ}(S:0<s.re)(m v:C n)(t:ℝ):
    HasDerivAt (moment k s m v) (moment (k+1) s m v t) t:=by
  unfold moment
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z x↦jet k s m v x z) (F':=fun z x↦jet (k+1) s m v x z)
    (Filter.univ_mem : Set.univ∈𝓝 t)
    (Eventually.of_forall (fun z↦(continuous_jet k s m v z).aestronglyMeasurable))
    (jet_i k S m v t) (jet_i (k+1) S m v t).aestronglyMeasurable
    (Eventually.of_forall (fun x z _↦bound (k+1) s m v x z))
    (env_i (k+1) S v) (Eventually.of_forall (fun x z _↦jet_D k s m v x z))).2

theorem base_shift {n:ℕ}{s:ℂ}(S:0<s.re)(m v:C n)(t:ℝ):
    moment 0 s m v t=(I/s)^(n.choose 2)*z n s*packet s⁻¹ (m+t•v):=by
  unfold moment
  have E(x:C n):jet 0 s m v x t=chi x (m+t•v)*packet s x:=by
    unfold jet;rw [pow_zero,one_mul,shift];unfold along;ring
  simp_rw [E,packet]
  rw [polynomial S]
#print axioms moment_D
#print axioms base_shift
end AdS5CFT4.Localization.WallAngular
