import AdS5CFT4.Localization.DefectTopOPE
/-! # Independent massless S⁵ fluctuation on the straight-string AdS₂
For one internal great-circle angle the actual induced worldsheet metric
in conformal coordinates is z^{-2}I + d(a u)⊗d(a u). The dimensionless
NG tension is T=L/(2π), L=√λ from the independently specified string
background. We compute a genuine finite-amplitude relative area Hessian
for the decaying real angular mode; no displacement (|k|³) result is
substituted for this massless scalar (|k|). The source identification
and gs tree-level approximation are physical inputs. -/
open Real Matrix Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectScalarString
def metric (z a p q:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![1/z^2+a^2*p^2,a^2*p*q;a^2*p*q,1/z^2+a^2*q^2]
theorem actual_det {z:ℝ}(Z:0< z)(a p q:ℝ):
    (metric z a p q).det=(1+a^2*z^2*(p^2+q^2))/z^4:=by
  rw [Matrix.det_fin_two]
  change (1/z^2+a^2*p^2)*(1/z^2+a^2*q^2)-(a^2*p*q)*(a^2*p*q)=_
  field_simp [Z.ne'] <;> ring
theorem area_density {z:ℝ}(Z:0< z)(a p q:ℝ):
    sqrt (metric z a p q).det=sqrt (1+a^2*z^2*(p^2+q^2))/z^2:=by
  rw [actual_det Z]
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (by positivity),div_pow,sq_sqrt (by positivity),←pow_mul] <;> norm_num
def u (k z t:ℝ):ℝ:=exp (-k*z)*cos (k*t)
theorem dz (k z t:ℝ):HasDerivAt (fun x ↦u k x t) (-k*exp (-k*z)*cos (k*t)) z:=by
  unfold u
  convert (((hasDerivAt_id z).const_mul (-k)).exp.mul_const (cos (k*t))) using 1 <;> simp only [id_eq,mul_one] <;> ring
theorem dt (k z t:ℝ):HasDerivAt (u k z) (-k*exp (-k*z)*sin (k*t)) t:=by
  unfold u
  convert (((hasDerivAt_id t).const_mul k).cos.const_mul (exp (-k*z))) using 1 <;> simp only [id_eq,mul_one] <;> ring
theorem harmonic (k z t:ℝ):
    deriv (fun v ↦deriv (fun x ↦u k x t) v) z+
    deriv (fun v ↦deriv (u k z) v) t=0:=by
  simp_rw [(dz k _ t).deriv,(dt k z _).deriv]
  have A:HasDerivAt (fun x:ℝ ↦ -k*exp (-k*x)*cos (k*t)) (k^2*exp (-k*z)*cos (k*t)) z:=by
    convert (((((hasDerivAt_id z).const_mul (-k)).exp).const_mul (-k)).mul_const (cos (k*t))) using 1 <;> simp only [id_eq,mul_one] <;> ring
  have B:HasDerivAt (fun x:ℝ ↦ -k*exp (-k*z)*sin (k*x)) (-k^2*exp (-k*z)*cos (k*t)) t:=by
    convert (((hasDerivAt_id t).const_mul k).sin.const_mul (-k*exp (-k*z))) using 1 <;> simp only [id_eq,mul_one] <;> ring
  rw [A.deriv,B.deriv];ring
def E(k z:ℝ):ℝ:=k^2*exp (-2*k*z)
theorem energy_eq(k z t:ℝ):
    (deriv (fun x ↦u k x t) z)^2+(deriv (u k z) t)^2=E k z:=by
  rw [(dz k z t).deriv,(dt k z t).deriv];unfold E
  have P:exp (-k*z)^2=exp (-2*k*z):=by rw [sq,←exp_add];congr 1;ring
  have Q:=sin_sq_add_cos_sq (k*t)
  calc _=k^2*exp (-k*z)^2*(sin (k*t)^2+cos (k*t)^2):=by ring
       _=_:=by rw [P,Q,mul_one]
def shift (a k z:ℝ):ℝ:=(sqrt (1+a^2*z^2*E k z)-1)/z^2
theorem actual_shift {z:ℝ}(Z:0< z)(a k t:ℝ):
    sqrt (metric z a (deriv (fun x ↦u k x t) z) (deriv (u k z) t)).det -1/z^2=shift a k z:=by
  rw [area_density Z,energy_eq];unfold shift;ring
def normDensity(a k z:ℝ):ℝ:=2*E k z/(sqrt (1+a^2*z^2*E k z)+1)
theorem ratio {a z:ℝ}(A:a≠0)(Z:0< z)(k:ℝ):
    2*shift a k z/a^2=normDensity a k z:=by
  have P:0≤E k z:=by unfold E;positivity
  have S:0≤1+a^2*z^2*E k z:=by positivity
  have C:0< sqrt (1+a^2*z^2*E k z)+1:=by positivity
  unfold shift normDensity
  field_simp [A,Z.ne',C.ne']
  nlinarith only [sq_sqrt S]
theorem density_bound(a k z:ℝ):0≤normDensity a k z ∧ normDensity a k z≤E k z:=by
  have P:0≤E k z:=by unfold E;positivity
  have R:1≤ sqrt (1+a^2*z^2*E k z):=by
    apply (le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg z)) P]
  unfold normDensity
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg P (sub_nonneg.mpr R)]
theorem density_limit (k z:ℝ):Tendsto (fun a:ℝ ↦normDensity a k z) (𝓝 0) (𝓝 (E k z)):=by
  have C:Continuous (fun a:ℝ ↦normDensity a k z):=by unfold normDensity E;fun_prop (disch:=intro;positivity)
  have E0:normDensity 0 k z=E k z:=by simp [normDensity] <;> ring
  rw [←E0];exact (C.continuousAt (x:=0)).tendsto
theorem energy_L1 {k:ℝ}(K:0< k):IntegrableOn (E k) (Ioi (0:ℝ)):=by
  unfold E
  have X:IntegrableOn (fun z:ℝ ↦exp ((-2*k)*z)) (Ioi (0:ℝ)):=integrableOn_exp_mul_Ioi (by linarith) 0
  exact X.const_mul _
theorem energy_integral {k:ℝ}(K:0< k):(∫z in Ioi (0:ℝ),E k z)=k/2:=by
  unfold E
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith: -2*k<0)]
  simp;field_simp [K.ne'] <;> ring
theorem hessian {k:ℝ}(K:0< k):
    Tendsto (fun a:ℝ ↦2*(∫z in Ioi (0:ℝ),shift a k z)/a^2) (𝓝[≠] 0) (𝓝 (k/2)):=by
  have M(a:ℝ):Continuous (fun z:ℝ ↦normDensity a k z):=by
    unfold normDensity E;fun_prop (disch:=intro;positivity)
  have H:=tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (l:=(𝓝[≠] (0:ℝ))) (F:=fun a z ↦normDensity a k z) (f:=E k)
    (E k) (Eventually.of_forall (fun a ↦(M a).aestronglyMeasurable))
    (Eventually.of_forall (fun a ↦ae_of_all _ fun z ↦by rw [Real.norm_eq_abs,abs_of_nonneg (density_bound a k z).1];exact (density_bound a k z).2))
    (energy_L1 K) (ae_of_all _ fun z ↦(density_limit k z).mono_left nhdsWithin_le_nhds)
  rw [energy_integral K] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a A
  rw [←integral_const_mul,←integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z Z
  exact (ratio (show a≠0 from A) (show 0<z from Z) k).symm
#print axioms actual_shift
#print axioms harmonic
#print axioms hessian
end AdS5CFT4.Localization.DefectScalarString
