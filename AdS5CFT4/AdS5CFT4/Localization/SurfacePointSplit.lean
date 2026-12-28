import AdS5CFT4.Localization.SurfaceSplitSpectrum
import AdS5CFT4.Localization.SurfaceGreenRadial
/-! # Genuine four-dimensional separated two-point difference
Input the α=0 quadratic spectrum and polarization coefficients for
distinct Levi blocks (2406.08541 E.27,E.36), m>1, so the radial masses
ν±1 lie on the stated positive branch. The H³ Green factor at a real
longitudinal split ℓ>0 is exp(-νℓ)/(4π sinh ℓ). We keep each phase and
paired integer mode before coincidence, and take a genuine limit in
the same angular direction. Unlike a termwise coincident divergent
Fourier series, this derivation uses absolute summability at ℓ>0. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfacePointSplit
open SurfaceSplitSpectrum
def μ(m n:ℝ):=sqrt (n^2+m^2)
abbrev G:=SurfaceGreenRadial.G
def χ(n θ:ℝ):ℂ:=Complex.exp (((n*θ:ℝ):ℂ)*Complex.I)
theorem χnorm(n θ:ℝ):‖χ n θ‖=1:=Complex.norm_exp_ofReal_mul_I _
def v(m t n:ℝ):=exp (-μ m n*t)
def mixed(m t n:ℝ):=v m t n*(cosh t-n/(μ m n)*sinh t)
theorem μneg(m n:ℝ):μ m (-n)=μ m n:=by unfold μ;rw [neg_sq]
theorem μpos {m:ℝ}(M:0< m)(n:ℝ):0< μ m n:=by unfold μ;positivity
theorem mixed_shift {m:ℝ}(M:0< m)(t n:ℝ):
    mixed m t n=(1/2-n/(2*μ m n))*exp (-(μ m n-1)*t)+
     (1/2+n/(2*μ m n))*exp (-(μ m n+1)*t):=by
  unfold mixed v;rw [cosh_eq,sinh_eq,show -(μ m n-1)*t= -μ m n*t+t by ring,show -(μ m n+1)*t= -μ m n*t-t by ring,
      exp_add,exp_sub,exp_neg];ring
theorem true_mixed {m t:ℝ}(M:0< m)(T:0< t)(n:ℝ):
    mixed m t n/(4*π*sinh t)=
      (1/2-n/(2*μ m n))*G (μ m n-1) t+(1/2+n/(2*μ m n))*G (μ m n+1) t:=by
  rw [mixed_shift M];unfold G SurfaceGreenRadial.G;ring
theorem vneg(m t n:ℝ):v m t (-n)=v m t n:=by unfold v;rw [μneg]
theorem mixpair(m t n:ℝ):mixed m t n+mixed m t (-n)=2*cosh t*v m t n:=by
  unfold mixed;rw [μneg,vneg];ring
theorem mzero(m t:ℝ):mixed m t 0=cosh t*v m t 0:=by unfold mixed;simp;ring
theorem νcast(m t:ℝ)(n:ℕ):v m t (n:ℝ)=e m t n:=rfl
theorem ratio {m:ℝ}(M:0< m)(n:ℝ):|n/(μ m n)|≤1:=by
  rw [abs_div,abs_of_pos (μpos M n),div_le_one (μpos M n)]
  unfold μ;apply (le_sqrt (abs_nonneg _) (by positivity)).mpr
  rw [sq_abs];nlinarith
theorem mixbound {m t:ℝ}(M:0< m)(T:0< t)(n:ℝ):
    |mixed m t n|≤exp t*v m t n:=by
  unfold mixed
  rw [abs_mul,abs_of_pos (show 0<v m t n by exact exp_pos _)]
  have E:|cosh t-n/(μ m n)*sinh t|≤cosh t+sinh t:=by
    apply (abs_sub _ _).trans
    rw [abs_of_pos (cosh_pos _),abs_mul,abs_of_nonneg (sinh_pos_iff.mpr T).le]
    nlinarith only [mul_le_mul_of_nonneg_right (ratio M n) (sinh_pos_iff.mpr T).le]
  have Q:=mul_le_mul_of_nonneg_left E (show 0≤v m t n from (exp_pos _).le)
  have V:cosh t+sinh t=exp t:=by rw [cosh_eq,sinh_eq];ring
  rw [V,mul_comm (v m t n) (exp t)] at Q;exact Q
def easyPair(m t θ:ℝ)(n:ℕ):ℂ:=
   χ ((n:ℝ)+1) θ*(v m t ((n:ℝ)+1):ℂ)+χ (-((n:ℝ)+1)) θ*(v m t (-((n:ℝ)+1)):ℂ)
def complexPair(m t θ:ℝ)(n:ℕ):ℂ:=
   χ ((n:ℝ)+1) θ*(mixed m t ((n:ℝ)+1):ℂ)+χ (-((n:ℝ)+1)) θ*(mixed m t (-((n:ℝ)+1)):ℂ)
def easy(m t θ:ℝ):ℂ:= (v m t 0:ℂ)+∑'n:ℕ,easyPair m t θ n
def comp(m t θ:ℝ):ℂ:= χ (-1) θ*((mixed m t 0:ℂ)+∑'n:ℕ,complexPair m t θ n)
theorem easy_abs (m:ℝ){t:ℝ}(T:0< t)(θ:ℝ):Summable (easyPair m t θ):=by
  let g:=fun n:ℕ ↦2*e m t (n+1)
  apply Summable.of_norm_bounded (g:=g) ((summable_e m T).mul_left 2)
  intro n;unfold easyPair
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,χnorm,χnorm,one_mul,one_mul,Complex.norm_real,Complex.norm_real,vneg]
  simp only [Real.norm_eq_abs,abs_of_nonneg (show 0≤v m t ((n:ℝ)+1) from (exp_pos _).le)]
  dsimp [g];rw [←νcast,Nat.cast_succ];linarith
theorem comp_abs {m t:ℝ}(M:0< m)(T:0< t)(θ:ℝ):Summable (complexPair m t θ):=by
  let g:=fun n:ℕ ↦(2*exp t)*e m t (n+1)
  apply Summable.of_norm_bounded (g:=g) ((summable_e m T).mul_left _)
  intro n;unfold complexPair
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,χnorm,χnorm,one_mul,one_mul,Complex.norm_real,Complex.norm_real]
  simp only [Real.norm_eq_abs]
  have A:=mixbound M T ((n:ℝ)+1)
  have B:=mixbound M T (-((n:ℝ)+1))
  rw [vneg] at B
  dsimp [g];rw [←νcast,Nat.cast_succ]
  nlinarith only [A,B]
theorem phase_zero(n:ℝ):χ n 0=1:=by simp [χ]
theorem easy_zero(m:ℝ){t:ℝ}(T:0< t):easy m t 0=(S m t:ℝ):=by
  unfold easy S
  simp only [easyPair,phase_zero,one_mul,vneg]
  have H(n:ℕ):((v m t ((n:ℝ)+1):ℂ)+(v m t ((n:ℝ)+1):ℂ))=(2:ℂ)*(e m t (n+1):ℂ):=by rw [←Nat.cast_succ,νcast];ring
  simp_rw [H,tsum_mul_left]
  rw [←Complex.ofReal_tsum (fun n:ℕ ↦ e m t (n+1))];simp [v,μ,e,ν]
theorem comp_zero {m t:ℝ}(M:0< m)(T:0< t):comp m t 0=(cosh t*S m t:ℝ):=by
  unfold comp S
  simp only [complexPair,phase_zero,one_mul,mzero]
  have H(n:ℕ):((mixed m t ((n:ℝ)+1):ℂ)+(mixed m t (-((n:ℝ)+1)):ℂ))=
      ((2*cosh t:ℝ):ℂ)*(e m t (n+1):ℂ):=by
    rw [←Complex.ofReal_add,mixpair,←Nat.cast_succ,νcast,Complex.ofReal_mul]
  simp_rw [H,tsum_mul_left]
  rw [←Complex.ofReal_tsum (fun n:ℕ ↦ e m t (n+1))];push_cast;unfold v μ e ν;ring
def difference(m g r t θ:ℝ):ℂ:= -(g^2/(16*π^2*r^2*sinh t):ℝ)*(comp m t θ-easy m t θ)
theorem real_difference {m t:ℝ}(M:0< m)(T:0< t)(g r:ℝ):
    difference m g r t 0=(-(g^2/(16*π^2*r^2))*((cosh t-1)/sinh t)*S m t:ℝ):=by
  rw [difference,comp_zero M T,easy_zero _ T];push_cast
  by_cases R:r=0
  · simp [R]
  · field_simp [show (r:ℂ)≠0 by exact_mod_cast R,show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero,
       show (sinh t:ℂ)≠0 by exact_mod_cast (sinh_pos_iff.mpr T).ne'] <;> ring
theorem half_ratio {t:ℝ}(T:0< t):(cosh t-1)/sinh t=sinh (t/2)/cosh (t/2):=by
  have P:0<sinh (t/2):=sinh_pos_iff.mpr (half_pos T)
  have C:cosh t=cosh (t/2)^2+sinh (t/2)^2:=by rw [←cosh_two_mul,show 2*(t/2)=t by ring]
  have S:sinh t=2*sinh (t/2)*cosh (t/2):=by rw [←sinh_two_mul,show 2*(t/2)=t by ring]
  rw [C,S]
  field_simp [P.ne',ne_of_gt (cosh_pos (t/2))]
  linear_combination cosh_sq_sub_sinh_sq (t/2)
theorem factor_limit:Tendsto (fun t:ℝ ↦(sinh (t/2)/cosh (t/2))/t) (𝓝[>] 0) (𝓝 (1/2)):=by
  have D:HasDerivAt (fun t:ℝ ↦sinh (t/2)) (1/2) 0:=by
    have A:HasDerivAt (fun t:ℝ ↦ t/2) (1/2) 0:=(hasDerivAt_id (0:ℝ)).div_const 2
    simpa using A.sinh
  have L:Tendsto (fun t:ℝ ↦sinh (t/2)/t) (𝓝[>] 0) (𝓝 (1/2)):=by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using D.tendsto_slope_zero_right
  have C:Tendsto (fun t:ℝ ↦cosh (t/2)) (𝓝[>] 0) (𝓝 1):=by
    have H:Continuous (fun t:ℝ ↦cosh (t/2)):=by fun_prop
    simpa using (H.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  convert L.div C (by norm_num) using 1
  · funext t;change (sinh (t/2)/cosh (t/2))/t=(sinh (t/2)/t)/cosh (t/2);ring
  · ring
theorem coincident {m:ℝ}(M:0< m)(g r:ℝ):
    Tendsto (fun t:ℝ ↦difference m g r t 0) (𝓝[>] 0) (𝓝 ((-g^2/(16*π^2*r^2):ℝ):ℂ)):=by
  have K:=((factor_limit.mul (limit M.le)).const_mul (-g^2/(16*π^2*r^2)))
  have H:Tendsto (fun t:ℝ ↦((-(g^2/(16*π^2*r^2))*((sinh (t/2)/cosh (t/2))/t)*(t*S m t):ℝ):ℂ)) (𝓝[>] 0) (𝓝 ((-g^2/(16*π^2*r^2):ℝ):ℂ)):=by
    have Q:=Complex.continuous_ofReal.continuousAt.tendsto.comp K
    convert Q using 1
    · funext t;simp only [Function.comp_apply,Complex.ofReal_inj];ring
    · norm_num
  apply H.congr';filter_upwards [self_mem_nhdsWithin] with t T
  have P:0<t:=T
  rw [real_difference M P,half_ratio P];congr 1;field_simp [P.ne'] <;> ring
#print axioms easy_abs
#print axioms comp_abs
#print axioms coincident
end AdS5CFT4.Localization.SurfacePointSplit
