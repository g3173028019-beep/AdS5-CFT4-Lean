import AdS5CFT4.Perturbative.BFKLLogRadius
import AdS5CFT4.Perturbative.KonishiMirrorTower

/-! # Real Fourier–Laplace modes of the forward Regge kernel

The measured cosine deficit on each positive-radius exponential is a
nonnegative Lorentzian.  Its odd-frequency sum is genuinely absolutely
convergent. No digamma or intercept formula is supplied as an input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real MeasureTheory Set
set_option linter.unusedSimpArgs false

def oddFreq (n:ℕ):ℝ:=2*n+1
def oddZ (s n:ℕ):ℝ:=1/(oddFreq n)^s
theorem oddFreq_pos (n:ℕ):0<oddFreq n:=by unfold oddFreq;positivity
theorem odd_zeta {s:ℕ} (S:1<s):
    HasSum (oddZ s) ((1-1/(2:ℝ)^s)*Konishi.zeta s):=by
  have Z:=Konishi.zsum S
  have A:Summable (fun n:ℕ=>Konishi.zTerm s (2*n)):=Z.summable.comp_injective (fun _ _ E=>by omega)
  have B:HasSum (fun n:ℕ=>Konishi.zTerm s (2*n+1)) ((1/(2:ℝ)^s)*Konishi.zeta s):=by
    apply (Z.mul_left (1/(2:ℝ)^s)).congr_fun;intro n;unfold Konishi.zTerm;push_cast
    rw [show 2*(n:ℝ)+1+1=2*((n:ℝ)+1) by ring,mul_pow];ring
  have F:=A.hasSum.even_add_odd B
  have D:=F.unique Z
  have E:(∑'n:ℕ,Konishi.zTerm s (2*n))=(1-1/(2:ℝ)^s)*Konishi.zeta s:=by linarith
  rw [←E];apply A.hasSum.congr_fun;intro n;unfold Konishi.zTerm oddZ oddFreq;push_cast;rfl

def lap (a w u:ℝ):=exp (-a*u)*(1-cos (w*u))
def band (a w:ℝ):=w^2/(a*(a^2+w^2))
theorem band_nonneg {a:ℝ} (A:0<a) (w:ℝ):0≤band a w:=by unfold band;positivity

theorem damped_cos {a:ℝ} (A:0<a) (w:ℝ):
    IntegrableOn (fun u=>exp (-a*u)*cos (w*u)) (Ioi 0) ∧
    (∫u in Ioi 0,exp (-a*u)*cos (w*u))=a/(a^2+w^2):=by
  let z:ℂ:= -(a:ℂ)+Complex.I*w
  have R:z.re<0:=by simpa [z,Complex.mul_re] using neg_lt_zero.mpr A
  have G:=integrableOn_exp_mul_complex_Ioi R 0
  have X (u:ℝ):(Complex.exp (z*u)).re=exp (-a*u)*cos (w*u):=by
    rw [Complex.exp_re];simp [z,Complex.mul_re,Complex.mul_im]
  refine ⟨G.re.congr (Filter.Eventually.of_forall X),?_⟩
  simp_rw [←X];change (∫u:ℝ in Ioi 0,RCLike.re (Complex.exp (z*(u:ℂ))))=_
  rw [integral_re G,integral_exp_mul_complex_Ioi R]
  simp [z,Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two,div_eq_mul_inv]

theorem lap_period {a:ℝ} (A:0<a) (w:ℝ):
    IntegrableOn (lap a w) (Ioi 0) ∧ (∫u in Ioi 0,lap a w u)=band a w:=by
  obtain ⟨I,E⟩:=damped_cos A w
  have M:=integrableOn_exp_mul_Ioi (neg_lt_zero.mpr A) 0
  have F:lap a w=fun u=>exp (-a*u)-exp (-a*u)*cos (w*u):=funext (fun u=>by unfold lap;ring)
  rw [F,integral_sub M I,integral_exp_mul_Ioi (neg_lt_zero.mpr A),E];refine ⟨M.sub I,?_⟩
  unfold band;norm_num;field_simp [A.ne',show a^2+w^2≠0 by positivity];ring

theorem band_le {a:ℝ} (A:0<a) (w:ℝ):band a w≤w^2/a^3:=by
  unfold band;apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  nlinarith [mul_nonneg A.le (sq_nonneg w)]
theorem band_sum (w:ℝ):Summable (fun n=>band (oddFreq n) w):=by
  have H:=((odd_zeta (s:=3) (by norm_num)).mul_left (w^2)).summable
  apply Summable.of_nonneg_of_le (fun n=>band_nonneg (oddFreq_pos n) w) _ H
  intro n;simpa [oddZ,div_eq_mul_inv] using band_le (oddFreq_pos n) w

def excess (w u:ℝ):=exp (-u)*(1-cos (w*u))/(1-exp (-u)^2)
theorem expanding {u:ℝ} (U:0<u) (w:ℝ):
    HasSum (fun n=>lap (oddFreq n) w u) (excess w u):=by
  have H:=exp_lt_one_iff.mpr (neg_lt_zero.mpr U)
  have P:exp (-u)^2<1:=by nlinarith [mul_lt_mul_of_pos_left H (exp_pos (-u))]
  have G:=(hasSum_geometric_of_lt_one (sq_nonneg (exp (-u))) P).mul_left (exp (-u)*(1-cos (w*u)))
  rw [show excess w u=exp (-u)*(1-cos (w*u))*(1-exp (-u)^2)⁻¹ by unfold excess;ring]
  apply G.congr_fun;intro n
  unfold lap oddFreq;rw [←exp_natCast_mul,←exp_natCast_mul];push_cast
  rw [show -(2*(n:ℝ)+1)*u=(-u)+n*(2*(-u)) by ring,exp_add];ring

theorem measure_bands (w:ℝ):
    IntegrableOn (excess w) (Ioi 0) ∧ (∫u in Ioi 0,excess w u)=∑'n,band (oddFreq n) w:=by
  have I (n:ℕ):IntegrableOn (lap (oddFreq n) w) (Ioi 0):=(lap_period (oddFreq_pos n) w).1
  have N (n:ℕ):(∫u in Ioi 0,‖lap (oddFreq n) w u‖)=band (oddFreq n) w:=by
    rw [←(lap_period (oddFreq_pos n) w).2];apply integral_congr_ae;filter_upwards with u
    exact Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (cos_le_one _)))
  have S:Summable (fun n:ℕ=>∫u in Ioi 0,‖lap (oddFreq n) w u‖):=by simp_rw [N];exact band_sum w
  have EQ:(fun u=>∑'n,lap (oddFreq n) w u)=ᵐ[volume.restrict (Ioi 0)]excess w:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u U;exact (expanding U w).tsum_eq
  refine ⟨?_,?_⟩
  · by_cases W:w=0
    · subst w;rw [show excess 0=fun _=>0 by funext u;simp [excess]];exact integrable_zero ..
    · apply Integrable.of_integral_ne_zero
      rw [←integral_congr_ae EQ,←integral_tsum_of_summable_integral_norm I S]
      simp_rw [(lap_period (oddFreq_pos _) w).2]
      have T:= (band_sum w).le_tsum 0 (fun n _=>band_nonneg (oddFreq_pos n) w)
      exact (lt_of_lt_of_le (show 0<band (oddFreq 0) w by unfold band oddFreq;positivity) T).ne'
  · rw [←integral_congr_ae EQ,←integral_tsum_of_summable_integral_norm I S];simp_rw [(lap_period (oddFreq_pos _) w).2]

end AdS5CFT4.Perturbative.Regge
#print axioms AdS5CFT4.Perturbative.Regge.measure_bands
