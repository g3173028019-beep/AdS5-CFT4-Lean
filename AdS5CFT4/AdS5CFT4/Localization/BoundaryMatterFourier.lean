import AdS5CFT4.Localization.BoundaryMatterMeasure
import AdS5CFT4.Localization.WallHyper
/-! Actual all-n Fourier transform of the boundary hypermultiplet
weight, using the genuine sigmoid substitution/Euler beta integral.
Reuse the common mathematical sigmoid/boltz infrastructure (4/3),
not any ABJM dynamics. Both weights are strictly positive.
Waddell 2612.17536 equations (4.10)-(4.11). -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryMatter
open AdS4CFT3.QuantumGas AdS4CFT3.Oscillatory

def freq(n:ℕ)(p:ℝ):ℂ:=(n:ℂ)/2+(p:ℂ)*Complex.I
def gammaWeight(n:ℕ)(p:ℝ):ℝ:=‖Complex.Gamma (freq n p)‖^2/(2*π*Real.Gamma n)
theorem freq_pos{n:ℕ}(N:0<n)(p:ℝ):0<(freq n p).re:=by unfold freq;simp [Complex.add_re,Complex.mul_re];positivity
theorem freq_compl(n:ℕ)(p:ℝ):(n:ℂ)-freq n p=star (freq n p):=by
  apply Complex.ext <;> simp [freq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;> ring
theorem bell_pos(x:ℝ):0<boltz x:=by unfold boltz;positivity
theorem bell_le(x:ℝ):boltz x≤1:=by unfold boltz;apply inv_le_one_of_one_le₀;nlinarith [one_le_cosh (x/2)]
theorem bell_power_L1{n:ℕ}(N:0<n):Integrable (fun x:ℝ↦boltz x^n):=by
  apply boltz_integrable.mono'
  · exact (show Continuous (fun x:ℝ↦boltz x^n) by unfold boltz;fun_prop (disch:=intro;positivity)).aestronglyMeasurable
  · filter_upwards with x
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero N.ne'
    rw [Real.norm_eq_abs,abs_of_pos (pow_pos (bell_pos x) _),pow_succ]
    exact mul_le_of_le_one_left (bell_pos x).le (pow_le_one₀ (bell_pos x).le (bell_le x))

private theorem betaPull(n:ℕ)(p x:ℝ):
    let y:=sigmoid x
    (y*(1-y)) • ((y:ℂ)^(freq n p-1)*(1-(y:ℂ))^(((n:ℂ)-freq n p)-1)) =
      (boltz x:ℂ)^n*char p x:=by
  let y:=sigmoid x
  let w:=1-y
  have hy:0<y:=sigmoid_pos _
  have hw:0<w:=sub_pos.mpr (sigmoid_lt_one _)
  have hrel:y*exp (-x)=w:=(sigmoid_mul_rexp_neg x).trans (sigmoid_neg x)
  have hlog:log y=log w+x:=by
    have E:=congrArg log hrel
    rw [log_mul hy.ne' (exp_pos _).ne',log_exp] at E
    linarith
  have hb:boltz x=w*exp (x/2):=by
    show boltz x=(1-sigmoid x)*exp (x/2)
    rw [←sigmoid_neg,sigmoid_def,neg_neg]
    unfold boltz
    rw [cosh_eq,exp_neg,show exp x=exp (x/2)^2 by rw [sq,←exp_add];congr 1;ring]
    field_simp;ring
  have hj:((y*w:ℝ):ℂ)=Complex.exp (((log y+log w):ℝ):ℂ):=by
    rw [←Complex.ofReal_exp,exp_add,exp_log hy,exp_log hw]
  have hbC:(boltz x:ℂ)=Complex.exp (((log w+x/2):ℝ):ℂ):=by
    rw [←Complex.ofReal_exp,exp_add,exp_log hw,hb]
  change (y*w) • ((y:ℂ)^(freq n p-1)*(1-(y:ℂ))^(((n:ℂ)-freq n p)-1))=_
  rw [show (1-(y:ℂ))=(w:ℂ) by dsimp [w];push_cast;rfl,Complex.real_smul,hj,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'),
      ←Complex.ofReal_log hy.le,←Complex.ofReal_log hw.le,←mul_assoc,←Complex.exp_add,←Complex.exp_add,
      hbC,←Complex.exp_nat_mul,char,←Complex.exp_add]
  congr 1
  rw [hlog]
  unfold freq
  push_cast;ring

theorem raw_transform{n:ℕ}(N:0<n)(p:ℝ):
    (∫x:ℝ,(boltz x:ℂ)^n*char p x)=
      ((‖Complex.Gamma (freq n p)‖^2/Real.Gamma n:ℝ):ℂ):=by
  let a:=freq n p
  let b:ℂ:=(n:ℂ)-a
  let g(y:ℝ):ℂ:=(y:ℂ)^(a-1)*(1-(y:ℂ))^(b-1)
  have S:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=Set.univ)
    MeasurableSet.univ (fun x _↦(hasDerivAt_sigmoid x).hasDerivWithinAt)
    (sigmoid_strictMono.monotone.monotoneOn Set.univ) g
  rw [Set.image_univ,range_sigmoid,setIntegral_univ] at S
  have B:(∫x:ℝ,(boltz x:ℂ)^n*char p x)=Complex.betaIntegral a b:=by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    calc _=∫x:ℝ,(sigmoid x*(1-sigmoid x)) • g (sigmoid x):=integral_congr_ae (.of_forall fun x↦(betaPull n p x).symm)
         _=_:=S.symm
  have A:0<a.re:=freq_pos N p
  have D:0<b.re:=by unfold b a;rw [freq_compl];simpa using A
  have J:=Complex.Gamma_mul_Gamma_eq_betaIntegral A D
  rw [show a+b=(n:ℂ) by dsimp [b];ring] at J
  have H:Complex.Gamma a*Complex.Gamma b=(‖Complex.Gamma a‖^2:ℝ):=by
    unfold b a
    rw [freq_compl]
    change Complex.Gamma (freq n p)*Complex.Gamma ((starRingEnd ℂ) (freq n p))=_
    rw [Complex.Gamma_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [H] at J
  have E:0<Real.Gamma n:=Real.Gamma_pos_of_pos (by exact_mod_cast N)
  rw [B,Complex.ofReal_div,←Complex.Gamma_ofReal,Complex.ofReal_natCast]
  apply (eq_div_iff (show Complex.Gamma (n:ℂ)≠0 by exact Complex.Gamma_ne_zero_of_re_pos (by simpa using (show (0:ℝ)<n by exact_mod_cast N)))).mpr
  simpa [mul_comm] using J.symm

theorem hyper_eq(n:ℕ)(x:ℝ):(hyperWeight n).w x=boltz (2*π*x)^n:=by
  change (2*cosh (π*x))⁻¹^n=boltz (2*π*x)^n
  unfold boltz
  rw [show (2*π*x)/2=π*x by ring]
theorem hyper_L1{n:ℕ}(N:0<n):Integrable (hyperWeight n).w:=by
  rw [show (hyperWeight n).w=fun x↦boltz (2*π*x)^n from funext (hyper_eq n)]
  exact (integrable_comp_mul_left_iff (fun x:ℝ↦boltz x^n) (R:=2*π) (by positivity)).2 (bell_power_L1 N)
theorem actual_transform{n:ℕ}(N:0<n)(p:ℝ):
    (∫x:ℝ,((hyperWeight n).w x:ℂ)*char p (2*π*x))=(gammaWeight n p:ℂ):=by
  simp_rw [hyper_eq,Complex.ofReal_pow]
  rw [Measure.integral_comp_mul_left (fun x:ℝ↦(boltz x:ℂ)^n*char p x),abs_of_pos (by positivity),
    raw_transform N,Complex.real_smul,←Complex.ofReal_mul]
  congr 1
  unfold gammaWeight
  ring

theorem gammaWeight_pos{n:ℕ}(N:0<n)(p:ℝ):0<gammaWeight n p:=by
  unfold gammaWeight
  positivity [norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (freq_pos N p)),
    Real.Gamma_pos_of_pos (show (0:ℝ)<n by exact_mod_cast N)]
theorem gammaWeight_cont{n:ℕ}(N:0<n):Continuous (gammaWeight n):=by
  have C:Continuous (freq n):=by unfold freq;fun_prop
  have G:Continuous (fun p↦Complex.Gamma (freq n p)):=by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply (Complex.continuousAt_Gamma (freq n p) ?_).comp C.continuousAt
    intro k E
    have H:=freq_pos N p
    rw [E] at H
    simp at H
    exact (not_lt_of_ge (Nat.cast_nonneg k)) H
  unfold gammaWeight
  exact (G.norm.pow 2).div_const _
theorem gammaWeight_upper{n:ℕ}(N:0<n)(p:ℝ):
    gammaWeight n p≤∫x,(hyperWeight n).w x:=by
  have E:=norm_integral_le_integral_norm (μ:=volume) (f:=fun x:ℝ↦((hyperWeight n).w x:ℂ)*char p (2*π*x))
  rw [actual_transform N,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gammaWeight_pos N p)] at E
  simpa [norm_mul,char_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ((hyperWeight n).pos _)] using E

def dualWeight(n:ℕ)(N:0<n):Weight where
  w:=gammaWeight n
  cont:=gammaWeight_cont N
  pos:=gammaWeight_pos N
  bound:=∫x,(hyperWeight n).w x
  bound_pos:=integral_pos_of_integrable_nonneg_ne_zero (x:=(0:ℝ)) (hyperWeight n).cont (hyper_L1 N)
    (fun x↦((hyperWeight n).pos x).le) ((hyperWeight n).pos 0).ne'
  upper:=gammaWeight_upper N

#print axioms raw_transform
#print axioms actual_transform
#print axioms gammaWeight_pos
end AdS5CFT4.Localization.BoundaryMatter
