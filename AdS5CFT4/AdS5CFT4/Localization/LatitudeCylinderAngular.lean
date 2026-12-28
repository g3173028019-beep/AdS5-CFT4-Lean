import AdS5CFT4.Localization.AnnularWilsonClosed
import AdS5CFT4.Localization.SchurGasSpectrum
/-! # True circular Fourier coefficient of the exponential latitude weight

The annular Laurent walk computed in the Hermite matrix model also
equals the literal compact-circle Fourier integral.  This proof is by
an actual finite-power recurrence and absolutely integrable Taylor
summation. It applies to two distinct nested latitude loops, whose
planar contour prescription itself is a separate physical input.
-/
noncomputable section
open MeasureTheory Filter Finset Complex
open scoped ComplexConjugate Topology
namespace AdS5CFT4.Localization.LatitudeCylinder
open SchurGas Annular
def char(d:ℤ)(x:ℝ):ℂ:=Complex.exp ((d:ℂ)*(2*Real.pi*Complex.I)*(x:ℂ))
theorem char_add(d e:ℤ)(x:ℝ):char (d+e) x=char d x*char e x:=by
  unfold char
  rw [←Complex.exp_add];congr 1;push_cast;ring
theorem char_zero(x:ℝ):char 0 x=1:=by simp [char]
theorem char_norm(d:ℤ)(x:ℝ):‖char d x‖=1:=by
  unfold char
  rw [show ((d:ℂ)*(2*(Real.pi:ℂ)*I)*(x:ℂ))=(((d:ℝ)*2*Real.pi*x:ℝ):ℂ)*I by push_cast;ring]
  exact norm_exp_ofReal_mul_I _
@[fun_prop] theorem char_cont(d:ℤ):Continuous (char d):=by unfold char;fun_prop
theorem char_integral(d:ℤ):(∫x,char d x ∂circle)=if d=0 then 1 else 0:=by
  simpa only [orbit_mixed,sub_zero,char] using orthogonality d 0
def wave(x:ℝ):ℂ:=char 1 x+char (-1) x
@[fun_prop] theorem wave_cont:Continuous wave:=by unfold wave;fun_prop
theorem wave_norm(x:ℝ):‖wave x‖≤2:=by
  unfold wave
  simpa only [char_norm,one_add_one_eq_two] using norm_add_le (char 1 x) (char (-1) x)
theorem wave_integrable(p:ℕ)(d:ℤ):Integrable (fun x↦wave x^p*char (-d) x) circle:=by
  apply Integrable.mono' (integrable_const ((2:ℝ)^p)) (show Continuous _ by fun_prop).aestronglyMeasurable
  exact Eventually.of_forall (fun x↦by rw [norm_mul,norm_pow,char_norm,mul_one];exact pow_le_pow_left₀ (norm_nonneg _) (wave_norm x) _)
theorem moment(p:ℕ)(d:ℤ):(∫x,wave x^p*char (-d) x ∂circle)=(walk p d:ℂ):=by
  induction p generalizing d with
  | zero=>
    simp only [pow_zero,one_mul,char_integral,walk]
    by_cases D:d=0 <;> simp [D]
  | succ p ih=>
    have E(x:ℝ):wave x^(p+1)*char (-d) x=
        wave x^p*char (-(d-1)) x+wave x^p*char (-(d+1)) x:=by
      rw [pow_succ,wave]
      -- Keep the previous powers at the same actual wave.
      rw [show -(d-1)=1+(-d) by ring,show -(d+1)=(-1)+(-d) by ring,char_add,char_add]
      ring
    simp_rw [E]
    rw [integral_add (wave_integrable p _) (wave_integrable p _),ih,ih,walk]
    push_cast;rfl
def term(u:ℝ)(d:ℤ)(p:ℕ)(x:ℝ):ℂ:=(expCoeff u p:ℂ)*wave x^p*char (-d) x
theorem term_int(u:ℝ)(d:ℤ)(p:ℕ):Integrable (term u d p) circle:=by
  unfold term
  simpa only [←mul_assoc] using (wave_integrable p d).const_mul (expCoeff u p:ℂ)
theorem term_norm_le{u:ℝ}(U:0≤u)(d:ℤ)(p:ℕ)(x:ℝ):‖term u d p x‖≤expCoeff (2*u) p:=by
  unfold term expCoeff
  rw [norm_mul,norm_mul,Complex.norm_real,norm_pow,char_norm,mul_one,Real.norm_of_nonneg (by positivity),mul_pow]
  have H:=pow_le_pow_left₀ (norm_nonneg _) (wave_norm x) p
  calc _≤u^p/(p.factorial:ℝ)*2^p:=mul_le_mul_of_nonneg_left H (by positivity)
    _=_:=by ring
theorem norm_integrals_sum{u:ℝ}(U:0≤u)(d:ℤ):Summable (fun p:ℕ↦∫x,‖term u d p x‖ ∂circle):=by
  apply (exp_coeff_sum (2*u)).summable.of_nonneg_of_le (fun _↦integral_nonneg (fun _↦norm_nonneg _))
  intro p
  calc _≤∫_x,expCoeff (2*u) p ∂circle:=integral_mono (term_int u d p).norm (integrable_const _) (term_norm_le U d p)
    _=_:=by simp [integral_const,measureReal_def,circle_mass]
theorem exp_series_point(u:ℝ)(d:ℤ)(x:ℝ):
    (∑'p,term u d p x)=Complex.exp ((u:ℂ)*wave x)*char (-d) x:=by
  have E(p:ℕ):term u d p x=((u:ℂ)*wave x)^p/(p.factorial:ℂ)*char (-d) x:=by
    unfold term expCoeff
    push_cast
    rw [mul_pow]
    ring
  simp_rw [E]
  rw [tsum_mul_right]
  congr 1
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
theorem actual_fourier{u:ℝ}(U:0≤u)(d:ℕ):
    (∫x,Complex.exp ((u:ℂ)*wave x)*char (-(d:ℤ)) x ∂circle)=(besselI u d:ℂ):=by
  simp_rw [←exp_series_point]
  rw [←integral_tsum_of_summable_integral_norm (term_int u _) (norm_integrals_sum U _)]
  have E(p:ℕ):(∫x,term u (d:ℤ) p x ∂circle)=(modeTerm u (d:ℤ) p:ℂ):=by
    unfold term modeTerm
    simp_rw [mul_assoc]
    rw [integral_const_mul,moment,Complex.ofReal_mul]
  simp_rw [E,←Complex.ofReal_tsum]
  rw [←angularMode,angular_bessel]
#print axioms moment
#print axioms actual_fourier
end AdS5CFT4.Localization.LatitudeCylinder
