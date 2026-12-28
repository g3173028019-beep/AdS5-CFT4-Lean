import AdS5CFT4.SUSY.HahnVerticalProfile
import AdS5CFT4.SUSY.PositiveGaussKernels

/-! # The actual beta moments of the collinear wave
Positive sigmoid coordinates express the projected inverse Mellin contour
as a compact Euclidean Euler average. The normalized Taylor coefficients
obey the same recurrence as the analytic 4d collinear block. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.Hahn
open BetaContour PositiveBlock

def density (i j:ℕ)(x:ℝ):= sigmoid x^i*(1-sigmoid x)^j
def mass (i j:ℕ):ℝ:=Gamma i*Gamma j/Gamma (i+j)
def bin (k m:ℕ):ℝ:=((m+k).choose k:ℝ)

theorem log_power {u:ℝ}(U:0<u)(i:ℕ):Complex.exp ((log u:ℂ)*(i:ℂ))=(u:ℂ)^i:=by
  rw [mul_comm,Complex.exp_natCast_mul,←Complex.ofReal_exp,exp_log U]
theorem nat_profile (i j:ℕ)(x:ℝ):profile i j x=(density i j x:ℝ):=by
  unfold profile L X Y density;rw [Complex.exp_add];push_cast only [Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [log_power (sigmoid_pos x),log_power (sub_pos.mpr (sigmoid_lt_one x))]
theorem density_pos (i j:ℕ)(x:ℝ):0<density i j x:=
  mul_pos (pow_pos (sigmoid_pos x) i) (pow_pos (sub_pos.mpr (sigmoid_lt_one x)) j)
theorem density_int {i j:ℕ}(I:0 < i)(J:0 < j):Integrable (density i j):=by
  apply (ip (a:=(i:ℝ)) (b:=(j:ℝ)) (by exact_mod_cast I) (by exact_mod_cast J)).re.congr
  filter_upwards with x;change (profile i j x).re=density i j x;rw [nat_profile,Complex.ofReal_re]
theorem density_mass {i j:ℕ}(I:0 < i)(J:0 < j):∫x,density i j x=mass i j:=by
  have H:=integral_profile (a:=(i:ℝ)) (b:=(j:ℝ)) (by exact_mod_cast I) (by exact_mod_cast J)
  have eq:(∫x,profile i j x).re=∫x,density i j x:=by
    have T:(∫x,(profile i j x).re)=(∫x,profile i j x).re:=integral_re (ip (a:=(i:ℝ)) (b:=(j:ℝ)) (by exact_mod_cast I) (by exact_mod_cast J))
    rw [←T]
    simp_rw [nat_profile,Complex.ofReal_re]
  rw [←eq,H];rfl

theorem bin_step (k m:ℕ):(m+1:ℝ)*bin k (m+1)=(m+k+1:ℝ)*bin k m:=by
  unfold bin
  rw [←Nat.choose_symm_add (a:=m+1) (b:=k),←Nat.choose_symm_add (a:=m) (b:=k)]
  have H:=Nat.add_one_mul_choose_eq (m+k) m
  rw [show m+1+k=m+k+1 by omega,mul_comm ((m:ℝ)+1)]
  exact_mod_cast H.symm

theorem mass_step {i j:ℕ}(I:0 < i)(J:0 < j):mass (i+1) j=((i:ℝ)/(i+j))*mass i j:=by
  unfold mass;push_cast only [Nat.cast_succ]
  have a:0<(i:ℝ):=by exact_mod_cast I
  have b:0<(j:ℝ):=by exact_mod_cast J
  rw [show (i:ℝ)+1+j=(i+j)+1 by ring,Real.Gamma_add_one a.ne',Real.Gamma_add_one (add_pos a b).ne']
  field_simp [(add_pos a b).ne',(Gamma_pos_of_pos (add_pos a b)).ne']

theorem coefficient (k m:ℕ):bin k m*mass (k+1+m) (k+1)=mass (k+1) (k+1)*coeff (k+1:ℝ) m:=by
  induction m with
  | zero=>simp [bin,coeff]
  | succ m ih=>
    rw [show k+1+(m+1)=k+1+m+1 by omega,mass_step (i:=k+1+m) (j:=k+1) (by omega) (by omega),coeff]
    have d:(m+1:ℝ)≠0:=by positivity
    have p:((k+1+m:ℝ)+(k+1))≠0:=by positivity
    have next:bin k (m+1)=((m+k+1:ℝ)*bin k m)/(m+1:ℝ):=by
      apply (eq_div_iff d).mpr;rw [mul_comm];exact bin_step k m
    have L:mass (k+1) (k+1)*(step (k+1:ℝ) m*coeff (k+1:ℝ) m)=
        step (k+1:ℝ) m*(bin k m*mass (k+1+m) (k+1)):=by rw [ih];ring
    rw [L,next];unfold step;push_cast
    rw [show (2*((k:ℝ)+1)+m)=((k+1+m)+(k+1)) by ring]
    field_simp [d,p];ring

#print axioms coefficient
end AdS5CFT4.SUSY.Hahn
