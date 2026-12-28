import AdS5CFT4.Moduli.GlobalHKLLFourier
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKHKLL
open Real Set MeasureTheory
open AdS5CFT4.Moduli.GlobalKG.HKLL (lo hi cosLogIntegral logCos_fourier)
open scoped Interval
def freq(k n:ℕ):ℝ:=(k:ℝ)+4+2*(n:ℝ)
def weighted(k:ℕ)(w t:ℝ):ℝ:=log (cos t)*(cos t^k*cos (w*t))
def row(k n:ℕ):ℝ:=∫t in lo..hi,weighted k (freq k n) t
lemma weighted_int(k:ℕ)(w:ℝ):IntervalIntegrable (weighted k w) volume lo hi:=by
 unfold weighted
 have C:Continuous (fun t:ℝ=>cos t^k*cos (w*t)):=by fun_prop
 exact intervalIntegrable_log_cos.mul_continuousOn C.continuousOn
lemma row_zero(n:ℕ):row 0 n=cosLogIntegral (n+2):=by
 unfold row cosLogIntegral weighted
 apply intervalIntegral.integral_congr;intro t _
 have W:freq 0 n=2*((n+2:ℕ):ℝ):=by unfold freq;push_cast;ring
 rw [W];simp
theorem row_rec(k n:ℕ):row (k+1) n=(row k n+row k (n+1))/2:=by
 have E:(fun t=>weighted (k+1) (freq (k+1) n) t)=fun t=>(weighted k (freq k n) t+weighted k (freq k (n+1)) t)/2:=by
  funext t
  have A:freq (k+1) n*t-t=freq k n*t:=by unfold freq;push_cast;ring
  have B:freq (k+1) n*t+t=freq k (n+1)*t:=by unfold freq;push_cast;ring
  unfold weighted
  rw [pow_succ,←A,←B,cos_sub,cos_add];ring
 unfold row
 rw [E,intervalIntegral.integral_div,intervalIntegral.integral_add (weighted_int k _) (weighted_int k _)]
lemma fac_real(n:ℕ):(((n+1).factorial:ℕ):ℝ)=((n:ℝ)+1)*(n.factorial:ℝ):=by rw [Nat.factorial_succ];push_cast <;>ring
def closed(k n:ℕ):ℝ:=(-1:ℝ)^(n+1)*Real.pi*((n+1).factorial:ℝ)*(k.factorial:ℝ)/(2^(k+1)*((n+k+2).factorial:ℝ))
lemma closed_zero(n:ℕ):closed 0 n=(-1:ℝ)^(n+1)*Real.pi/(2*((n:ℝ)+2)):=by
 unfold closed
 simp only [Nat.factorial_zero,Nat.cast_one,add_zero,zero_add,pow_one,mul_one]
 rw [show n+2=(n+1)+1 by omega,fac_real (n+1)]
 push_cast
 field_simp [show ((n+1).factorial:ℝ)≠0 by positivity,show (n:ℝ)+1+1≠0 by positivity,show (n:ℝ)+2≠0 by positivity] <;>ring
lemma closed_k(k n:ℕ):closed (k+1) n=((k:ℝ)+1)*closed k n/(2*((n:ℝ)+k+3)):=by
 unfold closed
 rw [show n+(k+1)+2=(n+k+2)+1 by omega,fac_real k,fac_real (n+k+2),pow_succ (2:ℝ) (k+1)]
 push_cast
 field_simp [show ((n+k+2).factorial:ℝ)≠0 by positivity,show (2:ℝ)^(k+1)≠0 by positivity,show (n:ℝ)+k+3≠0 by positivity,show (n:ℝ)+k+2+1≠0 by positivity] <;>ring
lemma closed_n(k n:ℕ):closed k (n+1)= -((n:ℝ)+2)*closed k n/((n:ℝ)+k+3):=by
 unfold closed
 rw [show n+1+k+2=(n+k+2)+1 by omega,fac_real (n+1),fac_real (n+k+2),pow_succ (-1:ℝ) (n+1)]
 push_cast
 field_simp [show ((n+k+2).factorial:ℝ)≠0 by positivity,show (2:ℝ)^(k+1)≠0 by positivity,show (n:ℝ)+k+3≠0 by positivity,show (n:ℝ)+k+2+1≠0 by positivity] <;>ring
lemma closed_rec(k n:ℕ):closed (k+1) n=(closed k n+closed k (n+1))/2:=by
 rw [closed_k,closed_n];field_simp [show (n:ℝ)+k+3≠0 by positivity] <;>ring
theorem actual_fourier(k n:ℕ):row k n=closed k n:=by
 induction k generalizing n with
 | zero=>rw [row_zero,logCos_fourier (n+1),closed_zero];push_cast <;>ring
 | succ k ih=>rw [row_rec,ih n,ih (n+1),closed_rec]
def kernelScale(k:ℕ):ℝ:= -(2:ℝ)^(k+1)*((k:ℝ)+1)*((k:ℝ)+2)/Real.pi
def ampFormula(k n:ℕ):ℝ:=(-1:ℝ)^n*((n+k+2).factorial:ℝ)/(((k+2).factorial:ℝ)*((n+1).factorial:ℝ))
theorem actual_kernel_multiplier(k n:ℕ):kernelScale k*row k n=(-1:ℝ)^n*((n+1).factorial:ℝ)*((k+2).factorial:ℝ)/((n+k+2).factorial:ℝ):=by
 rw [actual_fourier];unfold kernelScale closed
 rw [show k+2=(k+1)+1 by omega,fac_real (k+1),fac_real k,pow_succ (-1:ℝ) n]
 push_cast
 field_simp [Real.pi_ne_zero,show (2:ℝ)^(k+1)≠0 by positivity,show ((n+k+2).factorial:ℝ)≠0 by positivity] <;>ring
theorem true_amplitude_product(k n:ℕ):kernelScale k*ampFormula k n*row k n=1:=by
 have S:(-1:ℝ)^n*(-1:ℝ)^n=1:=by rw [←pow_two,←pow_mul,Nat.mul_comm,pow_mul];norm_num
 calc
  _=ampFormula k n*(kernelScale k*row k n):=by ring
  _=(-1:ℝ)^n*(-1:ℝ)^n:=by rw [actual_kernel_multiplier];unfold ampFormula;field_simp [show ((n+k+2).factorial:ℝ)≠0 by positivity,show ((k+2).factorial:ℝ)≠0 by positivity,show ((n+1).factorial:ℝ)≠0 by positivity] <;>ring
  _=1:=S
#print axioms row_rec
#print axioms actual_fourier
#print axioms actual_kernel_multiplier
#print axioms true_amplitude_product
end AdS5CFT4.Protected.GlobalKKHKLL
