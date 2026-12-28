import AdS5CFT4.Protected.TracelessFiveDouble

/-! Charge-five exact finite-rank single-particle projection in the
centered trace sector. Its only nonzero multipartition is T₂T₃.
The norm and cross are original measured finite-color Gaussians. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def coeff5(N:ℕ):ℂ:=5*( (N:ℂ)^2-2)/((N:ℂ)*((N:ℂ)^2+5))
def spo5(N:ℕ):P N:=tTrace N 5-C (coeff5 N)*double23 N

lemma rank5_ne(N:ℕ):(N:ℂ)^2+5≠0:=by
 rw [show (N:ℂ)^2+5=(((N:ℝ)^2+5:ℝ):ℂ) by push_cast;rfl]
 exact_mod_cast (show (N:ℝ)^2+5≠0 by positivity)
lemma coeff5_real(N:ℕ):conj (coeff5 N)=coeff5 N:=by
 simp only [coeff5,map_div₀,map_mul,map_pow,map_sub,map_add,map_ofNat,map_natCast]
lemma mixed5_reverse(hN:0<N):Gaussian.inner (tTrace N 5) (double23 N)=30*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2-2)/(N:ℂ)^2:=by
 rw [←inner_conj,su_mixed5 hN]
 simp only [map_mul,map_sub,map_div₀,map_pow,map_natCast,map_ofNat,map_one]

theorem coeff5_gram(hN:3≤N):coeff5 N=Gaussian.inner (tTrace N 5) (double23 N)/Gaussian.inner (double23 N) (double23 N):=by
 have H:0<N:=by omega
 have h:(3:ℝ)≤N:=by exact_mod_cast hN
 have A:(N:ℝ)^2-1≠0:=by nlinarith
 have B:(N:ℝ)^2-4≠0:=by nlinarith
 have A':(N:ℂ)^2-1≠0:=by exact_mod_cast A
 have B':(N:ℂ)^2-4≠0:=by exact_mod_cast B
 rw [mixed5_reverse H,su_double23_norm H]
 unfold coeff5
 field_simp [rank5_ne N,A',B',show (N:ℂ)≠0 by exact_mod_cast H.ne'] <;>ring

theorem spo5_orth(hN:0<N):Gaussian.inner (spo5 N) (double23 N)=0:=by
 unfold spo5
 rw [Perturbative.BargmannTransport.inner_sub_left,inner_scalarL,coeff5_real,mixed5_reverse hN,su_double23_norm hN]
 unfold coeff5
 field_simp [rank5_ne N,show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

theorem spo5_norm(hN:0<N):Gaussian.inner (spo5 N) (spo5 N)=5*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2-9)*((N:ℂ)^2-16)/((N:ℂ)*((N:ℂ)^2+5)):=by
 calc _=Gaussian.inner (spo5 N) (tTrace N 5):=by
       change Gaussian.inner (spo5 N) (tTrace N 5-C (coeff5 N)*double23 N)=_
       rw [Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,spo5_orth hN,mul_zero,sub_zero]
      _=_:=by
       unfold spo5 coeff5
       rw [Perturbative.BargmannTransport.inner_sub_left,inner_scalarL]
       have E:conj (5*((N:ℂ)^2-2)/((N:ℂ)*((N:ℂ)^2+5)))=5*((N:ℂ)^2-2)/((N:ℂ)*((N:ℂ)^2+5)):=coeff5_real N
       rw [E,su_norm5 hN,su_mixed5 hN]
       field_simp [rank5_ne N,show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring
theorem spo5_absent2:spo5 2=0:=by
 apply (Gaussian.inner_self_zero_iff _).mp;rw [spo5_norm (by norm_num)];norm_num
theorem spo5_absent3:spo5 3=0:=by
 apply (Gaussian.inner_self_zero_iff _).mp;rw [spo5_norm (by norm_num)];norm_num
theorem spo5_absent4:spo5 4=0:=by
 apply (Gaussian.inner_self_zero_iff _).mp;rw [spo5_norm (by norm_num)];norm_num

theorem spo5_nonzero(hN:5≤N):spo5 N≠0:=by
 have H:0<N:=by omega
 have h:(5:ℝ)≤N:=by exact_mod_cast hN
 have hp:0<5*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-9)*((N:ℝ)^2-16)/((N:ℝ)*((N:ℝ)^2+5)):=by
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by nlinarith)) (by nlinarith)) (by nlinarith)) (by nlinarith)) (by positivity)
 intro E
 have F:=spo5_norm H
 rw [E] at F
 have G:Gaussian.inner (0:P N) 0=0:=by simp [Gaussian.inner_coeff]
 rw [G] at F
 have K:5*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2-9)*((N:ℂ)^2-16)/((N:ℂ)*((N:ℂ)^2+5))=
  ((5*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-9)*((N:ℝ)^2-16)/((N:ℝ)*((N:ℝ)^2+5)):ℝ):ℂ):=by push_cast;rfl
 rw [K] at F
 exact hp.ne' (by exact_mod_cast F.symm)

#print axioms spo5_norm
#print axioms spo5_absent4
#print axioms spo5_nonzero
end AdS5CFT4.Protected.OneBridge
