import AdS5CFT4.Localization.HermiteSlaterHamiltonian
import AdS5CFT4.Localization.Center
/-! Remove the actual one-dimensional center oscillator from the
filled Weyl Slater state. The normalized common-color direction
has unit length, and the original wave under translation factors
in that coordinate. The residual Hamiltonian is defined by
subtracting this genuine directional oscillator from the total. -/
open Real Finset Matrix
open scoped Matrix
noncomputable section
namespace AdS5CFT4.Localization.HermiteOscillator
def cm {N:ℕ}(x:cartan N):ℝ:=(∑i,x i)/sqrt (N:ℝ)
def shift {N:ℕ}(x:cartan N)(t:ℝ):cartan N:=fun i↦x i+t/sqrt (N:ℝ)
lemma sqrtN_pos{N:ℕ}(hN:0<N):0<sqrt (N:ℝ):=sqrt_pos.2 (by exact_mod_cast hN)
lemma center_direction{N:ℕ}(hN:0<N):
    (∑_ : Fin N,(1/sqrt (N:ℝ))^2)=1:=by
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,one_pow]
  rw [sq_sqrt (by positivity)]
  exact mul_div_cancel₀ _ (by exact_mod_cast hN.ne')
lemma shift_squared{N:ℕ}(hN:0<N)(x:cartan N)(t:ℝ):
    (∑i,(shift x t i)^2)=(∑i,(x i)^2)+2*t*cm x+t^2:=by
  have S:=sqrtN_pos hN
  unfold shift cm
  simp_rw [add_sq]
  rw [sum_add_distrib,sum_add_distrib]
  have A: (∑i:Fin N,2*x i*(t/sqrt (N:ℝ)))=2*t*((∑i,x i)/sqrt (N:ℝ)):=by
    simp_rw [show ∀z:ℝ,2*z*(t/sqrt (N:ℝ))=(2*t/sqrt (N:ℝ))*z from fun z↦by ring]
    rw [←mul_sum]
    ring
  have B:(∑_:Fin N,(t/sqrt (N:ℝ))^2)=t^2:=by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,sq_sqrt (by positivity : 0≤(N:ℝ))]
    field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne']
  rw [A,B]
lemma cm_shift{N:ℕ}(hN:0<N)(x:cartan N)(t:ℝ):cm (shift x t)=cm x+t:=by
  unfold cm shift
  rw [sum_add_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [(sqrtN_pos hN).ne']
  ring_nf
  rw [sq_sqrt (by positivity : 0≤(N:ℝ))]
  <;> ring
lemma relative_center_zero{N:ℕ}(hN:0<N)(x:cartan N):cm (traceFree x)=0:=by
  rw [cm,traceFree_sum hN,zero_div]
lemma wave_exp(N:ℕ)(x:cartan N):
    groundState N x=exp (-(∑i,(x i)^2)/4)*(Matrix.vandermonde x).det:=by
  rw [exact_ground_wave]
  unfold env
  rw [←Real.exp_sum]
  congr 2
  rw [←sum_div,sum_neg_distrib]
lemma shifted_wave{N:ℕ}(hN:0<N)(x:cartan N)(t:ℝ):
    groundState N (shift x t)=
      (groundState N x*exp ((cm x)^2/4))*psi 0 (cm x+t):=by
  have V:(Matrix.vandermonde (shift x t)).det=(Matrix.vandermonde x).det:=by
    rw [Matrix.det_vandermonde,Matrix.det_vandermonde]
    simp [shift]
  rw [wave_exp _ (shift x t),V,shift_squared hN,wave_exp N x]
  simp only [psi,h,env,hermiteR_zero,Polynomial.eval_one,mul_one]
  let a:ℝ:=∑i,(x i)^2
  let c:ℝ:=cm x
  let D:ℝ:=(Matrix.vandermonde x).det
  change exp (-(a+2*t*c+t^2)/4)*D=
      exp (-a/4)*D*exp (c^2/4)*exp (-(c+t)^2/4)
  calc
    _=exp (-a/4)*exp (c^2/4)*exp (-(c+t)^2/4)*D:=by
      rw [←Real.exp_add,←Real.exp_add]
      congr 2
      ring
    _=_:=by ring
def amp{N:ℕ}(x:cartan N):ℝ:=groundState N x*exp ((cm x)^2/4)
lemma centerJet{N:ℕ}(hN:0<N)(x:cartan N)(t:ℝ):
    HasDerivAt (fun t↦groundState N (shift x t)) (amp x*psi1 0 (cm x+t)) t:=by
  have E:(fun t↦groundState N (shift x t))=(fun t↦amp x*psi 0 (cm x+t)):=funext (shifted_wave hN x)
  rw [E]
  have A:HasDerivAt (fun t:ℝ↦cm x+t) 1 t:=((hasDerivAt_id' t).const_add (cm x))
  simpa only [mul_one,Function.comp_apply] using ((psiJet 0 (cm x+t)).comp t A).const_mul (amp x)
lemma centerJet2{N:ℕ}(x:cartan N)(t:ℝ):
    HasDerivAt (fun t↦amp x*psi1 0 (cm x+t)) (amp x*psi2 0 (cm x+t)) t:=by
  have A:HasDerivAt (fun t:ℝ↦cm x+t) 1 t:=((hasDerivAt_id' t).const_add (cm x))
  simpa only [mul_one,Function.comp_apply] using ((psi1Jet 0 (cm x+t)).comp t A).const_mul (amp x)
def centerH(N:ℕ)(x:cartan N):ℝ:=
  -deriv (deriv (fun t↦groundState N (shift x t))) 0+(cm x)^2/4*groundState N x
theorem actual_center_energy{N:ℕ}(hN:0<N)(x:cartan N):
    centerH N x=1/2*groundState N x:=by
  have E:deriv (fun t↦groundState N (shift x t))=(fun t↦amp x*psi1 0 (cm x+t)):=
    funext fun t↦(centerJet hN x t).deriv
  have F:groundState N x=amp x*psi 0 (cm x):=by
    have Z:shift x 0=x:=funext fun i↦by simp [shift]
    simpa [Z,amp] using shifted_wave hN x 0
  have H:=one_body 0 (cm x)
  rw [show deriv (psi 0)=psi1 0 from funext fun t↦(psiJet 0 t).deriv,(psi1Jet 0 (cm x)).deriv] at H
  unfold centerH
  rw [E,(centerJet2 x 0).deriv,add_zero,F]
  norm_num at H
  linear_combination amp x*H
def relativeH(N:ℕ)(x:cartan N):ℝ:=totalH (groundState N) x-centerH N x
theorem tracefree_energy{N:ℕ}(hN:0<N)(x:cartan N):
    relativeH N (traceFree x)=((N:ℝ)^2-1)/2*groundState N (traceFree x):=by
  unfold relativeH
  rw [ground_energy,actual_center_energy hN]
  ring
#print axioms actual_center_energy
#print axioms tracefree_energy
end AdS5CFT4.Localization.HermiteOscillator
