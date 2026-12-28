import AdS5CFT4.Perturbative.O6GammaFactor
/-! Exact Euler product for the normalized squared norm of a
vertical Gamma value. The midpoint inequality passes to the
actual Gamma function, without any asymptotic series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Strong
open Real Complex Finset Filter
open scoped Topology

def vertical(a t:ℝ):ℂ:=(a:ℂ)+Complex.I*(t:ℂ)
def gammaQ(a t:ℝ):ℝ:=‖Complex.Gamma (vertical a t)‖^2/(Real.Gamma a)^2

def gammaQSeq(a t:ℝ)(N:ℕ):ℝ:=
  ‖Complex.GammaSeq (vertical a t) N‖^2/(Real.GammaSeq a N)^2

theorem vertical_re(a t:ℝ):(vertical a t).re=a:=by simp [vertical,Complex.mul_re]
theorem vertical_im(a t:ℝ):(vertical a t).im=t:=by simp [vertical,Complex.mul_im]

theorem vertical_sqnorm(a t:ℝ):‖vertical a t‖^2=a^2+t^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply,vertical_re,vertical_im]
  ring

theorem vertical_add_nat(a t:ℝ)(j:ℕ):vertical a t+(j:ℂ)=vertical (a+j) t:=by
  unfold vertical
  push_cast
  ring

theorem normalized_seq(a t:ℝ)(N:ℕ)(hN:0<N)(ha:0<a):
    gammaQSeq a t N=qProduct a t (N+1):=by
  have NP:0<(N:ℝ):=by exact_mod_cast hN
  have A:‖(N:ℂ)^(vertical a t)‖=(N:ℝ)^a:=by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos NP,vertical_re]
  have D:‖∏ j∈range (N+1),(vertical a t+(j:ℂ))‖^2=
      ∏ j∈range (N+1),((a+(j:ℝ))^2+t^2):=by
    rw [norm_prod,←Finset.prod_pow]
    apply prod_congr rfl
    intro j hj
    rw [vertical_add_nat,vertical_sqnorm]
  have P:0<∏ j∈range (N+1),(a+(j:ℝ)):=Finset.prod_pos (fun j hj=>by positivity)
  have Q:0<∏ j∈range (N+1),((a+(j:ℝ))^2+t^2):=
    Finset.prod_pos (fun j hj=>by positivity)
  have F:0<(N.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos N
  have R:0<(N:ℝ)^a:=Real.rpow_pos_of_pos NP _
  unfold gammaQSeq Complex.GammaSeq Real.GammaSeq qProduct qFactor
  rw [norm_div,norm_mul,A,Complex.norm_natCast,div_pow,D,div_pow]
  have E:(∏ j∈range (N+1),(a+(j:ℝ))^2)=(∏ j∈range (N+1),(a+(j:ℝ)))^2:=
    Finset.prod_pow _ _ _
  rw [Finset.prod_div_distrib,E]
  field_simp [P.ne',Q.ne',F.ne',R.ne']

theorem gammaQSeq_limit(a t:ℝ)(ha:0<a):
    Tendsto (gammaQSeq a t) atTop (𝓝 (gammaQ a t)):=
  ((Complex.GammaSeq_tendsto_Gamma (vertical a t)).norm.pow 2).div
    ((Real.GammaSeq_tendsto_Gamma a).pow 2) (pow_ne_zero _ (Real.Gamma_pos_of_pos ha).ne')

theorem qProduct_limit(a t:ℝ)(ha:0<a):
    Tendsto (fun N:ℕ=>qProduct a t (N+1)) atTop (𝓝 (gammaQ a t)):=by
  apply (gammaQSeq_limit a t ha).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact normalized_seq a t N hN ha

theorem gammaQ_midpoint(a t:ℝ)(ha:0<a):
    gammaQ a t*gammaQ (a+1) t≤gammaQ (a+1/2) t^2:=by
  apply le_of_tendsto_of_tendsto ((qProduct_limit a t ha).mul (qProduct_limit (a+1) t (by positivity)))
    ((qProduct_limit (a+1/2) t (by positivity)).pow 2)
  exact Eventually.of_forall fun N=>qProduct_midpoint a t (N+1) ha

#print axioms normalized_seq
#print axioms gammaQ_midpoint
end AdS5CFT4.Perturbative.O6Strong
