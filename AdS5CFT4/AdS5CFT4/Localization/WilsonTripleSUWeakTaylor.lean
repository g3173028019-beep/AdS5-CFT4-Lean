import AdS5CFT4.Localization.WilsonTripleSURadial
import AdS5CFT4.Localization.WilsonTripleTaylor
/-! Actual SU(N) normalized circular trace, second divided
remainder and all fixed powers under the original Gaussian Weyl
law, including the third connected moment. A moving small source
is treated by genuine dominated convergence, never by truncating
the unbounded Cartan eigenvalues. -/
noncomputable section
open Real Filter Set MeasureTheory Finset
open scoped Topology
namespace AdS5CFT4.Localization.WilsonTriple
open WilsonTripleTaylor MassLinear

def S(N:ℕ)(t:ℝ)(x:cartan N):ℝ:=(∑i:Fin N,exp (t*traceFree x i))/N
def divided(N:ℕ)(t:ℝ)(x:cartan N):ℝ:=(S N t x-1)/t^2
def limitQ{N:ℕ}(x:cartan N):ℝ:=Q x/(2*N)
theorem div_actual{N:ℕ}(H:0<N)(t:ℝ)(x:cartan N):
    divided N t x=(∑i:Fin N,divRemainder (fun r↦exp (r*traceFree x i))
      (fun r↦traceFree x i*exp (r*traceFree x i)) t)/N:=by
  unfold divided S divRemainder
  simp only [zero_mul,exp_zero,mul_one]
  rw [←sum_div,sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ←mul_sum,traceFree_sum H,mul_zero,sub_zero]
  have N0:(N:ℝ)≠0:=by exact_mod_cast H.ne'
  by_cases T:t=0
  · simp [T]
  · field_simp [N0,T] <;>ring
theorem charge_d1(a t:ℝ):HasDerivAt (fun r↦exp (r*a)) (a*exp (t*a)) t:=
  (((hasDerivAt_id' t).mul_const a).exp).congr_deriv (by ring)
theorem charge_d2(a t:ℝ):HasDerivAt (fun r↦a*exp (r*a)) (a^2*exp (t*a)) t:=
  ((charge_d1 a t).const_mul a).congr_deriv (by ring)
theorem div_pointwise{N:ℕ}(H:0<N)(x:cartan N):
    Tendsto (fun t:ℝ↦divided N t x) (𝓝[≠] 0) (𝓝 (limitQ x)):=by
  simp_rw [div_actual H]
  have A:=(tendsto_finsetSum (univ:Finset (Fin N)) (fun i _↦remainder_limit
    (f2:=fun r↦(traceFree x i)^2*exp (r*traceFree x i))
    (charge_d1 (traceFree x i)) (charge_d2 (traceFree x i) 0))).div_const (N:ℝ)
  convert A using 1
  simp only [zero_mul,exp_zero,mul_one]
  unfold limitQ Q MassRadius.R
  rw [←sum_div]
  ring

theorem center_bound{N:ℕ}(H:0<N)(x:cartan N)(i:Fin N):|traceFree x i|≤2*size x:=by
  have A:=coord_le x i
  have B:|∑j:Fin N,x j|≤size x:=abs_sum_le_sum_abs _ _
  have C:(1:ℝ)≤N:=by exact_mod_cast H
  have D:|∑j:Fin N,x j|/N≤size x:=by
    apply (div_le_iff₀ (by positivity)).mpr
    exact B.trans (le_mul_of_one_le_right (size_nonneg x) C)
  unfold traceFree
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤N)]
  linarith
theorem div_bound{N:ℕ}(H:0<N)(x:cartan N){t:ℝ}(T:|t|≤1):
    |divided N t x|≤4*exp (4*size x):=by
  rw [div_actual H,abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤N)]
  apply (div_le_iff₀ (by positivity:(0:ℝ)<N)).mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have B(i:Fin N):|divRemainder (fun r↦exp (r*traceFree x i))
      (fun r↦traceFree x i*exp (r*traceFree x i)) t|≤4*exp (4*size x):=by
    let a:=traceFree x i
    have K(z:ℝ)(Z:|z|≤1):|a^2*exp (z*a)|≤a^2*exp |a|:=by
      rw [abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (sq_nonneg a)
      exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg a) Z)
    refine (remainder_bound (by positivity : 0≤a^2*exp |a|) T (charge_d1 a) (charge_d2 a) K).trans ?_
    have E:|a|≤2*size x:=center_bound H x i
    have D:|a|≤2*exp (size x):=E.trans (mul_le_mul_of_nonneg_left
      (by linarith [add_one_le_exp (size x)]) (by norm_num))
    have L:=pow_le_pow_left₀ (abs_nonneg a) D 2
    rw [sq_abs,mul_pow,←exp_natCast_mul] at L
    calc
      _≤(4*exp (2*size x))*exp (2*size x):=
        mul_le_mul (by norm_num at L ⊢; exact L) (exp_le_exp.mpr E) (exp_pos _).le (by positivity)
      _=_:=by rw [show 4*size x=2*size x+2*size x by ring,exp_add];ring
  exact (sum_le_sum (fun i _↦B i)).trans (by simp;ring_nf;exact le_rfl)
theorem divided_meas(N:ℕ)(t:ℝ):Measurable (divided N t):=by
  unfold divided S traceFree
  fun_prop

theorem divided_pow_bound{N:ℕ}(H:0<N)(k:ℕ)(x:cartan N){t:ℝ}(T:|t|≤1):
    |(divided N t x)^k|≤(4:ℝ)^k*exp (4*k*size x):=by
  rw [abs_pow]
  have L:=pow_le_pow_left₀ (abs_nonneg _) (div_bound H x T) k
  rw [mul_pow,←exp_natCast_mul] at L
  convert L using 1 <;> ring
theorem divided_pow_int{N:ℕ}(H:0<N)(k:ℕ){t:ℝ}(T:|t|≤1):
    Integrable (fun x:cartan N↦(divided N t x)^k) (weylMeasure N):=
  ((size_exp N (4*k)).const_mul (4^k)).mono'
    ((divided_meas N t).pow_const k).aestronglyMeasurable
    (Eventually.of_forall (fun x↦by rw [Real.norm_eq_abs];exact divided_pow_bound H k x T))

theorem limit_power_avg(N k:ℕ):avg N (fun x↦(limitQ x)^k)=qMoment N k/(2*N)^k:=by
  unfold limitQ qMoment avg
  simp_rw [div_pow,integral_div]
  ring
theorem divided_avg_limit{N:ℕ}(H:0<N)(k:ℕ):
    Tendsto (fun t:ℝ↦avg N (fun x↦(divided N t x)^k)) (𝓝[≠] 0)
      (𝓝 (qMoment N k/(2*N)^k)):=by
  rw [←limit_power_avg]
  unfold avg
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence (fun x:cartan N↦(4:ℝ)^k*exp (4*k*size x))
  · exact Eventually.of_forall (fun t↦((divided_meas N t).pow_const k).aestronglyMeasurable)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num))] with t T
    exact Eventually.of_forall (fun x↦by rw [Real.norm_eq_abs];exact divided_pow_bound H k x (abs_le.mpr T))
  · exact (size_exp N (4*k)).const_mul _
  · exact Eventually.of_forall (fun x↦(div_pointwise H x).pow k)

#print axioms div_bound
#print axioms divided_avg_limit
end AdS5CFT4.Localization.WilsonTriple
