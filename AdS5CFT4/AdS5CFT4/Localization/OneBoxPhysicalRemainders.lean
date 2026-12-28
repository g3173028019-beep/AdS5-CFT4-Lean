import AdS5CFT4.Localization.OneBoxDoubleScaleTaylor

/-! Pointwise divided remainders and exponential majorants sufficient
for the **simultaneous** physical source t=2πs. No fixed-t asymptotic
substitution is used. -/
noncomputable section
open Real Filter MeasureTheory Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.OneBox
open MassLinear MassWilson ChiralQuadratic

def kernelDiv {N : ℕ} (s : ℝ) (p : cartan N×ℝ) : ℝ :=
  divRemainder (fun r ↦ weak0 r p) (fun r ↦ weak1 r p) s
def localBoxDiv {N : ℕ} (s : ℝ) (x : cartan N) : ℝ :=
  (regularHessian (scaled s x)-regularHessian (0:cartan N))/s^2
def boxLocalLimit {N : ℕ} (x : cartan N) : ℝ :=
  -(∫u:ℝ,Aweight (N-2) u)/(2*π)*MassPairs.pair 2 x

theorem major_nn {N : ℕ} (p : cartan N×ℝ) : 0≤major p := by
  unfold major
  have := rdom_ge_one p.1
  positivity

theorem kernelDiv_bound {N : ℕ} {s : ℝ} (S : |s|≤1) (p : cartan N×ℝ) :
    |kernelDiv s p|≤major p :=
  remainder_bound (major_nn p) S (weak_d1 p) (weak_d2 p) (fun z Z ↦ derivative2_bound p z Z)

theorem kernelDiv_limit {N : ℕ} (p : cartan N×ℝ) :
    Tendsto (fun s ↦ kernelDiv s p) (𝓝[≠] 0) (𝓝 (weak2 0 p/2)) :=
  remainder_limit (f2:=fun r ↦ weak2 r p) (weak_d1 p) (weak_d2 p 0)

theorem odd_first_zero {N : ℕ} (x : cartan N) :
    (∫u:ℝ,weak1 0 (x,u))=0 := by
  have E(u : ℝ) : weak1 0 (x,-u) = -weak1 0 (x,u) := by
    unfold weak1
    simp only [product1_zero,profile1,profile,neg_sq]
    ring
  have K := integral_neg_eq_self (μ:=volume) (fun u:ℝ↦weak1 0 (x,u))
  simp_rw [E,integral_neg] at K
  linarith

theorem major_inner_i {N : ℕ} (x : cartan N) :
    Integrable (fun u : ℝ ↦ major (x,u)) := by
  change Integrable (fun u : ℝ ↦ ((N:ℝ)*(8*(N:ℝ)+20)*(rdom x)^3)*(1+u^2)⁻¹)
  exact integrable_inv_one_add_sq.const_mul ((N:ℝ)*(8*(N:ℝ)+20)*(rdom x)^3)

theorem weak1_inner_i {N : ℕ} (x : cartan N) :
    Integrable (fun u : ℝ ↦ weak1 0 (x,u)) :=
  (major_inner_i x).mono'
    ((weak1_cont 0).comp (show Continuous (fun u : ℝ ↦ (x,u)) by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall (fun u ↦ derivative1_bound (x,u) 0 (by norm_num)))

theorem kernelDiv_cont {N : ℕ} (x : cartan N) (s : ℝ) :
    Continuous (fun u:ℝ ↦ kernelDiv s (x,u)) := by
  have C : Continuous (fun u : ℝ ↦ (x,u)) := by fun_prop
  unfold kernelDiv divRemainder weak0
  exact ((((joint_cont N s).comp C).sub ((joint_cont N 0).comp C)).sub
    (continuous_const.mul ((weak1_cont 0).comp C))).div_const _

theorem localBoxDiv_actual {N : ℕ} (x : cartan N) (s : ℝ) :
    localBoxDiv s x=-(2/π)*∫u:ℝ,kernelDiv s (x,u) := by
  unfold localBoxDiv kernelDiv divRemainder weak0 jointKernel
  simp only [Prod.fst,Prod.snd]
  have G : Integrable (fun u:ℝ↦positiveKernel (scaled s x) u-positiveKernel (scaled 0 x) u) :=
    (kernel_integrable (scaled s x)).sub (kernel_integrable (scaled 0 x))
  rw [integral_div,integral_sub G ((weak1_inner_i x).const_mul s),
    integral_sub (kernel_integrable (scaled s x)) (kernel_integrable (scaled 0 x)),integral_const_mul,odd_first_zero]
  have Z : scaled 0 x=0 := by funext i;simp [scaled]
  rw [Z]
  unfold regularHessian
  ring

theorem kernelDiv_inner_limit {N : ℕ} (x : cartan N) :
    Tendsto (fun s ↦ ∫u:ℝ,kernelDiv s (x,u)) (𝓝[≠] 0) (𝓝 (∫u:ℝ,weak2 0 (x,u)/2)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun u:ℝ↦major (x,u))
  · exact Eventually.of_forall (fun s ↦ (kernelDiv_cont x s).aestronglyMeasurable)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num))] with s S
    exact Eventually.of_forall (fun u ↦ kernelDiv_bound (abs_le.mpr S) (x,u))
  · exact major_inner_i x
  · exact Eventually.of_forall (fun u ↦ kernelDiv_limit (x,u))

theorem localBoxDiv_limit {N : ℕ} (N2 : 2≤N) (x : cartan N) :
    Tendsto (fun s ↦ localBoxDiv s x) (𝓝[≠] 0) (𝓝 (boxLocalLimit x)) := by
  simp_rw [localBoxDiv_actual x]
  have H := (kernelDiv_inner_limit x).const_mul (-(2/π))
  rw [integral_div,actual_inner_weak2 N2] at H
  convert H using 1
  unfold boxLocalLimit
  ring

theorem localBoxDiv_bound {N : ℕ} (x : cartan N) {s : ℝ} (S : |s|≤1) :
    |localBoxDiv s x|≤2*N*(8*N+20)*(rdom x)^3 := by
  rw [localBoxDiv_actual,abs_mul,abs_of_neg (neg_lt_zero.mpr (by positivity : 0<2/π)),neg_neg]
  have I : Integrable (fun u ↦kernelDiv s (x,u)) :=
    (major_inner_i x).mono' (kernelDiv_cont x s).aestronglyMeasurable
      (Eventually.of_forall (fun u ↦ kernelDiv_bound S (x,u)))
  have E : (∫u:ℝ,major (x,u))=N*(8*N+20)*(rdom x)^3*π := by
    unfold major
    simp only [Prod.fst,Prod.snd]
    rw [integral_const_mul]
    congr 1
    simpa using lorentz_integral 0
  have H := norm_integral_le_of_norm_le (f:=fun u : ℝ ↦ kernelDiv s (x,u)) (major_inner_i x) (Eventually.of_forall (fun u ↦ by rw [Real.norm_eq_abs];exact kernelDiv_bound S (x,u)))
  rw [Real.norm_eq_abs,E] at H
  calc
    _≤2/π*(N*(8*N+20)*(rdom x)^3*π) := mul_le_mul_of_nonneg_left H (by positivity)
    _=_:=by field_simp [Real.pi_ne_zero]

def physCharge {N : ℕ} (x : cartan N) (i : Fin N) : ℝ := 2*π*traceFree x i
def wilsonPhysicalDiv {N : ℕ} (s : ℝ) (x : cartan N) : ℝ :=
  (traceCircle true (2*π*s) x-1)/s^2
def wilsonLocalLimit {N : ℕ} (x : cartan N) : ℝ := (2*π^2/N)*Q x

theorem physCharge_sum {N : ℕ} (hN : 0<N) (x : cartan N) : ∑ i,physCharge x i=0 := by
  unfold physCharge
  rw [←mul_sum,traceFree_sum hN,mul_zero]

theorem wilsonPhysical_actual {N : ℕ} (hN : 0<N) (x : cartan N) (s : ℝ) :
    wilsonPhysicalDiv s x=(∑i:Fin N, divRemainder (fun r↦exp (r*physCharge x i))
      (fun r↦physCharge x i*exp (r*physCharge x i)) s)/N := by
  unfold wilsonPhysicalDiv traceCircle oneBody
  simp only [ite_true]
  have A : ∀ i:Fin N,2*π*s*traceFree x i=s*physCharge x i := by intro i;unfold physCharge;ring
  simp_rw [A,divRemainder]
  simp only [zero_mul,exp_zero,mul_one]
  rw [←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,←mul_sum,physCharge_sum hN,mul_zero,sub_zero]
  have N0 : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  by_cases H : s=0
  · simp [H]
  · field_simp [H,N0] <;> ring

theorem charge_d1 (c s : ℝ) :
    HasDerivAt (fun r ↦ exp (r*c)) (c*exp (s*c)) s := by
  exact (((hasDerivAt_id' s).mul_const c).exp).congr_deriv (by ring)

theorem charge_d2 (c s : ℝ) :
    HasDerivAt (fun r ↦ c*exp (r*c)) (c^2*exp (s*c)) s :=
  ((charge_d1 c s).const_mul c).congr_deriv (by ring)

theorem wilsonPhysical_limit {N : ℕ} (hN : 0<N) (x : cartan N) :
    Tendsto (fun s ↦ wilsonPhysicalDiv s x) (𝓝[≠] 0) (𝓝 (wilsonLocalLimit x)) := by
  simp_rw [wilsonPhysical_actual hN x]
  have H:= (tendsto_finsetSum (univ:Finset (Fin N)) (fun i _↦remainder_limit (f2:=fun r ↦ (physCharge x i)^2*exp (r*physCharge x i)) (charge_d1 (physCharge x i))
    (charge_d2 (physCharge x i) 0))).div_const (N:ℝ)
  convert H using 1
  simp only [zero_mul,exp_zero,mul_one]
  congr 1
  unfold wilsonLocalLimit Q physCharge
  have E : (∑ i : Fin N,(2*π*traceFree x i)^2/2) =
      (2*π^2)*(∑ i : Fin N,(traceFree x i)^2) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro i _;ring
  rw [E]
  ring

theorem physCharge_bound {N : ℕ} (hN : 0<N) (x : cartan N) (i : Fin N) :
    |physCharge x i|≤4*π*size x := by
  unfold physCharge
  rw [abs_mul,abs_of_pos (by positivity:0<2*π)]
  linarith [mul_le_mul_of_nonneg_left (center_coord hN x i) (show 0≤2*π by positivity)]

theorem wilsonPhysical_bound {N : ℕ} (hN : 0<N) (x : cartan N) {s : ℝ} (S : |s|≤1) :
    |wilsonPhysicalDiv s x|≤(4*π)^2*exp ((4*π+2)*size x) := by
  rw [wilsonPhysical_actual hN x,abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤N)]
  apply (div_le_iff₀ (by positivity:(0:ℝ)<N)).mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have B (i : Fin N) : |divRemainder (fun r↦exp (r*physCharge x i))
      (fun r↦physCharge x i*exp (r*physCharge x i)) s|≤(4*π)^2*exp ((4*π+2)*size x) := by
    let c:=physCharge x i
    have bound (z : ℝ) (Z : |z|≤1) : |c^2*exp (z*c)|≤c^2*exp |c| := by
      rw [abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (sq_nonneg c)
      exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg c) Z)
    refine (remainder_bound (by positivity : 0≤c^2*exp |c|) S (charge_d1 c) (charge_d2 c) bound).trans ?_
    have E : |c|≤4*π*size x := physCharge_bound hN x i
    have D : |c|≤4*π*exp (size x) := E.trans (mul_le_mul_of_nonneg_left
      (by linarith [add_one_le_exp (size x)]) (by positivity))
    have K:=pow_le_pow_left₀ (abs_nonneg c) D 2
    rw [sq_abs,mul_pow,←exp_natCast_mul] at K
    calc
      _≤((4*π)^2*exp (2*size x))*exp (4*π*size x) :=
        mul_le_mul (by simpa using K) (exp_le_exp.mpr E) (exp_pos _).le (by positivity)
      _=_:=by rw [add_mul,exp_add];ring
  exact (sum_le_sum (fun i _↦B i)).trans (by simp;ring_nf;exact le_rfl)

#print axioms localBoxDiv_limit
#print axioms localBoxDiv_bound
#print axioms wilsonPhysical_limit
#print axioms wilsonPhysical_bound
end AdS5CFT4.Localization.OneBox
