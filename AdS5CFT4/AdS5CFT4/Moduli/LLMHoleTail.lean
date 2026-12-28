import AdS5CFT4.Moduli.LLMHoleLargeN
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Factorial.BigOperators
/-! The unscaled Schur charge does not vanish outside the droplet at
fixed a>1. Looking inward from its top orbital instead yields a genuinely
geometric law (finite mean 1/(a−1)). This is an order-one quantum tail,
different from the absence of an expanded macroscopic brane. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Hole
open Real Filter Finset Set
open scoped Topology BigOperators
def tailWt(N:ℕ)(a:ℝ)(d:ℕ):ℝ:=∏j∈range d,((N-j:ℕ):ℝ)/(a*N)
def tailSum(N:ℕ)(a:ℝ)(m:ℕ):ℝ:=∑'d:ℕ,(d:ℝ)^m*tailWt N a d
def law(N:ℕ)(a:ℝ)(d:ℕ):ℝ:=if d≤N then basisWeight (N-d) (a*N)/moment N 0 (a*N) else 0

theorem wt_formula(N:ℕ)(a:ℝ)(d:ℕ):
    tailWt N a d=(N.descFactorial d:ℝ)/(a*N)^d:=by
  simp [tailWt,Nat.descFactorial_eq_prod_range,prod_div_distrib]
theorem wt_zero {N d:ℕ}(h:N<d)(a:ℝ):tailWt N a d=0:=by
  unfold tailWt;apply prod_eq_zero (mem_range.mpr h);simp
theorem finite_sum(N m:ℕ)(a:ℝ):tailSum N a m=∑d∈range (N+1),(d:ℝ)^m*tailWt N a d:=by
  unfold tailSum;exact tsum_eq_sum (fun d hd↦by rw [wt_zero (by simp only [Finset.mem_range,not_lt] at hd;omega),mul_zero])
theorem scale {N d:ℕ}{a:ℝ}(p:0<N)(ha:0<a)(h:d≤N):
    basisWeight (N-d) (a*N)=basisWeight N (a*N)*tailWt N a d:=by
  have n:(N:ℝ)≠0:=by exact_mod_cast p.ne'
  have c:(a*(N:ℝ))≠0:=mul_ne_zero ha.ne' n
  have pw:(a*N)^N=(a*N)^(N-d)*(a*N)^d:=by rw [←pow_add,Nat.sub_add_cancel h]
  have v:((N-d).factorial:ℝ)*(N.descFactorial d:ℝ)=(N.factorial:ℝ):=by exact_mod_cast Nat.factorial_mul_descFactorial h
  rw [wt_formula];unfold basisWeight;rw [pw];field_simp;linear_combination -v
theorem reversed_moment {N:ℕ}(hN:0<N){a:ℝ}(ha:0<a)(m:ℕ):
    (∑j∈range (N+1),((N-j:ℕ):ℝ)^m*basisWeight j (a*N))=
      basisWeight N (a*N)*tailSum N a m:=by
  rw [finite_sum,mul_sum,←Finset.sum_range_reflect (fun j↦((N-j:ℕ):ℝ)^m*basisWeight j (a*N))]
  apply sum_congr rfl;intro d hd
  have le:d≤N:=Nat.lt_succ_iff.mp (mem_range.mp hd)
  simp only [Nat.add_sub_cancel,Nat.sub_sub_self le]
  rw [scale hN ha le];ring
theorem normed_law {N:ℕ}(hN:0<N){a:ℝ}(ha:0<a)(d:ℕ):law N a d=tailWt N a d/tailSum N a 0:=by
  have v:=reversed_moment hN ha 0
  have e:moment N 0 (a*N)=basisWeight N (a*N)*tailSum N a 0:=by simpa [moment] using v
  have nz:basisWeight N (a*N)≠0:=by unfold basisWeight;positivity
  unfold law;split_ifs with h
  · rw [e,scale hN ha h,mul_div_mul_left _ _ nz]
  · simp [wt_zero (lt_of_not_ge h)]
theorem expect {N:ℕ}(hN:0<N){a:ℝ}(ha:0<a):excited N (a*N)=tailSum N a 1/tailSum N a 0:=by
  have v:=reversed_moment hN ha 0
  have e:moment N 0 (a*N)=basisWeight N (a*N)*tailSum N a 0:=by simpa [moment] using v
  have nz:basisWeight N (a*N)≠0:=by unfold basisWeight;positivity
  have m: (∑j∈range (N+1),((N:ℝ)-(j:ℝ))*basisWeight j (a*N))=basisWeight N (a*N)*tailSum N a 1:=by
    rw [←reversed_moment hN ha 1];apply sum_congr rfl;intro i hi
    rw [pow_one,Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [←probability_charge N _ (by positivity),e,m,mul_div_mul_left _ _ nz]
theorem tail_bound {a:ℝ}(ha:0<a)(N d:ℕ):0≤tailWt N a d ∧ tailWt N a d≤a⁻¹^d:=by
  constructor
  · unfold tailWt;positivity
  · unfold tailWt
    calc _≤∏_j∈range d,a⁻¹:=by
          apply Finset.prod_le_prod₀ (fun _ _↦by positivity);intro j _
          by_cases z:N=0
          · simp [z,ha.le]
          · have nr:(0:ℝ)<N:=by exact_mod_cast Nat.pos_of_ne_zero z
            rw [div_le_iff₀ (mul_pos ha nr),←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
            exact_mod_cast Nat.sub_le N j
         _=_:=by simp
theorem tail_point {a:ℝ}(ha:0<a)(d:ℕ):Tendsto (fun N:ℕ↦tailWt N a d) atTop (𝓝 (a⁻¹^d)):=by
  have one(j:ℕ):Tendsto (fun N:ℕ↦((N-j:ℕ):ℝ)/(a*N)) atTop (𝓝 a⁻¹):=by
    have v:=(tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) j).const_sub 1
    have c:=v.div_const a
    simp only [sub_zero,one_div] at c
    apply c.congr';filter_upwards [eventually_gt_atTop j] with N nj
    have nr:(N:ℝ)≠0:=by exact_mod_cast (Nat.zero_lt_of_lt nj).ne'
    rw [Nat.cast_sub nj.le];field_simp
  have m:=tendsto_finsetProd (range d) (fun j _↦one j)
  simpa [tailWt] using m
theorem tail_limits {a:ℝ}(ha:1<a):
    Tendsto (fun N↦tailSum N a 0) atTop (𝓝 (1-a⁻¹)⁻¹) ∧
    Tendsto (fun N↦tailSum N a 1) atTop (𝓝 (a⁻¹/(1-a⁻¹)^2)):=by
  have ap:0<a:=by linarith
  have ir:‖a⁻¹‖<1:=by rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap)];exact inv_lt_one_of_one_lt₀ ha
  have a0:=hasSum_geometric_of_norm_lt_one ir
  have a1:=hasSum_coe_mul_geometric_of_norm_lt_one ir
  constructor
  · rw [←a0.tsum_eq];simp only [tailSum,pow_zero,one_mul]
    exact tendsto_tsum_of_dominated_convergence a0.summable (tail_point ap)
      (Eventually.of_forall (fun N d↦by rw [Real.norm_eq_abs,abs_of_nonneg (tail_bound ap N d).1];exact (tail_bound ap N d).2))
  · rw [←a1.tsum_eq];simp only [tailSum,pow_one]
    exact tendsto_tsum_of_dominated_convergence a1.summable (fun d↦(tail_point ap d).const_mul (d:ℝ))
      (Eventually.of_forall (fun N d↦by rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_bound ap N d).1)];exact mul_le_mul_of_nonneg_left (tail_bound ap N d).2 (Nat.cast_nonneg _)))
theorem outer_distribution {a:ℝ}(ha:1<a)(d:ℕ):
    Tendsto (fun N↦law N a d) atTop (𝓝 ((1-a⁻¹)*a⁻¹^d)) ∧
    Tendsto (fun N:ℕ↦excited N (a*N)) atTop (𝓝 (1/(a-1))):=by
  have ap:0<a:=by linarith
  have ir:a⁻¹<1:=inv_lt_one_of_one_lt₀ ha
  have denom:(1-a⁻¹)⁻¹≠0:=inv_ne_zero (sub_pos.mpr ir).ne'
  obtain ⟨s0,s1⟩:=tail_limits ha
  constructor
  · have e:=(tail_point ap d).div s0 denom
    rw [div_inv_eq_mul,mul_comm] at e
    apply e.congr';filter_upwards [eventually_gt_atTop 0] with N h;exact (normed_law h ap d).symm
  · have e:=s1.div s0 denom
    have eq:(a⁻¹/(1-a⁻¹)^2)/(1-a⁻¹)⁻¹=1/(a-1):=by field_simp <;>ring
    rw [eq] at e
    apply e.congr';filter_upwards [eventually_gt_atTop 0] with N h;exact (expect h ap).symm
#print axioms outer_distribution
end AdS5CFT4.Moduli.LLM.Hole
