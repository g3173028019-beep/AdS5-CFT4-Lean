import AdS5CFT4.Localization.BoundaryNeumannUnit
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The constant order-N² term of the actual finite product of
factorials follows from elementary monotone integral comparison.
The leading logarithm alone is not sufficient for the physical
boundary F. No asymptotic Barnes formula is assumed. -/
open MeasureTheory intervalIntegral Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.BoundaryNeumann
def xlog (x:ℝ):ℝ:=x*log x
def primitive (x:ℝ):ℝ:=x^2/2*log x-x^2/4
def sumXlog (n:ℕ):ℝ:=∑i∈range n,xlog i
theorem primitive_d {x:ℝ}(X:0<x):HasDerivAt primitive (xlog x) x:=by
  unfold primitive xlog
  have P:=((hasDerivAt_pow 2 x).div_const 2).mul (Real.hasDerivAt_log X.ne')
  have Q:HasDerivAt (fun x:ℝ↦x^2/4) (2*x/4) x:=by
    simpa using (hasDerivAt_pow 2 x).div_const 4
  convert P.sub Q using 1
  field_simp [X.ne'];ring
theorem integral_xlog {n:ℕ}(N:1≤n):
    (∫x in 1..(n:ℝ),xlog x)=primitive n+1/4:=by
  have NN:1≤(n:ℝ):=by exact_mod_cast N
  have I:IntervalIntegrable xlog volume 1 n:=by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le NN]
    exact continuous_id.continuousOn.mul (continuousOn_log.mono (fun x H↦by
      have:=H.1;change x≠0;linarith))
  rw [integral_eq_sub_of_hasDerivAt (fun x X↦primitive_d (by
    rw [Set.uIcc_of_le NN] at X;linarith [X.1])) I]
  simp [primitive]
theorem xlog_mono : MonotoneOn xlog (Set.Ici 1):=by
  intro a A b B H
  unfold xlog
  change 1≤a at A
  change 1≤b at B
  have ha:0<a:=by linarith
  have hb:1≤b:=B
  exact mul_le_mul H (Real.log_le_log ha H) (Real.log_nonneg A) (by linarith)
theorem xlog_bounds {n:ℕ}(N:1≤n):
    sumXlog n≤primitive n+1/4 ∧ primitive n+1/4≤sumXlog n+(n:ℝ)*log n:=by
  have M:MonotoneOn xlog (Set.Icc (1:ℝ) (n:ℝ)):=xlog_mono.mono (fun _ H↦H.1)
  have L:=M.sum_le_integral_Ico N
  have U:=M.integral_le_sum_Ico N
  rw [Nat.cast_one,integral_xlog N] at L U
  have E:(∑i∈Ico 1 n,xlog i)=sumXlog n:=by
    unfold sumXlog;rw [←sum_range_add_sum_Ico _ N];simp [xlog]
  rw [E] at L
  have F:(∑i∈Ico 1 n,xlog (↑(i+1):ℝ))=sumXlog n+(n:ℝ)*log n:=by
    rw [sum_Ico_add' (fun i:ℕ↦xlog i) 1 n 1];simp only [Nat.reduceAdd]
    have N1:2≤n+1:=by omega
    rw [sum_Ico_eq_sub _ N1]
    simp [sumXlog,sum_range_succ,xlog]
  rw [F] at U
  exact ⟨L,U⟩
theorem logG_sum (n:ℕ):log (normProduct n)=∑i∈range n,log (i.factorial:ℝ):=by
  unfold normProduct
  rw [Real.log_prod (fun i _↦by exact_mod_cast i.val.factorial_ne_zero),
    Fin.sum_univ_eq_sum_range (fun k:ℕ↦log (k.factorial:ℝ))]
theorem linear_range (n:ℕ):∑i∈range n,(i:ℝ)=(n:ℝ)*((n:ℝ)-1)/2:=by
  induction n with
  |zero=>simp
  |succ n IH=>rw [sum_range_succ,IH];push_cast;ring
theorem factorial_envelope {n:ℕ}(N:1≤n):
    sumXlog n-(n:ℝ)*((n:ℝ)-1)/2≤log (normProduct n) ∧
    log (normProduct n)≤sumXlog n-(n:ℝ)*((n:ℝ)-1)/2+n*(log n+1):=by
  have L(i:ℕ):xlog i-(i:ℝ)≤log (i.factorial:ℝ):=by
    simpa [xlog,Real.sum_log_eq_log_factorial] using Real.le_sum_log_nat i
  have U(i:ℕ)(I:i∈range n):log (i.factorial:ℝ)≤xlog i-(i:ℝ)+(log n+1):=by
    have nP:1≤(n:ℝ):=by exact_mod_cast N
    by_cases Z:i=0
    · simp [Z,xlog];positivity
    · have iNat : 1 ≤ i := by omega
      have iP:1≤(i:ℝ):=by exact_mod_cast iNat
      have E:=Real.sum_log_le (x:=(i:ℝ)) iP
      rw [Nat.floor_natCast,Real.sum_log_eq_log_factorial] at E
      have iPos:0<(i:ℝ):=by linarith
      have iLe:(i:ℝ)≤(n:ℝ):=by exact_mod_cast (mem_range.mp I).le
      have H:=Real.log_le_log iPos iLe
      unfold xlog;linarith
  have A:=Finset.sum_le_sum (s:=range n) (fun i _↦L i)
  have B:=Finset.sum_le_sum (s:=range n) U
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,linear_range] at A B
  rw [←logG_sum] at A B
  exact ⟨A,by simpa [sumXlog,mul_add] using B⟩
theorem Barnes_envelope {n:ℕ}(N:1≤n):
    (n:ℝ)^2/2*log n-3*(n:ℝ)^2/4 - (n:ℝ)*log n ≤ log (normProduct n) ∧
    log (normProduct n)≤(n:ℝ)^2/2*log n-3*(n:ℝ)^2/4+n*(log n+2)+1/4:=by
  have A:=xlog_bounds N
  have B:=factorial_envelope N
  unfold primitive at A
  have nP:0≤(n:ℝ):=by positivity
  constructor <;> nlinarith [A.1,A.2,B.1,B.2]
theorem Barnes_limit : Tendsto (fun n:ℕ↦(log (normProduct n)-(n:ℝ)^2/2*log n)/(n:ℝ)^2)
    atTop (𝓝 (-(3/4:ℝ))):=by
  have I:Tendsto (fun n:ℕ↦((n:ℝ)⁻¹)) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have J:Tendsto (fun n:ℕ↦log (n:ℝ)/(n:ℝ)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have L:=tendsto_const_nhds (x:=(-3/4:ℝ)) |>.sub J
  have U:=(((J.add (I.const_mul 2)).add ((I.pow 2).const_mul (1/4))).const_add (-3/4:ℝ))
  norm_num at L U
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L U
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n N
    have nPos:0<n:=by omega
    have X:0<(n:ℝ):=by exact_mod_cast nPos
    have A:=Barnes_envelope N
    field_simp [X.ne']
    first | nlinarith only [A.1] | nlinarith only [A.2]
#print axioms Barnes_envelope
#print axioms Barnes_limit
end AdS5CFT4.Localization.BoundaryNeumann
