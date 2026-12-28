import AdS5CFT4.Gauge.EdgeHeatMidpointBound
import Mathlib.Analysis.SpecificLimits.Normed
/-! Actual S² scalar spectrum λ_l=l(l+1), multiplicity 2l+1,
with the constant included. We obtain the heat coefficient from
a convergent sum, not a supplied curvature coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.EdgeHeat
open Real Filter Set Finset
open scoped Topology BigOperators

def eig(n:ℕ):ℝ:=(n:ℝ)*(n+1)
def half(n:ℕ):ℝ:=(n:ℝ)+1/2
def term(t:ℝ)(n:ℕ):ℝ:=2*half n*exp (-t*eig n)
def trace(t:ℝ):ℝ:=∑' n:ℕ,term t n
def g0(t:ℝ)(n:ℕ):ℝ:=exp (-t*(n:ℝ)^2)
def diff0(t:ℝ)(n:ℕ):ℝ:=g0 t n-g0 t (n+1)

theorem half_pos(n:ℕ):0<half n:=by unfold half;positivity
theorem eig_nonneg(n:ℕ):0≤eig n:=by unfold eig;positivity
theorem half_sq(n:ℕ):half n^2=eig n+1/4:=by unfold half eig;ring
theorem lower_square(n:ℕ):(n:ℝ)^2=eig n+1/2-half n:=by unfold half eig;ring
theorem upper_square(n:ℕ):((n+1:ℕ):ℝ)^2=eig n+1/2+half n:=by unfold half eig;push_cast;ring
theorem actual_multiplicity(n:ℕ)(t:ℝ):
    term t n=(2*(n:ℝ)+1)*exp (-t*((n:ℝ)*(n+1))):=by unfold term eig half;ring

theorem exact_g0_coordinates (t:ℝ)(n:ℕ):
    g0 t n=exp (-t*eig n)*exp (-t/2)*exp (t*half n) ∧
    g0 t (n+1)=exp (-t*eig n)*exp (-t/2)*exp (-(t*half n)):=by
  constructor
  · unfold g0
    rw [lower_square,show -t*(eig n+1/2-half n)=(-t*eig n+ -t/2)+t*half n by ring,exp_add,exp_add]
  · unfold g0
    rw [upper_square,show -t*(eig n+1/2+half n)=(-t*eig n+ -t/2)+ -(t*half n) by ring,exp_add,exp_add]
theorem diff0_identity {t:ℝ}(ht:0<t)(n:ℕ):
    diff0 t n=t*term t n*exp (-t/2)*sinhc (t*half n):=by
  unfold diff0
  rw [(exact_g0_coordinates t n).1,(exact_g0_coordinates t n).2]
  unfold term sinhc
  rw [sinh_eq]
  field_simp [ht.ne',(half_pos n).ne'] <;>ring

theorem g0_limit {t:ℝ}(ht:0<t):Tendsto (g0 t) atTop (𝓝 0):=by
  have X:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have Y:=((tendsto_pow_atTop (by decide:2≠0)).comp X).const_mul_atTop ht
  have Z:=Real.tendsto_exp_neg_atTop_nhds_zero.comp Y
  have E:(fun n:ℕ=>exp (-(t*(n:ℝ)^2)))=g0 t:=by funext n;unfold g0;congr 1;ring
  rw [←E]
  exact Z

private theorem telescopes (G:ℕ→ℝ)(N:ℕ):
    (∑n∈range N,(G n-G (n+1)))=G 0-G N:=by
  induction N with
  | zero=>simp
  | succ N ih=>rw [sum_range_succ,ih];ring

theorem diff0_sum {t:ℝ}(ht:0<t):HasSum (diff0 t) 1:=by
  have nn(n:ℕ):0≤diff0 t n:=by
    unfold diff0 g0
    apply sub_nonneg.mpr
    apply exp_le_exp.mpr
    have N:(n:ℝ)≤(n:ℝ)+1:=by linarith
    have P:=pow_le_pow_left₀ (by positivity:(0:ℝ)≤n) N 2
    push_cast
    exact mul_le_mul_of_nonpos_left P (by linarith)
  apply (hasSum_iff_tendsto_nat_of_nonneg nn 1).mpr
  have L: Tendsto (fun n:ℕ=>g0 t 0-g0 t n) atTop (𝓝 1):=by
    have E:=(tendsto_const_nhds (x:=g0 t 0)).sub (g0_limit ht)
    simpa [g0] using E
  exact L.congr fun N=>(telescopes (g0 t) N).symm

theorem term_positive (t:ℝ)(n:ℕ):0<term t n:=by unfold term;have :=half_pos n;positivity
theorem trace_summable_bound {t:ℝ}(ht:0<t):
    Summable (term t)∧trace t≤exp (t/2)/t:=by
  have S:=diff0_sum ht
  have S':Summable (fun n=>exp (t/2)/t*diff0 t n):=S.summable.mul_left _
  have B(n:ℕ):term t n≤exp (t/2)/t*diff0 t n:=by
    have R:=sinhc_remainder (mul_pos ht (half_pos n))
    have R':1≤sinhc (t*half n):=by nlinarith [R.1,sq_nonneg (t*half n)]
    rw [diff0_identity ht]
    have E:exp (t/2)/t*(t*term t n*exp (-t/2)*sinhc (t*half n))=
        term t n*sinhc (t*half n):=by
      rw [show -t/2=-(t/2) by ring,exp_neg];field_simp [ht.ne',(exp_pos _).ne']
    rw [E]
    exact le_mul_of_one_le_right (term_positive t n).le R'
  have T:Summable (term t):=Summable.of_nonneg_of_le (fun n=>(term_positive t n).le) B S'
  exact ⟨T,by unfold trace;calc
    _≤∑' n,exp (t/2)/t*diff0 t n:=T.tsum_le_tsum B S'
    _=_:=by rw [tsum_mul_left,S.tsum_eq,mul_one]⟩

/-- Corrected telescoping function, selected so the finite constant
is the exact endpoint G(0)=1+t/3. The coefficient is justified by
the actual uniform error bound, not defined as the heat trace. -/
def G(t:ℝ)(n:ℕ):ℝ:=g0 t n*(1+t/3-t^2*(n:ℝ)^2/6)
def diff(t:ℝ)(n:ℕ):ℝ:=G t n-G t (n+1)

theorem actual_diff_identity {t:ℝ}(ht:0<t)(n:ℕ):
    diff t n=t*term t n*exp (-t/2)*bracket t (t*half n):=by
  unfold diff G
  rw [(exact_g0_coordinates t n).1,(exact_g0_coordinates t n).2,lower_square,upper_square]
  have L:1+t/3-t^2*(eig n+1/2-half n)/6=A t (t*half n)+t^2*half n/6:=by
    unfold A;rw [mul_pow,half_sq];ring
  have U:1+t/3-t^2*(eig n+1/2+half n)/6=A t (t*half n)-t^2*half n/6:=by
    unfold A;rw [mul_pow,half_sq];ring
  rw [L,U]
  unfold term bracket sinhc
  rw [sinh_eq,cosh_eq]
  field_simp [ht.ne',(half_pos n).ne'] <;>ring

#print axioms diff0_sum
#print axioms trace_summable_bound
#print axioms actual_diff_identity
end AdS5CFT4.Gauge.EdgeHeat
