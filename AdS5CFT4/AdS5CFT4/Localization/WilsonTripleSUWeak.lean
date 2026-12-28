import AdS5CFT4.Localization.WilsonTripleSUWeakTaylor
/-! Selected finite-N SU(N) three circular Wilson boundary weak
coefficient. The original trace-free Gaussian's actual radial
third cumulant appears from the true connected combination.
Coincident same-circle sources are used; there is no assertion
of separated-circle string pair-of-pants dynamics or all genera. -/
noncomputable section
open Real MeasureTheory Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.WilsonTriple

def dp(N:ℕ)(t:ℝ)(k:ℕ):ℝ:=avg N (fun x↦(divided N t x)^k)
def sp(N:ℕ)(t:ℝ)(k:ℕ):ℝ:=avg N (fun x↦(S N t x)^k)
def suConnected(N:ℕ)(t:ℝ):ℝ:=sp N t 3-3*sp N t 2*sp N t 1+2*(sp N t 1)^3
theorem dp_zero(N:ℕ)(t:ℝ):dp N t 0=1:=by
  unfold dp avg
  simp only [pow_zero]
  rw [MassLinear.measure_one,div_self (partition_pos N).ne']

lemma actual_affine(N:ℕ){t:ℝ}(T:t≠0)(x:cartan N):
    S N t x=1+t^2*divided N t x:=by
  unfold divided
  field_simp [T]
  ring
theorem affine_moment{N:ℕ}(H:0<N){t:ℝ}(T:|t|≤1)(T0:t≠0)(k:ℕ):
    sp N t k=∑j∈range (k+1),(k.choose j:ℝ)*(t^2)^j*dp N t j:=by
  unfold sp
  have E(x:cartan N):(S N t x)^k=
    ∑j∈range (k+1),((k.choose j:ℝ)*(t^2)^j)*(divided N t x)^j:=by
    rw [actual_affine N T0,add_comm,add_pow]
    apply sum_congr rfl
    intro j J
    simp [mul_pow]
    ring
  simp_rw [E]
  unfold avg
  rw [integral_finsetSum _ (fun j _↦(divided_pow_int H j T).const_mul _),sum_div]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul]
  unfold dp avg
  ring

theorem connected_div{N:ℕ}(H:0<N){t:ℝ}(T:|t|≤1)(T0:t≠0):
    suConnected N t/t^6=dp N t 3-3*dp N t 2*dp N t 1+2*(dp N t 1)^3:=by
  have A:=affine_moment H T T0 1
  have B:=affine_moment H T T0 2
  have D:=affine_moment H T T0 3
  norm_num [sum_range_succ,dp_zero] at A B D
  unfold suConnected
  rw [A,B,D]
  field_simp [T0] <;>ring

theorem measured_SU_weak{N:ℕ}(H:0<N):
    Tendsto (fun t:ℝ↦suConnected N t/t^6) (𝓝[≠] 0) (𝓝 (dimSU N/(N:ℝ)^3)):=by
  have A:=divided_avg_limit H 1
  have B:=divided_avg_limit H 2
  have D:=divided_avg_limit H 3
  have T: Tendsto (fun t↦dp N t 3-3*dp N t 2*dp N t 1+2*(dp N t 1)^3) (𝓝[≠] 0)
    (𝓝 (qMoment N 3/(2*N)^3-3*(qMoment N 2/(2*N)^2)*(qMoment N 1/(2*N)^1)+
      2*(qMoment N 1/(2*N)^1)^3)):=
    (D.sub ((B.const_mul 3).mul A)).add ((A.pow 3).const_mul 2)
  have E:qMoment N 3/(2*N)^3-3*(qMoment N 2/(2*N)^2)*(qMoment N 1/(2*N)^1)+
      2*(qMoment N 1/(2*N)^1)^3=dimSU N/(N:ℝ)^3:=by
    have N0:(N:ℝ)≠0:=by exact_mod_cast H.ne'
    calc
      _=(qMoment N 3-3*qMoment N 2*qMoment N 1+2*(qMoment N 1)^3)/(8*(N:ℝ)^3):=by field_simp [N0] <;>ring
      _=_:=by rw [measured_Q_cumulant H];field_simp [N0]
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num))] with t T0 T1
  exact (connected_div H (abs_le.mpr T1) T0).symm

/-- Physical circle source t=√λ/(2√N); we use the exact
equivalent positive-λ parametrization λ=4Nt². -/
theorem physical_weak_coefficient{N:ℕ}(H:0<N):
    Tendsto (fun t:ℝ↦suConnected N t/(4*N*t^2)^3) (𝓝[≠] 0)
      (𝓝 (dimSU N/(64*(N:ℝ)^6))) :=by
  have T:=(measured_SU_weak H).div_const ((4*N:ℝ)^3)
  convert T using 1
  · funext t
    rw [div_div]
    congr 1
    ring
  · rw [div_div]
    congr 2
    ring

def leadingCoefficient(N:ℕ):ℝ:=dimSU N/(64*(N:ℝ)^6)
theorem fixed_order_three_boundary:
    Tendsto (fun n:ℕ↦(n+2:ℝ)^4*leadingCoefficient (n+2)) atTop (𝓝 (1/64:ℝ)):=by
  have T:Tendsto (fun n:ℕ↦(n+2:ℝ)) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have I:=tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide:2≠0)).comp T)
  have A:=((tendsto_const_nhds (x:=(1:ℝ))).sub I).const_mul (1/64:ℝ)
  simp only [sub_zero,mul_one] at A
  apply A.congr
  intro n
  simp only [Function.comp_apply]
  unfold leadingCoefficient dimSU
  push_cast
  field_simp
  <;>ring
#print axioms measured_SU_weak
#print axioms physical_weak_coefficient
#print axioms fixed_order_three_boundary
end AdS5CFT4.Localization.WilsonTriple
