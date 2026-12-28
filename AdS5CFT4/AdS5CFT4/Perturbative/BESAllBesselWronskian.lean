import AdS5CFT4.Perturbative.BESAllBesselSquarePeriod
/-! Genuine same-parity off-diagonal weighted Wronskian.
The exact recurrence in the second order reduces the
infinity boundary to products of decaying Bessel functions,
so no assumed oscillatory asymptotic phase is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set Filter MeasureTheory
open scoped Topology Interval

def crossD(n m:ℕ)(x:ℝ):ℝ:=allJ n x*allJ m x/x

theorem crossD_L1(n m:ℕ)(N:0<n)(M:0<m):IntegrableOn (crossD n m) (Ioi 0):=by
  have A:IntegrableOn (squareD n) (Ioi 0):=by
    rw [show n=(n-1)+1 by omega];exact squareD_L1 _
  have B:IntegrableOn (squareD m) (Ioi 0):=by
    rw [show m=(m-1)+1 by omega];exact squareD_L1 _
  apply ((A.add B).const_mul (1/2:ℝ)).mono'
  · exact (((allJ_cont n).measurable.mul (allJ_cont m).measurable).div measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    have P:0<x:=X
    unfold crossD squareD
    simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos P,Pi.add_apply]
    field_simp [P.ne']
    nlinarith only [sq_nonneg (|allJ n x|-|allJ m x|),sq_abs (allJ n x),sq_abs (allJ m x)]

def qBoundary(n m:ℕ)(x:ℝ):ℝ:=
  x*(allJ n x*allJ (m+1) x-allJ (n+1) x*allJ m x)

theorem qBoundary_rec(n m:ℕ)(x:ℝ):
    qBoundary n (m+2) x= -qBoundary n m x+
      (m+2:ℝ)*allJ n x*allJ (m+2) x-(m+1:ℝ)*allJ (n+1) x*allJ (m+1) x:=by
  unfold qBoundary
  have A:=allJ_order_rec m x
  have B:=allJ_order_rec (m+1) x
  push_cast at B
  linear_combination allJ (n+1) x*A-allJ n x*B

theorem qBoundary_sameParity(n k:ℕ):
    Tendsto (qBoundary n (n+2*k)) atTop (𝓝 0):=by
  induction k with
  | zero=>
    simp only [mul_zero,add_zero]
    have E:qBoundary n n=(fun _ : ℝ=>0):=by funext x; unfold qBoundary; ring
    rw [E]
    exact tendsto_const_nhds
  | succ k H=>
    rw [show n+2*(k+1)=n+2*k+2 by omega]
    have A:=((allJ_atTop_zero n).mul (allJ_atTop_zero (n+2*k+2))).const_mul ((n+2*k:ℝ)+2)
    have B:=((allJ_atTop_zero (n+1)).mul (allJ_atTop_zero (n+2*k+1))).const_mul ((n+2*k:ℝ)+1)
    have T:=((H.neg).add A).sub B
    simp only [neg_zero,mul_zero,add_zero,sub_zero] at T
    apply T.congr
    intro x
    rw [qBoundary_rec];push_cast;ring

def wronskian(n m:ℕ)(x:ℝ):ℝ:=
  ((n:ℝ)-m)*allJ n x*allJ m x+2*qBoundary n m x

theorem wronskian_cont(n m:ℕ):Continuous (wronskian n m):=by
  unfold wronskian qBoundary
  exact (((allJ_cont n).const_mul ((n:ℝ)-m)).mul (allJ_cont m)).add
    ((continuous_id.mul (((allJ_cont n).mul (allJ_cont (m+1))).sub
      ((allJ_cont (n+1)).mul (allJ_cont m)))).const_mul 2)

theorem wronskian_zero(n m:ℕ)(M:0<m):wronskian n m 0=0:=by
  simp [wronskian,qBoundary,allJ_zero_positive m M]

theorem wronskian_limit(n k:ℕ):
    Tendsto (wronskian n (n+2*k)) atTop (𝓝 0):=by
  have A:=(((allJ_atTop_zero n).const_mul ((n:ℝ)-(n+2*k:ℕ))).mul (allJ_atTop_zero (n+2*k)))
  have B:=(qBoundary_sameParity n k).const_mul 2
  unfold wronskian
  simpa using A.add B

theorem allJ_der_first(n:ℕ)(x:ℝ)(X:0<x):
    HasDerivAt (allJ n) (((n:ℝ)/x)*allJ n x-2*allJ (n+1) x) x:=by
  cases n with
  | zero=>simpa using allJ0_der x
  | succ k=>
    have H:=allJ_der_adjacent k x
    convert H using 1
    push_cast
    field_simp [X.ne']
    linear_combination allJ_order_rec k x

theorem allJ_der_second(n:ℕ)(x:ℝ)(X:0<x):
    HasDerivAt (allJ (n+1)) (2*allJ n x-((n+1:ℝ)/x)*allJ (n+1) x) x:=by
  convert allJ_der_adjacent n x using 1
  field_simp [X.ne']
  linear_combination -allJ_order_rec n x

theorem wronskian_jet(n m:ℕ)(x:ℝ)(X:0<x):
    HasDerivAt (wronskian n m) (((n:ℝ)^2-(m:ℝ)^2)*crossD n m x) x:=by
  have a:=allJ_der_first n x X
  have b:=allJ_der_first m x X
  have c:=allJ_der_second n x X
  have d:=allJ_der_second m x X
  have H:=(((a.const_mul ((n:ℝ)-m)).mul b)).add
    (((hasDerivAt_id' x).mul ((a.mul d).sub (c.mul b))).const_mul 2)
  convert H using 1
  · rfl
  · unfold crossD
    simp only [id_eq,one_mul,Pi.mul_apply,Pi.sub_apply]
    field_simp [X.ne'] <;> ring

theorem cross_period_sameParity(n k:ℕ)(N:0<n)(K:0<k):
    (∫x in Ioi 0,crossD n (n+2*k) x)=0:=by
  have M:0<n+2*k:=by omega
  have H:=integral_Ioi_of_hasDerivAt_of_tendsto (a:=0)
    (wronskian_cont n (n+2*k)).continuousAt.continuousWithinAt
    (fun x X=>wronskian_jet n (n+2*k) x X)
    ((crossD_L1 n (n+2*k) N M).const_mul ((n:ℝ)^2-((n+2*k:ℕ):ℝ)^2))
    (wronskian_limit n k)
  rw [integral_const_mul,wronskian_zero n (n+2*k) M,sub_zero] at H
  exact (mul_eq_zero.mp H).resolve_left (by
    have P:(n:ℝ)<((n+2*k:ℕ):ℝ):=by exact_mod_cast (show n<n+2*k by omega)
    have Q:0≤(n:ℝ):=by positivity
    nlinarith)

#print axioms crossD_L1
#print axioms cross_period_sameParity
end AdS5CFT4.Perturbative.BES
