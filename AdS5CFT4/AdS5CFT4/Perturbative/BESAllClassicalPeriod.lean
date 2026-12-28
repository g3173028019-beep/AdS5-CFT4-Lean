import AdS5CFT4.Perturbative.BESBesselZeroOrderCross
/-! Genuine AFS all-charge leading period.
The order recurrence and weighted Wronskian reduce the
crossed opposite-parity Bessel integral to the diagonal square
period. This is an actual absolutely convergent continuum integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set Filter MeasureTheory
open scoped Topology Interval

theorem crossD_any_L1(n m:ℕ)(M:0<m):IntegrableOn (crossD n m) (Ioi 0):=by
  cases n with
  | zero=>exact crossD_zero_L1 m M
  | succ n=>exact crossD_L1 (n+1) m (by omega) M

theorem cross_period(n k:ℕ)(K:0<k):
    (∫x in Ioi 0,crossD n (n+2*k) x)=0:=by
  cases n with
  | zero=>simpa only [zero_add] using cross_period_zeroEven k K
  | succ n=>exact cross_period_sameParity (n+1) k (by omega) K

def allClassical(n m:ℕ)(x:ℝ):ℝ:=allJ (n+1) x*allJ (m+1) x/x^2

theorem allClassical_rec(n m:ℕ)(x:ℝ)(X:0<x):
    allClassical n m x=(crossD n (m+1) x+crossD (n+2) (m+1) x)/(n+1:ℝ):=by
  unfold allClassical crossD
  field_simp [X.ne']
  linear_combination allJ (m+1) x*allJ_order_rec n x

theorem allClassical_L1(n m:ℕ):IntegrableOn (allClassical n m) (Ioi 0):=by
  have A:IntegrableOn (fun x:ℝ=>(crossD n (m+1) x+crossD (n+2) (m+1) x)/(n+1:ℝ)) (Ioi 0):=
    ((crossD_any_L1 n (m+1) (by omega)).add (crossD_any_L1 (n+2) (m+1) (by omega))).div_const _
  apply A.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
  exact (allClassical_rec n m x X).symm

theorem allClassical_reduce(n m:ℕ):
    (∫x in Ioi 0,allClassical n m x)=
    ((∫x in Ioi 0,crossD n (m+1) x)+(∫x in Ioi 0,crossD (n+2) (m+1) x))/(n+1:ℝ):=by
  have E:(∫x in Ioi 0,allClassical n m x)=
      ∫x in Ioi 0,(crossD n (m+1) x+crossD (n+2) (m+1) x)/(n+1:ℝ):=
    setIntegral_congr_fun measurableSet_Ioi fun x X=>allClassical_rec n m x X
  rw [E,integral_div,integral_add (crossD_any_L1 n (m+1) (by omega))
      (crossD_any_L1 (n+2) (m+1) (by omega))]

theorem allClassical_period(n k:ℕ):
    (∫x in Ioi 0,allClassical n (n+2*k+1) x)=
      if k=0 then 1/(2*(n+1:ℝ)*(n+2:ℝ)) else 0:=by
  rw [allClassical_reduce]
  have A:=cross_period n (k+1) (by omega)
  rw [show n+2*(k+1)=n+2*k+1+1 by omega] at A
  rw [A,zero_add]
  by_cases K:k=0
  · subst k
    simp only [mul_zero,add_zero,if_true]
    have E:(∫x in Ioi 0,crossD (n+2) (n+1+1) x)=1/(2*(n+2:ℝ)):=by
      simpa only [show ∀ n:ℕ,n+1+1=n+2 by omega,crossD,squareD,pow_two,
        Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,show ∀ n:ℝ,n+1+1=n+2 by intro;ring] using square_period (n+1)
    rw [E]
    field_simp
  · have B:=cross_period (n+2) k (Nat.pos_of_ne_zero K)
    rw [show n+2+2*k=n+2*k+1+1 by omega] at B
    simp [B,K]

#print axioms allClassical_L1
#print axioms allClassical_period
end AdS5CFT4.Perturbative.BES
