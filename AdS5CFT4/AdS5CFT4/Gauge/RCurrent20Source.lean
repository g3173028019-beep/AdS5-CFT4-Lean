import AdS5CFT4.Gauge.RCurrent20OPEWick
/-! Real scalar source minimal coupling on each SO(2) plane, including
the seagull term which is lost by using only separated Wick products.
All finite adjoint slots are canonically normalized. The physical
connected second derivative of log Z subtracts the Hessian of the
action; no claim about full interacting composite renormalization. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrent20OPE
open Real Finset
open AdS5CFT4.Protected.Witten
open AdS5CFT4.Protected.Witten.RCurrent
open AdS5CFT4.Protected.Witten.MaxwellSource
open scoped BigOperators

def sourceKinetic {d:ℕ}(φ v:Field d)(i:Flav)(s:ℝ):ℝ:=
  ∑a:Fin d,((v i a 0-s*φ i a 1)^2+(v i a 1+s*φ i a 0)^2)/2

def current {d:ℕ}(φ v:Field d)(i:Flav):ℝ:=
  ∑a:Fin d,(φ i a 0*v i a 1-φ i a 1*v i a 0)

theorem actual_source_action {d:ℕ}(φ v:Field d)(i:Flav)(s:ℝ):
    sourceKinetic φ v i s=sourceKinetic φ v i 0+s*current φ v i+s^2/2*bilinear φ φ i:=by
  unfold sourceKinetic current bilinear
  simp only [Fin.sum_univ_two,zero_mul,sub_zero,add_zero,
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem actual_source_jet {d:ℕ}(φ v:Field d)(i:Flav)(s:ℝ):
    HasDerivAt (sourceKinetic φ v i) (current φ v i+s*bilinear φ φ i) s:=by
  have E:sourceKinetic φ v i=
    fun u=>sourceKinetic φ v i 0+u*current φ v i+u^2/2*bilinear φ φ i:=
    funext (actual_source_action φ v i)
  rw [E]
  convert (((hasDerivAt_id' s).mul_const (current φ v i)).const_add
    (sourceKinetic φ v i 0)).add (((hasDerivAt_pow 2 s).div_const 2).mul_const (bilinear φ φ i))
    using 1 <;>ring

theorem true_seagull {d:ℕ}(φ v:Field d)(i:Flav)(s:ℝ):
    HasDerivAt (deriv (sourceKinetic φ v i)) (bilinear φ φ i) s:=by
  have E:deriv (sourceKinetic φ v i)=fun u=>current φ v i+u*bilinear φ φ i:=
    funext fun z=>(actual_source_jet φ v i z).deriv
  rw [E]
  simpa using ((hasDerivAt_id' s).mul_const (bilinear φ φ i)).const_add (current φ v i)

def cov {d:ℕ}(x:E4)(i j:Flav):ℝ:=
  ∑a:Fin d,∑b:Fin d,∑u:Plane,∑v:Plane,
    if i=j ∧ a=b ∧ u=v then 2*(G x)^2 else 0

/-- The two real Wick pairings per real flavor and the two plane
components give four d, rather than a complex/color multiplicity
inserted after the fact. -/
theorem actual_pair_covariance (d:ℕ)(x:E4)(i j:Flav):
    cov (d:=d) x i j=if i=j then 4*(d:ℝ)*(G x)^2 else 0:=by
  by_cases h:i=j
  · subst j
    simp [cov,Fin.sum_univ_two]
    calc
      _ = ∑a:Fin d,∑b:Fin d,if a=b then 4*(G x)^2 else 0 :=by
        apply Finset.sum_congr rfl;intro a _
        apply Finset.sum_congr rfl;intro b _
        by_cases h:a=b <;>simp [h] <;>ring
      _=_:=by simp [Finset.sum_ite_eq,Finset.sum_ite_eq'] <;>ring
  · simp [cov,h]

def proj (i j:Flav):ℝ:=(if i=j then 1 else 0)-1/3

def projectedCov (d:ℕ)(x:E4)(i j:Flav):ℝ:=
  ∑r:Flav,∑t:Flav,proj i r*proj j t*cov (d:=d) x r t

theorem actual_primary_covariance (d:ℕ)(x:E4)(i j:Flav):
    projectedCov d x i j=4*(d:ℝ)*(G x)^2*proj i j:=by
  unfold projectedCov
  simp_rw [actual_pair_covariance]
  fin_cases i <;>fin_cases j <;>norm_num [proj,Fin.sum_univ_three] <;>ring

#print axioms actual_source_jet
#print axioms true_seagull
#print axioms actual_pair_covariance
#print axioms actual_primary_covariance
end AdS5CFT4.Gauge.RCurrent20OPE
