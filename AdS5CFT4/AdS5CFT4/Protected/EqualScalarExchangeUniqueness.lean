import AdS5CFT4.Protected.EqualScalarExchangeInvariantKG
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Uniqueness in the regular invariant class. After removing the
normalizable factor v^(n+1), the homogeneous KG equation is a
weighted Sturm–Liouville equation with positive quadratic energy.
The endpoint weights vanish independently of g, at both v=0 and v=1.
This is actual interval-integral uniqueness for a C² profile, not
an assumption of uniqueness of every Green distribution. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Set MeasureTheory
open scoped Interval

def pWeight(n:ℕ)(v:ℝ):ℝ:=v^(2*n+1)*(1-v)^2
def rhoWeight(n:ℕ)(v:ℝ):ℝ:=v^(2*n)*(1-v)
def drift(n:ℕ)(v:ℝ):ℝ:=((2*n:ℕ):ℝ)+1-(((2*n:ℕ):ℝ)+3)*v
def flux(n:ℕ)(g:ℝ→ℝ)(v:ℝ):ℝ:=pWeight n v*g v*deriv g v
def energy(n:ℕ)(g:ℝ→ℝ)(v:ℝ):ℝ:=
 pWeight n v*(deriv g v)^2+(((n:ℝ)+1)^2)*rhoWeight n v*(g v)^2

lemma weight_product(n:ℕ)(v:ℝ):pWeight n v=rhoWeight n v*(v*(1-v)):=by
 unfold pWeight rhoWeight
 rw [pow_succ]
 ring

lemma actual_weight_derivative(n:ℕ)(v:ℝ):
 HasDerivAt (pWeight n) (rhoWeight n v*drift n v) v:=by
 unfold pWeight
 have H:=((hasDerivAt_id v).pow (2*n+1)).mul (((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_id v)).pow 2)
 convert H using 1
 · funext x; rfl
 · simp [rhoWeight,drift,pow_succ]
   push_cast
   ring

theorem actual_flux_derivative(n:ℕ)(g:ℝ→ℝ)(hg:ContDiff ℝ 2 g)(v:ℝ)
 (ode:v*(1-v)*deriv (deriv g) v+drift n v*deriv g v=((n:ℝ)+1)^2*g v):
 HasDerivAt (flux n g) (energy n g v) v:=by
 have hd:ContDiff ℝ 1 (deriv g):=by apply ContDiff.deriv';norm_num;exact hg
 have H:=((actual_weight_derivative n v).mul ((hg.differentiable (by decide) v).hasDerivAt)).mul
   ((hd.differentiable (by decide) v).hasDerivAt)
 unfold flux
 convert H using 1
 unfold energy
 simp only [Pi.mul_apply]
 simp_rw [weight_product]
 linear_combination -(rhoWeight n v*g v)*ode

theorem energy_nonneg(n:ℕ)(g:ℝ→ℝ){v:ℝ}(hv:v∈Icc 0 1):
 0≤energy n g v:=by
 unfold energy pWeight rhoWeight
 have A:0≤v:=hv.1
 have B:0≤1-v:=sub_nonneg.mpr hv.2
 positivity

theorem energy_strict(n:ℕ)(g:ℝ→ℝ){v:ℝ}(hv:v∈Ioo 0 1)(hne:g v≠0):
 0<energy n g v:=by
 unfold energy pWeight rhoWeight
 have A:0<v:=hv.1
 have B:0<1-v:=sub_pos.mpr hv.2
 exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

theorem true_invariant_uniqueness(n:ℕ)(g:ℝ→ℝ)(hg:ContDiff ℝ 2 g)
 (ode:∀v∈Icc (0:ℝ) 1,v*(1-v)*deriv (deriv g) v+drift n v*deriv g v=((n:ℝ)+1)^2*g v):
 Set.EqOn g (fun _=>0) (Icc 0 1):=by
 have hd:ContDiff ℝ 1 (deriv g):=by apply ContDiff.deriv';norm_num;exact hg
 have C:Continuous (energy n g):=by
   unfold energy pWeight rhoWeight
   fun_prop (disch:=first | exact hg.continuous | exact hd.continuous)
 have E:(∫v in (0:ℝ)..1,energy n g v)=0:=by
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
   (fun v hv=>actual_flux_derivative n g hg v (ode v (by simpa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using hv))) (C.intervalIntegrable _ _)]
   simp [flux,pWeight,pow_succ]
 have Z:Set.EqOn g (fun _=>0) (Ioo 0 1):=by
   intro v hv
   by_contra H
   have P:=energy_strict n g hv H
   have T:=intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
     (show (0:ℝ)<1 by norm_num) (continuous_const.continuousOn (s:=Icc (0:ℝ) 1)) C.continuousOn
     (fun u hu=>energy_nonneg n g ⟨hu.1.le,hu.2⟩)
     ⟨v,⟨hv.1.le,hv.2.le⟩,P⟩
   rw [E] at T
   simp at T
 have K:=Z.closure hg.continuous continuous_const
 rw [closure_Ioo (show (0:ℝ)≠1 by norm_num)] at K
 exact K

#print axioms actual_weight_derivative
#print axioms actual_flux_derivative
#print axioms true_invariant_uniqueness
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
