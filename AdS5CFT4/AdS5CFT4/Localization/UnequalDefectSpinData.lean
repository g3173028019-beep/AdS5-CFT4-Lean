import AdS5CFT4.Localization.UnequalDefectAngularLimit
import AdS5CFT4.Localization.UnequalDefectChannels
/-! # Actual all-spin leading angular data of the (2,3) mixed correlator
For each fixed transverse spin s≥2 the low-spin regular subtractions
drop out of the true S² integral exactly. The scaled leading radial
coefficient is determined by an actual compact measured limit.
This is a weighted BOE datum for the selected strong term, not an
individual dimension or a positive same-external OPE weight. -/
noncomputable section
open Real Set Filter MeasureTheory Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.UnequalDefect

def radialA(r:ℝ):ℝ:= -(1+4*r+r^2)/(2*(1+r)^4)
def radialB(r:ℝ):ℝ:=3/(1+r)^2
def radialRegular(r:ℝ):ℝ:=r*(3*r^2+2*r+3)/(4*(1+r)^4)
def regular0(r:ℝ):ℝ:= -(11/32)+r*(-2*r-3*r^2-4*r-3)/(4*(1+r)^4)
def regular1(r:ℝ):ℝ:=r*(4*r)/(4*(1+r)^4)

def polar0(r x:ℝ):ℝ:=f0 r (angularD r x)
def polar1(r x:ℝ):ℝ:=f1 r (angularD r x)
def polar2(r x:ℝ):ℝ:=f2 r (2*r*(2*x-1))

def irrep2(r x:ℝ):ℝ:=a2 r (angularD r x)
def irrep1(r x:ℝ):ℝ:=a1 r (angularD r x)
def irrep0(r x:ℝ):ℝ:=a0 r (angularD r x) (2*r*(2*x-1))

lemma polar_form (r x:ℝ):
    polar0 r x=r^2*radialA r/(angularD r x) ∧
    polar1 r x=r^2*radialB r/(angularD r x)+radialRegular r ∧
    polar2 r x=regular0 r+regular1 r*x := by
  unfold polar0 polar1 polar2 f0 f1 f2 radialA radialB radialRegular regular0 regular1
  constructor
  · simp only [div_eq_mul_inv,mul_inv_rev];ring
  · constructor
    · simp only [div_eq_mul_inv,mul_inv_rev];ring
    · ring

def affinePoly(b e:ℝ):ℝ[X]:=C b+C e*X
lemma affine_eval(b e x:ℝ):(affinePoly b e).eval x=b+e*x:=by simp [affinePoly]
lemma affine_deg(b e:ℝ):(affinePoly b e).natDegree≤1:=by
  unfold affinePoly
  apply le_trans (natDegree_add_le _ _)
  apply max_le
  · simp
  · exact (natDegree_mul_le).trans (by simp)

lemma angP_cont(s:ℕ):Continuous (angP s):=by
  unfold angP;exact (qDiff_cont s s).const_mul _
lemma project_rational_affine {s:ℕ}(S:1<s){r:ℝ}(R:0<r)(H:r<1)(c b e:ℝ):
    spinProject s (fun x=>c/(angularD r x)+b+e*x)=
      c*r^s*radialAngular s r/angularMass s:=by
  have D:Continuous (angularD r):=continuous_const.sub (continuous_id.const_mul _)
  have B:ContinuousOn (fun x:ℝ=> (angularD r x)⁻¹) (Icc 0 1):=
    D.continuousOn.inv₀ (fun x X=> (angularD_pos R.le H X.2).ne')
  have J:IntervalIntegrable (fun x=>angP s x/(angularD r x)) volume 0 1:=by
    have C:ContinuousOn (fun x:ℝ=>angP s x/(angularD r x)) (Icc 0 1):=
      (angP_cont s).continuousOn.div D.continuousOn (fun x X=>(angularD_pos R.le H X.2).ne')
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le zero_le_one] using C
  have G:Continuous (fun x:ℝ=>angP s x*(affinePoly b e).eval x):=
    (angP_cont s).mul (Polynomial.continuous _)
  have M:IntervalIntegrable (fun x=>angP s x*(affinePoly b e).eval x) volume 0 1:=
    G.intervalIntegrable 0 1
  have P:∀x:ℝ,angP s x*(c/angularD r x+b+e*x)=
      c*(angP s x/angularD r x)+angP s x*(affinePoly b e).eval x:=by
    intro x;rw [affine_eval];ring
  unfold spinProject
  simp_rw [P]
  rw [intervalIntegral.integral_add (J.const_mul c) M,intervalIntegral.integral_const_mul,
    polynomial_measure _ _ ((affine_deg b e).trans S.le),
    coeff_eq_zero_of_natDegree_lt ((affine_deg b e).trans_lt S),zero_mul,add_zero]
  change c*angularPole s r/((4:ℝ)^s*angularMass s)=_
  rw [angular_pole_exact R.le H,mul_pow]
  field_simp [(angularMass_pos s).ne']

theorem exact_spin_projections {s:ℕ}(S:1<s){r:ℝ}(R:0<r)(H:r<1):
    spinProject s (irrep2 r)=r^(s+2)*radialA r*radialAngular s r/angularMass s ∧
    spinProject s (irrep1 r)=r^(s+2)*(radialB r+2*radialA r)*radialAngular s r/angularMass s ∧
    spinProject s (irrep0 r)=r^(s+2)*(radialB r+6/5*radialA r)*radialAngular s r/angularMass s := by
  have A:irrep2 r=(fun x↦(r^2*radialA r)/(angularD r x)+0+0*x):=by
    funext x
    change polar0 r x=_
    rw [(polar_form r x).1];ring
  have B:irrep1 r=(fun x↦(r^2*(radialB r+2*radialA r))/(angularD r x)+radialRegular r+0*x):=by
    funext x
    change polar1 r x+2*polar0 r x=_
    rw [(polar_form r x).1,(polar_form r x).2.1];ring
  have C:irrep0 r=(fun x↦(r^2*(radialB r+6/5*radialA r))/(angularD r x)+(regular0 r+radialRegular r)+regular1 r*x):=by
    funext x
    change polar2 r x+polar1 r x+6/5*polar0 r x=_
    rw [(polar_form r x).1,(polar_form r x).2.1,(polar_form r x).2.2];ring
  rw [A,B,C,project_rational_affine S R H,project_rational_affine S R H,project_rational_affine S R H]
  simp only [pow_add]
  constructor
  · ring
  · constructor <;> ring

theorem all_spin_leading {s:ℕ}(S:1<s):
    Tendsto (fun r:ℝ ↦spinProject s (irrep2 r)/r^(s+2)) (𝓝[>] (0:ℝ)) (𝓝 (-1/2)) ∧
    Tendsto (fun r:ℝ ↦spinProject s (irrep1 r)/r^(s+2)) (𝓝[>] (0:ℝ)) (𝓝 2) ∧
    Tendsto (fun r:ℝ ↦spinProject s (irrep0 r)/r^(s+2)) (𝓝[>] (0:ℝ)) (𝓝 (12/5)) := by
  have L:=(radial_angular_limit s).div_const (angularMass s)
  rw [div_self (angularMass_pos s).ne'] at L
  have A:ContinuousAt radialA 0:=by unfold radialA;fun_prop (disch := norm_num)
  have B:ContinuousAt radialB 0:=by unfold radialB;fun_prop (disch := norm_num)
  have TA:Tendsto radialA (𝓝[>] (0:ℝ)) (𝓝 (-1/2)):=by
    simpa [radialA] using A.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have TB:Tendsto radialB (𝓝[>] (0:ℝ)) (𝓝 3):=by
    simpa [radialB] using B.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have T1:=TA.mul L
  have T2:=(TB.add (TA.const_mul 2)).mul L
  have T3:=(TB.add (TA.const_mul (6/5))).mul L
  simp only [mul_one] at T1 T2 T3
  norm_num at T2 T3
  constructor
  · apply T1.congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with r R
    change radialA r*(radialAngular s r/angularMass s)=_
    rw [(exact_spin_projections S R.1 R.2).1]
    field_simp [pow_ne_zero (s+2) R.1.ne',(angularMass_pos s).ne']
  · constructor
    · apply T2.congr'
      filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with r R
      change (radialB r+2*radialA r)*(radialAngular s r/angularMass s)=_
      rw [(exact_spin_projections S R.1 R.2).2.1]
      field_simp [pow_ne_zero (s+2) R.1.ne',(angularMass_pos s).ne']
    · apply T3.congr'
      filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with r R
      change (radialB r+6/5*radialA r)*(radialAngular s r/angularMass s)=_
      rw [(exact_spin_projections S R.1 R.2).2.2]
      field_simp [pow_ne_zero (s+2) R.1.ne',(angularMass_pos s).ne']

#print axioms exact_spin_projections
#print axioms all_spin_leading
end AdS5CFT4.Localization.UnequalDefect
