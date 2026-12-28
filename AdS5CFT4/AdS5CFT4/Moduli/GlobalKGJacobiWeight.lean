import AdS5CFT4.Moduli.GlobalKGEquation
import AdS5CFT4.Protected.ContactParameters
/-! Genuine weighted Green identity in global AdS5 Jacobi variables.
The two endpoint exponents are those from AdS5, not from AdS4.
Standard Δ≥2 makes the weighted Jacobi kernels continuous on [0,1];
the leading weight vanishes at both boundaries. Reuse the generic
prefactor derivative and Beta integral, not the AdS4 physical norm. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG
open Real Filter Set Polynomial MeasureTheory
open scoped Topology Polynomial BigOperators Interval

def radialWeight(Δ:ℝ)(l:ℕ)(x:ℝ):ℝ:=x^((l:ℝ)+1)*(1-x)^(Δ-2)
def leadingWeight(Δ:ℝ)(l:ℕ)(x:ℝ):ℝ:=x^((l:ℝ)+2)*(1-x)^(Δ-1)

theorem leading_eq(Δ:ℝ)(l:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    leadingWeight Δ l x=x*(1-x)*radialWeight Δ l x:=by
  unfold leadingWeight radialWeight
  rw [show (l:ℝ)+2=((l:ℝ)+1)+1 by ring,show Δ-1=(Δ-2)+1 by ring,
    rpow_add xp,rpow_add (sub_pos.mpr xh),rpow_one,rpow_one]
  ring

theorem leading_derivative(Δ:ℝ)(l:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (leadingWeight Δ l)
      (radialWeight Δ l x*((l:ℝ)+2-((l:ℝ)+Δ+1)*x)) x:=by
  open AdS4CFT3.GlobalSpectrum in
  have e:leadingWeight Δ l=prefactor (2*(Δ-1)) (2*(l+2)):=by
    funext t
    unfold leadingWeight prefactor
    congr 1
    · congr 1;push_cast;ring
    · congr 1;ring
  open AdS4CFT3.GlobalSpectrum in
  have h:=prefactor_hasDerivAt (2*(Δ-1)) (2*(l+2)) xp xh
  rw [←e] at h
  apply h.congr_deriv
  unfold AdS4CFT3.GlobalSpectrum.logPrefactor
  rw [leading_eq Δ l xp xh]
  push_cast
  field_simp [xp.ne',(sub_pos.mpr xh).ne']
  <;>ring

theorem weight_cont {Δ:ℝ}(hp:2≤Δ)(l:ℕ):Continuous (radialWeight Δ l):=by
  unfold radialWeight
  exact (continuous_rpow_const (by positivity)).mul
    ((continuous_rpow_const (sub_nonneg.mpr hp)).comp (continuous_const.sub continuous_id))

theorem leading_cont {Δ:ℝ}(hp:2≤Δ)(l:ℕ):Continuous (leadingWeight Δ l):=by
  unfold leadingWeight
  exact (continuous_rpow_const (by positivity)).mul
    ((continuous_rpow_const (by linarith : 0≤Δ-1)).comp (continuous_const.sub continuous_id))

private theorem leading_zero (Δ:ℝ)(l:ℕ):leadingWeight Δ l 0=0:=by
  unfold leadingWeight
  rw [zero_rpow (show (l:ℝ)+2≠0 by positivity),zero_mul]

private theorem leading_one {Δ:ℝ}(hp:2≤Δ)(l:ℕ):leadingWeight Δ l 1=0:=by
  unfold leadingWeight
  rw [sub_self,zero_rpow (show Δ-1≠0 by linarith),mul_zero]

def crossWeight(Δ:ℝ)(l n m:ℕ)(x:ℝ):ℝ:=
  radialWeight Δ l x*(poly Δ l n).eval x*(poly Δ l m).eval x

def leadCross(Δ:ℝ)(l n m:ℕ)(x:ℝ):ℝ:=
  leadingWeight Δ l x*(poly Δ l n).derivative.eval x*(poly Δ l m).derivative.eval x

def flux(Δ:ℝ)(l n m:ℕ)(x:ℝ):ℝ:=
  leadingWeight Δ l x*(poly Δ l n).derivative.eval x*(poly Δ l m).eval x

theorem actual_green_derivative(Δ:ℝ)(l n m:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (flux Δ l n m) (leadCross Δ l n m x-eigen Δ l n*crossWeight Δ l n m x) x:=by
  have h:=((leading_derivative Δ l xp xh).mul ((poly Δ l n).derivative.hasDerivAt x)).mul
    ((poly Δ l m).hasDerivAt x)
  apply h.congr_deriv
  unfold leadCross crossWeight
  simp only [Pi.mul_apply]
  rw [leading_eq Δ l xp xh]
  linear_combination (radialWeight Δ l x*(poly Δ l m).eval x)*jacobi_actual_eval Δ l n x

/-- Cross Green relation obtained from genuine FTC and both vanishing
boundary fluxes of these regular polynomials. -/
theorem jacobi_green {Δ:ℝ}(hp:2≤Δ)(l n m:ℕ):
    (∫x in (0:ℝ)..1,leadCross Δ l n m x)=eigen Δ l n*(∫x in (0:ℝ)..1,crossWeight Δ l n m x):=by
  have c:Continuous (crossWeight Δ l n m):=by
    unfold crossWeight
    exact ((weight_cont hp l).mul (poly Δ l n).differentiable.continuous).mul
      (poly Δ l m).differentiable.continuous
  have d:Continuous (leadCross Δ l n m):=by
    unfold leadCross
    exact ((leading_cont hp l).mul (poly Δ l n).derivative.differentiable.continuous).mul
      (poly Δ l m).derivative.differentiable.continuous
  have f:Continuous (flux Δ l n m):=by
    unfold flux
    exact ((leading_cont hp l).mul (poly Δ l n).derivative.differentiable.continuous).mul
      (poly Δ l m).differentiable.continuous
  have ci:=c.intervalIntegrable (μ:=MeasureTheory.volume) 0 1
  have di:=d.intervalIntegrable (μ:=MeasureTheory.volume) 0 1
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one f.continuousOn
    (fun x hx=>actual_green_derivative Δ l n m hx.1 hx.2)
    (di.sub (ci.const_mul (eigen Δ l n)))
  rw [intervalIntegral.integral_sub di (ci.const_mul _),intervalIntegral.integral_const_mul] at h
  unfold flux at h
  rw [leading_zero Δ l,leading_one hp l] at h
  simp only [zero_mul,sub_zero] at h
  exact sub_eq_zero.mp h

theorem leadCross_symm(Δ:ℝ)(l n m:ℕ):leadCross Δ l n m=leadCross Δ l m n:=by
  funext x;unfold leadCross;ring

theorem crossWeight_symm(Δ:ℝ)(l n m:ℕ):crossWeight Δ l n m=crossWeight Δ l m n:=by
  funext x;unfold crossWeight;ring

theorem mode_orthogonal {Δ:ℝ}(hp:2≤Δ)(l n m:ℕ)(hne:n≠m):
    (∫x in (0:ℝ)..1,crossWeight Δ l n m x)=0:=by
  have hA:=jacobi_green hp l n m
  have hB:=jacobi_green hp l m n
  rw [leadCross_symm Δ l m n,crossWeight_symm Δ l m n] at hB
  have e:(eigen Δ l n-eigen Δ l m)*(∫x in (0:ℝ)..1,crossWeight Δ l n m x)=0:=by
    linear_combination hB-hA
  have ne:eigen Δ l n-eigen Δ l m≠0:=by
    have F:eigen Δ l n-eigen Δ l m=((n:ℝ)-m)*(Δ+l+n+m):=by unfold eigen;ring
    rw [F]
    apply mul_ne_zero
    · exact sub_ne_zero.mpr (by exact_mod_cast hne)
    · have hD:0<Δ:=by linarith
      positivity
  exact (mul_eq_zero.mp e).resolve_left ne

def jacobiNorm(Δ:ℝ)(l n:ℕ):ℝ:=∫x in (0:ℝ)..1,crossWeight Δ l n n x

theorem weight_shift(Δ:ℝ)(l:ℕ):leadingWeight Δ l=radialWeight (Δ+1) (l+1):=by
  funext x
  unfold leadingWeight radialWeight
  push_cast
  congr 1
  · ring
  · ring

theorem norm_recurrence {Δ:ℝ}(hp:2≤Δ)(l n:ℕ):
    jacobiNorm Δ l (n+1)=eigen Δ l (n+1)/((l:ℝ)+2)^2*jacobiNorm (Δ+1) (l+1) n:=by
  have h:=jacobi_green hp l (n+1) (n+1)
  change _=eigen Δ l (n+1)*jacobiNorm Δ l (n+1) at h
  have e:(∫x in (0:ℝ)..1,leadCross Δ l (n+1) (n+1) x)=
      (-eigen Δ l (n+1)/((l:ℝ)+2))^2*jacobiNorm (Δ+1) (l+1) n:=by
    unfold jacobiNorm
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    unfold leadCross crossWeight
    rw [derivative_shift,eval_mul,eval_C,weight_shift]
    ring
  rw [e] at h
  have en:eigen Δ l (n+1)≠0:=by
    unfold eigen
    have d:0<Δ:=by linarith
    positivity
  have cn:((l:ℝ)+2)≠0:=by positivity
  apply mul_left_cancel₀ en
  rw [←h]
  field_simp [cn]
  <;>ring

theorem norm_ground {Δ:ℝ}(hp:2≤Δ)(l:ℕ):
    jacobiNorm Δ l 0=Gamma ((l:ℝ)+2)*Gamma (Δ-1)/Gamma ((l:ℝ)+Δ+1):=by
  have p:poly Δ l 0=1:=by
    unfold poly AdS4CFT3.GlobalSpectrum.truncPoly
    simp [AdS4CFT3.GlobalSpectrum.coeff_zero]
  unfold jacobiNorm crossWeight
  simp only [p,eval_one,mul_one]
  have e:radialWeight Δ l=fun x:ℝ=>x^((l:ℝ)+2-1)*(1-x)^(Δ-1-1):=by
    funext x;unfold radialWeight;congr 1 <;> (congr 1;ring)
  rw [e,AdS5CFT4.Protected.Witten.Contact.beta_integral (by positivity) (by linarith)]
  congr 1
  ring

#print axioms jacobi_green
#print axioms mode_orthogonal
#print axioms norm_recurrence
#print axioms norm_ground
end AdS5CFT4.Moduli.GlobalKG
