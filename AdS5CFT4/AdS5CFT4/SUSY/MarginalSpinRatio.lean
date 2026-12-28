import AdS5CFT4.SUSY.MarginalSpinPositive
import AdS5CFT4.SUSY.MarginalDescendantRatio
/-! The actual nonnegative spin-zero DO family has a simple
coefficient recurrence after the angular cancellation.
With fixed external dimension the first-order ratio at high level
is independent of both exchanged spin and primary dimension. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open MarginalDescendant

def stepRatio(d:Packet)(n:ℕ):ℝ:=
 (h d+shiftParam d+n)^2*(h d+shiftParam d+n-1)^2/
 (((n:ℝ)+1)*(2*h d+n)*((n:ℝ)+d.spin+2)*(d.dim+n-1))
lemma combine_ratio(J u v A0 B0 n1 a l1 l2:ℝ)
    (hn:n1≠0)(ha:a≠0)(hl1:l1≠0)(hl2:l2≠0)(hl1':l1+1≠0)(hl2':l2+1≠0):
 J/((l1+1)*(l2+1))*(u^2/(n1*a)*A0*(v^2/(l1*l2)*B0))=
 (u^2*v^2/(n1*a*(l1+1)*(l2+1)))*(J/(l1*l2)*(A0*B0)):=by
 field_simp [hn,ha,hl1,hl2,hl1',hl2'] <;>ring

theorem actual_scalarCoeff_step(d:Packet)(n:ℕ):
 scalarCoeff d (n+1)=stepRatio d n*scalarCoeff d n:=by
 rw [actual_scalar_coeff_positive_factor,actual_scalar_coeff_positive_factor]
 unfold positiveFactor direct stepRatio A B
 rw [show n+1+d.spin=(n+d.spin)+1 by omega,coeff_step (h_pos d) _ n,
      coeff_step (g_pos d) _ (n+d.spin)]
 push_cast
 have T1:g d+shiftParam d+((n:ℝ)+d.spin)=h d+shiftParam d+n-1:=by rw [hg_relation];ring
 have T2:2*g d+((n:ℝ)+d.spin)=d.dim+n-2:=by unfold g;ring
 rw [T1,T2]
 have N:0<(n:ℝ)+1:=by positivity
 have H:0<2*h d+n:=by positivity [h_pos d]
 have L:0<(n:ℝ)+d.spin+1:=by positivity
 have D:0<d.dim+n-2:=by linarith [dim_gap d,Nat.cast_nonneg (α:=ℝ) n]
 have L':0<((n:ℝ)+d.spin+1)+1:=by positivity
 have D':0<(d.dim+n-2)+1:=by linarith
 rw [show (n:ℝ)+1+d.spin+1=((n:ℝ)+d.spin+1)+1 by ring,
     show d.dim+((n:ℝ)+1)-2=(d.dim+n-2)+1 by ring,
     show (n:ℝ)+d.spin+2=((n:ℝ)+d.spin+1)+1 by ring,
     show d.dim+n-1=(d.dim+n-2)+1 by ring]
 exact combine_ratio _ _ _ _ _ _ _ _ _ N.ne' H.ne' L.ne' D.ne' L'.ne' D'.ne'

def spinScaled(d:Packet)(p n:ℕ):ℝ:=scalarCoeff d n/((n:ℝ)+1)^p
def spinRatioFun(d:Packet)(p:ℕ)(x:ℝ):ℝ:=
 (1+(h d+shiftParam d-1)*x)^2*(1+(h d+shiftParam d-2)*x)^2/
 ((1+x)^p*(1+(2*h d-1)*x)*(1+((d.spin:ℝ)+1)*x)*(1+(d.dim-2)*x))
lemma spinScaled_nonneg(d:Packet)(p n:ℕ):0≤spinScaled d p n:=by
 unfold spinScaled;positivity [scalarCoeff_nonneg d n]

lemma spin_ratio_fraction(m a b c u v:ℝ)(p:ℕ)(hm:m≠0)(hmp:m+1≠0)(ha:a≠0)(hb:b≠0)(hc:c≠0):
 (u/m)^2*(v/m)^2/(((m+1)/m)^p*(a/m)*(b/m)*(c/m))=
 (u^2*v^2/(m*a*b*c))*(m^p/(m+1)^p):=by
 rw [div_pow,div_pow,div_pow,pow_two m]
 field_simp [hm,hmp,ha,hb,hc] <;>ring
lemma spin_ratio_read(d:Packet)(p n:ℕ):
 spinRatioFun d p (((n:ℝ)+1)⁻¹)=stepRatio d n*(((n:ℝ)+1)^p/((n:ℝ)+2)^p):=by
 have N:0<(n:ℝ)+1:=by positivity
 have M:0<(n:ℝ)+2:=by positivity
 have H:0<2*h d+n:=by positivity [h_pos d]
 have L:0<(n:ℝ)+d.spin+2:=by positivity
 have D:0<d.dim+n-1:=by linarith [dim_gap d,Nat.cast_nonneg (α:=ℝ) n]
 unfold spinRatioFun stepRatio
 rw [ratio_atom _ _ N.ne',ratio_atom _ _ N.ne',ratio_atom _ _ N.ne',
     ratio_atom _ _ N.ne',ratio_atom _ _ N.ne']
 rw [show 1+(((n:ℝ)+1)⁻¹)=((n:ℝ)+2)/((n:ℝ)+1) by field_simp [N.ne'];ring]
 rw [show (n:ℝ)+1+(h d+shiftParam d-1)=h d+shiftParam d+n by ring,
     show (n:ℝ)+1+(h d+shiftParam d-2)=h d+shiftParam d+n-1 by ring,
     show (n:ℝ)+1+(2*h d-1)=2*h d+n by ring,
     show (n:ℝ)+1+((d.spin:ℝ)+1)=(n:ℝ)+d.spin+2 by ring,
     show (n:ℝ)+1+(d.dim-2)=d.dim+n-1 by ring,
     show (n:ℝ)+2=(n+1)+1 by ring]
 exact spin_ratio_fraction _ _ _ _ _ _ p N.ne' (by positivity) H.ne' L.ne' D.ne'
theorem actual_spinScaled_step(d:Packet)(p n:ℕ):
 spinScaled d p (n+1)=spinRatioFun d p (((n:ℝ)+1)⁻¹)*spinScaled d p n:=by
 rw [spin_ratio_read]
 unfold spinScaled
 rw [actual_scalarCoeff_step]
 push_cast
 rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
 field_simp [(show (n:ℝ)+1≠0 by positivity),(show (n:ℝ)+2≠0 by positivity)] <;>ring

lemma spinRatioFun_at_zero(d:Packet)(p:ℕ):spinRatioFun d p 0=1:=by simp [spinRatioFun]
theorem actual_spinRatio_derivative(d:Packet)(p:ℕ):
 HasDerivAt (spinRatioFun d p) (4-2*d.external-p) 0:=by
 let u:=h d+shiftParam d
 have A:=((affine_zero_deriv (u-1)).pow 2).mul ((affine_zero_deriv (u-2)).pow 2)
 have B:=((((affine_zero_deriv 1).pow p).mul (affine_zero_deriv (2*h d-1))).mul
      (affine_zero_deriv ((d.spin:ℝ)+1))).mul (affine_zero_deriv (d.dim-2))
 have H:=A.fun_div B (by norm_num)
 convert H using 1
 · funext x;simp [spinRatioFun,u]
 · simp [u,h,shiftParam]
   ring
#print axioms actual_scalarCoeff_step
#print axioms actual_spinScaled_step
#print axioms actual_spinRatio_derivative
end AdS5CFT4.SUSY.MarginalSpin
