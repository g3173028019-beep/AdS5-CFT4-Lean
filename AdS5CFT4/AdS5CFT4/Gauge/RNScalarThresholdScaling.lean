import AdS5CFT4.Gauge.RNScalarThresholdTrials
/-! Extend the actual exterior static action coordinate reduction
from e<1 to all genuine positive-temperature e<2. All denominators
are controlled by the previously proved factorization; the finite
Dirichlet work term is retained and integrated exactly. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar.Threshold
open Real Set MeasureTheory AdS5CFT4.Gauge.RNScalar AdS5CFT4.Moduli.Charge
open scoped Interval Topology

theorem full_scaled_density {L H a x:ℝ}(lp:0<L)(hp:0<H)(hx:x∈Ioo (0:ℝ) 1)
    (e2:eCharge L H a<2)(q:ℝ)(Y DY:ℝ→ℝ):
    radialDensity L H a q (massSquared L) (invRadius H x) (testCore H Y (invRadius H x))
      (testCoreD H Y DY (invRadius H x))*(H/x^2)=
        bareDimensionless (eCharge L H a) q x (Y x) (DY x)/L^5:=by
  obtain ⟨A,B⟩:=scaled_core hp hx.1 Y DY
  rw [A,B]
  unfold radialDensity invRadius
  rw [scaledF lp hp hx.1,scaledA lp hp hx.1]
  unfold bareDimensionless massSquared
  have P:=full_black_positive (e_nonneg (L:=L) (a:=a) hp) e2 hx
  unfold eCharge
  field_simp [lp.ne',hp.ne',hx.1.ne',P.ne'] <;>ring

theorem full_bare_integral {e:ℝ}(e0:0≤e)(e2:e<2)(t:Trial):
    (∫x in t.l..t.r,bareDimensionless e diagonalCharge x (t.Y x) (t.DY x))=form e t:=by
  let W:=fun x=>2*weightD e x*(t.Y x)^2+4*blackWeight e x*t.Y x*t.DY x
  have Bw:Continuous (blackWeight e):=by unfold blackWeight;fun_prop
  have Dw:Continuous (weightD e):=by unfold weightD;fun_prop
  have Wc:ContinuousOn W (Icc t.l t.r):=
    ((Dw.continuousOn.const_mul 2).mul (t.yc.pow 2)).add
      (((Bw.continuousOn.const_mul 4).mul t.yc).mul t.dyc)
  have P:ContinuousOn (fun x=>2*blackWeight e x*(t.Y x)^2) (Icc t.l t.r):=
    (Bw.continuousOn.const_mul 2).mul (t.yc.pow 2)
  have J(x:ℝ)(hx:x∈Ioo t.l t.r):
      HasDerivAt (fun s=>2*blackWeight e s*(t.Y s)^2) (W x) x:=by
    unfold W
    apply (((blackWeight_jet e x).const_mul 2).fun_mul ((t.actual x hx).pow 2)).congr_deriv
    simp only [Pi.pow_apply]
    ring
  have Wi:=trial_intervalIntegrable t Wc
  have W0:(∫x in t.l..t.r,W x)=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.lr.le P J Wi,t.zeroL,t.zeroR]
    ring
  have Eq:∀x∈uIcc t.l t.r,bareDimensionless e diagonalCharge x (t.Y x) (t.DY x)=
      density e x (t.Y x) (t.DY x)+W x:=by
    intro x hx
    rw [uIcc_of_le t.lr.le] at hx
    have X:=trial_range t hx
    rw [integrated_identity X.1 (full_black_positive e0 e2 X).ne',
      physical_density_all e0 e2 X]
  rw [intervalIntegral.integral_congr Eq,intervalIntegral.integral_add (form_integrable e0 e2 t) Wi,W0,add_zero]
  rfl

/-- Coordinate substitution from a genuine original density with the
verified actual compact profile; the only additional continuity premise
is the ordinary original smooth radial density on this finite exterior
interval. -/
theorem full_scaled_original_integral {L H a:ℝ}(lp:0<L)(hp:0<H)(e2:eCharge L H a<2)(t:Trial)
    (gc:ContinuousOn (fun u=>radialDensity L H a diagonalCharge (massSquared L) u
      (testCore H t.Y u) (testCoreD H t.Y t.DY u))
      (Icc (invRadius H t.r) (invRadius H t.l))):
    (∫u in invRadius H t.r..invRadius H t.l,radialDensity L H a diagonalCharge (massSquared L) u
      (testCore H t.Y u) (testCoreD H t.Y t.DY u))=form (eCharge L H a) t/L^5:=by
  let F:=invRadius H
  let g:=fun u=>radialDensity L H a diagonalCharge (massSquared L) u
    (testCore H t.Y u) (testCoreD H t.Y t.DY u)
  have im: F '' uIcc t.l t.r⊆Icc (F t.r) (F t.l):=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=hy
    rw [uIcc_of_le t.lr.le] at hx
    exact ⟨div_le_div_of_nonneg_left hp.le (t.l0.trans_le hx.1) hx.2,
      div_le_div_of_nonneg_left hp.le t.l0 hx.1⟩
  have Dc:ContinuousOn (fun x:ℝ=> -H/x^2) (uIcc t.l t.r):=by
    apply continuousOn_const.div ((continuous_id.pow 2).continuousOn)
    intro x hx
    rw [uIcc_of_le t.lr.le] at hx
    exact pow_ne_zero _ (t.l0.trans_le hx.1).ne'
  have S:=intervalIntegral.integral_comp_mul_deriv' (f:=F) (g:=g)
    (fun x hx=>invRadius_jet (t.l0.trans_le ((uIcc_of_le t.lr.le ▸ hx).1))) Dc (gc.mono im)
  have K:(∫x in t.l..t.r,(g ∘ F) x*(-H/x^2))=
      -((∫x in t.l..t.r,bareDimensionless (eCharge L H a) diagonalCharge x (t.Y x) (t.DY x))/L^5):=by
    rw [←intervalIntegral.integral_div,←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le t.lr.le] at hx
    have G:=full_scaled_density lp hp (trial_range t hx) e2 diagonalCharge t.Y t.DY
    change g (F x)*(H/x^2)=_ at G
    change g (F x)*(-H/x^2)=_
    linear_combination -G
  have R:(∫u in F t.l..F t.r,g u)= -(∫u in F t.r..F t.l,g u):=intervalIntegral.integral_symm (F t.r) (F t.l)
  rw [K,R,full_bare_integral (e_nonneg hp) e2 t] at S
  exact (neg_injective S).symm

#print axioms full_scaled_density
#print axioms full_bare_integral
#print axioms full_scaled_original_integral
end AdS5CFT4.Gauge.RNScalar.Threshold
