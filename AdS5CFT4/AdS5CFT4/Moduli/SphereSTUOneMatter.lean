import AdS5CFT4.Moduli.SphereSTUOneRadial
import AdS5CFT4.Moduli.SphereSTUOneThermo
/-! Identify the algebraic residual coefficients with the actual
canonical inverse-metric contractions of the scalar/electric sources.
For nonzero-radius exterior the original scalar divergence also has
an elementary physical volume form. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real Filter Set
open scoped Topology

def pMeasured(L m q r:ℝ):ℝ:=radialCoeff L m q r/L^2*
  ((X q r 0)⁻¹+(X q r 1)⁻¹+(X q r 2)⁻¹)
def eMeasured(L q h r:ℝ):ℝ:=
  (X q r 0)⁻¹^2*(-timeCoeff L (mAt L q h) q r)⁻¹*Efield L q h r^2
def lX(q r:ℝ)(i:Fin 3):ℝ:=if i=0 then -4*Z q r else 2*Z q r

theorem actual_scalar_logs(q r:ℝ)(i:Fin 3):exp (lX q r i)=X q r i:=by
  have E:R q r=exp (Z q r):=rfl
  have A:exp (4*Z q r)=R q r^4:=by rw [E,←exp_nat_mul];norm_num
  have B:exp (2*Z q r)=R q r^2:=by rw [E,←exp_nat_mul];norm_num
  by_cases I:i=0
  · simp only [lX,X,I,if_true]
    rw [show -4*Z q r= -(4*Z q r) by ring,exp_neg,A,one_div]
  · simp [lX,X,I,B]

theorem measured_P{L m q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)(fp:0<f L m q r):
    pMeasured L m q r=PP L m q r:=by
  unfold pMeasured radialCoeff PP X
  simp
  have A:R q r^2*((R q r)^4+(R q r^2)⁻¹+(R q r^2)⁻¹)=R q r^6+2:=by
    field_simp [(R_pos q r).ne'] <;>ring
  calc
    _=(R q r^2*((R q r)^4+(R q r^2)⁻¹+(R q r^2)⁻¹))/(f L m q r*L^2):=by ring
    _=_:=by rw [A,R_six qp rp];ring

theorem measured_E{L q h r:ℝ}(Lp:0<L)(qp:0≤q)(hp:0<h)(hr:h<r):
    eMeasured L q h r=EE L (mAt L q h) q r:=by
  have rp:=hp.trans hr
  have fp:=exterior_positive Lp hp hr qp
  have E:R q r^12=((r^2+q)/r^2)^2:=by
    rw [show (12:ℕ)=6*2 by decide,pow_mul,R_six qp rp]
    unfold H
    congr 1
    field_simp [rp.ne'] <;>ring
  have A:aAt L q h^2=q*(mAt L q h+q):=by
    rw [a_square Lp hp qp,m_plus_charge Lp];ring
  unfold eMeasured X timeCoeff Efield EE
  simp
  calc
    _=R q r^12*4*r^2*aAt L q h^2/(f L (mAt L q h) q r*(r^2+q)^4):=by
      field_simp [fp.ne',(R_pos q r).ne',(denom_pos qp rp).ne'] <;>ring
    _=_:=by rw [E,A];field_simp [rp.ne',fp.ne',(denom_pos qp rp).ne'] <;>ring

theorem lX_jet{q r:ℝ}(qp:0≤q)(rp:0<r)(i:Fin 3):
    HasDerivAt (fun z=>lX q z i) ((if i=0 then -4 else 2)*Z1 q r) r:=by
  by_cases I:i=0
  · simpa [lX,I] using (z1_jet qp rp).const_mul (-4)
  · simpa [lX,I] using (z1_jet qp rp).const_mul 2

theorem actual_scalar_kinetic{q r:ℝ}(qp:0≤q)(rp:0<r):
    ((deriv (fun z=>lX q z 0) r)^2+(deriv (fun z=>lX q z 1) r)^2+
     (deriv (fun z=>lX q z 2) r)^2)/2=KK q r:=by
  simp only [(lX_jet qp rp 0).deriv,(lX_jet qp rp 1).deriv,(lX_jet qp rp 2).deriv,KK]
  norm_num
  ring

theorem actual_round_Ricci_coeff{L m q r:ℝ}(rp:0<r)(fp:0<f L m q r):
    2*radialCoeff L m q r/radiusSq q r=2/(r^2*f L m q r):=by
  unfold radialCoeff radiusSq
  field_simp [rp.ne',fp.ne',(R_pos q r).ne'] <;>ring

def scalarFlux(L m q:ℝ)(i:Fin 3)(r:ℝ):ℝ:=r^3*f L m q r*deriv (fun z=>lX q z i) r
def scalarDiv(L m q r:ℝ)(i:Fin 3):ℝ:=deriv (scalarFlux L m q i) r/(R q r^2*r^3)
theorem actual_scalar_flux_weight{L m q r:ℝ}(fp:0<f L m q r):
    R q r^2*r^3*(radialCoeff L m q r)⁻¹=r^3*f L m q r:=by
  unfold radialCoeff
  field_simp [fp.ne',(R_pos q r).ne'] <;>ring

theorem measured_scalar_divergence{L m q r:ℝ}(qp:0≤q)(rp:0<r)(fp:0<f L m q r)(i:Fin 3):
    radialCoeff L m q r*scalarDiv L m q r i=(if i=0 then -4 else 2)*lapZ L m q r:=by
  let B:ℝ:=if i=0 then -4 else 2
  have E:scalarFlux L m q i=ᶠ[𝓝 r](fun s=>s^3*f L m q s*(B*Z1 q s)):=
    (eventually_gt_nhds rp).mono (fun s sp=>by rw [scalarFlux,(lX_jet qp sp i).deriv])
  have D:=(((hasDerivAt_pow 3 r).fun_mul (f_jet L m q rp)).fun_mul ((z2_jet qp rp).const_mul B))
  unfold scalarDiv radialCoeff
  rw [E.deriv_eq,D.deriv]
  change _=B*lapZ L m q r
  unfold lapZ U1 V1 W1 A1
  field_simp [rp.ne',fp.ne',(R_pos q r).ne'] <;>ring

#print axioms measured_E
#print axioms measured_P
#print axioms actual_scalar_kinetic
#print axioms measured_scalar_divergence
end AdS5CFT4.Moduli.SphereSTUOne
