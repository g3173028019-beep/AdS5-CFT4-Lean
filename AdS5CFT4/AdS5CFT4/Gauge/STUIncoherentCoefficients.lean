import AdS5CFT4.Gauge.STUCriticalVectorRows
import AdS5CFT4.Gauge.STUDiffusionThermo
/-! General three independently charged STU homogeneous dynamical
vector, keeping the total momentum constraint instead of projecting
onto n·E=0. The literal original per-field Maxwell rows and geometric
Komar coefficient were checked in the single-charge vector machinery;
the action contains the sum of all three canonical kinetic sources,
and background scalars have zero transverse derivative. Unit L=1. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STUCritical AdS5CFT4.Gauge
open scoped BigOperators
abbrev Vec:=Fin 3→ℝ
def X(Q:Charge)(r:ℝ):ℝ:=xEF Q 1 r
def cRad(Q:Charge)(r:ℝ):ℝ:=cEF Q r
def F(Q:Charge)(M r:ℝ):ℝ:=fEF Q M 1 r
def Z(Q:Charge)(r:ℝ)(i:Fin 3):ℝ:=STUDC.gaugeWeight Q r i
def E(Q:Charge)(M r:ℝ)(i:Fin 3):ℝ:=ED Q M 1 r i
def density(Q:Charge)(M r:ℝ)(i:Fin 3):ℝ:=fluxD (Z Q r i) (cRad Q r) (X Q r) (E Q M r i)
def coefficient(Q:Charge)(M r:ℝ)(i:Fin 3):ℝ:=Z Q r i*E Q M r i/X Q r
def kinetic(Q:Charge)(M r:ℝ)(i:Fin 3):ℝ:=fluxH (Z Q r i) (X Q r)*F Q M r/cRad Q r
theorem physical_coefficients {Q:Charge}{M r:ℝ}(mp:0<M)(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    density Q M r i=2*sqrt M*sqrt (Q i)∧
    coefficient Q M r i=2*r*sqrt M*sqrt (Q i)/P Q r∧
    kinetic Q M r i=B Q r i^2*D Q M r/(r*P Q r):=by
  let Y:=rootP Q r
  have yp:0<Y:=AdS5CFT4.Moduli.STU.root_pos _ _
  have Pp:=Ppos rp qp
  have Bp:=Bpos rp qp i
  have T:Y^6=P Q r:=root_six rp qp
  have Z0:Z Q r i=B Q r i^2/Y^4:=STUDC.gaugeWeight_value rp qp i
  have SX:sqrt (X Q r)=Y:=by simpa [X,Y] using (STUDC.spatial_root (Q:=Q) (r:=r) (by norm_num:0<(1:ℝ)))
  have C0:cRad Q r=r/Y:=rfl
  have X0:X Q r=Y^2:=by unfold X xEF;norm_num;rfl
  have E0:E Q M r i=2*r*sqrt M*sqrt (Q i)/B Q r i^2:=by
    unfold E ED w
    rw [sqrt_mul mp.le]
    ring
  have F0:F Q M r=D Q M r/Y^4:=by unfold F fEF;norm_num;rfl
  unfold density coefficient kinetic fluxD fluxH
  rw [Z0,SX,C0,X0,E0,F0]
  refine ⟨?_,?_,?_⟩
  · field_simp [yp.ne',rp.ne',Bp.ne'] <;>ring
  · calc
      _=2*r*sqrt M*sqrt (Q i)/Y^6:=by field_simp [yp.ne',rp.ne',Bp.ne'] <;>ring
      _=_:=by rw [T]
  · calc
      _=B Q r i^2*D Q M r/(r*Y^6):=by field_simp [yp.ne',rp.ne'] <;>ring
      _=_:=by rw [T]
/-- Summed proper Killing-Einstein row for nonzero frequency.
Use the already proved true per-field source and Komar density;
sum the three independent Maxwell stress terms. -/
theorem full_momentum_constraint {Z a V:Vec}{c x s Vd:ℝ}(hc:0<c)(hx:0<x)(hs:s≠0):
    s*gravCoeff c x*Vd= -∑i:Fin 3,fluxD (Z i) c x (a i)*(s*V i) ↔
      Vd= -∑i:Fin 3,(Z i*a i/x)*V i:=by
  unfold gravCoeff fluxD
  have X:sqrt x≠0:=(sqrt_pos.mpr hx).ne'
  norm_num [Fin.sum_univ_succ]
  constructor
  · intro H
    field_simp [hc.ne',hx.ne',X,hs] at H ⊢
    linear_combination H
  · rintro rfl
    field_simp [hc.ne',hx.ne'] <;>ring
#print axioms physical_coefficients
#print axioms full_momentum_constraint
end AdS5CFT4.Gauge.STUIncoherent
