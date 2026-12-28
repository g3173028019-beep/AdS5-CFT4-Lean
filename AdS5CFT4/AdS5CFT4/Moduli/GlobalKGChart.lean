import AdS5CFT4.Moduli.D3GlobalRicci
/-! Actual compact radial coordinate x=sin²ρ∈(0,1) of Lorentzian
global AdS5, with dimensionless global time τ=t/L. Start from the
independently verified mass-zero spherical ingoing Einstein metric
with its measured unit-S³ frame; actual areal-radius derivative
r=L√(x/(1−x)), static time coordinate transform, and induced pair
supply the compact-chart metric, rather than postulating its KG
Sturm–Liouville weight. The unit-S³ frame's angular measure is fixed
by the earlier quaternion geometry. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG
open Real Matrix Filter Set
open scoped BigOperators Topology
open Black.Ix

def areal(L x:ℝ):ℝ:=L*sqrt (x/(1-x))
def arealD(L x:ℝ):ℝ:=L/(2*(1-x)^2*sqrt (x/(1-x)))

theorem areal_positive {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1):0<areal L x:=by
  unfold areal
  exact mul_pos lp (sqrt_pos.mpr (div_pos xp (sub_pos.mpr xh)))

theorem actual_areal_derivative {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1):
    HasDerivAt (areal L) (arealD L x) x:=by
  have hp:0<1-x:=sub_pos.mpr xh
  have q:HasDerivAt (fun t:ℝ=>t/(1-t)) (1/(1-x)^2) x:=by
    have h:=(hasDerivAt_id x).div ((hasDerivAt_const x 1).sub (hasDerivAt_id x)) hp.ne'
    convert h using 1 <;> first | rfl | (simp only [Pi.sub_apply,id_eq,one_mul]; field_simp [hp.ne'] <;>ring)
  have d:=(q.sqrt (div_pos xp hp).ne').const_mul L
  convert d using 1
  · rfl
  · unfold arealD
    field_simp [hp.ne',(sqrt_pos.mpr (div_pos xp hp)).ne']
    <;>ring

theorem global_lapse_compact {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1):
    Global.F L 0 (areal L x)=1/(1-x):=by
  have h:=Real.sq_sqrt (by positivity :0≤x/(1-x))
  unfold Global.F areal
  rw [mul_pow,h]
  field_simp [lp.ne',(sub_pos.mpr xh).ne']
  <;>ring

theorem compact_warp {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1):
    areal L x^2=L^2*x/(1-x) ∧
    (arealD L x)^2/Global.F L 0 (areal L x)=L^2/(4*x*(1-x)^2):=by
  have hp:0<1-x:=sub_pos.mpr xh
  have h:=sq_sqrt (div_nonneg xp.le hp.le)
  constructor
  · unfold areal
    rw [mul_pow,h]
    ring
  · rw [global_lapse_compact lp xp xh]
    unfold arealD
    rw [div_pow,mul_pow,mul_pow,h]
    field_simp [xp.ne',hp.ne']
    <;>ring

def compactDiag(L x:ℝ)(i:Fin 5):ℝ:=
  ![-L^2/(1-x),L^2/(4*x*(1-x)^2),L^2*x/(1-x),L^2*x/(1-x),L^2*x/(1-x)] i

def compactMetric(L x:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal (compactDiag L x)

def inverseDiag(L x:ℝ)(i:Fin 5):ℝ:=
  ![-(1-x)/L^2,4*x*(1-x)^2/L^2,(1-x)/(L^2*x),(1-x)/(L^2*x),(1-x)/(L^2*x)] i

def compactInverse(L x:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal (inverseDiag L x)

def toEF(L x:ℝ)(u:Fin 5→ℝ):Black.Ix→ℝ
  | v=>L*u 0+arealD L x*u 1/Global.F L 0 (areal L x)
  | r=>arealD L x*u 1
  | .x i=>u (Fin.natAdd 2 i)

/-- Pullback of the original mass-zero ingoing metric in the measured
spherical unit frame. -/
def pulledPair(L x:ℝ)(u w:Fin 5→ℝ):ℝ:=
  Black.sum5 (fun i=>Black.sum5 (fun j=>
    Black.metric 1 (areal L x) (Global.F L 0 (areal L x)) i j*
    toEF L x u i*toEF L x w j))

theorem actual_pullback {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)(u w:Fin 5→ℝ):
    pulledPair L x u w=∑i:Fin 5,compactDiag L x i*u i*w i:=by
  let f:=Global.F L 0 (areal L x)
  let d:=arealD L x
  let a:=areal L x
  have fe:f=1/(1-x):=global_lapse_compact lp xp xh
  have fp:0<f:=by rw [fe];positivity
  obtain ⟨q,qr⟩:=compact_warp lp xp xh
  have h:=Black.static_coordinate_pair fp.ne' (L*u 0) (d*u 1) (L*w 0) (d*w 1)
  change d^2/f=L^2/(4*x*(1-x)^2) at qr
  change a^2=L^2*x/(1-x) at q
  calc
    pulledPair L x u w=
        -f*(L*u 0+d*u 1/f)*(L*w 0+d*w 1/f)+
        (L*u 0+d*u 1/f)*(d*w 1)+(d*u 1)*(L*w 0+d*w 1/f)+
        a^2*(u 2*w 2+u 3*w 3+u 4*w 4):=by
      norm_num [pulledPair,Black.sum5,Black.metric,toEF,Fin.sum_univ_three,f,d,a]
      ring
    _= -f*(L*u 0)*(L*w 0)+(d*u 1)*(d*w 1)/f+
        a^2*(u 2*w 2+u 3*w 3+u 4*w 4):=by rw [h]
    _=_:=by
      rw [show (d*u 1)*(d*w 1)/f=(d^2/f)*u 1*w 1 by ring,qr,q,fe]
      norm_num [compactDiag,Fin.sum_univ_succ]
      ring

theorem compact_inverse {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1):
    compactInverse L x*compactMetric L x=1:=by
  rw [compactInverse,compactMetric,diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j
    fin_cases i <;>
      norm_num [compactDiag,inverseDiag] <;>
      field_simp [lp.ne',xp.ne',(sub_pos.mpr xh).ne'] <;> ring
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

def volume(L x:ℝ):ℝ:=L^5*x/(2*(1-x)^3)

theorem volume_actual {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1):
    sqrt |(compactMetric L x).det|=volume L x:=by
  have hp:0<1-x:=sub_pos.mpr xh
  have h:(compactMetric L x).det= -(volume L x)^2:=by
    rw [compactMetric,det_diagonal]
    norm_num [Fin.prod_univ_succ,compactDiag,volume]
    field_simp [xp.ne',hp.ne'] <;> ring
  rw [h,abs_neg,abs_of_nonneg (sq_nonneg _),sqrt_sq]
  unfold volume
  positivity

/-- Intrinsic constant-global-time slice metric and lapse. -/
def timeSlice(L x:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  diagonal (fun i=>compactDiag L x i.succ)

def timeLapse(L x:ℝ):ℝ:=sqrt (-(compactDiag L x 0))

def KGweight(L x:ℝ):ℝ:=L^3*x/(2*(1-x)^2)

theorem physical_KG_weight {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1):
    sqrt (timeSlice L x).det/timeLapse L x=KGweight L x:=by
  have hp:0<1-x:=sub_pos.mpr xh
  have d:(timeSlice L x).det=L^8*x^2/(4*(1-x)^5):=by
    rw [timeSlice,det_diagonal]
    norm_num [Fin.prod_univ_succ,compactDiag]
    field_simp [xp.ne',hp.ne'] <;> ring
  have s:timeLapse L x=sqrt (L^2/(1-x)):=by simp [timeLapse,compactDiag];congr 1;ring
  have a:0<L^2/(1-x):=by positivity
  have b:0<L^8*x^2/(4*(1-x)^5):=by positivity
  rw [d,s]
  apply (sq_eq_sq₀ (by positivity) (by unfold KGweight;positivity)).mp
  rw [div_pow,sq_sqrt b.le,sq_sqrt a.le]
  unfold KGweight
  field_simp [lp.ne',hp.ne'];ring

def radialCurrentCoeff(L x:ℝ):ℝ:=volume L x*inverseDiag L x 1

theorem radial_current_actual {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1):
    radialCurrentCoeff L x=2*L^3*x^2/(1-x):=by
  unfold radialCurrentCoeff volume
  norm_num [inverseDiag]
  field_simp [lp.ne',(sub_pos.mpr xh).ne'];ring

#print axioms actual_pullback
#print axioms volume_actual
#print axioms physical_KG_weight
end AdS5CFT4.Moduli.GlobalKG
