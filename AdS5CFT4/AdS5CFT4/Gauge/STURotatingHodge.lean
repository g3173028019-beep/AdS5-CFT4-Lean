import AdS5CFT4.Gauge.STURotatingSquare
/-! Five-dimensional static inverse metric and volume convention. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUUplift.Rot
open Real Matrix AdS5CFT4.Moduli.STU
open scoped BigOperators
def F5d(ell:Charge)(L h r:ℝ):ℝ:=fEF (qOf ell) (mass ell h) L r
def C5d(ell:Charge)(r:ℝ):ℝ:=cEF (qOf ell) r
def X5d(ell:Charge)(L r:ℝ):ℝ:=xEF (qOf ell) L r
def metric5(ell:Charge)(L h r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  Matrix.diagonal ![-F5d ell L h r,(C5d ell r)^2/F5d ell L h r,
    X5d ell L r,X5d ell L r,X5d ell L r]
def inv5(ell:Charge)(L h r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  Matrix.diagonal ![-1/F5d ell L h r,F5d ell L h r/(C5d ell r)^2,
    1/X5d ell L r,1/X5d ell L r,1/X5d ell L r]
def vol5(ell:Charge)(L h r:ℝ):ℝ:=sqrt (-(metric5 ell L h r).det)
theorem real_static_bounds {L h r:ℝ}(lp:0<L)(rp:0<r)(ell:Charge)
    (dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r):
    0<F5d ell L h r ∧ 0<C5d ell r ∧ 0<X5d ell L r:=by
  unfold F5d C5d X5d fEF cEF xEF
  refine ⟨?_,?_,?_⟩ <;> positivity [root_pos (qOf ell) r]
theorem actual_inverse5 {L h r:ℝ}(lp:0<L)(rp:0<r)(ell:Charge)
    (dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r):
    metric5 ell L h r*inv5 ell L h r=1:=by
  obtain ⟨F,C,X⟩:=real_static_bounds lp rp ell dp
  unfold metric5 inv5
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases H:i=j
  · subst j;fin_cases i <;>norm_num [F.ne',C.ne',X.ne'] <;>field_simp [F.ne',C.ne',X.ne']
  · simp [H,Matrix.one_apply]
theorem actual_volume5 {L h r:ℝ}(lp:0<L)(rp:0<r)(ell:Charge)
    (dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r):
    vol5 ell L h r=r*rootP (qOf ell) r^2/L^3:=by
  obtain ⟨F,C,X⟩:=real_static_bounds lp rp ell dp
  unfold vol5 metric5
  rw [Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]
  have A:F5d ell L h r*(C5d ell r^2/F5d ell L h r*(X5d ell L r*(X5d ell L r*X5d ell L r)))=(C5d ell r)^2*(X5d ell L r)^3:=by field_simp [F.ne'] <;>ring
  rw [A,sqrt_mul (sq_nonneg _),sqrt_sq C.le]
  unfold C5d X5d cEF
  rw [horizon_area lp rp (q_nonneg ell),←root_three rp (q_nonneg ell)]
  field_simp [lp.ne',(root_pos (qOf ell) r).ne'] <;>ring
def hodgeDr(ell:Charge)(L h r:ℝ):ℝ:= -(inv5 ell L h r 1 1)*vol5 ell L h r
def hodgeF(ell:Charge)(L h r:ℝ)(i:Fin 3):ℝ:=
    -(inv5 ell L h r 1 1)*(inv5 ell L h r 0 0)*vol5 ell L h r*
      ED (qOf ell) (mass ell h) L r i
/- Wedge dr with dt∧dx³ and wedge dr∧dt with dx³ each introduce
exactly a minus sign relative to the fixed volume. -/
theorem actual_hodge_wedge_condition(ell:Charge)(L h r:ℝ)(i:Fin 3):
    -hodgeDr ell L h r=inv5 ell L h r 1 1*vol5 ell L h r ∧
    -hodgeF ell L h r i=inv5 ell L h r 1 1*inv5 ell L h r 0 0*vol5 ell L h r*
      ED (qOf ell) (mass ell h) L r i:=by unfold hodgeDr hodgeF;constructor <;>ring
theorem measured_star_dr {L h r:ℝ}(lp:0<L)(rp:0<r)(ell:Charge)
    (dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r):
    hodgeDr ell L h r= -AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r/(L^5*r):=by
  unfold hodgeDr
  rw [actual_volume5 lp rp ell dp]
  norm_num [inv5,F5d,C5d,fEF,cEF]
  field_simp [lp.ne',rp.ne',(root_pos (qOf ell) r).ne'] <;>ring
theorem measured_star_electric {L h r:ℝ}(lp:0<L)(hp:0<h)(rp:0<r)(ell:Charge)
    (pos:∀i,0≤ell i)(dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r)(i:Fin 3):
    L^2/2*(scalarX (qOf ell) r i)⁻¹^2*hodgeF ell L h r i=ell i/boost ell L h:=by
  obtain ⟨F,C,X⟩:=real_static_bounds lp rp ell dp
  have R:=root_pos (qOf ell) r
  have B:=Bpos rp (q_nonneg ell) i
  have M:=mass_pos ell hp
  unfold hodgeF
  rw [actual_volume5 lp rp ell dp]
  norm_num [inv5]
  unfold F5d C5d fEF cEF ED scalarX boost w
  have Z:sqrt (mass ell h*qOf ell i)=sqrt (mass ell h)*ell i:=by
    unfold qOf;rw [sqrt_mul M.le,sqrt_sq (pos i)]
  rw [Z]
  field_simp [lp.ne',rp.ne',R.ne',B.ne',dp.ne'] <;>ring
#print axioms actual_inverse5
#print axioms actual_volume5
#print axioms measured_star_dr
#print axioms measured_star_electric
end AdS5CFT4.Gauge.STUUplift.Rot
