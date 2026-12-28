import AdS5CFT4.Gauge.NCD3TsT
/-! Pointwise open-string data from the original inverse g+B, not from
identifying the closed-string metric with the gauge background.
Seiberg--Witten hep-th/9908142v3 Eq. (3.19), Φ=0 and B in metric units
(B_here=2πα' B_SW), is the physical open/closed-string relation.
This is the selected classical local relation, not the full derivative
corrections to the D-brane effective action. -/
noncomputable section
namespace AdS5CFT4.Gauge.NCD3
open Real Matrix
def closedE(K β u:ℝ):M2:=closedPlane K β u+nsB K β u
def measuredInv(K β u:ℝ):M2:=!![1/(K*u^2),-β/K;β/K,1/(K*u^2)]
def symPart(A:M2):M2:=fun i j=>(A i j+A j i)/2
def antiPart(A:M2):M2:=fun i j=>(A i j-A j i)/2
def noncommutator(α K β u:ℝ):M2:=(2*π*α) • antiPart (measuredInv K β u)
theorem true_closed_inverse {K u:ℝ}(kp:0<K)(up:0<u)(β:ℝ):
    closedE K β u * measuredInv K β u=1 ∧ measuredInv K β u*closedE K β u=1:=by
  have H:0<1+β^2*u^4:=by positivity
  constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
    norm_num [closedE,closedPlane,flatPlane,nsB,measuredInv,hfun,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    field_simp [kp.ne',up.ne',H.ne'] <;>ring
theorem actual_open_metric {K u:ℝ}(kp:0<K)(up:0<u)(β:ℝ):
    symPart (measuredInv K β u)*flatPlane (K*u^2)=1 ∧
    flatPlane (K*u^2)*symPart (measuredInv K β u)=1:=by
  constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
    norm_num [symPart,Matrix.transpose_apply,measuredInv,flatPlane,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    field_simp [kp.ne',up.ne'] <;>ring <;>simp
theorem constant_theta (α K β u:ℝ):
    noncommutator α K β u=!![0,-2*π*α*β/K;2*π*α*β/K,0]:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [noncommutator,antiPart,Matrix.transpose_apply,measuredInv] <;>ring
theorem true_theta_MR {α R:ℝ}(ap:0<α)(rp:0<R)(b u:ℝ):
    noncommutator α (α*R^2) (b*R^2) u=!![0,-2*π*b;2*π*b,0]:=by
  rw [constant_theta]
  ext i j;fin_cases i <;>fin_cases j <;>norm_num <;>field_simp [ap.ne',rp.ne'] <;>ring
theorem closed_det(K β u:ℝ):(closedE K β u).det=(K*u^2)^2*hfun β u:=by
  rw [Matrix.det_fin_two]
  have H:=h_identity β u
  simp [closedE,closedPlane,flatPlane,nsB]
  calc
    _=(K*u^2)^2*hfun β u*(hfun β u*(1+β^2*u^4)):=by ring
    _=_:=by rw [H,mul_one]
theorem open_det(z:ℝ):(flatPlane z).det=z^2:=by rw [Matrix.det_fin_two];simp [flatPlane,pow_two]
def openCoupling(gs K β u:ℝ):ℝ:=
  closedgs gs β u*sqrt ((flatPlane (K*u^2)).det/(closedE K β u).det)
theorem actual_constant_Gs {gs K u:ℝ}(gp:0<gs)(kp:0<K)(up:0<u)(β:ℝ):
    openCoupling gs K β u=gs:=by
  have z:0<K*u^2:=by positivity
  have h:=hpos β u
  unfold openCoupling closedgs
  rw [open_det,closed_det,show (K*u^2)^2/((K*u^2)^2*hfun β u)=1/hfun β u by field_simp [z.ne',h.ne'],
    mul_assoc,←sqrt_mul h.le]
  rw [mul_one_div_cancel h.ne',sqrt_one,mul_one]
/- The normalized four-dimensional spatial density of DBI, with any
unchanged nonsingular t,x1 block, is likewise unchanged. -/
theorem true_dbidensity {gs K u:ℝ}(gp:0<gs)(kp:0<K)(up:0<u)(β:ℝ):
    sqrt ((closedE K β u).det)/closedgs gs β u=sqrt ((flatPlane (K*u^2)).det)/gs:=by
  rw [closed_det,open_det,closedgs,sqrt_mul (sq_nonneg _)]
  have A:=sqrt_pos.mpr (hpos β u)
  field_simp [gp.ne',A.ne']
#print axioms true_closed_inverse
#print axioms actual_open_metric
#print axioms true_theta_MR
#print axioms actual_constant_Gs
#print axioms true_dbidensity
end AdS5CFT4.Gauge.NCD3
