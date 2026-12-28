import AdS5CFT4.Gauge.STUHelicalExteriorStability
import AdS5CFT4.Gauge.STURCurrentModeBoundary
/-! Exact compact physical weights of all four original fields.
For u=h/r, absolute Jacobian is h/u²; all four share the
same previously checked black compact tortoise. The metric dual
field has distinct inverse-area α0=R^-3, not the Maxwell α_i. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
def fallback:Data where
  R:=1
  c:=1
  f:=1
  Z:=fun _=>1
  Q:=fun _=>0
  E:=fun _=>0
  Rpos:=by norm_num
  cpos:=by norm_num
  fpos:=by norm_num
  Zpos:=by intro i;norm_num
  charge:=by intro i;norm_num
def profile(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(u:ℝ):Data:=by
  classical
  exact if H:u∈ex then physicalData Q h u hp qp temp H else fallback
theorem profile_actual(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){u:ℝ}(hu:u∈ex):
    profile Q h hp qp temp u=physicalData Q h u hp qp temp hu:=by classical
  unfold profile;rw [dif_pos hu]
def alphaMetric(Q:Charge)(h u:ℝ):ℝ:=u^3/(h^3*sqrt (STUTensor.g Q h u))
def alpha(Q:Charge)(h u:ℝ)(i:Fin 4):ℝ:=
  Fin.cases (alphaMetric Q h u) (STURCurrentMode.α Q h u) i
def black:=STURCurrentMode.black
def compactK(Q:Charge)(h u:ℝ)(i:Fin 4):ℝ:=alpha Q h u i*black Q h u
def compactW(Q:Charge)(h u:ℝ)(i:Fin 4):ℝ:=alpha Q h u i/black Q h u
def jac(h u:ℝ):ℝ:=h/u^2
theorem alpha_pos(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i){u:ℝ}(hu:u∈ex)(i:Fin 4):
    0<alpha Q h u i:=by
  cases i using Fin.cases with
  | zero =>
    unfold alpha alphaMetric
    exact div_pos (pow_pos hu.1 _) (mul_pos (pow_pos hp _) (sqrt_pos.mpr (STUTensor.g_pos qp h u)))
  | succ j =>
    change 0<STURCurrentMode.α Q h u j
    unfold STURCurrentMode.α STURCurrentMode.H STUTensor.a
    have Qp:=qp j
    have G:=sqrt_pos.mpr (STUTensor.g_pos qp h u)
    have H:0<1+Q j/h^2*u^2:=add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (div_nonneg Qp (sq_nonneg h)) (sq_nonneg u))
    exact div_pos (mul_pos (div_pos hp hu.1) (sq_pos_of_pos H)) G
def physicalCoeff(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):Coeff where
  D:=profile Q h hp qp temp
  K:=compactK Q h
  W:=compactW Q h
  jac:=jac h
  Kpos:=by
    intro u hu i
    exact mul_pos (alpha_pos Q h hp qp hu i) (STURCurrentMode.black_positive hp qp temp ⟨hu.1.le,hu.2⟩)
  Wpos:=by
    intro u hu i
    exact div_pos (alpha_pos Q h hp qp hu i) (STURCurrentMode.black_positive hp qp temp ⟨hu.1.le,hu.2⟩)
  jacpos:=by intro u hu;exact div_pos hp (sq_pos_of_pos hu.1)
def arealK(D:Data)(i:Fin 4):ℝ:=Fin.cases (py D) (p D) i
def arealW(D:Data)(i:Fin 4):ℝ:=Fin.cases (wy D) (w D) i
theorem alphaMetric_actual {Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(hu:u∈ex):
    alphaMetric Q h u=1/rootP Q (h/u)^3:=by
  have M:=STUTensor.actual_mass_compact (Q:=Q) (L:=(1:ℝ)) (by norm_num) hp qp hu.1
  unfold STUTensor.massC STUTensor.area at M
  norm_num at M
  unfold alphaMetric
  field_simp [hp.ne',hu.1.ne',(sqrt_pos.mpr (STUTensor.g_pos qp h u)).ne',(root_pos Q (h/u)).ne']
  linear_combination -M
theorem alpha_actual(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){u:ℝ}(hu:u∈ex)(i:Fin 4):
    alpha Q h u i=Fin.cases (1/(physicalData Q h u hp qp temp hu).R^3)
      (fun j=>(physicalData Q h u hp qp temp hu).R*(physicalData Q h u hp qp temp hu).Z j) i:=by
  cases i using Fin.cases with
  | zero => exact alphaMetric_actual hp qp hu
  | succ j =>
    have E:=STURCurrentMode.actual_alpha hp hu.1 qp j
    unfold STUIncoherent.alpha STUCritical.fluxH STUIncoherent.Z STUIncoherent.X at E
    rw [STUDC.spatial_root (Q:=Q) (r:=h/u) (L:=(1:ℝ)) (by norm_num)] at E
    simpa [alpha,physicalData,mul_comm] using E.symm
theorem compact_actual(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){u:ℝ}(hu:u∈ex)(i:Fin 4):
    compactK Q h u i=arealK (physicalData Q h u hp qp temp hu) i/jac h u ∧
    compactW Q h u i=jac h u*arealW (physicalData Q h u hp qp temp hu) i:=by
  let D:=physicalData Q h u hp qp temp hu
  have L:black Q h u=u^2/h*D.f/D.c:=by
    have E:=STUTensor.actual_lapse_compact (Q:=Q) (L:=(1:ℝ)) (by norm_num) hp qp hu.1
    simpa [D,physicalData,black,STURCurrentMode.black] using E
  have C:=D.cpos.ne'
  have R:=D.Rpos.ne'
  have F:=D.fpos.ne'
  
  unfold compactK compactW jac
  rw [alpha_actual Q h hp qp temp hu i,L]
  change _=arealK D i/(h/u^2)∧_=h/u^2*arealW D i
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero,arealK,arealW,py,wy]
    rw [show (physicalData Q h u hp qp temp hu).R=D.R from rfl]
    constructor <;>field_simp [C,R,F,hp.ne',hu.1.ne'] <;>ring
  | succ j =>
    simp only [Fin.cases_succ,arealK,arealW,p,w]
    constructor <;>field_simp [C,R,F,hp.ne',hu.1.ne'] <;>ring
theorem high_actual(Q:Charge)(h k:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(H:PhysicalHigh Q h k):
    ∀u∈ex,strictHigh ((physicalCoeff Q h hp qp temp).D u) k:=by
  intro u hu
  change strictHigh (profile Q h hp qp temp u) k
  rw [profile_actual Q h hp qp temp hu]
  exact actual_high hp qp temp hu H
#print axioms compact_actual
#print axioms high_actual
end AdS5CFT4.Gauge.STUHelicalExterior
