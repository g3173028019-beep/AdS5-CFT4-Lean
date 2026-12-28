import AdS5CFT4.Localization.TensorTorusChiralVector
/-! # Mapping class of the actual compactification torus = electromagnetic S/T
The change du=d du'+b dv', dv=c du'+a dv' preserves orientation when
ad−bc=1. The same 6d H has the new periods F'=dF+cG,G'=bF+aG.
We compute the actual metric congruence and constitutive transform for
every such matrix (integer matrices preserve the actual cycle lattice). -/
open Real Finset Matrix
noncomputable section
namespace AdS5CFT4.Localization.TensorTorus

def cycleMatrix(a b c d:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![d,b;c,a]
def denom(c d x y:ℝ):ℝ:=(c*x+d)^2+(c*y)^2
def newX(a b c d x y:ℝ):ℝ:=((a*x+b)*(c*x+d)+a*c*y^2)/denom c d x y
def newY(c d x y:ℝ):ℝ:=y/denom c d x y
theorem denom_pos(a b c d x y:ℝ)(D:a*d-b*c=1)(Y:0<y):0<denom c d x y:=by
  unfold denom
  by_contra! H
  have E:c*y=0:=by
    by_contra K
    have V:=sq_pos_of_ne_zero K
    nlinarith only [V,H,sq_nonneg (c*x+d)]
  have C:c=0:=(mul_eq_zero.mp E).resolve_right Y.ne'
  subst c
  have hd:d^2≤0:=by simpa using H
  have Z:d=0:=by by_contra K;exact (not_lt_of_ge hd) (sq_pos_of_ne_zero K)
  simp [Z] at D
theorem newY_pos(a b c d x y:ℝ)(D:a*d-b*c=1)(Y:0<y):0<newY c d x y:=
  div_pos Y (denom_pos a b c d x y D Y)
theorem cycle_det(a b c d:ℝ)(D:a*d-b*c=1):(cycleMatrix a b c d).det=1:=by
  rw [Matrix.det_fin_two];simp [cycleMatrix];linarith only [D]
theorem modulus_identity(a b c d x y:ℝ)(D:a*d-b*c=1):
  denom c d x y*((a*x+b)^2+(a*y)^2)=((a*x+b)*(c*x+d)+a*c*y^2)^2+y^2:=by
  have H:denom c d x y*((a*x+b)^2+(a*y)^2)-((a*x+b)*(c*x+d)+a*c*y^2)^2=(y*(a*d-b*c))^2:=by
    unfold denom;ring
  rw [D,mul_one] at H
  linarith only [H]
theorem actual_metric_transform(a b c d x y A:ℝ)(D:a*d-b*c=1)(Y:0<y):
    (cycleMatrix a b c d).transpose*torusMetric x y A*cycleMatrix a b c d=
    torusMetric (newX a b c d x y) (newY c d x y) A:=by
  have P:=denom_pos a b c d x y D Y
  have U:=modulus_identity a b c d x y D
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [cycleMatrix,torusMetric,Matrix.mul_apply,Fin.sum_univ_two,newX,newY] <;>
    field_simp [Y.ne',P.ne']
  all_goals simp only [denom] at U ⊢
  all_goals first | (ring; done) | (linear_combination A*U) | (linear_combination -A*U)

def periods(a b c d:ℝ)(H:Mixed):Mixed:=(d•H.1+c•H.2,b•H.1+a•H.2)
theorem coefficient_transform(a b c d x y:ℝ)(D:a*d-b*c=1)(Y:0<y):
    newX a b c d x y*(d+c*x)-newY c d x y*(c*y)=b+a*x ∧
    newX a b c d x y*(c*y)+newY c d x y*(d+c*x)=a*y:=by
  have P:=denom_pos a b c d x y D Y
  unfold newX newY
  constructor <;> field_simp [P.ne'] <;> unfold denom
  · linear_combination c*y^2*D
  · linear_combination -(d+c*x)*D
theorem actual_dual_transform(a b c d x y:ℝ)(D:a*d-b*c=1)(Y:0<y)(F:F2):
    (periods a b c d (F,dual x y F)).2=
      dual (newX a b c d x y) (newY c d x y) (periods a b c d (F,dual x y F)).1:=by
  obtain ⟨U,V⟩:=coefficient_transform a b c d x y D Y
  unfold periods dual
  dsimp only
  rw [star4_add,star4_scale,star4_scale,star4_add,star4_scale,star4_scale,star4_sq]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  linarith only [congrArg (fun z:ℝ↦z*F i) U,congrArg (fun z:ℝ↦z*star4 F i) V]

theorem S_modulus(x y:ℝ)(Y:0<y):
    newX 0 (-1) 1 0 x y= -x/(x^2+y^2)∧newY 1 0 x y=y/(x^2+y^2):=by
  simp [newX,newY,denom]
theorem T_modulus(x y:ℝ):
    newX 1 1 0 1 x y=x+1∧newY 0 1 x y=y:=by simp [newX,newY,denom]
theorem S_periods(H:Mixed):periods 0 (-1) 1 0 H=(H.2,-H.1):=by
  apply Prod.ext <;>ext i <;>simp [periods]
theorem T_periods(H:Mixed):periods 1 1 0 1 H=(H.1,H.1+H.2):=by
  apply Prod.ext <;>ext i <;>simp [periods]
abbrev Cycle:=ℤ×ℤ
def liftCycle(a b c d:ℤ)(q:Cycle):Cycle:=(d*q.1+b*q.2,c*q.1+a*q.2)
def alternatingCharge(q r:Cycle):ℤ:=q.1*r.2-q.2*r.1
theorem integral_pairing(a b c d:ℤ)(D:a*d-b*c=1)(q r:Cycle):
    alternatingCharge (liftCycle a b c d q) (liftCycle a b c d r)=alternatingCharge q r:=by
  unfold alternatingCharge liftCycle;dsimp
  linear_combination (q.1*r.2-q.2*r.1)*D
def fieldPeriod(H:Mixed)(q:Cycle):F2:=(q.1:ℝ)•H.1+(q.2:ℝ)•H.2
theorem integral_period(a b c d:ℤ)(q:Cycle)(H:Mixed):
    fieldPeriod (periods a b c d H) q=fieldPeriod H (liftCycle a b c d q):=by
  ext i
  simp [fieldPeriod,periods,liftCycle,Pi.smul_apply]
  ring
#print axioms actual_metric_transform
#print axioms actual_dual_transform
#print axioms integral_pairing
#print axioms integral_period
end AdS5CFT4.Localization.TensorTorus
