import AdS5CFT4.Perturbative.GKPLameEuclideanFloquet

/-! True periodic Green kernel built from the independently measured
real Euclidean fundamental waves and their physical monodromy.
Both homogeneous branches, derivative jump, periodic boundary conditions
and the full diagonal are checked without a guessed inverse kernel. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Filter Set

def plusWave(p:Modulus)(e x:ℝ):ℝ:=euWave p e (euRate p e) x
def minusWave(p:Modulus)(e x:ℝ):ℝ:=euWave p e (-euRate p e) x
def euDecay(p:Modulus)(e:ℝ):ℝ:=Real.exp (-euPeriodAction p e)
def greenDen(p:Modulus)(e:ℝ):ℝ:=2*euRate p e*(1-euDecay p e)
def greenLeft(p:Modulus)(e x y:ℝ):ℝ:=
    (plusWave p e x*minusWave p e y+euDecay p e*minusWave p e x*plusWave p e y)/greenDen p e
def greenRight(p:Modulus)(e x y:ℝ):ℝ:=greenLeft p e y x
def periodicGreen(p:Modulus)(e x y:ℝ):ℝ:=if x≤y then greenLeft p e x y else greenRight p e x y
def greenLeftVel(p:Modulus)(e x y:ℝ):ℝ:=
    (deriv (plusWave p e) x*minusWave p e y+euDecay p e*deriv (minusWave p e) x*plusWave p e y)/greenDen p e
def greenRightVel(p:Modulus)(e x y:ℝ):ℝ:=
    (plusWave p e y*deriv (minusWave p e) x+euDecay p e*minusWave p e y*deriv (plusWave p e) x)/greenDen p e

theorem euDecay_lt(p:Modulus){e:ℝ}(E:e≤0):0<euDecay p e ∧ euDecay p e<1:=by
  unfold euDecay
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (euPeriodAction_pos p E))⟩

theorem greenDen_pos(p:Modulus){e:ℝ}(E:e≤0):0<greenDen p e:=by
  unfold greenDen
  exact mul_pos (by linarith [euRate_pos p E]) (sub_pos.mpr (euDecay_lt p E).2)

theorem greenLeft_jet(p:Modulus){e:ℝ}(E:e≤0)(x y:ℝ):
    HasDerivAt (fun z=>greenLeft p e z y) (greenLeftVel p e x y) x:=by
  unfold greenLeft greenLeftVel plusWave minusWave
  have A:HasDerivAt (euWave p e (euRate p e)) (deriv (euWave p e (euRate p e)) x) x:=
    (euWave_jet p E _ x).differentiableAt.hasDerivAt
  have B:HasDerivAt (euWave p e (-euRate p e)) (deriv (euWave p e (-euRate p e)) x) x:=
    (euWave_jet p E _ x).differentiableAt.hasDerivAt
  exact ((A.mul_const _).add ((B.const_mul _).mul_const _)).div_const _

theorem greenRight_jet(p:Modulus){e:ℝ}(E:e≤0)(x y:ℝ):
    HasDerivAt (fun z=>greenRight p e z y) (greenRightVel p e x y) x:=by
  unfold greenRight greenLeft greenRightVel plusWave minusWave
  have A:HasDerivAt (euWave p e (euRate p e)) (deriv (euWave p e (euRate p e)) x) x:=
    (euWave_jet p E _ x).differentiableAt.hasDerivAt
  have B:HasDerivAt (euWave p e (-euRate p e)) (deriv (euWave p e (-euRate p e)) x) x:=
    (euWave_jet p E _ x).differentiableAt.hasDerivAt
  exact ((B.const_mul _).add (A.const_mul _)).div_const _

theorem greenLeftVel_jet(p:Modulus){e:ℝ}(E:e≤0)(x y:ℝ):
    HasDerivAt (fun z=>greenLeftVel p e z y) ((potential p x-e)*greenLeft p e x y) x:=by
  have A:=euWave_second p E (euRate p e) (euRate_sq p E) x
  have B:=euWave_second p E (-euRate p e) (by rw [neg_sq,euRate_sq p E]) x
  unfold greenLeftVel greenLeft plusWave minusWave
  convert ((A.mul_const _).add ((B.const_mul _).mul_const _)).div_const (greenDen p e) using 1
  ring

theorem greenRightVel_jet(p:Modulus){e:ℝ}(E:e≤0)(x y:ℝ):
    HasDerivAt (fun z=>greenRightVel p e z y) ((potential p x-e)*greenRight p e x y) x:=by
  have A:=euWave_second p E (euRate p e) (euRate_sq p E) x
  have B:=euWave_second p E (-euRate p e) (by rw [neg_sq,euRate_sq p E]) x
  unfold greenRightVel greenRight greenLeft plusWave minusWave
  convert ((B.const_mul _).add (A.const_mul _)).div_const (greenDen p e) using 1
  ring

theorem green_jump(p:Modulus){e:ℝ}(E:e≤0)(y:ℝ):
    greenRightVel p e y y-greenLeftVel p e y y= -1:=by
  have W:=euWronskian p E (euRate p e) y
  change plusWave p e y*deriv (minusWave p e) y-deriv (plusWave p e) y*minusWave p e y=
      -2*euRate p e at W
  unfold greenRightVel greenLeftVel
  rw [←sub_div]
  have H:(plusWave p e y*deriv (minusWave p e) y+euDecay p e*minusWave p e y*deriv (plusWave p e) y)-
      (deriv (plusWave p e) y*minusWave p e y+euDecay p e*deriv (minusWave p e) y*plusWave p e y)=
      (1-euDecay p e)*(plusWave p e y*deriv (minusWave p e) y-deriv (plusWave p e) y*minusWave p e y):=by ring
  rw [H,W]
  have D:(1-euDecay p e)*(-2*euRate p e)= -greenDen p e:=by unfold greenDen;ring
  rw [D,neg_div,div_self (greenDen_pos p E).ne']

theorem decay_inverse(p:Modulus)(e:ℝ):euDecay p e*Real.exp (euPeriodAction p e)=1:=by
  unfold euDecay
  rw [←exp_add,neg_add_cancel,exp_zero]

theorem plus_period_zero(p:Modulus){e:ℝ}(E:e≤0):
    plusWave p e (euFullPeriod p)=plusWave p e 0*Real.exp (euPeriodAction p e):=by
  simpa [plusWave,euPeriodAction] using euWave_full_period p E (euRate p e) 0
theorem minus_period_zero(p:Modulus){e:ℝ}(E:e≤0):
    minusWave p e (euFullPeriod p)=minusWave p e 0*euDecay p e:=by
  simpa [minusWave,euPeriodAction,euDecay,neg_mul] using euWave_full_period p E (-euRate p e) 0

theorem plusVel_period_zero(p:Modulus){e:ℝ}(E:e≤0):
    deriv (plusWave p e) (euFullPeriod p)=deriv (plusWave p e) 0*Real.exp (euPeriodAction p e):=by
  unfold plusWave
  simpa [euPeriodAction] using euVelocity_full_period p E (euRate p e) 0
theorem minusVel_period_zero(p:Modulus){e:ℝ}(E:e≤0):
    deriv (minusWave p e) (euFullPeriod p)=deriv (minusWave p e) 0*euDecay p e:=by
  unfold minusWave
  simpa [euPeriodAction,euDecay,neg_mul] using euVelocity_full_period p E (-euRate p e) 0

private theorem boundary_algebra(q r a b c d:ℝ)(Q:q*r=1):
    a*(b*q)+q*c*(d*r)=d*c+q*b*a:=by
  linear_combination c*d*Q

theorem green_boundary(p:Modulus){e:ℝ}(E:e≤0)(y:ℝ):
    greenRight p e (euFullPeriod p) y=greenLeft p e 0 y ∧
    greenRightVel p e (euFullPeriod p) y=greenLeftVel p e 0 y:=by
  constructor
  · unfold greenRight greenLeft
    rw [plus_period_zero p E,minus_period_zero p E]
    exact congrArg (fun z:ℝ=>z/greenDen p e) (boundary_algebra _ _ _ _ _ _ (decay_inverse p e))
  · unfold greenRightVel greenLeftVel
    rw [plusVel_period_zero p E,minusVel_period_zero p E]
    exact congrArg (fun z:ℝ=>z/greenDen p e) (boundary_algebra _ _ _ _ _ _ (decay_inverse p e))

theorem green_diagonal(p:Modulus){e:ℝ}(E:e≤0)(y:ℝ):
    periodicGreen p e y y=euProduct p e y*(1+euDecay p e)/greenDen p e:=by
  rw [periodicGreen,if_pos le_rfl]
  unfold greenLeft
  have H:plusWave p e y*minusWave p e y=euProduct p e y:=euWave_pair p E (euRate p e) y
  congr 1
  linear_combination (1+euDecay p e)*H

#print axioms green_jump
#print axioms green_boundary
#print axioms green_diagonal
end AdS5CFT4.Perturbative.GKP.Lame
