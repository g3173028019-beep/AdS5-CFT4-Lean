import AdS5CFT4.Perturbative.GKPLamePeriodicGreen

/-! The literal periodic Green is a genuine distributional inverse
against every real C² periodic test function on the physical Lamé
period. Derive the delta action using actual integrations by parts
and exact derivative jump, not a postulated Green identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set MeasureTheory
open scoped Topology Interval

def shiftedOp(p:Modulus)(e:ℝ)(f w:ℝ→ℝ)(x:ℝ):ℝ:= (potential p x-e)*f x-w x

theorem greenLeft_boundary_jet(p:Modulus){e:ℝ}(E:e≤0)(y:ℝ){f v w:ℝ→ℝ}
    (F:∀x,HasDerivAt f (v x) x)(V:∀x,HasDerivAt v (w x) x)(x:ℝ):
    HasDerivAt (fun z=>greenLeftVel p e z y*f z-greenLeft p e z y*v z)
      (greenLeft p e x y*shiftedOp p e f w x) x:=by
  convert ((greenLeftVel_jet p E x y).mul (F x)).sub ((greenLeft_jet p E x y).mul (V x)) using 1
  unfold shiftedOp
  ring

theorem greenRight_boundary_jet(p:Modulus){e:ℝ}(E:e≤0)(y:ℝ){f v w:ℝ→ℝ}
    (F:∀x,HasDerivAt f (v x) x)(V:∀x,HasDerivAt v (w x) x)(x:ℝ):
    HasDerivAt (fun z=>greenRightVel p e z y*f z-greenRight p e z y*v z)
      (greenRight p e x y*shiftedOp p e f w x) x:=by
  convert ((greenRightVel_jet p E x y).mul (F x)).sub ((greenRight_jet p E x y).mul (V x)) using 1
  unfold shiftedOp
  ring

theorem actual_periodic_green_weak(p:Modulus){e:ℝ}(E:e≤0){y:ℝ}
    (Y:0≤y ∧ y≤euFullPeriod p){f v w:ℝ→ℝ}
    (F:∀x,HasDerivAt f (v x) x)(V:∀x,HasDerivAt v (w x) x)(W:Continuous w)
    (FP:f (euFullPeriod p)=f 0)(VP:v (euFullPeriod p)=v 0):
    ∫x in (0:ℝ)..euFullPeriod p,periodicGreen p e x y*shiftedOp p e f w x=f y:=by
  have FC:Continuous f:=continuous_iff_continuousAt.mpr fun x=>(F x).continuousAt
  have U:Continuous (potential p):=continuous_const.mul
    ((continuous_iff_continuousAt.mpr fun x=>(sn_jet p x).continuousAt).pow 2)
  have O:Continuous (shiftedOp p e f w):=((U.sub continuous_const).mul FC).sub W
  have L:Continuous (fun x=>greenLeft p e x y):=continuous_iff_continuousAt.mpr fun x=>(greenLeft_jet p E x y).continuousAt
  have R:Continuous (fun x=>greenRight p e x y):=continuous_iff_continuousAt.mpr fun x=>(greenRight_jet p E x y).continuousAt
  let a:=fun x:ℝ=>greenLeft p e x y*shiftedOp p e f w x
  let b:=fun x:ℝ=>greenRight p e x y*shiftedOp p e f w x
  let g:=fun x:ℝ=>periodicGreen p e x y*shiftedOp p e f w x
  have A:Continuous a:=L.mul O
  have B:Continuous b:=R.mul O
  have E1:EqOn a g (uIoo 0 y):=by
    intro x X
    rw [uIoo_of_le Y.1] at X
    unfold a g periodicGreen
    rw [if_pos X.2.le]
  have E2:EqOn b g (uIoo y (euFullPeriod p)):=by
    intro x X
    rw [uIoo_of_le Y.2] at X
    unfold b g periodicGreen
    rw [if_neg (not_le_of_gt X.1)]
  have I1:IntervalIntegrable g volume 0 y:=(A.intervalIntegrable _ _).congr_uIoo E1
  have I2:IntervalIntegrable g volume y (euFullPeriod p):=(B.intervalIntegrable _ _).congr_uIoo E2
  change (∫x in (0:ℝ)..euFullPeriod p,g x)=f y
  rw [←intervalIntegral.integral_add_adjacent_intervals I1 I2,
    intervalIntegral.integral_congr_uIoo E1.symm,intervalIntegral.integral_congr_uIoo E2.symm]
  have H1:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=y)
    (fun x _=>greenLeft_boundary_jet p E y F V x) (A.intervalIntegrable _ _)
  have H2:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=y) (b:=euFullPeriod p)
    (fun x _=>greenRight_boundary_jet p E y F V x) (B.intervalIntegrable _ _)
  unfold a b
  rw [H1,H2,(green_boundary p E y).1,(green_boundary p E y).2,FP,VP,
    show greenRight p e y y=greenLeft p e y y by rfl]
  linear_combination (-f y)*green_jump p E y

#print axioms actual_periodic_green_weak
end AdS5CFT4.Perturbative.GKP.Lame
