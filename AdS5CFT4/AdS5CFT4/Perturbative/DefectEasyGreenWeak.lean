import AdS5CFT4.Perturbative.DefectEasyGreenKernel

/-! Actual distributional radial inverse identity on
any finite positive interval enclosing the source, for
twice continuously differentiable test functions supported
away from its endpoints. The delta is obtained by the
true fundamental theorem of calculus on the two pieces,
not an asserted formal derivative of a step. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectEasy
open Real Filter MeasureTheory Set
open scoped Interval Topology

theorem weak_piece(p l r:ℝ)(L:0 < l)(R:l≤r)
    (y dy f df ddf:ℝ→ℝ)
    (Y:∀x,0 < x→HasDerivAt y (dy x) x)
    (DY:∀x,0 < x→HasDerivAt dy (pot p x*y x) x)
    (F:∀x,HasDerivAt f (df x) x)(DF:∀x,HasDerivAt df (ddf x) x)
    (C:Continuous ddf):
    IntervalIntegrable (fun x=>y x*(pot p x*f x-ddf x)) volume l r ∧
    (∫ x in l..r,y x*(pot p x*f x-ddf x))=
       (dy r*f r-y r*df r)-(dy l*f l-y l*df l):=by
  have Pos(x:ℝ)(X:x∈uIcc l r):0 < x:=by
    rw [uIcc_of_le R] at X;exact L.trans_le X.1
  have Ty:ContinuousOn y (uIcc l r):=fun x X=>(Y x (Pos x X)).continuousAt.continuousWithinAt
  have Tf:Continuous f:=continuous_iff_continuousAt.mpr (fun x=>(F x).continuousAt)
  have Cpow:Continuous (fun x:ℝ=>x^2):=by fun_prop
  have Cdiv:ContinuousOn (fun x:ℝ=>c 3/x^2) (uIcc l r):=
    continuousOn_const.div Cpow.continuousOn (fun x X=>pow_ne_zero 2 (Pos x X).ne')
  have Tp:ContinuousOn (pot p) (uIcc l r):=continuousOn_const.add Cdiv
  have I:IntervalIntegrable (fun x=>y x*(pot p x*f x-ddf x)) volume l r:=
    (Ty.mul ((Tp.mul Tf.continuousOn).sub C.continuousOn)).intervalIntegrable
  refine ⟨I,?_⟩
  have D(x:ℝ)(X:x∈uIcc l r):HasDerivAt (fun x=>dy x*f x-y x*df x)
      (y x*(pot p x*f x-ddf x)) x:=by
    have V:=((DY x (Pos x X)).mul (F x)).sub ((Y x (Pos x X)).mul (DF x))
    convert V using 1 <;>ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt D I

theorem exact_weak_source(p a l r:ℝ)(P:0 < p)(L:0 < l)(A:l<a)(R:a<r)
    (f df ddf:ℝ→ℝ)(F:∀x,HasDerivAt f (df x) x)(DF:∀x,HasDerivAt df (ddf x) x)
    (C:Continuous ddf)(B₁:f l=0)(B₂:df l=0)(B₃:f r=0)(B₄:df r=0):
    (∫ x in l..r,easyGreen p a x*(pot p x*f x-ddf x))=f a:=by
  have E:=weak_piece p l a L A.le (leftG p a) (leftD p a) f df ddf
    (fun x X=>physical_left_jet p a x P X) (fun x X=>physical_left_second p a x P X) F DF C
  have H:=weak_piece p a r (L.trans A) R.le (rightG p a) (rightD p a) f df ddf
    (fun x X=>physical_right_jet p a x P X) (fun x X=>physical_right_second p a x P X) F DF C
  have C₁:EqOn (fun x=>easyGreen p a x*(pot p x*f x-ddf x))
      (fun x=>leftG p a x*(pot p x*f x-ddf x)) (uIcc l a):=by
    intro x X;rw [uIcc_of_le A.le] at X;dsimp;rw [left_read p a x X.2]
  have C₂:EqOn (fun x=>easyGreen p a x*(pot p x*f x-ddf x))
      (fun x=>rightG p a x*(pot p x*f x-ddf x)) (uIcc a r):=by
    intro x X;rw [uIcc_of_le R.le] at X;dsimp;rw [right_read p a x X.1]
  have I₁:IntervalIntegrable (fun x=>easyGreen p a x*(pot p x*f x-ddf x)) volume l a:=
    (intervalIntegrable_congr (C₁.mono Ioc_subset_Icc_self)).mpr E.1
  have I₂:IntervalIntegrable (fun x=>easyGreen p a x*(pot p x*f x-ddf x)) volume a r:=
    (intervalIntegrable_congr (C₂.mono Ioc_subset_Icc_self)).mpr H.1
  rw [←intervalIntegral.integral_add_adjacent_intervals I₁ I₂,
    intervalIntegral.integral_congr C₁,intervalIntegral.integral_congr C₂,E.2,H.2,
    B₁,B₂,B₃,B₄,diagonal_glue]
  have J:=actual_delta_jump p a P (L.trans A)
  linear_combination -f a*J

#print axioms exact_weak_source
end AdS5CFT4.Perturbative.DefectEasy
