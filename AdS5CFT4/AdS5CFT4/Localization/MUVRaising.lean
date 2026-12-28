import AdS5CFT4.Localization.MUVRadialJets
import Mathlib.Analysis.Calculus.SmoothSeries
/-! # Genuine modular raising through the complete convergent rank-N sum
2D_w = y(∂y+i∂x)+w. Both real partial derivatives are exchanged
with the original lattice sum and actual radial integral, at
every strictly positive y and every natural weight. The argument
retains the weight-zero origin, whose constant derivative vanishes.
-/
noncomputable section
open Complex Real UpperHalfPlane Matrix EisensteinSeries MeasureTheory Filter Set
open scoped MatrixGroups UpperHalfPlane Topology ComplexConjugate
namespace AdS5CFT4.Localization.MUV
open IIBR4Lattice DGWLattice DGWRankLattice DGWRankPolynomial

def Wxy(n w:ℕ)(x y:ℝ):ℂ:=1/2*∑'v,radialXY n w v x y
def Xsum(n w:ℕ)(x y:ℝ):ℂ:=1/2*∑'v,radialX n w v x y
def Ysum(n w:ℕ)(x y:ℝ):ℂ:=1/2*∑'v,radialY n w v x y

theorem W_real(n w:ℕ)(x y:ℝ)(Y:0 < y):Wxy n w x y=weighted n w (point x y Y):=by
  unfold Wxy weighted;simp_rw [radial_real n w _ x y Y]

theorem xy_abs {n:ℕ}(N:2≤n)(w:ℕ)(x y:ℝ)(Y:0 < y):Summable (fun v:Lattice↦‖radialXY n w v x y‖):=by
  simp_rw [radial_real n w _ x y Y]
  exact MUV.absolute N w (point x y Y)
theorem u_summable(n w:ℕ)(x y:ℝ)(Y:0 < y):
    Summable (fun v:Lattice↦144*localCoeff n w y/(cost (point x y Y) v)^2):=by
  convert (cost_summable (point x y Y)).mul_left (144*localCoeff n w y) using 1
  funext v;ring
theorem X_abs {n:ℕ}(N:2≤n)(w:ℕ)(x y:ℝ)(Y:0 < y):Summable (fun v:Lattice↦radialX n w v x y):=by
  apply Summable.of_norm_bounded (u_summable n w x y Y)
  intro v
  exact radialX_bound N w v x y x Y (by simpa using (show 0<y/2 by positivity))
theorem Y_abs {n:ℕ}(N:2≤n)(w:ℕ)(x y:ℝ)(Y:0 < y):Summable (fun v:Lattice↦radialY n w v x y):=by
  apply Summable.of_norm_bounded (u_summable n w x y Y)
  intro v
  exact radialY_bound N w v x y y Y (by simpa using (show 0<y/2 by positivity))

theorem actual_x {n:ℕ}(N:2≤n)(w:ℕ)(x y:ℝ)(Y:0 < y):
    HasDerivAt (fun u↦Wxy n w u y) (Xsum n w x y) x:=by
  have D:HasDerivAt (fun u↦∑' v,radialXY n w v u y) (∑'v,radialX n w v x y) x:=
    hasDerivAt_tsum_of_isPreconnected (u:=fun v:Lattice↦144*localCoeff n w y/(cost (point x y Y) v)^2)
      (t:=Ioo (x-y/2) (x+y/2)) (u_summable n w x y Y)
      isOpen_Ioo (convex_Ioo _ _).isPreconnected
      (fun v a _↦x_deriv N w v a y Y)
      (fun v a A↦radialX_bound N w v x y a Y (abs_lt.mpr ⟨by linarith [A.1],by linarith [A.2]⟩))
      (show x∈Ioo (x-y/2) (x+y/2) from ⟨by linarith,by linarith⟩)
      (xy_abs N w x y Y).of_norm
      (show x∈Ioo (x-y/2) (x+y/2) from ⟨by linarith,by linarith⟩)
  exact D.const_mul _

theorem actual_y {n:ℕ}(N:2≤n)(w:ℕ)(x y:ℝ)(Y:0 < y):
    HasDerivAt (Wxy n w x) (Ysum n w x y) y:=by
  have D:HasDerivAt (fun b↦∑' v,radialXY n w v x b) (∑'v,radialY n w v x y) y:=
    hasDerivAt_tsum_of_isPreconnected (u:=fun v:Lattice↦144*localCoeff n w y/(cost (point x y Y) v)^2)
      (t:=Ioo (y-y/2) (y+y/2)) (u_summable n w x y Y)
      isOpen_Ioo (convex_Ioo _ _).isPreconnected
      (fun v b B↦y_deriv N w v x b (by linarith [B.1]))
      (fun v b B↦radialY_bound N w v x y b Y (abs_lt.mpr ⟨by linarith [B.1],by linarith [B.2]⟩))
      (show y∈Ioo (y-y/2) (y+y/2) from ⟨by linarith,by linarith⟩)
      (xy_abs N w x y Y).of_norm
      (show y∈Ioo (y-y/2) (y+y/2) from ⟨by linarith,by linarith⟩)
  exact D.const_mul _

theorem radial_raise {n:ℕ}(N:2≤n)(w:ℕ)(v:Lattice)(x y:ℝ)(Y:0 < y):
    y*(radialY n w v x y+I*radialX n w v x y)+w*radialXY n w v x y=radialXY n (w+1) v x y:=by
  have X:=x_int N w v x y x Y (by simpa using (show 0<y/2 by positivity))
  have Y0:=y_int N w v x y y Y (by simpa using (show 0<y/2 by positivity))
  have Z:=xy_int N w v x y Y
  unfold radialY radialX radialXY
  rw [←integral_const_mul,←integral_add Y0 (X.const_mul _),←integral_const_mul,←integral_const_mul]
  have A:IntegrableOn (fun t↦(y:ℂ)*((B n t:ℂ)*jetY w (v 1) (v 0) t x y+I*((B n t:ℂ)*jetX w (v 1) (v 0) t x y))) (Ioi (0:ℝ)):=
    (Y0.add (X.const_mul (Complex.I))).const_mul (y:ℂ)
  rw [←integral_add A (Z.const_mul (w:ℂ))]
  apply integral_congr_ae
  filter_upwards with t
  have E:=jet_E w (v 1) (v 0) t x y Y
  change y*(jetY w (v 1) (v 0) t x y+I*jetX w (v 1) (v 0) t x y)+w*cell w (v 1) (v 0) t x y=_ at E
  calc
    _=(B n t:ℂ)*(y*(jetY w (v 1) (v 0) t x y+I*jetX w (v 1) (v 0) t x y)+w*cell w (v 1) (v 0) t x y):=by ring
    _=_:=by rw [E]

theorem actual_raising_sum {n:ℕ}(N:2≤n)(w:ℕ)(x y:ℝ)(Y:0 < y):
    y*(deriv (Wxy n w x) y+I*deriv (fun u↦Wxy n w u y) x)+w*Wxy n w x y=Wxy n (w+1) x y:=by
  rw [(actual_x N w x y Y).deriv,(actual_y N w x y Y).deriv]
  unfold Xsum Ysum Wxy
  have X:=X_abs N w x y Y
  have Y0:=Y_abs N w x y Y
  have Z:Summable (fun v:Lattice↦radialXY n w v x y):=(xy_abs N w x y Y).of_norm
  calc
    _=1/2*(y*((∑'v,radialY n w v x y)+I*(∑'v,radialX n w v x y))+w*(∑'v,radialXY n w v x y)):=by ring
    _=1/2*(∑'v,(y*(radialY n w v x y+I*radialX n w v x y)+w*radialXY n w v x y)):=by
      rw [←tsum_mul_left,←Summable.tsum_add Y0 (X.mul_left _),←tsum_mul_left,←tsum_mul_left,
        ←Summable.tsum_add ((Y0.add (X.mul_left _)).mul_left _) (Z.mul_left _)]
    _=_:=by simp_rw [radial_raise N w _ x y Y]
#print axioms actual_x
#print axioms actual_y
#print axioms radial_raise
#print axioms actual_raising_sum
end AdS5CFT4.Localization.MUV
