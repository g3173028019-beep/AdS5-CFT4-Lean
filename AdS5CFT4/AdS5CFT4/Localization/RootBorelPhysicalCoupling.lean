import AdS5CFT4.Localization.RootBorelPhysical
import AdS5CFT4.Localization.ClassicalRootMassPhysical
/-! B/C share exactly the same two finite-rank parity-Hermite
Borel cells but exchange their positive vertical costs y and 2y.
This follows from the actual original coupling-Laplacian and
different root lengths; it does not assume full S-dual completion. -/
noncomputable section
open Real Polynomial
namespace AdS5CFT4.Localization.RootBorel
open ClassicalRootMass MassModular MassKernel
def measured(n k:ℕ)(y:ℝ):ℝ:=
  y^2/4*deriv (deriv (fun u↦deriv (deriv (fun m↦log (Z (n+2) k (scale (n+2) k*rho u) m))) 0)) y
def verticalCell(P:ℝ[X])(Y:ℝ):ℝ:=4*(sqrt Y/sqrt π)*∑'j,V P ((p j)^2*Y)
lemma rho_cost{y:ℝ}(H:0<y):rho y=1/(2*sqrt (π*y)):=by
  unfold rho
  rw [sqrt_mul (by norm_num : 0≤(4:ℝ)),sqrt_mul pi_pos.le]
  norm_num
  ring
lemma scaleD(n:ℕ):scale (n+2) 0=1:=by simp [scale]
lemma scaleB(n:ℕ):scale (n+2) 1=1:=by simp [scale,show n+2≠1 by omega]
lemma axis1(Y:ℝ):Yaxis Y 1=2*Y:=by norm_num [Yaxis]
lemma axis2(Y:ℝ):Yaxis (2*Y) 2=Y:=by norm_num [Yaxis];ring
lemma pair_same(n:ℕ):pairP n 1=pairP n 2:=by simp [pairP,occ,parity]
lemma axis_same(n:ℕ):axisP n 1=axisP n 2:=by simp [axisP,occ,parity]
theorem typeD(n:ℕ){y:ℝ}(H:0<y):measured n 0 y=verticalCell (pairP n 0) (π*y):=by
  unfold measured
  rw [physical_operator _ _ (by decide) H,scaleD,one_mul,rho_cost H,
      actual_root_vertical n 0 (by decide) (mul_pos pi_pos H)]
  simp [verticalCell]
theorem typeB(n:ℕ){y:ℝ}(H:0<y):
    measured n 1 y=verticalCell (pairP n 1) (π*y)+verticalCell (axisP n 1) (2*(π*y)):=by
  unfold measured
  rw [physical_operator _ _ (by decide) H,scaleB,one_mul,rho_cost H,
      actual_root_vertical n 1 (by decide) (mul_pos pi_pos H)]
  simp [verticalCell,axis1]
theorem typeC(n:ℕ){y:ℝ}(H:0<y):
    measured n 2 y=verticalCell (pairP n 1) (2*(π*y))+verticalCell (axisP n 1) (π*y):=by
  unfold measured
  rw [physical_operator _ _ (by decide) H,scale,rho_cost H]
  simp only [if_true]
  rw [show (1/sqrt 2)*(1/(2*sqrt (π*y)))=1/(2*sqrt (2*(π*y))) by
    rw [sqrt_mul (by norm_num : 0≤(2:ℝ))]
    field_simp [(sqrt_pos.mpr (mul_pos pi_pos H)).ne',(sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'],
      actual_root_vertical n 2 (by decide) (show 0<2*(π*y) by positivity),←pair_same,←axis_same]
  simp [verticalCell,axis2]
#print axioms typeD
#print axioms typeB
#print axioms typeC
end AdS5CFT4.Localization.RootBorel
