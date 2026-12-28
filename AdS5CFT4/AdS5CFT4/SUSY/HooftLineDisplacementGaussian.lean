import AdS5CFT4.SUSY.BoundaryFreeMaxwellStress
import AdS5CFT4.SUSY.HooftLineDisplacementSphere
/-! Actual separated bulk Gaussian derivative kernels along
the magnetic line, not the half-space image problem.
Original trace-orthonormal diagonal color convention
Skin=(1/g²)Tr(∂φ)^2 and Maxwell counterpart give propagator
(g²/2) G4, G4 normalized by actual unit S³ flux above.
The regular Cartan fluctuations are neutral and free at
the leading quadratic saddle. No interacting offdiag loop
or path-integral construction inferred. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.HooftLine
open BoundaryFree (c4 eps norm3)
def spatialInsert(i:Fin 3)(x:ℝ)(j:Fin 3):ℝ:=if i=j then x else 0
def sepKernel(t:ℝ)(X Y:Fin 3→ℝ):ℝ:=c4/(t^2+norm3 (fun i=>X i-Y i))
def twoCoord(t:ℝ)(i j:Fin 3)(x y:ℝ):ℝ:=sepKernel t (spatialInsert i x) (spatialInsert j y)
lemma actual_two_coord(t:ℝ)(i j:Fin 3)(x y:ℝ):
 twoCoord t i j x y=c4/(t^2+x^2+y^2-2*kr3 i j*x*y):=by
 unfold twoCoord sepKernel norm3 spatialInsert kr3
 fin_cases i <;>fin_cases j <;>simp [Fin.sum_univ_three] <;>congr 1 <;>ring
lemma actual_first_at_zero(t:ℝ)(ht:t≠0)(i j:Fin 3)(y:ℝ):
 deriv (fun x=>twoCoord t i j x y) 0=2*c4*kr3 i j*y/(t^2+y^2)^2:=by
 have nz:(t^2+y^2:ℝ)≠0:=by positivity
 have E:(fun x=>twoCoord t i j x y)=fun x=>c4/(t^2+x^2+y^2-2*kr3 i j*x*y):=funext (fun x=>actual_two_coord t i j x y)
 rw [E]
 have D:HasDerivAt (fun x:ℝ=>t^2+x^2+y^2-2*kr3 i j*x*y) (-2*kr3 i j*y) 0:=by
  convert ((((hasDerivAt_const 0 (t^2:ℝ)).add (hasDerivAt_pow 2 0)).add
    (hasDerivAt_const 0 (y^2:ℝ))).sub (((hasDerivAt_id 0).const_mul (2*kr3 i j)).mul_const y)) using 1
  · rfl
  · norm_num
 have H:=(hasDerivAt_const 0 c4).div D (by simpa using nz)
 change HasDerivAt (fun x=>c4/(t^2+x^2+y^2-2*kr3 i j*x*y)) _ 0 at H
 rw [H.deriv]
 norm_num;ring
def physicalDerivCov(t:ℝ)(i j:Fin 3):ℝ:=
 deriv (fun y=>deriv (fun x=>twoCoord t i j x y) 0) 0
theorem actual_sep_deriv(t:ℝ)(ht:t≠0)(i j:Fin 3):
 physicalDerivCov t i j=2*c4/(t^4)*kr3 i j:=by
 unfold physicalDerivCov
 simp_rw [actual_first_at_zero t ht i j]
 have H:=(((hasDerivAt_id 0).const_mul (2*c4*kr3 i j)).div
  (((hasDerivAt_const 0 (t^2:ℝ)).add (hasDerivAt_pow 2 0)).pow 2) (by simpa using pow_ne_zero 4 ht))
 change HasDerivAt (fun y=>2*c4*kr3 i j*y/(t^2+y^2)^2) _ 0 at H
 rw [H.deriv]
 norm_num [id_eq,Pi.add_apply,Pi.pow_apply]
 field_simp [ht] <;>ring
def magneticCov(t:ℝ)(i j:Fin 3):ℝ:=
 ∑a:Fin 3,∑b:Fin 3,∑c:Fin 3,∑d:Fin 3,eps i a b*eps j c d*kr3 b d*physicalDerivCov t a c
theorem actual_sep_magnetic(t:ℝ)(ht:t≠0)(i j:Fin 3):
 magneticCov t i j=4*c4/(t^4)*kr3 i j:=by
 unfold magneticCov
 simp_rw [actual_sep_deriv _ ht]
 fin_cases i <;>fin_cases j <;>simp [eps,kr3,Fin.sum_univ_three] <;>ring
def cartanForce(b g:ℝ)(U V:Fin 3→ℝ)(i:Fin 3):ℝ:= -4*π*b/g^2*(U i+V i)
def cartanDisplacementCov(b g t:ℝ)(i j:Fin 3):ℝ:=
 (-4*π*b/g^2)^2*(g^2/2)*(magneticCov t i j+physicalDerivCov t i j)
theorem actual_cartan_cov(b g t:ℝ)(hg:g≠0)(ht:t≠0)(i j:Fin 3):
 cartanDisplacementCov b g t i j=12*b^2/(g^2*t^4)*kr3 i j:=by
 rw [cartanDisplacementCov,actual_sep_magnetic _ ht,actual_sep_deriv _ ht,c4]
 field_simp [hg,ht,Real.pi_ne_zero];ring
def colorDisplacement{N:ℕ}(b:Fin N→ℝ)(g t:ℝ)(i j:Fin 3):ℝ:=∑a:Fin N,cartanDisplacementCov (b a) g t i j
theorem actual_color_cov{N:ℕ}(b:Fin N→ℝ)(g t:ℝ)(hg:g≠0)(ht:t≠0)(i j:Fin 3):
 colorDisplacement b g t i j=12*(∑a:Fin N,(b a)^2)/(g^2*t^4)*kr3 i j:=by
 unfold colorDisplacement
 simp_rw [actual_cartan_cov _ _ _ hg ht]
 rw [Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
#print axioms actual_sep_deriv
#print axioms actual_sep_magnetic
#print axioms actual_cartan_cov
#print axioms actual_color_cov
end AdS5CFT4.SUSY.HooftLine
