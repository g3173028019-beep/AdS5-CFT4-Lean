import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! Original static Ryu–Takayanagi graph in the spatial Poincare
patch of AdS5. Unit boundary radius for now; world coordinates
(z,θ,φ), angular indices in a local orthonormal S² frame. The
physical ambient radial/angular metric is dz²+dr²+r²dΩ²,
multiplied by L²/z². The graph r=r(z,Ω) has genuinely measured
three-tangent determinant, not a postulated quadratic area. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereShape
open Matrix Finset Real
abbrev V:=Fin 3→ℝ
def dot(p q:V):ℝ:=∑i,p i*q i
def tangent(p u:V):Fin 4→ℝ:=![u 0,u 1,u 2,dot p u]
def weight(r:ℝ)(j:Fin 4):ℝ:=if j=1∨j=2 then r^2 else 1
def ambient(L z r:ℝ)(a b:Fin 4→ℝ):ℝ:=
  L^2/z^2*(∑j:Fin 4,weight r j*a j*b j)
def baseWeight(r:ℝ)(j:Fin 3):ℝ:=if j=0 then 1 else r^2
def gram(L z r:ℝ)(p:V):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>
   L^2/z^2*((if i=j then baseWeight r i else 0)+p i*p j)
theorem original_pullback(L z r:ℝ)(p u v:V):
    ambient L z r (tangent p u) (tangent p v)=
      ∑i:Fin 3,∑j:Fin 3,u i*gram L z r p i j*v j:=by
  norm_num [ambient,weight,tangent,gram,dot,baseWeight,Fin.sum_univ_four,Fin.sum_univ_three]
  ring
def radicand(r:ℝ)(p:V):ℝ:=r^4*(1+(p 0)^2)+r^2*((p 1)^2+(p 2)^2)
theorem actual_determinant(L z r:ℝ)(p:V):
    (gram L z r p).det=(L^2/z^2)^3*radicand r p:=by
  rw [Matrix.det_fin_three]
  norm_num [gram,baseWeight,radicand]
  ring
def entropyDensity(L G z r:ℝ)(p:V):ℝ:=Real.sqrt (gram L z r p).det/(4*G)
theorem original_area {L z:ℝ}(hl:0<L)(hz:0<z)(G r:ℝ)(p:V):
    entropyDensity L G z r p=L^3/(4*G*z^3)*Real.sqrt (radicand r p):=by
  rw [entropyDensity,actual_determinant,show (L^2/z^2)^3=(L^3/z^3)^2 by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  ring
/-! Local variation about a spherical radial graph r=b. The
angular deformation value y, radial derivative x, and both
actual angular derivatives j,k are arbitrary real jets. -/
def variedGradient(d x j k t:ℝ):V:=![d+t*x,t*j,t*k]
def polynomial(b d y x j k t:ℝ):ℝ:=radicand (b+t*y) (variedGradient d x j k t)
def polyD(b d y x j k t:ℝ):ℝ:=
  4*(b+t*y)^3*y*(1+(d+t*x)^2)+2*(b+t*y)^4*(d+t*x)*x+
        2*(b+t*y)*y*t^2*(j^2+k^2)+2*(b+t*y)^2*t*(j^2+k^2)
def polyDD(b d y x j k t:ℝ):ℝ:=
  12*(b+t*y)^2*y^2*(1+(d+t*x)^2)+16*(b+t*y)^3*y*(d+t*x)*x+
  2*(b+t*y)^4*x^2+
  2*y^2*t^2*(j^2+k^2)+8*(b+t*y)*y*t*(j^2+k^2)+2*(b+t*y)^2*(j^2+k^2)
lemma polynomial_jet(b d y x j k t:ℝ):
    HasDerivAt (polynomial b d y x j k) (polyD b d y x j k t) t:=by
  let r:=fun t:ℝ=>b+t*y
  let q:=fun t:ℝ=>d+t*x
  have R:HasDerivAt r y t:=by
    simpa [r] using ((hasDerivAt_id t).mul_const y).const_add b
  have Q:HasDerivAt q x t:=by
    simpa [q] using ((hasDerivAt_id t).mul_const x).const_add d
  have P:=((R.pow 4).mul ((Q.pow 2).const_add 1)).add
    (((R.pow 2).mul ((hasDerivAt_id t).pow 2)).mul_const (j^2+k^2))
  have E:polynomial b d y x j k=fun t=>r t^4*(1+q t^2)+r t^2*t^2*(j^2+k^2):=by
    funext t;norm_num [polynomial,radicand,variedGradient,r,q];ring
  rw [E]
  apply P.congr_deriv
  simp [polyD,r,q];ring
lemma polynomial_second(b d y x j k t:ℝ):
    HasDerivAt (polyD b d y x j k) (polyDD b d y x j k t) t:=by
  let r:=fun t:ℝ=>b+t*y
  let q:=fun t:ℝ=>d+t*x
  have R:HasDerivAt r y t:=by
    simpa [r] using ((hasDerivAt_id t).mul_const y).const_add b
  have Q:HasDerivAt q x t:=by
    simpa [q] using ((hasDerivAt_id t).mul_const x).const_add d
  have T:=hasDerivAt_id t
  have A:=((((R.pow 3).const_mul 4).mul_const y).mul ((Q.pow 2).const_add 1))
  have B:=(((((R.pow 4).const_mul 2).mul Q).mul_const x))
  have C:=(((((R.const_mul 2).mul_const y).mul (T.pow 2)).mul_const (j^2+k^2)))
  have D:=((((R.pow 2).const_mul 2).mul T).mul_const (j^2+k^2))
  have P:=((A.add B).add C).add D
  apply P.congr_deriv
  simp [polyDD,r,q];ring

#print axioms original_pullback
#print axioms actual_determinant
#print axioms polynomial_second
end AdS5CFT4.Gauge.SphereShape
