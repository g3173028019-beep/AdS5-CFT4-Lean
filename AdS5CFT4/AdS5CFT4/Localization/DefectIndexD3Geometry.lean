import AdS5CFT4.Localization.DefectIndexD3BPS
/-! # The actual induced rotating D3 Gram and the restricted WZ pullback
Restrict the given equal-electric-charge unequal-spin CCLP metric
2306.05463 (2.3)-(2.9) to θ=π/2, fixed ψ, μ₁=1, μ₂=μ₃=0, and
(t,r,ϕ,ϕ₁) coordinates. The internal circle has the full gauge-fiber
connection dϕ₁+(2/3)A. Its determinant cancels the connection exactly.
The only C₄ component needed is the given gauge choice
P[C₄]=(1/3)dϕ₁∧dα₂, where α₂ is the actual two-form of (2.18).
We contract that actual induced Gram and take the genuine radial
derivative of its restricted α₂ coefficient. Background field
equations, kappa supersymmetry and the global RR gauge extension are
separate physical inputs; complex saddle dominance is not assumed.
-/
open Complex Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.DefectIndexD3Geometry
def Xi(a:ℂ):ℂ:=1-a^2
def rhoSq(b r:ℂ):ℂ:=r^2+b^2
def deltaR(a b r q m:ℂ):ℂ:=((r^2+a^2)*(r^2+b^2)*(1+r^2)+q^2+2*a*b*q)/r^2-2*m
def ft(a b r q m:ℂ):ℂ:=2*(m+a*b*q)*rhoSq b r-q^2
def aa(a r:ℂ):ℂ:=(1+r^2)/Xi a
def bb(a b r q:ℂ):ℂ:=q*b/(Xi a*rhoSq b r)
def cc(a r:ℂ):ℂ:=(r^2+a^2)/Xi a
def kk(a b r q m:ℂ):ℂ:=ft a b r q m/((rhoSq b r)^2*(Xi a)^2)
def gtt(a b r q m:ℂ):ℂ:= -aa a r+kk a b r q m
def gtp(a b r q m:ℂ):ℂ:= -bb a b r q-a*kk a b r q m
def gpp(a b r q m:ℂ):ℂ:=cc a r+2*a*bb a b r q+a^2*kk a b r q m
def grr(a b r q m:ℂ):ℂ:=rhoSq b r/deltaR a b r q m
def fiberT(a b r q α:ℂ):ℂ:=q/(Xi a*rhoSq b r)-2*α/3
def fiberP(a b r q:ℂ):ℂ:= -a*q/(Xi a*rhoSq b r)
def angular(x y z u v:ℂ):Matrix (Fin 3) (Fin 3) ℂ:=
  !![x+u^2,y+u*v,u;y+u*v,z+v^2,v;u,v,1]
theorem angular_det(x y z u v:ℂ):(angular x y z u v).det=x*z-y^2:=by
  rw [angular,Matrix.det_fin_three];simp [Matrix.cons_val];ring
def gram(a b r q m α:ℂ):Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ:=
  Matrix.fromBlocks !![grr a b r q m] 0 0
    (angular (gtt a b r q m) (gtp a b r q m) (gpp a b r q m) (fiberT a b r q α) (fiberP a b r q))
theorem base_det(a b r q m:ℂ)(X:Xi a≠0)(R:r≠0)(B:rhoSq b r≠0):
    gtt a b r q m*gpp a b r q m-(gtp a b r q m)^2=
      -(r^2)*deltaR a b r q m/(rhoSq b r*(Xi a)^2):=by
  unfold gtt gtp gpp aa bb cc kk
  have F:ft a b r q m=2*(m+a*b*q)*rhoSq b r-q^2:=rfl
  have D:deltaR a b r q m=((r^2+a^2)*rhoSq b r*(1+r^2)+q^2+2*a*b*q)/r^2-2*m:=rfl
  rw [F,D]
  field_simp [X,R,B]
  unfold Xi rhoSq
  ring
theorem actual_det(a b r q m α:ℂ)(X:Xi a≠0)(R:r≠0)(B:rhoSq b r≠0)(D:deltaR a b r q m≠0):
    (gram a b r q m α).det= -(r^2)/(Xi a)^2:=by
  rw [gram,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_one,angular_det,base_det a b r q m X R B]
  change grr a b r q m * (-(r^2)*deltaR a b r q m/(rhoSq b r*(Xi a)^2)) = _
  unfold grr
  field_simp [X,B,D] <;>ring
theorem dbi {a b r:ℝ}(A:a^2 < 1)(R:0 < r)(q m α:ℂ)
    (D:deltaR a b r q m≠0):
    Real.sqrt ((-(gram a b r q m α).det).re)=DefectIndexD3Radial.first a r:=by
  have X:Xi (a:ℂ)≠0:=by unfold Xi;exact_mod_cast (show (1-a^2:ℝ)≠0 by linarith)
  have R':(r:ℂ)≠0:=by exact_mod_cast R.ne'
  have B:rhoSq (b:ℂ) (r:ℂ)≠0:=by unfold rhoSq;exact_mod_cast (show (r^2+b^2:ℝ)≠0 by positivity)
  rw [actual_det a b r q m α X R' B D]
  unfold Xi DefectIndexD3Radial.first
  have E: -(-(r:ℂ)^2/(1-(a:ℂ)^2)^2)=((r^2/(1-a^2)^2:ℝ):ℂ):=by push_cast;ring
  rw [E,Complex.ofReal_re,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq R.le,Real.sqrt_sq (by linarith : 0 ≤ 1-a^2)]
def wedge2(u v:Fin 2→ℂ):ℂ:=u 0*v 1-u 1*v 0
def alphaCoeff(a b:ℝ)(q α:ℂ)(r:ℝ):ℂ:=
  3*q/(2*rhoSq b r)*wedge2 ![1/Xi (a:ℂ),-(a:ℂ)/Xi (a:ℂ)] ![2*α/3,b]+
  3*q*b/(4*Xi (a:ℂ)*Xi (b:ℂ))
theorem alpha_exact(a b:ℝ)(q α:ℂ)(r:ℝ):
    alphaCoeff a b q α r=q*(3*(b:ℂ)+2*(a:ℂ)*α)/(2*Xi (a:ℂ)*rhoSq b r)+3*q*b/(4*Xi (a:ℂ)*Xi (b:ℂ)):=by
  unfold alphaCoeff wedge2
  simp only [Matrix.cons_val,div_eq_mul_inv,_root_.mul_inv_rev]
  ring
theorem alpha_D(a b:ℝ)(q α:ℂ){r:ℝ}(R:0 < r):
    HasDerivAt (alphaCoeff a b q α) (-(q*(3*(b:ℂ)+2*(a:ℂ)*α)/Xi (a:ℂ))*(DefectIndexD3Radial.second b r:ℂ)) r:=by
  have P0: r^2+b^2≠0:=by positivity
  have D:HasDerivAt (fun t:ℝ ↦(t^2+b^2)⁻¹) (-(2*r)/(r^2+b^2)^2) r:=by
    convert (((hasDerivAt_id r).pow 2).add_const (b^2)).inv P0 using 1
    · funext t;simp [Pi.pow_apply,id_eq,add_comm]
    · simp [Pi.pow_apply,id_eq] <;>ring
  have E:=((D.ofReal_comp).const_mul (q*(3*(b:ℂ)+2*(a:ℂ)*α)/(2*Xi (a:ℂ)))).add_const
    (3*q*b/(4*Xi (a:ℂ)*Xi (b:ℂ)))
  convert E using 1
  · funext t;rw [alpha_exact];unfold rhoSq
    push_cast;simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring
  · unfold DefectIndexD3Radial.second
    push_cast;simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_neg];ring
/-- The coordinate order is (t,r,ϕ,ϕ₁), and the wedge row order
(dϕ₁,dr,dt,dϕ) has positive orientation. -/
def orientation:Matrix (Fin 4) (Fin 4) ℂ:=
  !![0,0,0,1;0,1,0,0;1,0,0,0;0,0,1,0]
theorem orientation_pos:orientation.det=1:=by
  rw [orientation,Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.cons_val,Matrix.submatrix,Fin.succAbove]
def pullbackWZ(a b:ℝ)(q α:ℂ)(r:ℝ):ℂ:=deriv (alphaCoeff a b q α) r*orientation.det/3
theorem actual_WZ(a b:ℝ)(q α:ℂ){r:ℝ}(R:0 < r):
    pullbackWZ a b q α r= -DefectIndexD3Radial.k a b q α*(DefectIndexD3Radial.second b r:ℂ):=by
  rw [pullbackWZ,(alpha_D a b q α R).deriv,orientation_pos]
  unfold DefectIndexD3Radial.k Xi
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring
theorem DBI_WZ {a b r:ℝ}(A:a^2 < 1)(R:0 < r)(q m α:ℂ)(D:deltaR a b r q m≠0):
    (Real.sqrt ((-(gram a b r q m α).det).re):ℂ)-pullbackWZ a b q α r=
      DefectIndexD3Radial.density a b q α r:=by
  rw [dbi A R q m α D,actual_WZ a b q α R]
  unfold DefectIndexD3Radial.density;ring
theorem horizon_poly(a b t:ℂ):
    ((-t^2+a^2)*(-t^2+b^2)*(1-t^2)+(DefectIndexD3BPS.charge a b t)^2+
      2*a*b*DefectIndexD3BPS.charge a b t)-2*(1+a+b)*DefectIndexD3BPS.charge a b t*(-t^2)=0:=by
  unfold DefectIndexD3BPS.charge DefectIndexD3BPS.AA DefectIndexD3BPS.BB
  ring
theorem actual_BPS_horizon(a b:ℂ){r:ℝ}(R:0 < r):
    let t:ℂ:=(r:ℂ)*Complex.I
    deltaR a b r (DefectIndexD3BPS.charge a b t)
      ((1+a+b)*DefectIndexD3BPS.charge a b t)=0:=by
  let t:ℂ:=(r:ℂ)*Complex.I
  have R':(r:ℂ)≠0:=by exact_mod_cast R.ne'
  have T:-(t^2)=(r:ℂ)^2:=DefectIndexD3BPS.square_t r
  dsimp only
  unfold deltaR
  field_simp [R']
  rw [←T]
  have E:=horizon_poly a b t
  linear_combination E
#print axioms actual_BPS_horizon
#print axioms actual_det
#print axioms dbi
#print axioms actual_WZ
#print axioms DBI_WZ
end AdS5CFT4.Localization.DefectIndexD3Geometry
