import AdS5CFT4.SUSY.CoulombSupervertexLittleGroup
/-! Scalar rational dressing has no dependence on the chosen
nonzero angle-minor chart (squared complementary sign drops).
The first prospective crossing-symmetric degree-one Mandelstam
dressing of this actual abelian four-point vertex vanishes by
momentum conservation: the local D²F⁴ four-leg ansatz has no
independent symmetric linear polynomial. Not a classification
of every higher-point or nonlinear action supervertex. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.Coulomb
open BigOperators

def pairDressing(u v:Spinors)(p:Fin 6):ℂ:=
 dualSquare v p ^ 2 / angle u p ^ 2
theorem actual_dressing_chart_independent(u v:Spinors)(h:∀α d,totalP u v α d=0)
 (ha:bracket u 0 1≠0)(p:Fin 6)(hp:angle u p≠0):
 pairDressing u v p=F4Dressing u v:=by
 have H:=actual_complementary_minor u v h ha p
 unfold pairDressing F4Dressing
 have Z:dualSquare v p=bracket v 2 3*angle u p/bracket u 0 1:=by
  apply (eq_div_iff ha).2;rw [mul_comm,H]
 rw [Z]
 field_simp
def mandel(u v:Spinors)(a b:Fin 4):ℂ:=bracket u a b*bracket v a b
theorem actual_STU(u v:Spinors)(h:∀α d,totalP u v α d=0):
 mandel u v 0 1+mandel u v 0 2+mandel u v 0 3=0:=by
 have A:=h 0 0
 have B:=h 0 1
 have C:=h 1 0
 have D:=h 1 1
 simp only [totalP,momentum,Fin.sum_univ_four] at A B C D
 unfold mandel bracket
 linear_combination u 0 0*v 0 0*D-u 0 0*v 0 1*C-
  u 0 1*v 0 0*B+u 0 1*v 0 1*A
def linearDressing(a b c:ℂ)(u v:Spinors):ℂ:=
 a*mandel u v 0 1+b*mandel u v 0 2+c*mandel u v 0 3
theorem symmetric_linear_vanish(u v:Spinors)(h:∀α d,totalP u v α d=0)(c:ℂ):
 linearDressing c c c u v=0:=by
 unfold linearDressing
 rw [←mul_add,←mul_add,actual_STU u v h,mul_zero]
theorem abelian_D2F4_zero(u v:Spinors)(h:∀α d,totalP u v α d=0)(c:ℂ):
 linearDressing c c c u v • F4Supervertex u v=0:=by
 rw [symmetric_linear_vanish u v h,zero_smul]
#print axioms actual_dressing_chart_independent
#print axioms actual_STU
#print axioms abelian_D2F4_zero
end AdS5CFT4.SUSY.Ward.Coulomb
