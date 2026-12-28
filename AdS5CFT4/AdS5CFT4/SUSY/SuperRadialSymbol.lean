import AdS5CFT4.SUSY.ReducedSuperCasimir

/-! The full four-variable lowest-component quadratic
Casimir of Bissi–Lukowski 1508.02391 (42),(44),(46),
specialised to equal weights within each pair. Their internal
coordinates a,b use inverse physical polarizations.
The fermionic descendant Ward reduction (46) is input.
We verify the nontrivial four-root conjugation, not its
derivation from the full superspace odd operators. -/
noncomputable section
namespace AdS5CFT4.SUSY.SuperRadial
open Blocks

def wardP(x y a b:ℂ):ℂ:=(x-a)*(x-b)*(y-a)*(y-b)
def lp(x a b:ℂ):ℂ:=1/(x-a)+1/(x-b)
def qp(x a b:ℂ):ℂ:=2/((x-a)*(x-b))
def fer(x a b:ℂ):ℂ:=4*x*(x-1)*(x*(a+b)-2*a*b)/((x-a)*(x-b))
def ordinary(x y f fx fy fxx fyy:ℂ):ℂ:=
 2*(col 0 0 x f fx fxx+col 0 0 y f fy fyy+
 2*x*y/(x-y)*((1-x)*fx-(1-y)*fy))
def reduced(x y f fx fy fxx fyy:ℂ):ℂ:=
 ordinary x y f fx fy fxx fyy+
 8*(x*(1-x)*fx+y*(1-y)*fy-(x+y)*f)
def pair(x y a b f fx fy fxx fyy:ℂ):ℂ:=
 ordinary x y f fx fy fxx fyy+fer x a b*fx+fer y a b*fy
def scalarShift(x y a b:ℂ):ℂ:=
 pair x y a b 1 (lp x a b) (lp y a b) (qp x a b) (qp y a b)+8*(x+y)

lemma fermionic_log(x a b:ℂ)(ha:x≠a)(hb:x≠b):
 fer x a b= -4*x^2*(1-x)*lp x a b+8*x*(1-x):=by
 unfold fer lp
 field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr hb]
 ring

lemma normalized_pair(x y a b f fx fy fxx fyy:ℂ)
 (xa:x≠a)(xb:x≠b)(ya:y≠a)(yb:y≠b):
 pair x y a b f (fx+lp x a b*f) (fy+lp y a b*f)
 (fxx+2*lp x a b*fx+qp x a b*f) (fyy+2*lp y a b*fy+qp y a b*f)=
 reduced x y f fx fy fxx fyy+scalarShift x y a b*f:=by
 simp only [pair,reduced,scalarShift,ordinary,col]
 rw [fermionic_log x a b xa xb,fermionic_log y a b ya yb]
 ring

/-- Avoid a large four-variable denominator expansion. First
decompose the scalar conjugation correction into pair and
locally symmetric triple contributions. -/
def edge(t r:ℂ):ℂ:= -4*t^2*(1-t)/(t-r)^2+(8*t-10*t^2)/(t-r)+4*t
lemma local_exp(t a b:ℂ)(ta:t≠a)(tb:t≠b):
 2*col 0 0 t 1 (lp t a b) (qp t a b)+fer t a b*lp t a b+8*t=
 edge t a+edge t b-4*t^2*(1-t)/((t-a)*(t-b)):=by
 rw [fermionic_log t a b ta tb]
 unfold col lp qp edge
 field_simp [sub_ne_zero.mpr ta,sub_ne_zero.mpr tb];ring
lemma cross_component(x y a:ℂ)(xy:x≠y)(xa:x≠a)(ya:y≠a):
 ((1-x)/(x-a)-(1-y)/(y-a))/(x-y)= -(1-a)/((x-a)*(y-a)):=by
 field_simp [sub_ne_zero.mpr xy,sub_ne_zero.mpr xa,sub_ne_zero.mpr ya]
 ring
lemma cross_exp(x y a b:ℂ)(xy:x≠y)(xa:x≠a)(xb:x≠b)(ya:y≠a)(yb:y≠b):
 2*(2*x*y/(x-y)*((1-x)*lp x a b-(1-y)*lp y a b))=
 -4*x*y*(1-a)/((x-a)*(y-a))-4*x*y*(1-b)/((x-b)*(y-b)):=by
 unfold lp
 have A:=cross_component x y a xy xa ya
 have B:=cross_component x y b xy xb yb
 linear_combination (4*x*y)*A+(4*x*y)*B
lemma scalar_expanded(x y a b:ℂ)(xy:x≠y)(xa:x≠a)(xb:x≠b)(ya:y≠a)(yb:y≠b):
 scalarShift x y a b=edge x a+edge x b+edge y a+edge y b
 -4*x^2*(1-x)/((x-a)*(x-b))-4*y^2*(1-y)/((y-a)*(y-b))
 -4*x*y*(1-a)/((x-a)*(y-a))-4*x*y*(1-b)/((x-b)*(y-b)):=by
 unfold scalarShift pair ordinary
 linear_combination local_exp x a b xa xb+local_exp y a b ya yb+cross_exp x y a b xy xa xb ya yb
def edgeAdjusted(t r:ℂ):ℂ:=edge t r-4*(1-t)*r/(t-r)
def triple(x y a b:ℂ):ℂ:=
 -4*a*b*(1-x)/((x-a)*(x-b))-4*a*b*(1-y)/((y-a)*(y-b))-
 4*x*y*(1-a)/((x-a)*(y-a))-4*x*y*(1-b)/((x-b)*(y-b))
lemma triple_sym(x y a b:ℂ):
 triple x y a b=triple a b x y:=by
 unfold triple
 rw [show (a-x)*(a-y)=(x-a)*(y-a) by ring,show (b-x)*(b-y)=(x-b)*(y-b) by ring,
  show (a-x)*(b-x)=(x-a)*(x-b) by ring,show (a-y)*(b-y)=(y-a)*(y-b) by ring]
 ring

lemma combine(t a b:ℂ)(ta:t≠a)(tb:t≠b):
 -4*t^2*(1-t)/((t-a)*(t-b)) =
 -4*a*b*(1-t)/((t-a)*(t-b))-4*(1-t)-4*(1-t)*a/(t-a)-4*(1-t)*b/(t-b):=by
 field_simp [sub_ne_zero.mpr ta,sub_ne_zero.mpr tb]
 ring
lemma scalar_split(x y a b:ℂ)(xy:x≠y)(xa:x≠a)(xb:x≠b)(ya:y≠a)(yb:y≠b):
 scalarShift x y a b=edgeAdjusted x a+edgeAdjusted x b+edgeAdjusted y a+edgeAdjusted y b
 +triple x y a b-4*(2-x-y):=by
 rw [scalar_expanded x y a b xy xa xb ya yb]
 unfold edgeAdjusted triple
 linear_combination combine x a b xa xb+combine y a b ya yb
lemma edge_antisymmetric(t r:ℂ)(tr:t≠r):edgeAdjusted t r-edgeAdjusted r t= -2*(t-r):=by
 unfold edgeAdjusted edge
 field_simp [sub_ne_zero.mpr tr,sub_ne_zero.mpr tr.symm]
 ring

theorem shift_symmetric(x y a b:ℂ)(xy:x≠y)(ab:a≠b)
 (xa:x≠a)(xb:x≠b)(ya:y≠a)(yb:y≠b):
 scalarShift x y a b=scalarShift a b x y:=by
 rw [scalar_split x y a b xy xa xb ya yb,scalar_split a b x y ab xa.symm ya.symm xb.symm yb.symm,
  triple_sym a b x y]
 linear_combination edge_antisymmetric x a xa+edge_antisymmetric x b xb+
  edge_antisymmetric y a ya+edge_antisymmetric y b yb
#print axioms normalized_pair
#print axioms shift_symmetric
end AdS5CFT4.SUSY.SuperRadial
