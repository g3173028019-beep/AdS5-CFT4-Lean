import AdS5CFT4.Perturbative.SL2MeasuredEigenPrimary
/-! Actual auxiliary 2×2 noncompact collinear Lax operators,
spin j=1/2 on each physical scalar site. Explicitly compute
the (1,2) product entry on all lowest-weight primaries;
it changes the total-spin channel and determines the braided
R eigenvalue recurrence. The chosen real spectral parameter
is oriented so the Hamiltonian derivative is +2H_s. Source
hep-th/0307042 §3 uses a universal R-matrix and scalar/spectral
normalization freedom. We do not assert the full RLL/YBE
from its selected primary entry. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Real

abbrev Shape2:=ℝ→ℝ→ℝ

def dLeft(f:Shape2)(x y:ℝ):ℝ:=deriv (fun a=>f a y) x
def dRight(f:Shape2)(x y:ℝ):ℝ:=deriv (f x) y

def zLeft(f:Shape2)(x y:ℝ):ℝ:=x*dLeft f x y+f x y/2
def zRight(f:Shape2)(x y:ℝ):ℝ:=y*dRight f x y+f x y/2

def minusLeft(f:Shape2)(x y:ℝ):ℝ:= -dLeft f x y
def minusRight(f:Shape2)(x y:ℝ):ℝ:= -dRight f x y

def plusLeft(f:Shape2)(x y:ℝ):ℝ:=x^2*dLeft f x y+x*f x y
def plusRight(f:Shape2)(x y:ℝ):ℝ:=y^2*dRight f x y+y*f x y

def laxLeft(u:ℝ)(i j:Fin 2)(f:Shape2):Shape2:=
  if i=0 then if j=0 then fun x y=>u*f x y+zLeft f x y else minusLeft f
  else if j=0 then plusLeft f else fun x y=>u*f x y-zLeft f x y

def laxRight(v:ℝ)(i j:Fin 2)(f:Shape2):Shape2:=
  if i=0 then if j=0 then fun x y=>v*f x y+zRight f x y else minusRight f
  else if j=0 then plusRight f else fun x y=>v*f x y-zRight f x y

def laxProduct(u v:ℝ)(i j:Fin 2)(f:Shape2)(x y:ℝ):ℝ:=
  ∑ a:Fin 2,laxLeft u i a (laxRight v a j f) x y

theorem primary_dx(s:ℕ)(x y:ℝ):
    HasDerivAt (fun a=>primary s a y) ((s:ℝ)*primary (s-1) x y) x:=by
  have H:=((hasDerivAt_id' x).sub_const y).pow s
  convert H using 1 <;> first | rfl | simp [primary]

theorem primary_dy(s:ℕ)(x y:ℝ):
    HasDerivAt (primary s x) (-(s:ℝ)*primary (s-1) x y) y:=by
  have H:=((hasDerivAt_id' y).const_sub x).pow s
  convert H using 1 <;> first | rfl | (unfold primary;ring)

theorem primary_minusr(s:ℕ):minusRight (primary s)=fun x y=>(s:ℝ)*primary (s-1) x y:=by
  funext x y
  unfold minusRight dRight
  rw [(primary_dy s x y).deriv]
  ring

theorem primary_zr(s:ℕ):zRight (primary s)=fun x y=>-y*s*primary (s-1) x y+primary s x y/2:=by
  funext x y
  unfold zRight dRight
  rw [(primary_dy s x y).deriv]
  ring

theorem primary_lower_lax(u v:ℝ)(s:ℕ)(x y:ℝ):
    laxProduct u v 0 1 (primary s) x y=
      (s:ℝ)*((s:ℝ)+u-v)*primary (s-1) x y:=by
  unfold laxProduct
  simp only [Fin.sum_univ_two,laxLeft,laxRight,show (1:Fin 2)≠0 by decide,if_true,if_false]
  rw [primary_minusr,primary_zr]
  unfold zLeft minusLeft dLeft
  have D1:= (primary_dx (s-1) x y).const_mul (s:ℝ)
  have D2:= ((primary_dx s x y).const_mul v).sub
    (((primary_dx (s-1) x y).const_mul (-y*s)).add ((primary_dx s x y).div_const 2))
  have D2':=D2.deriv
  change deriv (fun a=>v*primary s a y-(-y*s*primary (s-1) a y+primary s a y/2)) x = _ at D2'
  rw [D1.deriv,D2']
  cases s with
  | zero=>simp [primary]
  | succ s=>
    cases s with
    | zero=>norm_num [primary];ring
    | succ s=>
      simp only [Nat.add_sub_cancel,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.cast_succ,primary]
      rw [pow_succ (x-y) s]
      ring

#print axioms primary_lower_lax
end AdS5CFT4.Perturbative.SL2
