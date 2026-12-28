import AdS5CFT4.Moduli.CoulombWZAngularCutoff
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-! Selected local eleven-coordinate test chart for the six-form
Cartan Euler polynomial (five internal angular coordinates and a
six-dimensional extension of the four-dimensional R sources).
The three actual Abelian connection one-forms are dφ_i + amp_i s_i dt_i,
so the primitive cutoff forms and their exterior derivatives have
true coordinate jets, not independently stipulated coefficients. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWZ.Angular
open Matrix Real
open scoped BigOperators
abbrev Ix:=Fin 11
abbrev Chart:=Ix→ℝ

def angle(i:Fin 3):Ix:=⟨2+i.val,by omega⟩
def sx(i:Fin 3):Ix:=⟨5+2*i.val,by omega⟩
def tx(i:Fin 3):Ix:=⟨6+2*i.val,by omega⟩

def covector (i:Ix):Chart:=fun j=>if j=i then 1 else 0
def rho (i:Fin 3)(z:Chart):ℝ:=
  if i=0 then z 0 else if i=1 then z 1 else 1-z 0-z 1
def rhoGrad (i:Fin 3):Chart:=
  if i=0 then covector 0 else if i=1 then covector 1 else fun j=> -covector 0 j-covector 1 j

def cov (amp:Fin 3→ℝ)(i:Fin 3)(z:Chart):Chart:=
  fun j=>covector (angle i) j+amp i*z (sx i)*covector (tx i) j

def alphaCoeff (amp:Fin 3→ℝ)(i:Fin 3)(z:Chart):Chart:=
  fun j=>cut (rho i z)*cov amp i z j

def wedgePair (u v:Chart)(j k:Ix):ℝ:=u j*v k-u k*v j
def Fij (amp:Fin 3→ℝ)(i:Fin 3)(j k:Ix):ℝ:=
  amp i*wedgePair (covector (sx i)) (covector (tx i)) j k

theorem coordinate_jet (z:Chart)(j k:Ix):
    HasDerivAt (fun t=>Function.update z j t k) (covector k j) (z j):=by
  by_cases h:k=j
  · subst k
    rw [show (fun t:ℝ=>Function.update z j t j)=id by funext t;simp,
      show covector j j=1 by simp [covector]]
    exact hasDerivAt_id (z j)
  · simpa [Function.update_apply,covector,h,Ne.symm h] using
      hasDerivAt_const (z j) (z k)

theorem actual_rho_jet (i:Fin 3)(z:Chart)(j:Ix):
    HasDerivAt (fun t=>rho i (Function.update z j t)) (rhoGrad i j) (z j):=by
  fin_cases i
  · simpa [rho,rhoGrad] using coordinate_jet z j 0
  · simpa [rho,rhoGrad] using coordinate_jet z j 1
  · simpa [rho,rhoGrad] using
      (((hasDerivAt_const (z j) (1:ℝ)).fun_sub (coordinate_jet z j 0)).fun_sub (coordinate_jet z j 1))

theorem actual_cov_jet (amp:Fin 3→ℝ)(i:Fin 3)(z:Chart)(j k:Ix):
    HasDerivAt (fun t=>cov amp i (Function.update z j t) k)
      (amp i*covector (sx i) j*covector (tx i) k) (z j):=by
  exact ((((coordinate_jet z j (sx i)).const_mul (amp i)).mul_const
    (covector (tx i) k)).const_add (covector (angle i) k))

def alphaPartial (amp:Fin 3→ℝ)(i:Fin 3)(z:Chart)(j k:Ix):ℝ:=
  deriv cut (rho i z)*rhoGrad i j*cov amp i z k+
    cut (rho i z)*amp i*covector (sx i) j*covector (tx i) k

theorem actual_alpha_jet (amp:Fin 3→ℝ)(i:Fin 3)(z:Chart)(j k:Ix):
    HasDerivAt (fun t=>alphaCoeff amp i (Function.update z j t) k)
       (alphaPartial amp i z j k) (z j):=by
  have h:HasDerivAt cut (deriv cut (rho i z)) (rho i z):=
    (cut_smooth (n:=1)).differentiable (by norm_num) _ |>.hasDerivAt
  have J:HasDerivAt (fun t=>cut (rho i (Function.update z j t)))
      (deriv cut (rho i z)*rhoGrad i j) (z j):=by
    have E:=actual_rho_jet i z j
    have X:rho i (Function.update z j (z j))=rho i z:=by rw [Function.update_eq_self]
    rw [←X] at h
    simpa [Function.comp_def,X,mul_comm] using h.scomp (z j) E
  apply (J.fun_mul (actual_cov_jet amp i z j k)).congr_deriv
  unfold alphaPartial
  rw [Function.update_eq_self]
  ring

theorem actual_exterior_alpha (amp:Fin 3→ℝ)(i:Fin 3)(z:Chart)(j k:Ix):
    deriv (fun t=>alphaCoeff amp i (Function.update z j t) k) (z j)-
    deriv (fun t=>alphaCoeff amp i (Function.update z k t) j) (z k)=
      deriv cut (rho i z)*wedgePair (rhoGrad i) (cov amp i z) j k+
      cut (rho i z)*Fij amp i j k:=by
  rw [(actual_alpha_jet amp i z j k).deriv,(actual_alpha_jet amp i z k j).deriv]
  unfold alphaPartial Fij wedgePair
  ring

theorem actual_exterior_cov (amp:Fin 3→ℝ)(i:Fin 3)(z:Chart)(j k:Ix):
    deriv (fun t=>cov amp i (Function.update z j t) k) (z j)-
    deriv (fun t=>cov amp i (Function.update z k t) j) (z k)=Fij amp i j k:=by
  rw [(actual_cov_jet amp i z j k).deriv,(actual_cov_jet amp i z k j).deriv]
  unfold Fij wedgePair
  ring

#print axioms actual_rho_jet
#print axioms actual_alpha_jet
#print axioms actual_exterior_alpha
#print axioms actual_exterior_cov
end AdS5CFT4.Moduli.CoulombWZ.Angular
