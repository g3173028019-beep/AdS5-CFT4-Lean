import AdS5CFT4.Protected.PenroseAngularNorm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! The actual one-plane rotation acts on the selected highest
dilaton harmonic (Z₀)^k. The original mixed metric dy+B dx
horizontal derivative is ∂x−B∂y, hence the true angular kinetic
contraction yields charge k after canonical scalar scaling. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.TauCurrent
open RoundFive PenroseSphere Complex MeasureTheory
open scoped ComplexConjugate

def rotate(t:ℝ)(X:T):T:=WithLp.toLp 2 (fun j=>if j=0 then cexp (I*(t:ℂ))*X j else X j)

theorem actual_rotation(k:ℕ)(X:T)(t:ℝ):
 wave k 0 0 (rotate t X)=cexp (I*(t:ℂ))^k*wave k 0 0 X:=by
 simp [rotate,wave,mul_pow]

theorem actual_generator(k:ℕ)(X:T):
 deriv (fun t:ℝ=>wave k 0 0 (rotate t X)) 0=I*(k:ℂ)*wave k 0 0 X:=by
 have D:HasDerivAt (fun t:ℝ=>cexp (I*(t:ℂ))) I 0:=by
   have h:=((Complex.hasDerivAt_exp (I*(0:ℂ))).comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).const_mul I)).comp_ofReal
   simpa using h
 have F:HasDerivAt (fun t:ℝ=>cexp (I*(t:ℂ))^k*wave k 0 0 X)
   (I*(k:ℂ)*wave k 0 0 X) 0:=by
   convert (D.fun_pow k).mul_const (wave k 0 0 X) using 1 <;>simp <;>ring <;>simp
 simp_rw [actual_rotation]
 exact F.deriv

def horizontal(k:ℕ)(X:T)(B:ℝ)(f d:ℂ):ℂ:=
 d*wave k 0 0 X-(B:ℂ)*f*deriv (fun t:ℝ=>wave k 0 0 (rotate t X)) 0
theorem horizontal_read(k:ℕ)(X:T)(B:ℝ)(f d:ℂ):
 horizontal k X B f d=(d-(B:ℂ)*I*(k:ℂ)*f)*wave k 0 0 X:=by
 rw [horizontal,actual_generator];ring

theorem true_measured_charge(k:ℕ)(B:ℝ)(f d g e:ℂ):
 (∫ s:S,conj (horizontal k s.val B f d)*horizontal k s.val B g e ∂angular)=
  (2*(Real.pi:ℂ)^3/((k+1:ℕ)*(k+2:ℕ)))*
  conj (d-(B:ℂ)*I*(k:ℂ)*f)*(e-(B:ℂ)*I*(k:ℂ)*g):=by
 simp_rw [horizontal_read,map_mul]
 have h (s:S):conj (d-(B:ℂ)*I*(k:ℂ)*f)*conj (wave k 0 0 s.val)*
  ((e-(B:ℂ)*I*(k:ℂ)*g)*wave k 0 0 s.val)=
  (conj (wave k 0 0 s.val)*wave k 0 0 s.val)*
   (conj (d-(B:ℂ)*I*(k:ℂ)*f)*(e-(B:ℂ)*I*(k:ℂ)*g)):=by ring
 simp_rw [h,integral_mul_const,actual_ground_norm]
 ring

/-- Actual coefficient linear in the geometric source B, before
canonical vector normalization. At the level of scalar angular-
integrated canonical kinetic density the norm factor cancels. -/
theorem actual_cubic(k:ℕ)(f d g e:ℂ):
 deriv (fun B:ℝ=>conj (d-(B:ℂ)*I*(k:ℂ)*f)*(e-(B:ℂ)*I*(k:ℂ)*g)) 0=
 I*(k:ℂ)*(conj f*e-conj d*g):=by
 have D:HasDerivAt (fun B:ℝ=>((B:ℝ):ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt
 have H:=((D.mul_const (I*(k:ℂ)*conj f)).const_add (conj d)).mul
   ((D.mul_const (-(I*(k:ℂ)*g))).const_add e)
 have F:HasDerivAt (fun B:ℝ=>conj (d-(B:ℂ)*I*(k:ℂ)*f)*(e-(B:ℂ)*I*(k:ℂ)*g))
   (I*(k:ℂ)*(conj f*e-conj d*g)) 0:=by
   convert H using 1
   · funext B;simp [map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I];ring
   · simp;ring
 exact F.deriv

#print axioms actual_generator
#print axioms true_measured_charge
#print axioms actual_cubic
end AdS5CFT4.Protected.KK.TauCurrent
