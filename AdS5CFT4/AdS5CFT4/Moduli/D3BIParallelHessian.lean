import AdS5CFT4.Moduli.D3BornInfeldLegendre
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Original local Abelian D3 Born–Infeld Lagrangian in constant
parallel electric and magnetic fields, with genuine E/B background
variation in every direction. Compute the actual directional second
derivative of the positive determinant branch, not a guessed optical
quadratic form. Overall D3 tension can be restored by multiplication. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld.Optics
open Real Filter Set
open scoped Topology

def A(e:ℝ):ℝ:=1-e^2
def B(b:ℝ):ℝ:=1+b^2
def axial(a:ℝ):Vec:=![0,0,a]
def perpSq(v:Vec):ℝ:=(v 0)^2+(v 1)^2
def firstRad(e b:ℝ)(p q:Vec):ℝ:=2*b*A e*q 2-2*e*B b*p 2
def secondRad(e b:ℝ)(p q:Vec):ℝ:=sq q-sq p-(e*q 2+b*p 2)^2-2*e*b*dot p q
def thirdRad(e b:ℝ)(p q:Vec):ℝ:= -2*(e*q 2+b*p 2)*dot p q
def fourthRad(p q:Vec):ℝ:= -(dot p q)^2
def polynomial(a b c d f s:ℝ):ℝ:=a+b*s+c*s^2+d*s^3+f*s^4
def polynomialSlope(b c d f s:ℝ):ℝ:=b+2*c*s+3*d*s^2+4*f*s^3
def polyLag(a b c d f s:ℝ):ℝ:=1-Real.sqrt (polynomial a b c d f s)

theorem actual_parallel_radical(e b:ℝ)(p q:Vec)(s:ℝ):
    radicand (path (axial e) p s) (path (axial b) q s)=
      polynomial (A e*B b) (firstRad e b p q) (secondRad e b p q) (thirdRad e b p q) (fourthRad p q) s:=by
  simp [radicand,D,sq,dot,path,axial,polynomial,firstRad,secondRad,thirdRad,fourthRad,A,B]
  ring

theorem polynomial_jet(a b c d f s:ℝ):
    HasDerivAt (polynomial a b c d f) (polynomialSlope b c d f s) s:=by
  have X:=((hasDerivAt_id s).const_mul b).const_add a
  have Y:=(hasDerivAt_pow 2 s).const_mul c
  have Z:=(hasDerivAt_pow 3 s).const_mul d
  have W:=(hasDerivAt_pow 4 s).const_mul f
  convert ((X.fun_add Y).fun_add Z).fun_add W using 1
  · funext x;simp [polynomial,id_eq] <;>ring
  · unfold polynomialSlope
    norm_num [id_eq]
    ring

theorem polynomialSlope_jet_zero(b c d f:ℝ):
    HasDerivAt (polynomialSlope b c d f) (2*c) 0:=by
  have X:=((hasDerivAt_id (0:ℝ)).const_mul (2*c)).const_add b
  have Y:=(hasDerivAt_pow 2 (0:ℝ)).const_mul (3*d)
  have Z:=(hasDerivAt_pow 3 (0:ℝ)).const_mul (4*f)
  convert (X.fun_add Y).fun_add Z using 1
  · funext x;simp [polynomialSlope,id_eq] <;>ring
  · norm_num [id_eq]

theorem polyLag_jet {a b c d f s:ℝ}(hp:0<polynomial a b c d f s):
    HasDerivAt (polyLag a b c d f) (-(polynomialSlope b c d f s)/(2*Real.sqrt (polynomial a b c d f s))) s:=by
  have H:=(Real.hasDerivAt_sqrt hp.ne').comp s (polynomial_jet a b c d f s)
  apply (H.const_sub 1).congr_deriv
  ring

private theorem polynomial_positive_near {a:ℝ}(ap:0<a)(b c d f:ℝ):
    ∀ᶠs in 𝓝 (0:ℝ),0<polynomial a b c d f s:=by
  have C:ContinuousAt (polynomial a b c d f) 0:=by unfold polynomial;fun_prop
  have h:0<polynomial a b c d f 0:=by simpa [polynomial] using ap
  exact C (Ioi_mem_nhds h)

/-- Actual second derivative, via derivative identity throughout the
positive-branch neighborhood. This proves the Hessian, not merely
an asymptotic of a finite difference. -/
theorem polyLag_hessian {a:ℝ}(ap:0<a)(b c d f:ℝ):
    HasDerivAt (deriv (polyLag a b c d f))
      ((b^2/(4*a)-c)/Real.sqrt a) 0:=by
  have S:HasDerivAt (fun s=>Real.sqrt (polynomial a b c d f s)) (b/(2*Real.sqrt a)) 0:=by
    have Hp:polynomial a b c d f 0=a:=by simp [polynomial]
    have Q:polynomial a b c d f 0≠0:=by rw [Hp];exact ap.ne'
    have H:=(Real.hasDerivAt_sqrt Q).comp 0 (polynomial_jet a b c d f 0)
    apply H.congr_deriv
    simp [Hp,polynomialSlope]
    ring
  have hn:2*Real.sqrt (polynomial a b c d f 0)≠0:=by
    simp [polynomial]
    exact (Real.sqrt_pos.2 ap).ne'
  have N:=((polynomialSlope_jet_zero b c d f).neg).div (S.const_mul 2) hn
  have N':HasDerivAt (fun s=>-(polynomialSlope b c d f s)/(2*Real.sqrt (polynomial a b c d f s)))
      ((b^2/(4*a)-c)/Real.sqrt a) 0:=by
    apply N.congr_deriv
    simp [polynomial,polynomialSlope,Pi.neg_apply]
    have hp:Real.sqrt a≠0:=(Real.sqrt_pos.2 ap).ne'
    have E:=Real.sq_sqrt ap.le
    field_simp [hp,ap.ne']
    generalize hr:Real.sqrt a=r at E ⊢
    rw [←E]
    ring
  apply N'.congr_of_eventuallyEq
  filter_upwards [polynomial_positive_near ap b c d f] with s sp
  exact (polyLag_jet sp).deriv

def quadraticForm(e b:ℝ)(p q:Vec):ℝ:=
    perpSq p-perpSq q+B b/A e*(p 2)^2-A e/B b*(q 2)^2+2*e*b*dot p q

theorem quadratic_identity {e b:ℝ}(hp:0<A e)(p q:Vec):
    (firstRad e b p q)^2/(4*(A e*B b))-secondRad e b p q=quadraticForm e b p q:=by
  have bp:0<B b:=by unfold B;positivity
  unfold firstRad secondRad quadraticForm perpSq sq dot
  field_simp [hp.ne',bp.ne']
  unfold A B
  ring

theorem actual_parallel_hessian {e b:ℝ}(hp:0<A e)(p q:Vec):
    HasDerivAt (deriv (fun s:ℝ=>lagrangian (path (axial e) p s) (path (axial b) q s)))
      (quadraticForm e b p q/Real.sqrt (A e*B b)) 0:=by
  have bp:0<B b:=by unfold B;positivity
  have E:(fun s:ℝ=>lagrangian (path (axial e) p s) (path (axial b) q s))=
      polyLag (A e*B b) (firstRad e b p q) (secondRad e b p q) (thirdRad e b p q) (fourthRad p q):=by
    funext s;rw [lagrangian,actual_parallel_radical];rfl
  rw [E,←quadratic_identity hp p q]
  exact polyLag_hessian (mul_pos hp bp) _ _ _ _

#print axioms actual_parallel_radical
#print axioms polyLag_hessian
#print axioms actual_parallel_hessian
end AdS5CFT4.Moduli.D3BornInfeld.Optics
