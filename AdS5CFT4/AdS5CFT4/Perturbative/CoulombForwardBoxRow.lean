import Mathlib

/-! Selected physical forward Coulomb W scalar box: source 1508.00554
Eq.(5.1)–(5.9), setting t=0 and using physical s>0, squared mass M>0.
The original positive simplex coordinates x,y,z with x+y+z≤1 have
denominator M−sxy−iε independent of z; integrating z gives the actual
length 1−x−y. Use the physical lower-half-plane branch throughout.
This scalar box is a constituent of the physical amplitude, not the
full massive W multiplet scattering amplitude. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombForward
open Complex Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def massA(M e:ℝ):ℂ:=(M:ℂ)-(e:ℂ)*I
def D(M e B y:ℝ):ℂ:=massA M e-(B*y:ℝ)
def integrand(M e B L y:ℝ):ℂ:=((L-y:ℝ):ℂ)/(D M e B y)^2
def primitive(M e B L y:ℝ):ℂ:=
  ((L-y:ℝ):ℂ)/((B:ℂ)*D M e B y)-Complex.log (D M e B y)/(B:ℂ)^2
def row(M s e x:ℝ):ℂ:=∫y in (0:ℝ)..(1-x),integrand M e (s*x) (1-x) y

theorem D_im(M e B y:ℝ):(D M e B y).im= -e:=by simp [D,massA]
theorem D_nonzero(M B y:ℝ){e:ℝ}(E:0<e):D M e B y≠0:=by
  intro H
  have T:=congrArg Complex.im H
  rw [D_im] at T
  simp at T
  linarith
theorem D_slit(M B y:ℝ){e:ℝ}(E:0<e):D M e B y∈slitPlane:=by
  rw [mem_slitPlane_iff,D_im]
  exact Or.inr (neg_ne_zero.mpr E.ne')

theorem primitive_jet(M L y:ℝ){e B:ℝ}(E:0<e)(B0:B≠0):
    HasDerivAt (primitive M e B L) (integrand M e B L y) y:=by
  have T:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 y:=by simpa using (hasDerivAt_id y).ofReal_comp
  have U:HasDerivAt (fun u:ℝ=>((L-u:ℝ):ℂ)) (-1) y:=by
    simpa only [Complex.ofReal_sub] using T.const_sub (L:ℂ)
  have A:HasDerivAt (D M e B) (-(B:ℂ)) y:=by
    unfold D
    convert (T.const_mul (B:ℂ)).const_sub (massA M e) using 1
    · funext u;push_cast;rfl
    · ring
  have N:=D_nonzero M B y E
  have J:=A.clog_real (D_slit M B y E)
  have Bc:(B:ℂ)≠0:=by exact_mod_cast B0
  have R:=((U.div A N).div_const (B:ℂ)).sub (J.div_const ((B:ℂ)^2))
  convert R using 1
  · funext t
    unfold primitive
    change ((L-t:ℝ):ℂ)/((B:ℂ)*D M e B t)-Complex.log (D M e B t)/(B:ℂ)^2=
      ((L-t:ℝ):ℂ)/D M e B t/(B:ℂ)-Complex.log (D M e B t)/(B:ℂ)^2
    rw [div_div,mul_comm (B:ℂ)]
  · unfold integrand
    field_simp [N,Bc] <;>ring

theorem primitive_readout(M L:ℝ){e B:ℝ}(E:0<e)(B0:B≠0):
    (∫y in (0:ℝ)..L,integrand M e B L y)=
      -(L:ℂ)/((B:ℂ)*massA M e)-
        (Complex.log (D M e B L)-Complex.log (massA M e))/(B:ℂ)^2:=by
  have C:Continuous (D M e B):=by unfold D;fun_prop
  have I:Continuous (integrand M e B L):=by
    unfold integrand
    exact (by fun_prop:Continuous (fun y:ℝ=>((L-y:ℝ):ℂ))).div (C.pow 2)
      (fun y=>pow_ne_zero _ (D_nonzero M B y E))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>primitive_jet M L y E B0)
    (I.intervalIntegrable _ _)]
  unfold primitive D
  norm_num <;>ring

theorem exact_row(M s e x:ℝ)(E:0<e)(S:0<s)(X:0<x):
    row M s e x=-(1-x:ℝ)/((s*x:ℝ):ℂ)/massA M e-
      (Complex.log (D M e (s*x) (1-x))-Complex.log (massA M e))/((s*x:ℝ):ℂ)^2:=by
  unfold row
  rw [primitive_readout M (1-x) E (mul_pos S X).ne']
  push_cast
  ring

#print axioms primitive_jet
#print axioms exact_row
end AdS5CFT4.Perturbative.CoulombForward
