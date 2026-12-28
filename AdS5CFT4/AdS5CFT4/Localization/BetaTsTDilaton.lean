import AdS5CFT4.Localization.BetaTsT
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! # TsT dilaton and invariant NS density on the genuine three angular directions
The physical string-frame dilaton transformation is e^(2φ′)=e^(2φ₀)/det(I+EΓ).
Use the independently evaluated original TsT determinant and metric.
For every nonnegative squared radius, including degeneration of a
circle, the transformed e^(−2φ′)√det(g′) equals its original value.
This is a local NS density identity, not derivation of the full RR
completion or an assertion of extra dimensions from the gauge theory.
-/
open Real Matrix
noncomputable section
namespace AdS5CFT4.Localization.BetaTsTDilaton
open BetaTsT

def phi(a b c g p:ℝ):ℝ:=p-log (den a b c g)/2
def density(a b c g p:ℝ):ℝ:=exp (-2*phi a b c g p)*sqrt (metric a b c g).det

theorem actual_dilaton {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g p:ℝ):
    exp (2*phi a b c g p)=exp (2*p)/den a b c g:=by
  unfold phi
  rw [show 2*(p-log (den a b c g)/2)=2*p-log (den a b c g) by ring,exp_sub,exp_log (den_pos A0 B0 C0 g)]

theorem inverse_dilaton {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g p:ℝ):
    exp (-2*phi a b c g p)=exp (-2*p)*den a b c g:=by
  unfold phi
  rw [show -2*(p-log (den a b c g)/2)= -2*p+log (den a b c g) by ring,exp_add,exp_log (den_pos A0 B0 C0 g)]

theorem actual_sqrt {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g:ℝ):
    sqrt (metric a b c g).det=sqrt (a*b*c)/den a b c g:=by
  have D:=den_pos A0 B0 C0 g
  rw [det_metric D.ne',sqrt_div (by positivity),sqrt_sq D.le]

theorem density_invariant {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g p:ℝ):
    density a b c g p=exp (-2*p)*sqrt (a*b*c):=by
  unfold density
  rw [inverse_dilaton A0 B0 C0,actual_sqrt A0 B0 C0]
  field_simp [(den_pos A0 B0 C0 g).ne']

theorem brane_dilaton {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g:ℝ):
    exp (-phi a b c g 0)=sqrt (den a b c g):=by
  have D:=den_pos A0 B0 C0 g
  apply (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp
  rw [pow_two,←exp_add,show -phi a b c g 0+-phi a b c g 0= -2*phi a b c g 0 by ring,
    inverse_dilaton A0 B0 C0,sq_sqrt D.le]
  simp

#print axioms actual_dilaton
#print axioms density_invariant
#print axioms brane_dilaton
end AdS5CFT4.Localization.BetaTsTDilaton
