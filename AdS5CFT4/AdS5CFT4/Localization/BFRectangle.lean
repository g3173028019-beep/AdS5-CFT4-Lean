import AdS5CFT4.Localization.BFHeisenberg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Exact topological BF zero-mode holonomy and the Heisenberg phase
Witten hep-th/9812012 Eqs.1.1--1.3,2.11,3.15 provide the physical
reduced five-dimensional topological term, with angular B and C
holonomy periods 2π and one integral dual pair of two-cycles.
For the chosen orientation it induces the connection N/(2π) c db.
We integrate it along the four actual differentiable edges of a
rectangle; the selected exponent exp(−i∮) has precisely the
noncommutative phase of the honest finite shift/clock operators.
This calculation is local to the torsion-free dual-pair zero modes;
it does not establish the differential-cohomology extension to
arbitrary manifolds or the massive IIB spectrum.
-/
open Real Complex MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.BFRectangle
open BFHeisenberg
def b(u:ℝ)(j:Fin 4)(t:ℝ):ℝ:=
  if j=0 then u*t else if j=1 then u else if j=2 then u*(1-t) else 0
def c(v:ℝ)(j:Fin 4)(t:ℝ):ℝ:=
  if j=0 then 0 else if j=1 then v*t else if j=2 then v else v*(1-t)
theorem b_D(u:ℝ)(j:Fin 4)(t:ℝ):
    HasDerivAt (b u j) (if j=0 then u else if j=2 then -u else 0) t:=by
  fin_cases j
  · change HasDerivAt (b u (0:Fin 4)) u t
    rw [show b u 0=(fun t ↦u*t) by funext t;simp [b]]
    simpa using (hasDerivAt_id' t).const_mul u
  · change HasDerivAt (b u (1:Fin 4)) 0 t
    rw [show b u 1=(fun _ ↦u) by funext t;simp [b]]
    simpa using hasDerivAt_const t u
  · change HasDerivAt (b u (2:Fin 4)) (-u) t
    have D:=((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).const_mul u
    rw [show b u 2=(fun t ↦u*(1-t)) by funext t;simp [b]]
    simpa using D
  · change HasDerivAt (b u (3:Fin 4)) 0 t
    rw [show b u 3=(fun _ ↦(0:ℝ)) by funext t;simp [b]]
    simpa using hasDerivAt_const t (0:ℝ)
def loopIntegral(u v:ℝ):ℝ:=∑j:Fin 4,∫t in (0:ℝ)..1,c v j t*deriv (b u j) t
theorem closed_loop(u v:ℝ):loopIntegral u v= -u*v:=by
  unfold loopIntegral
  have E(j:Fin 4)(t:ℝ):deriv (b u j) t=(if j=0 then u else if j=2 then -u else 0):=(b_D u j t).deriv
  simp_rw [E]
  norm_num [Fin.sum_univ_succ,c,intervalIntegral.integral_const]
  ring
def holonomy(N:ℕ)(u v:ℝ):ℂ:=Complex.exp (-Complex.I*(N:ℂ)/(2*Real.pi)*(loopIntegral u v:ℂ))
theorem phase {N:ℕ}[NeZero N](a b:ℤ):
    holonomy N (2*Real.pi*a/N) (2*Real.pi*b/N)=ZMod.stdAddChar (((a*b:ℤ):ZMod N)):=by
  have Z:(N:ℂ)≠0:=by exact_mod_cast (NeZero.ne N)
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  rw [holonomy,closed_loop,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp [Z,P] <;>ring
theorem operator {N:ℕ}[NeZero N](a b:ℤ)(ψ:State N):
    m (b:ZMod N) (e (a:ZMod N) ψ)=
      fun x ↦holonomy N (2*Real.pi*a/N) (2*Real.pi*b/N)*e (a:ZMod N) (m (b:ZMod N) ψ) x:=by
  funext x
  unfold m e
  rw [phase,Int.cast_mul,mul_add,AddChar.map_add_eq_mul]
  ring
#print axioms closed_loop
#print axioms phase
#print axioms operator
end AdS5CFT4.Localization.BFRectangle
