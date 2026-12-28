import AdS5CFT4.Gauge.MagneticNullThree
import AdS5CFT4.Gauge.MagneticNullIR
import Mathlib.Analysis.Calculus.MeanValue

/-! Complete stationary electric polarization solutions of the actual
constant-W three-Cartan null Maxwell rows (not all charged branes).
The singlet exponent 2κ and tracefree exponent −κ follow from the
true cross-wedge, κ=Bc/W. No extra scalar mode is asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Real Set

def average (E:Fin 3→ℝ→ℝ) (t:ℝ):ℝ:=(∑i:Fin 3,E i t)/3
def plane (E:Fin 3→ℝ→ℝ) (i:Fin 3) (t:ℝ):ℝ:=E i t-average E t

def polarEq (k:ℝ) (E:Fin 3→ℝ→ℝ):Prop:=
  ∀t i,HasDerivAt (E i) (k*((∑j:Fin 3,E j t)-E i t)) t

theorem plane_trace (E:Fin 3→ℝ→ℝ) (t:ℝ): ∑i:Fin 3,plane E i t=0:=by
  simp [plane,average,Fin.sum_univ_three]
  ring

theorem average_jet {k:ℝ} {E:Fin 3→ℝ→ℝ} (e:polarEq k E) (t:ℝ):
    HasDerivAt (average E) (2*k*average E t) t:=by
  have J:=(((e t 0).add (e t 1)).add (e t 2)).div_const 3
  convert J using 1
  · funext x;simp [average,Fin.sum_univ_three]
  · simp [average,Fin.sum_univ_three]
    ring

theorem plane_jet {k:ℝ} {E:Fin 3→ℝ→ℝ} (e:polarEq k E) (t:ℝ) (i:Fin 3):
    HasDerivAt (plane E i) (-k*plane E i t) t:=by
  apply ((e t i).sub (average_jet e t)).congr_deriv
  unfold plane average
  ring

theorem scalar_exp_unique {a:ℝ} {f:ℝ→ℝ} (e:∀t,HasDerivAt f (a*f t) t) (t:ℝ):
    f t=f 0*exp (a*t):=by
  let g:=fun t=>exp (-a*t)*f t
  have G(t:ℝ):HasDerivAt g 0 t:=by
    apply ((exp_jet (-a) t).mul (e t)).congr_deriv
    ring
  have eq:g t=g 0:=isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun t _=>(G t).differentiableAt.differentiableWithinAt)
    (fun t _=>(G t).deriv) (mem_univ t) (mem_univ 0)
  have eq0:g 0=f 0:=by simp [g]
  calc f t=exp (a*t)*g t:=by
         unfold g
         rw [←mul_assoc,←exp_add,show a*t+ -a*t=0 by ring,exp_zero,one_mul]
       _=f 0*exp (a*t):=by rw [eq,eq0];ring

theorem complete_polarization {k:ℝ} {E:Fin 3→ℝ→ℝ} (e:polarEq k E) (t:ℝ) (i:Fin 3):
    E i t=average E 0*exp (2*k*t)+plane E i 0*exp (-k*t):=by
  have A:=scalar_exp_unique (average_jet e) t
  have B:=scalar_exp_unique (fun t=>plane_jet e t i) t
  calc E i t=average E t+plane E i t:=by unfold plane;ring
       _=_:=by rw [A,B]

/-- Actual equality to the original stationary null Maxwell rows
when P,W,h are the constant-W infrared background. -/
theorem true_polar_equiv (Q:Fields) (Bc W:ℝ) (w0:∀t,Q.w t=W) (hW:0<W)
    (E:Fin 3→ℝ→ℝ) (diff:∀t i,DifferentiableAt ℝ (E i) t):
    (∀t,Maxwell3 Q Bc E t) ↔ polarEq (Bc/W) E:=by
  have D(t:ℝ)(i:Fin 3):
     deriv (fun r=>Q.w r*E i r) t=W*deriv (E i) t:=by
    simp_rw [w0]
    exact ((diff t i).hasDerivAt.const_mul W).deriv
  constructor
  · intro h t i
    have ee:=(original_three_Maxwell Q Bc E t).mp (h t) i
    rw [D] at ee
    apply (diff t i).hasDerivAt.congr_deriv
    field_simp [hW.ne']
    linarith
  · intro h t
    apply (original_three_Maxwell Q Bc E t).mpr
    intro i
    rw [D,(h t i).deriv]
    field_simp [hW.ne']

#print axioms complete_polarization
#print axioms true_polar_equiv
end AdS5CFT4.Gauge.MagneticNull
