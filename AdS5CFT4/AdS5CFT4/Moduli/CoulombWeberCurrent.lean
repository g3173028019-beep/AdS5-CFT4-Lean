import AdS5CFT4.Moduli.CoulombWeberModes
import Mathlib.Analysis.Calculus.MeanValue
/-! Actual conserved Klein–Gordon/Wronskian normalization of
the real oscillator (using its complex positive-frequency
basis), including time reversal and complex conjugation. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWeber
open Real Complex Set Filter
open scoped Topology ComplexConjugate

def current {v m2:ℝ}(F:Mode v m2)(t:ℝ):ℝ:= -2*(conj (F.Y t)*F.D t).im

theorem actual_current_jet {v m2:ℝ}(F:Mode v m2)(t:ℝ):
    HasDerivAt (current F) 0 t:=by
  have d:=F.first t
  have c:HasDerivAt (fun s=>conj (F.Y s)) (conj (F.D t)) t:=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
  have J:=((imCLM.hasFDerivAt.comp_hasDerivAt t (c.fun_mul (F.second t))).const_mul (-2))
  apply J.congr_deriv
  rw [F.ode]
  change -2*(conj (F.D t)*F.D t+conj (F.Y t)*(-(frequencySq v m2 t:ℂ)*F.Y t)).im=0
  try simp [Complex.mul_im,Complex.mul_re]
  ring

theorem actual_current_const {v m2:ℝ}(F:Mode v m2)(t:ℝ):
    current F t=current F 0:=by
  have E:EqOn (current F) (fun _=>current F 0) univ:=
    isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (fun s _=>(actual_current_jet F s).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun s _=>by rw [(actual_current_jet F s).deriv,deriv_const])
    (mem_univ (0:ℝ)) rfl
  exact E (mem_univ t)

def reverseConj {v m2:ℝ}(F:Mode v m2):Mode v m2 where
  Y:=fun t=>conj (F.Y (-t))
  D:=fun t=> -conj (F.D (-t))
  DD:=fun t=>conj (F.DD (-t))
  first:=fun t=>by
    have J:HasDerivAt (fun s:ℝ=> -s) (-1) t:=(hasDerivAt_id' t).neg
    have H:=((F.first (-t)).scomp t J).star
    simpa [Function.comp_def,Complex.star_def] using H
  second:=fun t=>by
    have J:HasDerivAt (fun s:ℝ=> -s) (-1) t:=(hasDerivAt_id' t).neg
    have H:=(((F.second (-t)).scomp t J).star).fun_neg
    simpa [Function.comp_def,Complex.star_def] using H
  ode:=fun t=>by
    rw [F.ode]
    simp [frequencySq,map_mul,map_neg] <;>push_cast <;>ring

theorem actual_reverse_current {v m2:ℝ}(F:Mode v m2)(t:ℝ):
    current (reverseConj F) t=current F (-t):=by
  unfold current reverseConj
  simp [Complex.mul_im,Complex.mul_re]
  ring

theorem reverse_same_normalization {v m2:ℝ}(F:Mode v m2)(hf:current F 0=1)(t:ℝ):
    current (reverseConj F) t=1:=by
  rw [actual_reverse_current,actual_current_const,hf]

#print axioms actual_current_jet
#print axioms actual_current_const
#print axioms actual_reverse_current
end AdS5CFT4.Moduli.CoulombWeber
