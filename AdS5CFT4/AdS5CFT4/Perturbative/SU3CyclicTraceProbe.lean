import AdS5CFT4.Perturbative.SU3CyclicThreeStates

/-! Witness nonvanishing of the two independent planar eigenpolynomials
by literal trace-free finite rank matrices. This avoids large coordinate
matrix multiplication by using the exact elementary matrix law. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU3Chain
open Matrix

abbrev M3:=Matrix (Fin 3) (Fin 3) ℂ
def punit(i j:Fin 3):M3:=Matrix.single i j 1

theorem punit_trace(i j:Fin 3):(punit i j).trace=if i=j then 1 else 0:=by
  by_cases h:i=j
  · subst j
    simp [punit,Matrix.trace_single_eq_same]
  · simp [punit,h,Matrix.trace_single_eq_of_ne _ _ _ h]

theorem punit_mul(i j k l:Fin 3):
    punit i j*punit k l=if j=k then punit i l else 0:=by
  by_cases h:j=k
  · subst k
    simp [punit,Matrix.single_mul_single_same]
  · simp [punit,h,Matrix.single_mul_single_of_ne _ _ _ _ h]

def probeY(a:Flavor):M3:=
  if a=0 then punit 0 0-punit 2 2 else
  if a=1 then punit 0 1 else punit 1 0

theorem probe_trace_free(a:Flavor):(probeY a).trace=0:=by
  fin_cases a <;>norm_num [probeY,punit_trace,Matrix.trace_sub]

theorem actual_probe_reads:
    traceRead probeY nearXY=1 ∧ traceRead probeY nearYX=0 ∧
    traceRead probeY separatedXY=0:=by
  norm_num [traceRead,nearXY,nearYX,separatedXY,wordProduct,probeY,Matrix.mul_one,
    Matrix.trace_sub,sub_mul,mul_sub,punit_mul,punit_trace]

theorem actual_nonprotected_nonzero:
    traceRead probeY nearXY-traceRead probeY nearYX≠0 ∧
    traceRead probeY nearXY+traceRead probeY nearYX-2*traceRead probeY separatedXY≠0:=by
  obtain ⟨A,B,C⟩:=actual_probe_reads
  rw [A,B,C]
  norm_num

#print axioms actual_nonprotected_nonzero
end AdS5CFT4.Perturbative.SU3Chain
