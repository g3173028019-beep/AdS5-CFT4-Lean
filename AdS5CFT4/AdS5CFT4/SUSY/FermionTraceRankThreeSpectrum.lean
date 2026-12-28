import AdS5CFT4.SUSY.FermionTraceProductPhysics
import AdS5CFT4.SUSY.FermionTraceRankThreeCoeff
import Mathlib.LinearAlgebra.Eigenspace.Basic
/-! Exact nonprotected SU(3) four trace states with independently
measured nonzero top word. The one-loop eigenvalues are the original
finite-color H, rather than assumed independent cyclic words. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace
set_option backward.isDefEq.respectTransparency false

theorem rank3_top_read:removalChain rank3Probe (traceWord 3 3*traceWord 3 5)=(120:ℂ) • (1:Fock 3):=by
  rw [actual_rank3_trace_read,actual_rank3Coeff]
  norm_num

theorem rank3_top_nonzero:traceWord 3 3*traceWord 3 5≠0:=by
  intro E
  have J:=rank3_top_read
  rw [E,map_zero] at J
  exact (smul_ne_zero (by norm_num : (120:ℂ)≠0) (one_ne_zero : (1:Fock 3)≠0)) J.symm
lemma rank3_cube_nonzero:traceWord 3 3≠0:=by
  intro E
  exact rank3_top_nonzero (by rw [E,zero_mul])
lemma rank3_quintic_nonzero:traceWord 3 5≠0:=by
  intro E
  exact rank3_top_nonzero (by rw [E,mul_zero])

def rank3State(i:Fin 4):Fock 3:=![1,traceWord 3 3,traceWord 3 5,traceWord 3 3*traceWord 3 5] i
def rank3Energy(i:Fin 4):ℂ:=![0,6,10,16] i

lemma rank3State_nonzero(i:Fin 4):rank3State i≠0:=by
  fin_cases i <;>simp [rank3State,rank3_cube_nonzero,rank3_quintic_nonzero,rank3_top_nonzero]

lemma vacuumH(N:ℕ)(hN:0<N):H N 1=0:=by
  have E:=all_traceless_singlets (L:=0) hN 1 (gauge_vac) (center_vac N) (by simpa using count_vac N)
  simpa using E
lemma rank3_quintic_H:H 3 (traceWord 3 5)=(10:ℂ) • traceWord 3 5:=by
  have E:=odd_trace_spectrum (N:=3) (by decide) 1
  norm_num at E
  exact E

theorem rank3_actual_energy(i:Fin 4):H 3 (rank3State i)=rank3Energy i • rank3State i:=by
  fin_cases i <;>simp [rank3State,rank3Energy,vacuumH 3 (by decide),cubic_spectrum (N:=3) (by decide),
    rank3_quintic_H,actual_cubic_quintic_H (N:=3) (by decide)]

lemma rank3_energy_injective:Function.Injective rank3Energy:=by
  intro i j h
  fin_cases i <;>fin_cases j <;>norm_num [rank3Energy] at h <;>rfl

theorem rank3_physical_independent:LinearIndependent ℂ rank3State:=by
  apply (H 3).eigenvectors_linearIndependent' rank3Energy rank3_energy_injective
  intro i
  exact ⟨Module.End.mem_eigenspace_iff.mpr (rank3_actual_energy i),rank3State_nonzero i⟩

#print axioms rank3_top_nonzero
#print axioms rank3_actual_energy
#print axioms rank3_physical_independent
end AdS5CFT4.SUSY.FermionD2
