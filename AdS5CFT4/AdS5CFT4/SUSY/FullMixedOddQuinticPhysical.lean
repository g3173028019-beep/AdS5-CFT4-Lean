import AdS5CFT4.SUSY.FullMixedOddQuinticCenter
import AdS5CFT4.SUSY.FermionDilatationDictionary
/-! Physical selected quintic operator dictionary. Actual raw
pure-fermion H action is pushed into the same normalized trace
source whose Gram has been measured independently. The general
FullMixed interacting H intertwiner is not assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Protected.FermionTrace
set_option backward.isDefEq.respectTransparency false

theorem actual_quintic_source_action{N:ℕ}(hN:0<N):
    purePush N (FermionD2.H N (traceWord N 5))=
      (10:ℂ) • suPermTrace (N:=N) (fun _:Fin 5=>singleOddLabel) quinticCycle:=by
  have E:=FermionD2.odd_trace_spectrum hN 1
  norm_num at E
  rw [E,map_smul,actual_raw_quintic_push,actual_SU_quintic_word]

theorem actual_quintic_SU_nonzero{N:ℕ}(hN:3≤N):
    suPermTrace (N:=N) (fun _:Fin 5=>singleOddLabel) quinticCycle≠0:=by
  rw [actual_SU_quintic_word]
  exact actual_quintic_nonzero hN

theorem actual_quintic_SU2_absent:
    gram (suPermTrace (N:=2) (fun _:Fin 5=>singleOddLabel) quinticCycle)
         (suPermTrace (N:=2) (fun _:Fin 5=>singleOddLabel) quinticCycle)=0:=by
  rw [actual_SU_quintic_norm]
  norm_num

theorem actual_quintic_SU_gauss(N:ℕ)(a b:Fin N):
    G a b (suPermTrace (N:=N) (fun _:Fin 5=>singleOddLabel) quinticCycle)=0:=
  actual_su_perm_singlet a b _ _

#print axioms actual_quintic_source_action
#print axioms actual_quintic_SU_nonzero
#print axioms actual_quintic_SU_gauss
end AdS5CFT4.SUSY.FullMixed
