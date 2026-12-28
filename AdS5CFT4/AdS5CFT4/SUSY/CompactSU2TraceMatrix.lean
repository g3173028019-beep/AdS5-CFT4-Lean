import AdS5CFT4.SUSY.CompactSU2TraceLetters
import AdS5CFT4.SUSY.CompactMixedTraceGeneric
import AdS5CFT4.SUSY.CompactSU2ProtectedTower

/-! Bind the genuinely verified graded two-color ring
identities to the original finite-color creator
operators and the actual radial seed operators. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
open CompactTrace
set_option backward.isDefEq.respectTransparency false

def physicalSix:CompactTrace.Six (Op 2) where
  b:=bb
  f:=ff
  bb_comm i j:=(bb_comm i j).eq
  bf_comm i j:=(bf_comm i j).eq
  ff_swap:=ff_swap
  ff_sq:=ff_sq

lemma bosonMat_physical:CompactTrace.bosonMat physicalSix=bosonMat:=rfl
lemma fermionMat_physical:CompactTrace.fermionMat physicalSix=fermionMat:=rfl

theorem actual_projected_boson_square:bosonMat*bosonMat=
    CompactTrace.diagOp (CompactTrace.qOp physicalSix):=by
  rw [←bosonMat_physical]
  exact CompactTrace.actual_boson_square physicalSix

theorem actual_projected_mixed_anti:bosonMat*fermionMat+fermionMat*bosonMat=
    CompactTrace.diagOp (CompactTrace.uOp physicalSix):=by
  rw [←bosonMat_physical,←fermionMat_physical]
  exact CompactTrace.actual_mixed_anticommutator physicalSix

theorem actual_projected_fermion_cube:fermionMat*(fermionMat*fermionMat)=
    CompactTrace.diagOp (CompactTrace.wOp physicalSix):=by
  rw [←fermionMat_physical]
  exact CompactTrace.actual_fermion_cube physicalSix

theorem actual_q_radial:(2:ℂ) • CompactTrace.qOp physicalSix=R:=by
  apply LinearMap.ext
  intro x
  simp [CompactTrace.qOp,physicalSix,bb,R,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,Module.End.mul_apply,map_add,map_sub,map_smul]
  have H:=LinearMap.congr_fun (BC_commute (1,0) (0,1)) x
  change BC (1,0) (BC (0,1) x)=BC (0,1) (BC (1,0) x) at H
  rw [H]
  module

theorem actual_u_radial:CompactTrace.uOp physicalSix=U:=by
  apply LinearMap.ext
  intro x
  simp [CompactTrace.uOp,physicalSix,bb,ff,U,TB,TF,Fin.sum_univ_two,
    LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,
    LinearMap.sum_apply,map_add,map_sub,map_smul]
  module

#print axioms physicalSix
#print axioms actual_projected_boson_square
#print axioms actual_projected_mixed_anti
#print axioms actual_projected_fermion_cube
#print axioms actual_q_radial
#print axioms actual_u_radial
end AdS5CFT4.SUSY.CompactMixed
