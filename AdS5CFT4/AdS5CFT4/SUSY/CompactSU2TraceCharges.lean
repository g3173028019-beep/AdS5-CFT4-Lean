import AdS5CFT4.SUSY.CompactMixedNumber
import AdS5CFT4.SUSY.CompactSU2TraceSpectrum

/-! Physical independent charge of each radial family:
the actually measured 4 NB + NF oscillator operator
distinguishes all four seeds and every radial integer.
This proves independence without assuming trace labels
are independent. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma occupation_bb(i:Fin 3):comm occupation (bb i)=(4:ℂ) • bb i:=by
  fin_cases i <;>norm_num [bb,comm_smulR,comm_subR,actual_occupation_BC] <;>module
lemma occupation_ff(i:Fin 3):comm occupation (ff i)=ff i:=by
  fin_cases i <;>norm_num [ff,comm_smulR,comm_subR,actual_occupation_FC]

lemma occupation_q:comm occupation (CompactTrace.qOp physicalSix)=(8:ℂ) • CompactTrace.qOp physicalSix:=by
  change comm occupation (bb 0*bb 0+bb 1*bb 2)=_
  rw [show CompactTrace.qOp physicalSix=bb 0*bb 0+bb 1*bb 2 from rfl]
  apply LinearMap.ext
  intro x
  simp only [comm_addR,comm_mulR,occupation_bb,LinearMap.add_apply,LinearMap.smul_apply,
    Module.End.mul_apply,map_smul]
  module

lemma occupation_u:comm occupation (CompactTrace.uOp physicalSix)=(5:ℂ) • CompactTrace.uOp physicalSix:=by
  have E:CompactTrace.uOp physicalSix=bb 0*ff 0+bb 0*ff 0+bb 1*ff 2+bb 2*ff 1:=rfl
  rw [E]
  apply LinearMap.ext
  intro x
  simp only [comm_addR,comm_mulR,occupation_bb,occupation_ff,LinearMap.add_apply,LinearMap.smul_apply,
    Module.End.mul_apply,map_smul]
  module

lemma occupation_v:comm occupation (CompactTrace.vOp physicalSix)=(6:ℂ) • CompactTrace.vOp physicalSix:=by
  have E:CompactTrace.vOp physicalSix=bb 0*(ff 1*ff 2)+bb 0*(ff 1*ff 2)+
    bb 1*(ff 2*ff 0)+bb 1*(ff 2*ff 0)+bb 2*(ff 0*ff 1)+bb 2*(ff 0*ff 1):=rfl
  rw [E]
  apply LinearMap.ext
  intro x
  simp only [comm_addR,comm_mulR,occupation_bb,occupation_ff,LinearMap.add_apply,LinearMap.smul_apply,
    Module.End.mul_apply,map_smul,map_add]
  module

lemma occupation_t:comm occupation (CompactTrace.tOp physicalSix)=(3:ℂ) • CompactTrace.tOp physicalSix:=by
  have E:CompactTrace.tOp physicalSix=ff 0*(ff 1*ff 2):=rfl
  rw [E]
  apply LinearMap.ext
  intro x
  simp only [comm_mulR,occupation_ff,LinearMap.add_apply,LinearMap.smul_apply,
    Module.End.mul_apply,map_add]
  module

lemma occupation_R:comm occupation R=(8:ℂ) • R:=by
  rw [←actual_q_radial,comm_smulR,occupation_q,smul_smul,smul_smul]
  norm_num

lemma occupation_seed_read(A:Op 2)(z:ℂ)(H:comm occupation A=z • A):
    occupation (A scalarVac)=z • A scalarVac:=by
  have E:=LinearMap.congr_fun H scalarVac
  change occupation (A scalarVac)-A (occupation scalarVac)=z • A scalarVac at E
  rwa [actual_occupation_vac,map_zero,sub_zero] at E

lemma occupation_Uvac:occupation Uvac=(5:ℂ) • Uvac:=by
  have H:=occupation_seed_read _ 5 occupation_u
  simpa [actual_u_radial,Uvac] using H

lemma occupation_V:occupation (V 2)=(6:ℂ) • V 2:=by
  have H:=occupation_seed_read _ 6 occupation_v
  simpa [actual_v_seed] using H

lemma occupation_seed:occupation seed=(3:ℂ) • seed:=by
  have H:=occupation_seed_read _ 3 occupation_t
  rw [actual_t_seed,map_smul,smul_comm (3:ℂ) (1/2:ℂ)] at H
  exact smul_right_injective (Mix 2) (by norm_num : (1/2:ℂ)≠0) H

lemma occupation_R_read{v:Mix 2}{z:ℂ}(H:occupation v=z • v):
    occupation (R v)=(8+z) • R v:=by
  have E:=LinearMap.congr_fun occupation_R v
  change occupation (R v)-R (occupation v)=(8:ℂ) • R v at E
  rw [sub_eq_iff_eq_add.mp E,H,map_smul,add_smul]

def charge(s:Fin 4)(k:ℕ):ℕ:=8*k+(![0,5,6,3] s)

theorem actual_family_charge(s:Fin 4)(k:ℕ):
    occupation (physicalFamily s k)=(charge s k:ℂ) • physicalFamily s k:=by
  induction k with
  | zero=>
    fin_cases s
    · simpa [physicalFamily,charge,scalarTower] using actual_occupation_vac
    · simpa [physicalFamily,charge,oddProtected,Uvac] using occupation_Uvac
    · simpa [physicalFamily,charge,partner] using occupation_V
    · simpa [physicalFamily,charge,tower] using occupation_seed
  | succ k ih=>
    rw [←R_family,occupation_R_read ih]
    congr 1
    unfold charge
    push_cast
    ring

#print axioms occupation_R
#print axioms actual_family_charge
end AdS5CFT4.SUSY.CompactMixed
