import AdS5CFT4.SUSY.CompactSU2LadderCCR
import AdS5CFT4.SUSY.CompactSU2TraceSpectrum
/-! The four literal trace seeds have actual scalar occupation 0 or
1. The two-derivative lowering operator annihilates each. This uses
the original boson occupation/exterior coefficients. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma ladder_L_noZ (u:F 2):L (noZ u)=0:=by
  simp [L,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.mul_apply,BA_noZ]

lemma ladder_L_oneZ (a b:Fin 2)(u:F 2):L (oneZ a b u)=0:=by
  fin_cases a <;>fin_cases b <;>
    norm_num [L,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      Module.End.mul_apply,BA_oneZ,BA_noZ,map_sub,Prod.mk.injEq]

lemma ladder_NB_noZ (u:F 2):NB 2 (noZ u)=0:=by
  simp [NB,LinearMap.sum_apply,Module.End.mul_apply,BA_noZ]

lemma ladder_NB_oneZ (a b:Fin 2)(u:F 2):NB 2 (oneZ a b u)=oneZ a b u:=by
  fin_cases a <;>fin_cases b <;>
    norm_num [NB,Fintype.sum_prod_type,Fin.sum_univ_two,LinearMap.sum_apply,
      Module.End.mul_apply,BA_oneZ,BC_noZ,Prod.mk.injEq]

def seedBosons(s:Fin 4):ℕ:=![0,1,1,0] s

theorem actual_L_seed(s:Fin 4):L (physicalFamily s 0)=0:=by
  fin_cases s
  · simp [physicalFamily,scalarTower,scalarVac,ladder_L_noZ]
  · have H:L Uvac=0:=by rw [Uvac_expand]; simp [ladder_L_oneZ]
    simpa [physicalFamily,oddProtected,Uvac] using H
  · simp [physicalFamily,partner,V,map_sum,ladder_L_oneZ]
  · simp [physicalFamily,tower,seed,ladder_L_noZ]

theorem actual_NB_seed(s:Fin 4):
    NB 2 (physicalFamily s 0)=(seedBosons s:ℂ) • physicalFamily s 0:=by
  fin_cases s
  · simp [physicalFamily,scalarTower,scalarVac,seedBosons,ladder_NB_noZ]
  · have H:NB 2 Uvac=Uvac:=by rw [Uvac_expand]; simp [ladder_NB_oneZ]
    simpa [physicalFamily,oddProtected,Uvac,seedBosons] using H
  · simp [physicalFamily,partner,V,seedBosons,map_sum,ladder_NB_oneZ]
  · simp [physicalFamily,tower,seed,seedBosons,ladder_NB_noZ]

theorem actual_family_center(s:Fin 4)(k:ℕ):ZB 2 (physicalFamily s k)=0:=by
  fin_cases s
  · exact (actual_scalarTower_physical k).2.1
  · exact (actual_oddProtected_physical k).2.1
  · exact (physical_partner k).2.1
  · exact (physical_tower k).2.1

lemma ladder_NB_read {v:Mix 2}{z:ℂ}(h:NB 2 v=z • v):
    NB 2 (R v)=(z+2) • R v:=by
  have H:=LinearMap.congr_fun actual_NB_R v
  change NB 2 (R v)-R (NB 2 v)=(2:ℂ) • R v at H
  rw [sub_eq_iff_eq_add,h,map_smul,←add_smul,add_comm] at H
  exact H

theorem actual_family_NB(s:Fin 4)(k:ℕ):
    NB 2 (physicalFamily s k)=((seedBosons s:ℂ)+2*(k:ℂ)) • physicalFamily s k:=by
  induction k with
  | zero=>simpa using actual_NB_seed s
  | succ k ih=>
    rw [←R_family,ladder_NB_read ih]
    push_cast
    ring_nf

#print axioms actual_L_seed
#print axioms actual_family_NB
#print axioms actual_family_center
end AdS5CFT4.SUSY.CompactMixed
