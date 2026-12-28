import AdS5CFT4.Moduli.D3MulticenterSource

/-! Finite exterior algebra coefficient identities for the arbitrary
gradient stress. Only exact integer signs and single-wedge overlaps are
checked; the six coefficients are arbitrary real functions. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.RR.Multi
open Finset BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

theorem tensor_signs (i j:IX) (a b:Fin 6) : co i j a b=predCo i j a b := by
  revert a b; fin_cases i <;> fin_cases j <;> decide

def pi4 (i:Fin 4):IX := Fin.castAdd 6 i
theorem stress_parallel (v:Fin 6→ℝ) (i j:Fin 4) :
    stress v (pi4 i) (pi4 j)= -(eta (pi4 i):ℝ)*(if i=j then 1 else 0)*(∑b,v b*v b)/4 := by
  have il:(pi4 i).val<4:=i.isLt; have jl:(pi4 j).val<4:=j.isLt
  have eq: pi4 i=pi4 j ↔ i=j := by simp [pi4,Fin.ext_iff]
  rw [raw_stress]; simp [tensor_signs,predCo,il,jl,intD,eq,ite_mul,mul_ite,Finset.mul_sum]
  split_ifs <;> simp
  apply Finset.sum_congr rfl; intro a _; ring

theorem stress_trans (v:Fin 6→ℝ) (i j:Fin 6) :
    stress v (ti i) (ti j)=((if i=j then 1 else 0)*(∑a,v a*v a)-2*v i*v j)/4 := by
  have neq (a:Fin 6):¬(ti a).val<4:=by simp [ti,Fin.natAdd]
  have eq(a b:Fin 6):ti a=ti b ↔ a=b := by simp [ti,Fin.ext_iff]
  rw [raw_stress]; simp [tensor_signs,predCo,neq,eq,intD,ite_mul,mul_ite,Finset.mul_sum,
    mul_sub,Finset.sum_sub_distrib,Finset.sum_ite_irrel]
  split_ifs
  all_goals try simp
  all_goals ring

theorem stress_mixed (v:Fin 6→ℝ) (i:Fin 4) (j:Fin 6) :
    stress v (pi4 i) (ti j)=0 ∧ stress v (ti j) (pi4 i)=0 := by
  have il:(pi4 i).val<4:=i.isLt
  have jl:¬(ti j).val<4:=by simp [ti,Fin.natAdd]
  simp [raw_stress,tensor_signs,predCo,il,jl]

#print axioms tensor_signs
#print axioms stress_trans
end AdS5CFT4.Moduli.IIB.RR.Multi
