import AdS5CFT4.SUSY.CompactMixedFiniteRankEnergy
/-! The length-weighted ensemble has an actual conserved
fermion-number chemical potential: D0−NF/2 equals length,
and the original mixed H preserves fermion number exactly. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma NF_Bplus{N:ℕ}(i j:Fin N):comm (NF N) (Bplus i j)=Bplus i j:=by
  unfold Bplus
  simp only [comm_sumR,comm_subR,comm_mulR,actual_NF_BC,actual_NF_FC,
    zero_mul,mul_zero,zero_add,add_zero]
lemma NF_Bminus{N:ℕ}(i j:Fin N):comm (NF N) (Bminus i j)= -Bminus i j:=by
  unfold Bminus
  simp only [comm_sumR,comm_subR,comm_mulR,flavor_NF_BA,flavor_NF_FA,zero_mul,mul_zero,
    zero_add,add_zero]
  apply LinearMap.ext;intro v
  simp only [LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.neg_apply,map_neg,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro k _;abel
lemma NF_Fplus{N:ℕ}(i j:Fin N):comm (NF N) (Fplus i j)=(2:ℂ) • Fplus i j:=by
  unfold Fplus
  rw [Finset.smul_sum,comm_sumR]
  apply Finset.sum_congr rfl;intro k _
  rw [comm_mulR,actual_NF_FC,actual_NF_FC]
  apply LinearMap.ext;intro v
  simp [LinearMap.add_apply,LinearMap.smul_apply,two_smul]
lemma NF_Fminus{N:ℕ}(i j:Fin N):comm (NF N) (Fminus i j)=(-2:ℂ) • Fminus i j:=by
  unfold Fminus
  rw [Finset.smul_sum,comm_sumR]
  apply Finset.sum_congr rfl;intro k _
  rw [comm_mulR,flavor_NF_FA,flavor_NF_FA]
  apply LinearMap.ext;intro v
  simp [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.neg_apply,map_neg,neg_smul,two_smul]

theorem actual_NF_conserved(N:ℕ):comm (NF N) (H N)=0:=by
  unfold H Hmixed Hfermion
  simp only [comm_smulR,comm_addR,comm_sumR,comm_mulR,NF_Bplus,NF_Bminus,NF_Fplus,NF_Fminus]
  apply LinearMap.ext;intro v
  simp [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sum_apply,Module.End.mul_apply,
    LinearMap.neg_apply,map_neg,map_smul,neg_smul,two_smul]

theorem actual_D0_shifted_fermion(N:ℕ):flavorD0 N-(1/2:ℂ) • NF N=flavorLength N:=by
  unfold flavorD0 flavorLength
  module

#print axioms actual_NF_conserved
#print axioms actual_D0_shifted_fermion
end AdS5CFT4.SUSY.CompactMixed
