import AdS5CFT4.SUSY.CompactMixedPhysicalParity
/-! Derive all even/odd commutations of the actual parity with
the original finite-color dynamics and constraints. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma parity_ZB(N:ℕ):comm (mixedParity N) (ZB N)=0:=by
  simp [ZB,comm_sumR,parity_BA]
lemma parity_ZF(N:ℕ):anti (mixedParity N) (ZF N)=0:=by
  simp [ZF,anti_sumR,parity_FA]
lemma parity_GB{N:ℕ}(a b:Fin N):comm (mixedParity N) (GB a b)=0:=by
  simp [GB,comm_sumR,comm_subR,comm_mulR,parity_BC,parity_BA]
  apply LinearMap.ext;intro v;simp
lemma parity_GF{N:ℕ}(a b:Fin N):comm (mixedParity N) (GF a b)=0:=by
  simp [GF,comm_sumR,comm_subR,comm_mul_odd,parity_FC,parity_FA]
  apply LinearMap.ext;intro v;simp
lemma parity_G{N:ℕ}(a b:Fin N):comm (mixedParity N) (G a b)=0:=by
  simp [G,comm_addR,parity_GB,parity_GF]
lemma parity_NB(N:ℕ):comm (mixedParity N) (NB N)=0:=by
  simp [NB,comm_sumR,comm_mulR,parity_BC,parity_BA]
lemma parity_NF(N:ℕ):comm (mixedParity N) (NF N)=0:=by
  simp [NF,comm_sumR,comm_mul_odd,parity_FC,parity_FA]
  apply LinearMap.ext;intro v;simp
lemma parity_length(N:ℕ):comm (mixedParity N) (flavorLength N)=0:=by
  simp [flavorLength,comm_addR,parity_NB,parity_NF]
lemma parity_Bplus{N:ℕ}(i j:Fin N):anti (mixedParity N) (Bplus i j)=0:=by
  simp only [Bplus,anti_sumR,anti_subR,anti_mul_first_even (mixedParity N) (BC _),
    anti_mul_first_odd (mixedParity N) (FC _),parity_BC,parity_FC]
  apply LinearMap.ext;intro v;simp
lemma parity_Bminus{N:ℕ}(i j:Fin N):anti (mixedParity N) (Bminus i j)=0:=by
  simp only [Bminus,anti_sumR,anti_subR,anti_mul_first_even (mixedParity N) (BA _),
    anti_mul_first_odd (mixedParity N) (FA _),parity_BA,parity_FA]
  apply LinearMap.ext;intro v;simp
lemma parity_Fplus{N:ℕ}(i j:Fin N):comm (mixedParity N) (Fplus i j)=0:=by
  simp [Fplus,comm_sumR,comm_mul_odd,parity_FC]
  apply LinearMap.ext;intro v;simp
lemma parity_Fminus{N:ℕ}(i j:Fin N):comm (mixedParity N) (Fminus i j)=0:=by
  simp [Fminus,comm_sumR,comm_mul_odd,parity_FA]
  apply LinearMap.ext;intro v;simp
theorem actual_parity_H(N:ℕ):comm (mixedParity N) (H N)=0:=by
  simp only [H,Hmixed,Hfermion,comm_smulR,comm_addR,comm_sumR,
    comm_mul_odd (mixedParity N) (Bplus _ _),comm_mulR (mixedParity N) (Fplus _ _),
    parity_Bplus,parity_Bminus,parity_Fplus,parity_Fminus]
  apply LinearMap.ext;intro v;simp
theorem actual_parity_S(N:ℕ):anti (mixedParity N) (S N)=0:=by
  simp only [S,anti_sumR,anti_mul_first_even,parity_BC,parity_FA]
  apply LinearMap.ext;intro v;simp
theorem actual_parity_T(N:ℕ):anti (mixedParity N) (flavorT N)=0:=by
  simp only [flavorT_read,anti_sumR,anti_mul_first_odd,parity_FC,parity_BA]
  apply LinearMap.ext;intro v;simp
theorem actual_parity_physical{N l:ℕ}{v:Mix N}(h:v∈physicalCut N l):
    mixedParity N v∈physicalCut N l:=by
  obtain ⟨hl,hb,hf,hg⟩:=physicalCut_mem.mp h
  refine physicalCut_mem.mpr ⟨?_,annihilated_comm _ _ (comm_zero.mpr (comm_zero.mp (parity_ZB N)).symm) hb,
    annihilated_anti _ _ (by unfold anti;rw [add_comm];exact parity_ZF N) hf,
    fun a b=>annihilated_comm _ _ (comm_zero.mpr (comm_zero.mp (parity_G a b)).symm) (hg a b)⟩
  have E:=LinearMap.congr_fun (comm_zero.mp (parity_length N)) v
  change mixedParity N (flavorLength N v)=flavorLength N (mixedParity N v) at E
  rw [hl,map_smul] at E
  exact E.symm

#print axioms actual_parity_H
#print axioms actual_parity_S
#print axioms actual_parity_T
#print axioms actual_parity_physical
end AdS5CFT4.SUSY.CompactMixed
