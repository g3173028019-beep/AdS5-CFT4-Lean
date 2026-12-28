import AdS5CFT4.SUSY.CompactMixedCartanCenter
import AdS5CFT4.SUSY.CompactMixedPhysicalCut
/-! Actual centered trace creators Tr(ZΨ), Tr(Z²Ψ) acting on the
original finite-color Fock space. All physical constraints are
checked before taking the harmonic quotient. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def matProduct{N:ℕ}(A B:Fin N→Fin N→Op N)(i j:Fin N):Op N:=
  ∑k:Fin N,A i k*B k j
def opTrace{N:ℕ}(A:Fin N→Fin N→Op N):Op N:=∑i:Fin N,A i i

def oddTrace1(N:ℕ):Op N:=opTrace (matProduct cartBC cartFC)
def oddTrace2(N:ℕ):Op N:=opTrace (matProduct cartBC (matProduct cartBC cartFC))
def oddTraceProduct(N:ℕ):Mix N:=oddTrace1 N (oddTrace2 N (noZ 1))

lemma G_oddTrace1{N:ℕ}(a b:Fin N):comm (G a b) (oddTrace1 N)=0:=
  trace_cov a b _ (product_cov a b _ _ (cartBC_cov a b) (cartFC_cov a b))
lemma G_oddTrace2{N:ℕ}(a b:Fin N):comm (G a b) (oddTrace2 N)=0:=
  trace_cov a b _ (product_cov a b _ _ (cartBC_cov a b)
    (product_cov a b _ _ (cartBC_cov a b) (cartFC_cov a b)))

lemma ZB_oddTrace1{N:ℕ}(hN:0<N):comm (ZB N) (oddTrace1 N)=0:=by
  simp [oddTrace1,opTrace,matProduct,comm_sumR,comm_mulR,ZB_cartBC hN,ZB_cartFC]
lemma ZB_oddTrace2{N:ℕ}(hN:0<N):comm (ZB N) (oddTrace2 N)=0:=by
  simp [oddTrace2,opTrace,matProduct,comm_sumR,comm_mulR,ZB_cartBC hN,ZB_cartFC]
lemma ZF_oddTrace1{N:ℕ}(hN:0<N):anti (ZF N) (oddTrace1 N)=0:=by
  simp [oddTrace1,opTrace,matProduct,anti_sumR,anti_mul_first_even,ZF_cartBC,ZF_cartFC hN]
lemma ZF_oddTrace2{N:ℕ}(hN:0<N):anti (ZF N) (oddTrace2 N)=0:=by
  simp [oddTrace2,opTrace,matProduct,anti_sumR,anti_mul_first_even,ZF_cartBC,ZF_cartFC hN]

lemma annihilated_comm{N:ℕ}(A B:Op N)(h:comm A B=0){v:Mix N}(hv:A v=0):A (B v)=0:=by
  have E:=LinearMap.congr_fun (comm_zero.mp h) v
  change A (B v)=B (A v) at E
  rwa [hv,map_zero] at E
lemma annihilated_anti{N:ℕ}(A B:Op N)(h:anti A B=0){v:Mix N}(hv:A v=0):A (B v)=0:=by
  have E:=LinearMap.congr_fun h v
  change A (B v)+B (A v)=0 at E
  rwa [hv,map_zero,add_zero] at E
lemma G_empty{N:ℕ}(a b:Fin N):G a b (noZ 1)=0:=by
  simp [G,GB,GF,BA_noZ,FA_noZ,DerivativeFermion.A_vac,LinearMap.sum_apply,
    Module.End.mul_apply,LinearMap.sub_apply,LinearMap.add_apply]
lemma ZB_empty(N:ℕ):ZB N (noZ 1)=0:=by simp [ZB,BA_noZ,LinearMap.sum_apply]
lemma ZF_empty(N:ℕ):ZF N (noZ 1)=0:=by simp [ZF,FA_noZ,DerivativeFermion.A_vac,LinearMap.sum_apply]

theorem oddTraceProduct_constraints{N:ℕ}(hN:0<N):
    ZB N (oddTraceProduct N)=0∧ZF N (oddTraceProduct N)=0∧
    ∀a b:Fin N,G a b (oddTraceProduct N)=0:=by
  unfold oddTraceProduct
  exact ⟨annihilated_comm _ _ (ZB_oddTrace1 hN) (annihilated_comm _ _ (ZB_oddTrace2 hN) (ZB_empty N)),
    annihilated_anti _ _ (ZF_oddTrace1 hN) (annihilated_anti _ _ (ZF_oddTrace2 hN) (ZF_empty N)),
    fun a b=>annihilated_comm _ _ (G_oddTrace1 a b) (annihilated_comm _ _ (G_oddTrace2 a b) (G_empty a b))⟩

lemma length_BC{N:ℕ}(p:Color N):comm (flavorLength N) (BC p)=BC p:=by
  simp [flavorLength,comm_addL,actual_NB_BC,actual_NF_BC]
lemma length_FC{N:ℕ}(p:Color N):comm (flavorLength N) (FC p)=FC p:=by
  simp [flavorLength,comm_addL,actual_NB_FC,actual_NF_FC]
lemma length_TB(N:ℕ):comm (flavorLength N) (TB N)=TB N:=by
  simp [TB,comm_sumR,length_BC]
lemma length_TF(N:ℕ):comm (flavorLength N) (TF N)=TF N:=by
  simp [TF,comm_sumR,length_FC]
lemma length_cartBC{N:ℕ}(i j:Fin N):comm (flavorLength N) (cartBC i j)=cartBC i j:=by
  unfold cartBC;rw [comm_subR,length_BC]
  by_cases E:i=j
  · rw [if_pos E,comm_smulR,length_TB]
  · rw [if_neg E];apply LinearMap.ext;intro v;simp [comm]
lemma length_cartFC{N:ℕ}(i j:Fin N):comm (flavorLength N) (cartFC i j)=cartFC i j:=by
  unfold cartFC;rw [comm_subR,length_FC]
  by_cases E:i=j
  · rw [if_pos E,comm_smulR,length_TF]
  · rw [if_neg E];apply LinearMap.ext;intro v;simp [comm]
lemma weight_mul{N:ℕ}(A B:Op N)(a b:ℂ)
    (ha:comm (flavorLength N) A=a • A)(hb:comm (flavorLength N) B=b • B):
    comm (flavorLength N) (A*B)=(a+b) • (A*B):=by
  rw [comm_mulR,ha,hb,smul_mul_assoc,mul_smul_comm,add_smul]
lemma weight_sum{N:ℕ}{ι:Type*}(s:Finset ι)(A:ι→Op N)(a:ℂ)
    (h:∀i∈s,comm (flavorLength N) (A i)=a • A i):
    comm (flavorLength N) (∑i∈s,A i)=a • ∑i∈s,A i:=by
  rw [comm_sumR,Finset.smul_sum]
  exact Finset.sum_congr rfl h
lemma weight_mat{N:ℕ}(A B:Fin N→Fin N→Op N)(a b:ℂ)
    (ha:∀i j,comm (flavorLength N) (A i j)=a • A i j)
    (hb:∀i j,comm (flavorLength N) (B i j)=b • B i j)(i j:Fin N):
    comm (flavorLength N) (matProduct A B i j)=(a+b) • matProduct A B i j:=
  weight_sum _ _ _ fun k _=>weight_mul _ _ _ _ (ha i k) (hb k j)
lemma length_trace1(N:ℕ):comm (flavorLength N) (oddTrace1 N)=(2:ℂ) • oddTrace1 N:=by
  unfold oddTrace1 opTrace
  apply weight_sum;intro i _
  have E:=weight_mat (N:=N) cartBC cartFC 1 1 (fun i j=>by rw [length_cartBC,one_smul]) (fun i j=>by rw [length_cartFC,one_smul]) i i
  convert E using 2 <;>norm_num
lemma length_trace2(N:ℕ):comm (flavorLength N) (oddTrace2 N)=(3:ℂ) • oddTrace2 N:=by
  unfold oddTrace2 opTrace
  apply weight_sum;intro i _
  have E:=weight_mat (N:=N) cartBC (matProduct cartBC cartFC) 1 (1+1)
    (fun i j=>by rw [length_cartBC,one_smul])
    (weight_mat cartBC cartFC 1 1 (fun i j=>by rw [length_cartBC,one_smul]) (fun i j=>by rw [length_cartFC,one_smul])) i i
  convert E using 2 <;>norm_num
lemma weighted_apply{N:ℕ}(A:Op N)(w k:ℂ){v:Mix N}
    (h:comm (flavorLength N) A=w • A)(hv:flavorLength N v=k • v):
    flavorLength N (A v)=(w+k) • A v:=by
  have E:=LinearMap.congr_fun h v
  change flavorLength N (A v)-A (flavorLength N v)=w • A v at E
  rw [hv,map_smul] at E
  rw [add_smul]
  exact sub_eq_iff_eq_add.mp E
lemma length_empty(N:ℕ):flavorLength N (noZ 1)=0:=by
  simp [flavorLength,NB,NF,BA_noZ,FA_noZ,DerivativeFermion.A_vac,LinearMap.sum_apply,Module.End.mul_apply]
theorem actual_oddTraceProduct_physical{N:ℕ}(hN:0<N):oddTraceProduct N∈physicalCut N 5:=by
  refine physicalCut_mem.mpr ⟨?_,oddTraceProduct_constraints hN⟩
  unfold oddTraceProduct
  have E:=weighted_apply (oddTrace2 N) 3 0 (length_trace2 N) (by simpa using length_empty N)
  have J:=weighted_apply (oddTrace1 N) 2 (3+0) (length_trace1 N) E
  convert J using 1 <;>norm_num

#print axioms oddTraceProduct_constraints
#print axioms actual_oddTraceProduct_physical
end AdS5CFT4.SUSY.CompactMixed
