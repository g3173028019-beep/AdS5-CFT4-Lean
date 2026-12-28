import AdS5CFT4.SUSY.CompactMixedFullCartanEval
import AdS5CFT4.SUSY.CompactMixedOddTraceFamily
/-! Exact simultaneous Cartan marker of all one-odd trace creators:
Tr(Ẑ^b Ψ̂) maps to the exterior generator of the centered b-th
power of the centered scalar diagonal. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def meanVec{N:ℕ}(d:Fin N→ℂ):ℂ:=(N:ℂ)⁻¹*∑i,d i
def centerVec{N:ℕ}(d:Fin N→ℂ)(i:Fin N):ℂ:=d i-meanVec d
def tracePowerVec{N:ℕ}(d:Fin N→ℂ)(b:ℕ):Fin N→ℂ:=centerVec (fun i=>centerVec d i^b)
def fullOddTraceRead{N:ℕ}(d:Fin N→ℂ)(b:ℕ):FullCartanOdd N:=
  ExteriorAlgebra.ι ℂ (tracePowerVec d b)

lemma full_mark_TB{N:ℕ}(d:Fin N→ℂ)(v:Mix N):
    fullCartanMark d (TB N v)=(∑i,d i) • fullCartanMark d v:=by
  simp only [TB,LinearMap.sum_apply,map_sum,full_mark_BC,diagScalar,ite_true,←Finset.sum_smul]
lemma full_mark_TF{N:ℕ}(d:Fin N→ℂ)(v:Mix N):
    fullCartanMark d (TF N v)=(∑i:Fin N,χfull i)*fullCartanMark d v:=by
  simp only [TF,LinearMap.sum_apply,map_sum,full_mark_FC,ite_true,←Finset.sum_mul]
lemma full_mark_cartBC{N:ℕ}(d:Fin N→ℂ)(i j:Fin N)(v:Mix N):
    fullCartanMark d (cartBC i j v)=(if i=j then centerVec d i else 0) • fullCartanMark d v:=by
  unfold cartBC
  rw [LinearMap.sub_apply,map_sub,full_mark_BC]
  by_cases E:i=j <;>simp [E,diagScalar,full_mark_TB,LinearMap.smul_apply,map_smul,
    smul_smul,centerVec,meanVec,sub_smul]
lemma full_mark_cartFC_diag{N:ℕ}(d:Fin N→ℂ)(i:Fin N)(v:Mix N):
    fullCartanMark d (cartFC i i v)=
    (χfull i-(N:ℂ)⁻¹ • (∑k:Fin N,χfull k))*fullCartanMark d v:=by
  unfold cartFC
  simp only [ite_true,LinearMap.sub_apply,map_sub,LinearMap.smul_apply,map_smul,full_mark_FC,full_mark_TF,sub_mul,smul_mul_assoc]

lemma full_mark_matProduct{N:ℕ}(d:Fin N→ℂ)(A:Fin N→Fin N→Op N)(i j:Fin N)(v:Mix N):
    fullCartanMark d (matProduct cartBC A i j v)=centerVec d i • fullCartanMark d (A i j v):=by
  simp only [matProduct,LinearMap.sum_apply,Module.End.mul_apply,map_sum,full_mark_cartBC]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk;simp [hk.symm]
  · simp
lemma full_mark_oddMat{N:ℕ}(d:Fin N→ℂ)(b:ℕ)(i:Fin N)(v:Mix N):
    fullCartanMark d (traceOddMat N b i i v)=(centerVec d i)^b •
      ((χfull i-(N:ℂ)⁻¹ • (∑k:Fin N,χfull k))*fullCartanMark d v):=by
  induction b with
  | zero=>simpa [traceOddMat] using full_mark_cartFC_diag d i v
  | succ b ih=>rw [traceOddMat,full_mark_matProduct,ih,smul_smul,pow_succ']
lemma centered_power_expansion{N:ℕ}(d:Fin N→ℂ)(b:ℕ):
    (∑i:Fin N,(centerVec d i)^b • (Pi.single i 1-(N:ℂ)⁻¹ • (∑k:Fin N,Pi.single k 1)))=
    tracePowerVec d b:=by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Pi.single_apply,Finset.sum_ite_eq',
    mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,tracePowerVec,meanVec]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_ite_eq',mul_one]
  rw [←Finset.sum_mul]
  simp [centerVec,meanVec,mul_comm]
theorem full_mark_traceOdd{N:ℕ}(d:Fin N→ℂ)(b:ℕ)(v:Mix N):
    fullCartanMark d (traceOdd N b v)=fullOddTraceRead d b*fullCartanMark d v:=by
  simp only [traceOdd,opTrace,LinearMap.sum_apply,map_sum,full_mark_oddMat,←smul_mul_assoc,←Finset.sum_mul]
  congr 1
  unfold fullOddTraceRead
  rw [←centered_power_expansion]
  simp only [χfull,map_sum,map_smul,map_sub]

def oddReadProduct{N:ℕ}(d:Fin N→ℂ):List ℕ→FullCartanOdd N
  | []=>1
  | k::l=>fullOddTraceRead d k*oddReadProduct d l
theorem actual_full_Cartan_read{N:ℕ}(d:Fin N→ℂ)(l:List ℕ):
    fullCartanMark d (traceOddList N l)=oddReadProduct d l:=by
  induction l with
  | nil=>exact full_mark_vac d
  | cons k l ih=>rw [traceOddList,full_mark_traceOdd,ih,oddReadProduct]

#print axioms full_mark_traceOdd
#print axioms actual_full_Cartan_read
end AdS5CFT4.SUSY.CompactMixed
