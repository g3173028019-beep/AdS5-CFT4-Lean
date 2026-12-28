import AdS5CFT4.Localization.MixedColorRawForm
/-! # Actual arbitrary-charge trace and multi-trace polarizations
The starting covariant form is the ordered trace of the product of
traceless matrices. Its infinitesimal color Ward follows from the
literal product derivation of a matrix commutator and trace cyclicity.
Symmetrization and disjoint products then yield actual all-charge
finite-color BPS trace tensors without assumptions about trace labels.
-/
noncomputable section
open Complex Finset Matrix
namespace AdS5CFT4.Localization.MixedColor

def centerFree(N:ℕ):M N→ₗ[ℂ]M N where
  toFun X:=X-(X.trace/(N:ℂ)) • (1:M N)
  map_add' X Y:=by
    simp only [Matrix.trace_add,add_div,add_smul]
    abel
  map_smul' c X:=by
    simp only [Matrix.trace_smul,smul_eq_mul,RingHom.id_apply,mul_div_assoc,smul_sub,smul_smul]

theorem br_trace{N:ℕ}(A B:M N):(br A B).trace=0:=by
  unfold br
  rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

theorem centerFree_one{N:ℕ}(N0:0<N):centerFree N (1:M N)=0:=by
  have H:(N:ℂ)≠0:=by exact_mod_cast N0.ne'
  change 1-((1:M N).trace/(N:ℂ)) • (1:M N)=0
  simp [H]

theorem centerFree_br{N:ℕ}(A B:M N):centerFree N (br A B)=br A (centerFree N B):=by
  change br A B-((br A B).trace/(N:ℂ)) • (1:M N)=br A (B-(B.trace/(N:ℂ)) • (1:M N))
  rw [br_trace]
  simp only [zero_div,zero_smul,sub_zero,br,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.one_mul]
  abel

theorem centerFree_modify{N p:ℕ}(A:M N)(k:Fin p)(v:Fin p→M N):
    (fun i↦centerFree N (modify A k v i))=modify A k (fun i↦centerFree N (v i)):=by
  funext j
  by_cases H:j=k
  · subst j
    simp [modify,centerFree_br]
  · simp [modify,H]

def prodMat{N p:ℕ}(v:Fin p→M N):M N:=(List.ofFn v).prod

theorem prodMat_succ{N p:ℕ}(v:Fin (p+1)→M N):prodMat v=v 0*prodMat (fun j:Fin p↦v j.succ):=by
  simp [prodMat,List.ofFn_succ]

theorem head_modify{N p:ℕ}(A:M N)(v:Fin (p+1)→M N):
    prodMat (modify A 0 v)=br A (v 0)*prodMat (fun j:Fin p↦v j.succ):=by
  rw [prodMat_succ]
  simp only [modify,Function.update_self]
  congr 1

theorem tail_modify{N p:ℕ}(A:M N)(v:Fin (p+1)→M N)(k:Fin p):
    prodMat (modify A k.succ v)=v 0*prodMat (modify A k (fun j:Fin p↦v j.succ)):=by
  rw [prodMat_succ]
  have E:modify A k.succ v 0=v 0:=by
    exact Function.update_of_ne (Ne.symm (Fin.succ_ne_zero k)) _ _
  have T:(fun j:Fin p↦modify A k.succ v j.succ)=modify A k (fun j:Fin p↦v j.succ):=by
    funext j
    by_cases H:j=k
    · subst j
      simp [modify]
    · have J:j.succ≠k.succ:=by simpa using H
      simp [modify,H,J]
  rw [E,T]

theorem actual_product_Ward{N:ℕ}(p:ℕ)(A:M N)(v:Fin p→M N):
    (∑k:Fin p,prodMat (modify A k v))=br A (prodMat v):=by
  induction p with
  | zero=>simp [prodMat,br]
  | succ p ih=>
    rw [Fin.sum_univ_succ,head_modify]
    simp_rw [tail_modify]
    rw [←mul_sum,ih,prodMat_succ]
    unfold br
    noncomm_ring

def rawTraceTensor(N p:ℕ):Tensor N (Fin p):=
  (Matrix.traceLinearMap (α:=ℂ) (n:=Fin N) (R:=ℂ)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ p (M N)).compLinearMap (fun _↦centerFree N))

theorem rawTrace_read{N p:ℕ}(v:Fin p→M N):
    rawTraceTensor N p v=(prodMat (fun i↦centerFree N (v i))).trace:=by
  simp [rawTraceTensor,MultilinearMap.mkPiAlgebraFin_apply,prodMat]

def rawTrace{N:ℕ}(N0:0<N)(p:ℕ):RawForm N (Fin p) where
  read:=rawTraceTensor N p
  gauge:=by
    intro A v
    simp_rw [rawTrace_read,centerFree_modify]
    rw [←Matrix.trace_sum,actual_product_Ward p,br_trace]
  neutral:=by
    intro v k
    change rawTraceTensor N p (Function.update v k 1)=0
    unfold rawTraceTensor
    rw [LinearMap.compMultilinearMap_apply,MultilinearMap.compLinearMap_apply]
    have H:(fun i↦centerFree N (Function.update v k (1:M N) i))=
      Function.update (fun i↦centerFree N (v i)) k 0:=by
      funext i
      by_cases I:i=k
      · subst i;simp [centerFree_one N0]
      · simp [I]
    rw [H,MultilinearMap.map_update_zero,map_zero]

def singleTrace{N:ℕ}(N0:0<N)(p:ℕ):Form N (Fin p):=symmetrized (rawTrace N0 p)
def doubleTrace{N:ℕ}(N0:0<N)(p q:ℕ):Form N (Fin p⊕Fin q):=
  symmetrized (disjointForm (rawTrace N0 p) (rawTrace N0 q))

theorem actual_double_trace_color{N:ℕ}(N0:0<N)(p q:ℕ){k l:Fin p⊕Fin q}(KL:k≠l):
    (((p+q-1:ℕ):ℂ))*H1 (doubleTrace N0 p q) (doubleTrace N0 p q) k l=
      (N:ℂ)*innerColor (doubleTrace N0 p q) (doubleTrace N0 p q):=by
  simpa using original_pair_Casimir (doubleTrace N0 p q) (doubleTrace N0 p q) KL

#print axioms actual_product_Ward
#print axioms rawTrace
#print axioms actual_double_trace_color
end AdS5CFT4.Localization.MixedColor
