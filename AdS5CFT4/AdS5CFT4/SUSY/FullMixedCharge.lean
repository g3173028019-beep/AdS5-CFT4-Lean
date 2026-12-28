import AdS5CFT4.SUSY.FullMixedGauge
/-! Additive physical Cartan/energy gradings on the entire
finite-color polynomial-exterior Hilbert space: use the
actual oscillator number operators. Any genuine spin-density
selection by degree is then preserved under the complete
finite-color trace splitting/joining vertex. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open SL2Finite (Ix)
set_option maxHeartbeats 400000
def countMode{K L N:ℕ}(c:Label K L):Op K L N:=∑r:Ix N,create (c,r)*remove (c,r)
theorem count_adjoint{K L N:ℕ}(c:Label K L):Adj (countMode (N:=N) c) (countMode c):=by
 unfold countMode
 apply Adj_sum;intro r _
 exact Adj_mul (mode_adjoint (c,r)) (Adj_symm (mode_adjoint (c,r)))
theorem count_create{K L N:ℕ}(c b:Label K L)(r:Ix N):
 comm (countMode c) (create (b,r))=if c=b then create (b,r) else 0:=by
 unfold countMode
 have E(s:Ix N):comm (create (c,s)*remove (c,s)) (create (b,r))=δ (c,s) (b,r) • create (c,s):=actual_bilinear _ _ _ rfl
 simp_rw [comm_sumL,E]
 by_cases h:c=b
 · subst c
   simp only [δ,Prod.mk.injEq,true_and,ite_true,ite_smul,one_smul,zero_smul]
   simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
 · simp [δ,Prod.mk.injEq,h]
theorem count_remove{K L N:ℕ}(c b:Label K L)(r:Ix N):
 comm (countMode c) (remove (b,r))= -(if c=b then remove (b,r) else 0):=by
 have H:=Adj_sub (Adj_mul (count_adjoint (N:=N) c) (mode_adjoint (b,r)))
  (Adj_mul (mode_adjoint (b,r)) (count_adjoint (N:=N) c))
 have J:=Adj_ite (mode_adjoint (b,r)) (c=b)
 rw [←count_create] at J
 have T:=Adj_unique H J
 apply LinearMap.ext;intro w
 have W:=LinearMap.congr_fun T w
 simp only [comm,LinearMap.sub_apply,LinearMap.neg_apply,Module.End.mul_apply] at W ⊢
 rw [←neg_sub,W]
lemma comm_smulL{K L N:ℕ}(A B:Op K L N)(z:ℂ):comm (z • A) B=z • comm A B:=by
 apply LinearMap.ext;intro w
 simp [comm,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,map_smul,smul_sub]
def chargeOp{K L N:ℕ}(q:Label K L→ℂ):Op K L N:=∑a:Label K L,q a • countMode a
theorem charge_create{K L N:ℕ}(q:Label K L→ℂ)(p:MMode K L N):
 comm (chargeOp q) (create p)=q p.1 • create p:=by
 rcases p with ⟨b,r⟩
 unfold chargeOp
 simp_rw [comm_sumL,comm_smulL,count_create]
 simp only [smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
theorem charge_remove{K L N:ℕ}(q:Label K L→ℂ)(p:MMode K L N):
 comm (chargeOp q) (remove p)= -(q p.1) • remove p:=by
 rcases p with ⟨b,r⟩
 unfold chargeOp
 simp_rw [comm_sumL,comm_smulL,count_remove]
 apply LinearMap.ext;intro w
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.neg_apply,smul_neg,←Finset.sum_neg_distrib,smul_ite,smul_zero,LinearMap.zero_apply,apply_ite,Finset.sum_ite_eq',Finset.mem_univ,ite_true,neg_smul]
 have T(d:Label K L):((if d=b then q d • -(remove (b,r):Op K L N) else q d • -0) w)=
   if d=b then -(q b • remove (b,r) w) else 0:=by
  by_cases J:d=b <;>simp [J]
 simp_rw [T]
 simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,LinearMap.smul_apply]
def pairCharge{K L:ℕ}(q:Label K L→ℂ)(u:LPair K L):ℂ:=q u.1+q u.2
theorem charge_ordered{K L N:ℕ}(q:Label K L→ℂ)(u v:Packet K L N):
 comm (chargeOp q) (ordered u v)=(pairCharge q u.1-pairCharge q v.1) • ordered u v:=by
 unfold ordered pairCreate pairRemove
 simp only [comm_mulR,charge_create,charge_remove,first,second,pairCharge]
 apply LinearMap.ext;intro w
 simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,map_add,map_smul]
 module
theorem H_charge{K L N:ℕ}(q:Label K L→ℂ)(h:LPair K L→LPair K L→ℂ)
 (selection:∀a b,pairCharge q a≠pairCharge q b→h a b=0):
 chargeOp (N:=N) q*H h=H h*chargeOp q:=by
 have E:comm (chargeOp (N:=N) q) (H h)=0:=by
  unfold H
  simp_rw [comm_sumR,comm_smulR,charge_ordered,smul_smul]
  apply LinearMap.ext;intro w
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply]
  apply Finset.sum_eq_zero;intro u _
  apply Finset.sum_eq_zero;intro v _
  by_cases T:pairCharge q u.1=pairCharge q v.1
  · simp [T]
  · have R:=selection u.1 v.1 T
    simp [coefficient,R]
 apply LinearMap.ext;intro w
 have J:=LinearMap.congr_fun E w
 change chargeOp q (H h w)-H h (chargeOp q w)=0 at J
 exact sub_eq_zero.mp J
theorem sector_preserved{K L N:ℕ}(q:Label K L→ℂ)(h:LPair K L→LPair K L→ℂ)
 (selection:∀a b,pairCharge q a≠pairCharge q b→h a b=0)(w:Mix K L N)(e:ℂ)
 (E:chargeOp q w=e • w):chargeOp q (H h w)=e • H h w:=by
 have T:=LinearMap.congr_fun (H_charge (N:=N) q h selection) w
 change chargeOp q (H h w)=H h (chargeOp q w) at T
 rw [E,map_smul] at T
 exact T
#print axioms count_create
#print axioms count_remove
#print axioms charge_ordered
#print axioms sector_preserved
end AdS5CFT4.SUSY.FullMixed
