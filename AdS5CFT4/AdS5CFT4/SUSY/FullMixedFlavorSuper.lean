import AdS5CFT4.SUSY.FullMixedBilinearSuper
import AdS5CFT4.SUSY.FullMixedGaussWord
/-! Actual finite-color color-singlet global linear
supercharges. The color sum of true oscillator bilinears
forms the graded flavor-matrix algebra on all lengths,
and commutes with the actual gauge Gauss generator.
Any selected physical singleton linear generators can
thus act on the singlet Fock sector with their real parity. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open SL2Finite (Ix)
set_option maxHeartbeats 500000
def flavorE{K L N:ℕ}(a b:Label K L):Op K L N:=∑r:Ix N,bilinear (a,r) (b,r)
theorem actual_flavor_bracket{K L N:ℕ}(a b c d:Label K L):
 flavorE (N:=N) a b*flavorE c d-braid a b c d • (flavorE c d*flavorE a b)=
 (if b=c then flavorE a d else 0)-braid a b c d • (if d=a then flavorE c b else 0):=by
 apply LinearMap.ext;intro w
 unfold flavorE
 simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,LinearMap.sum_apply,map_sum]
 have S:(∑s:Ix N,∑r:Ix N,bilinear (a,r) (b,r) (bilinear (c,s) (d,s) w))=
   ∑r:Ix N,∑s:Ix N,bilinear (a,r) (b,r) (bilinear (c,s) (d,s) w):=Finset.sum_comm
 rw [S]
 simp only [Finset.smul_sum,←Finset.sum_sub_distrib]
 have E(r s:Ix N):bilinear (a,r) (b,r) (bilinear (c,s) (d,s) w)-
    braid a b c d • bilinear (c,s) (d,s) (bilinear (a,r) (b,r) w)=
    δ (b,r) (c,s) • bilinear (a,r) (d,s) w-(braid a b c d*δ (d,s) (a,r)) • bilinear (c,s) (b,r) w:=by
  have T:=LinearMap.congr_fun (actual_superbracket (a,r) (b,r) (c,s) (d,s)) w
  exact T
 simp_rw [E]
 simp only [δ,Prod.mk.injEq,Finset.sum_sub_distrib,←smul_smul,ite_smul,one_smul,zero_smul]
 by_cases B:b=c <;>by_cases A:d=a <;>
  simp only [B,A,true_and,false_and,ite_false,ite_true,zero_smul,smul_zero,sub_zero,zero_sub,
   Finset.sum_const_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,LinearMap.sum_apply,LinearMap.zero_apply,
   ←Finset.smul_sum]
theorem actual_flavor_adjoint{K L N:ℕ}(a b:Label K L):
 Adj (flavorE (N:=N) a b) (flavorE b a):=by
 unfold flavorE bilinear
 apply Adj_sum;intro r _
 exact Adj_mul (mode_adjoint (a,r)) (Adj_symm (mode_adjoint (b,r)))
lemma op_ite_read{K L N:ℕ}(c:Prop)[Decidable c](A:Op K L N)(w:Mix K L N):
 (if c then A else 0) w=if c then A w else 0:=by by_cases h:c <;>simp [h]
lemma op_ite_inner{K L N:ℕ}(c:Prop)[Decidable c](A B:Op K L N)(w:Mix K L N):
 A ((if c then B else 0) w)=if c then A (B w) else 0:=by by_cases h:c <;>simp [h]
lemma op_vec_ite{K L N:ℕ}(c:Prop)[Decidable c](A:Op K L N)(w:Mix K L N):
 A (if c then w else 0)=if c then A w else 0:=by by_cases h:c <;>simp [h]
theorem actual_flavor_G{K L N:ℕ}(a b:Fin N)(c d:Label K L):
 comm (G a b) (flavorE c d)=0:=by
 unfold flavorE
 rw [comm_sumR]
 apply LinearMap.ext;intro w
 have T(i j:Fin N):comm (G a b) (bilinear (c,i,j) (d,i,j)) w=
  (if b=i then create (c,a,j) (remove (d,i,j) w) else 0)-
  (if a=j then create (c,i,b) (remove (d,i,j) w) else 0)+
  (if b=j then create (c,i,j) (remove (d,i,a) w) else 0)-
  (if a=i then create (c,i,j) (remove (d,b,j) w) else 0):=by
  unfold bilinear
  rw [comm_mulR,actual_G_create,actual_G_remove]
  simp only [LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,map_sub,
     op_ite_inner,op_ite_read,op_vec_ite]
  abel
 simp only [LinearMap.sum_apply,Fintype.sum_prod_type,T,Finset.sum_add_distrib,Finset.sum_sub_distrib,LinearMap.zero_apply]
 have A:(∑i:Fin N,∑j:Fin N,if b=i then create (c,a,j) (remove (d,i,j) w) else 0)=
  ∑j:Fin N,create (c,a,j) (remove (d,b,j) w):=by
   rw [Finset.sum_comm];simp [Finset.sum_ite_eq']
 have B:(∑i:Fin N,∑j:Fin N,if a=j then create (c,i,b) (remove (d,i,j) w) else 0)=
  ∑i:Fin N,create (c,i,b) (remove (d,i,a) w):=by simp [Finset.sum_ite_eq']
 have C:(∑i:Fin N,∑j:Fin N,if b=j then create (c,i,j) (remove (d,i,a) w) else 0)=
  ∑i:Fin N,create (c,i,b) (remove (d,i,a) w):=by simp [Finset.sum_ite_eq']
 have D:(∑i:Fin N,∑j:Fin N,if a=i then create (c,i,j) (remove (d,b,j) w) else 0)=
  ∑j:Fin N,create (c,a,j) (remove (d,b,j) w):=by
   rw [Finset.sum_comm];simp [Finset.sum_ite_eq']
 rw [A,B,C,D]
 abel
theorem physical_flavor{K L N:ℕ}(c d:Label K L)(w:Mix K L N)(H:∀a b:Fin N,G a b w=0):
 ∀a b:Fin N,G a b (flavorE c d w)=0:=by
 intro a b
 have E:=LinearMap.congr_fun (actual_flavor_G a b c d) w
 change G a b (flavorE c d w)-flavorE c d (G a b w)=0 at E
 rw [H,map_zero,sub_zero] at E
 exact E
#print axioms actual_flavor_bracket
#print axioms actual_flavor_adjoint
#print axioms physical_flavor
end AdS5CFT4.SUSY.FullMixed
