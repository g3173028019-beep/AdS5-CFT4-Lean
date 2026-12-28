import AdS5CFT4.SUSY.LatitudeCount
/-! Local Euclidean D3 in a selected oriented orthonormal spacelike
four-plane of the calibrated ten-dimensional IIB Clifford module.
Here the same four gamma factors previously used in latitude spin
algebra are literal bulk tangent axes, not a new boundary
coordinate. All positive Weyl spinors here are complexified.
For the selfdual two-plane gauge field F=f(e0∧e1+e2∧e3),
the linear gamma contraction is f(U+V). Its kernel is exactly
the + eigenspace of the four-dimensional oriented volume. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.EuD3
open Latitude

def U:M32:=P*Q
def V:M32:=A*B
def J:M32:=U+V
lemma true_volume:H=U*V:=by unfold H U V;noncomm_ring
lemma U_sq:U*U= -(1:M32):=by
 unfold U
 rw [show (P*Q)*(P*Q)=P*(Q*P)*Q by noncomm_ring,lg_anti 1 0 (by decide),mul_neg,neg_mul,
   show P*(P*Q)*Q=(P*P)*(Q*Q) by noncomm_ring,lg_sq 0,lg_sq 1,one_mul]
lemma V_sq:V*V= -(1:M32):=by
 unfold V
 rw [show (A*B)*(A*B)=A*(B*A)*B by noncomm_ring,lg_anti 3 2 (by decide),mul_neg,neg_mul,
   show A*(A*B)*B=(A*A)*(B*B) by noncomm_ring,lg_sq 2,lg_sq 3,one_mul]
lemma UV_comm:U*V=V*U:=by
 unfold U V
 calc
  _=P*(Q*A)*B:=by noncomm_ring
  _= -(P*A*(Q*B)):=by rw [lg_anti 1 2 (by decide)];noncomm_ring
  _=(P*A)*(B*Q):=by rw [lg_anti 1 3 (by decide)];noncomm_ring
  _= -A*(P*B)*Q:=by rw [lg_anti 0 2 (by decide)];noncomm_ring
  _=_:=by rw [lg_anti 0 3 (by decide)];noncomm_ring
lemma J_factor:J=U*(1-H):=by
 rw [true_volume,mul_sub,mul_one,←mul_assoc,U_sq,neg_one_mul,sub_neg_eq_add]
 rfl
lemma J_even:chirality*J=J*chirality:=by
 unfold J U V
 rw [mul_add,even_pair 0 1,even_pair 2 3,add_mul]
lemma JH:J*H= -J:=by
 rw [J_factor,mul_assoc,sub_mul,one_mul,H_sq]
 noncomm_ring
lemma HJ:H*J= -J:=by
 have E:H*U=U*H:=by rw [true_volume,mul_assoc U V U,←UV_comm]
 rw [J_factor,←mul_assoc,E,mul_assoc,mul_sub,H_sq,mul_one]
 noncomm_ring

def jOp:V16→ₗ[ℂ]V16 where
 toFun v:=evenBlock J *ᵥ v
 map_add':=Matrix.mulVec_add _
 map_smul':=Matrix.mulVec_smul _
lemma j_full(v:V16):left (jOp v)=J *ᵥ left v:=(even_action _ J_even _).symm
lemma h_full(v:V16):left (pureH v)=H *ᵥ left v:=(even_action _ H_even _).symm
lemma jH(v:V16):jOp (pureH v)= -jOp v:=by
 apply left_inj_real;rw [j_full,h_full,Matrix.mulVec_mulVec,JH,Matrix.neg_mulVec,left_neg,j_full]
lemma Hj(v:V16):pureH (jOp v)= -jOp v:=by
 apply left_inj_real;rw [h_full,j_full,Matrix.mulVec_mulVec,HJ,Matrix.neg_mulVec,left_neg,j_full]

theorem j_kernel(v:V16):jOp v=0↔pureH v=v:=by
 constructor
 · intro E
   have K:=congrArg (fun x:V16=>left x) E
   rw [j_full,J_factor,←Matrix.mulVec_mulVec] at K
   have W:=congrArg (fun x:V32=>U *ᵥ x) K
   have L:left (0:V16)=0:=by ext i;cases i <;>simp [left]
   rw [L,Matrix.mulVec_zero,Matrix.mulVec_mulVec,U_sq,Matrix.neg_mulVec,Matrix.one_mulVec,
     neg_eq_zero,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero,←h_full] at W
   exact (left_inj_real W).symm
 · intro H
   have E:=congrArg left H
   rw [h_full] at E
   apply left_inj_real
   rw [j_full,J_factor,←Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,E,sub_self,Matrix.mulVec_zero]
   ext i;cases i <;>simp [left]

#print axioms j_kernel
#print axioms jH
#print axioms Hj
end AdS5CFT4.SUSY.IIBSpin.EuD3
