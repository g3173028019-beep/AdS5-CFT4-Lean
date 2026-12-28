import AdS5CFT4.SUSY.SchurIIBMajoranaRRDoublet
/-! The flat 4d N=4 SYM latitude Wilson loop supersymmetry uses
the complexified ten-generator Clifford matrices of dimensional
reduction. The 4 boundary gamma directions and six scalar labels
are internal representation data here, not physical extra
spacetime coordinates. Only spatial boundary axes 1,2 enter the
Euclidean circle, so both have positive Clifford square; no
Lorentzian Majorana condition is imposed on the Euclidean seeds.
Physical classical variation input: Semenoff–Young
hep-th/0609158v2 Eqs.12–15 and the Wilson scalar coupling. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

def lg(i:Fin 5):M32:=if i=0 then GA 1 else if i=1 then GA 2 else if i=2 then GS 0 else if i=3 then GS 1 else GS 2
abbrev P:M32:=lg 0
abbrev Q:M32:=lg 1
abbrev A:M32:=lg 2
abbrev B:M32:=lg 3
abbrev C:M32:=lg 4
theorem lg_cliff(i j:Fin 5):lg i*lg j+lg j*lg i=
 (if i=j then (2:ℂ) • (1:M32) else 0):=by
 fin_cases i <;>fin_cases j <;>simp [lg,aCliff,sCliff,crossCliff] <;>rw [add_comm,crossCliff]
lemma lg_sq(i:Fin 5):lg i*lg i=1:=by
 have E:=lg_cliff i i
 rw [if_pos rfl] at E
 ext a b
 have h:=congrArg (fun X:M32=>X a b) E
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at h
 linear_combination h/2
lemma lg_anti(i j:Fin 5)(h:i≠j):lg i*lg j= -(lg j*lg i):=by
 have E:=lg_cliff i j
 rw [if_neg h] at E
 exact eq_neg_of_add_eq_zero_left E
lemma lg_chiral(i:Fin 5):chirality*lg i= -(lg i*chirality):=by
 fin_cases i <;>simp only [lg] 
 · exact chirality_anti10 (Sum.inl 1)
 · exact chirality_anti10 (Sum.inl 2)
 · exact chirality_anti10 (Sum.inr 0)
 · exact chirality_anti10 (Sum.inr 1)
 · exact chirality_anti10 (Sum.inr 2)

def H:M32:=P*Q*A*B
lemma B_H:B*H=Q*P*A:=by
 unfold H
 calc
  _=(B*P)*Q*A*B:=by noncomm_ring
  _= -P*(B*Q)*A*B:=by rw [lg_anti 3 0 (by decide)];noncomm_ring
  _=P*Q*(B*A)*B:=by rw [lg_anti 3 1 (by decide)];noncomm_ring
  _= -(P*Q*A)*(B*B):=by rw [lg_anti 3 2 (by decide)];noncomm_ring
  _=_:=by rw [lg_sq 3,mul_one,show P*Q*A=(P*Q)*A by rfl,lg_anti 0 1 (by decide),neg_mul,neg_neg]
theorem H_sq:H*H=1:=by
 calc
  _=(P*Q*A)*(B*H):=by unfold H;noncomm_ring
  _=P*Q*(A*Q)*P*A:=by rw [B_H];noncomm_ring
  _= -(P*(Q*Q)*A*P*A):=by rw [lg_anti 2 1 (by decide)];noncomm_ring
  _= -(P*(A*P)*A):=by rw [lg_sq 1,mul_one];noncomm_ring
  _=(P*P)*(A*A):=by rw [lg_anti 2 0 (by decide)];noncomm_ring
  _=1:=by rw [lg_sq 0,lg_sq 2,mul_one]
#print axioms lg_cliff
#print axioms lg_chiral
#print axioms H_sq
end AdS5CFT4.SUSY.IIBSpin.Latitude
