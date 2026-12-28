import AdS5CFT4.Protected.GiantJoinedExactInteraction
import AdS5CFT4.Protected.GiantJoinedDiagonalSew
/-! Exact readout of the additional original determinant state at a
diagonal heavy matrix with two active colors z_a=1,z_b=2. The
spectator eigenvalues enter only through the genuine inverse trace.
This detects whether an interacting two-state truncation is valid. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Matrix MvPolynomial
open AdS5CFT4.Perturbative
open AdS5CFT4.Protected.SixSinglet (sPair sPair_square pPair_trace)
open scoped Classical
variable {N:ℕ}

lemma diag_pair_state(z:Fin N→ℂ)(a b:Fin N)(ab:a≠b):
 diagonalEval z a b (pairState N)=2*diagDet z:=by
 rw [pairState,map_mul,diagonal_eval_det,pair_trace,AddMonoidHom.map_trace]
 change diagDet z*((diagonalEval z a b).mapMatrix (Xmat N*Xmat N)).trace=_
 rw [map_mul,diagonal_eval_X,sPair_square a b ab,pPair_trace]
 ring

lemma diag_joined_state(z:Fin N→ℂ)(a b:Fin N)(ab:a≠b)(h:∀i,z i≠0)(ha:z a=1)(hb:z b=2):
 diagonalEval z a b (joined N)=(5/2:ℂ)*diagDet z:=by
 unfold joined
 rw [AddMonoidHom.map_trace]
 change ((diagonalEval z a b).mapMatrix (Zmat N*Xmat N*(Zmat N).adjugate*Xmat N)).trace=_
 change ((diagonalEval z a b).mapMatrix (Zmat N*Xmat N*adj N*Xmat N)).trace=_
 simp only [map_mul,diagonal_eval_Z,diagonal_eval_X,diagonal_eval_adj z a b h,
   two_diag_pair_trace _ _ _ _ ab]
 norm_num [ha,hb]
 ring

lemma diag_joined_U(z:Fin N→ℂ)(a b:Fin N)(ab:a≠b)(h:∀i,z i≠0)(ha:z a=1)(hb:z b=2):
 diagonalEval z a b (Zmat N*Zmat N*Xmat N*adj N*Xmat N).trace=(9/2:ℂ)*diagDet z:=by
 rw [AddMonoidHom.map_trace]
 change ((diagonalEval z a b).mapMatrix (Zmat N*Zmat N*Xmat N*adj N*Xmat N)).trace=_
 simp only [map_mul,diagonal_eval_Z,diagonal_eval_X,diagonal_eval_adj z a b h,
   Matrix.diagonal_mul_diagonal,two_diag_pair_trace _ _ _ _ ab]
 norm_num [ha,hb]
 ring

lemma diag_joined_S(z:Fin N→ℂ)(a b:Fin N)(ab:a≠b)(h:∀i,z i≠0)(ha:z a=1)(hb:z b=2):
 diagonalEval z a b (Zmat N*Zmat N*Xmat N*adj N*adj N*Xmat N).trace=
 (17/4:ℂ)*diagDet z^2:=by
 rw [AddMonoidHom.map_trace]
 change ((diagonalEval z a b).mapMatrix (Zmat N*Zmat N*Xmat N*adj N*adj N*Xmat N)).trace=_
 simp only [map_mul,diagonal_eval_Z,diagonal_eval_X,diagonal_eval_adj z a b h]
 rw [Matrix.mul_assoc (_*_*(sPair a b)) _ _,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,
   two_diag_pair_trace _ _ _ _ ab]
 norm_num [ha,hb]
 ring

lemma diag_light_ZXX(z:Fin N→ℂ)(a b:Fin N)(ab:a≠b)(ha:z a=1)(hb:z b=2):
 diagonalEval z a b (Zmat N*Xmat N*Xmat N).trace=3:=by
 rw [AddMonoidHom.map_trace]
 change ((diagonalEval z a b).mapMatrix (Zmat N*Xmat N*Xmat N)).trace=_
 simp only [map_mul,diagonal_eval_Z,diagonal_eval_X]
 have H:=two_diag_pair_trace z (fun _:Fin N=>(1:ℂ)) a b ab
 norm_num [ha,hb,Matrix.diagonal_one] at H
 exact H

lemma diag_spectator(z:Fin N→ℂ)(a b:Fin N)(ab:a≠b)(h:∀i,z i≠0)(ha:z a=1)(hb:z b=2):
 diagonalEval z a b (spectatorJoined N)=diagDet z*((3/2:ℂ)*diagInvSum z-17/4):=by
 have E:=congrArg (diagonalEval z a b) (scaled_spectator N)
 simp only [map_mul,map_sub,diagonal_eval_det,diagonal_adj_trace z a b h,
   diag_joined_U z a b ab h ha hb,diag_joined_S z a b ab h ha hb,diag_light_ZXX z a b ab ha hb] at E
 apply mul_left_cancel₀ (diagonal_det_nonzero z h)
 linear_combination E

theorem actual_diag_joined_energy(z:Fin N→ℂ)(a b:Fin N)(ab:a≠b)(h:∀i,z i≠0)(ha:z a=1)(hb:z b=2):
 diagonalEval z a b (oneLoop (joined N))=
 diagDet z*((N:ℂ)-5/2+3*diagInvSum z):=by
 rw [actual_second_giant_source]
 simp only [map_mul,map_sub,map_add,map_ofNat,map_natCast,map_one,diag_pair_state z a b ab,
   diag_joined_state z a b ab h ha hb,diag_spectator z a b ab h ha hb]
 ring

#print axioms diag_spectator
#print axioms actual_diag_joined_energy
end AdS5CFT4.Protected.GiantLoop
