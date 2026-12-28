import AdS5CFT4.Protected.InternalTTChartConnection
/-! True covariant first derivative of the pulled-back complex
Killing form. Its antisymmetry and genuine null contractions
are obtained from the actual Christoffel connection, not from
an abstract harmonic eigenvalue postulate. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm

def crossed(i j:Idx)(y:Chart):ℂ:=zc i y*rot j y-zc j y*rot i y

def dOmega(j i:Idx)(y:Chart):ℂ:=4*invPower 2 y*skew i j+8*invPower 3 y*crossed i j y
def covOmega(L:ℝ)(j i:Idx)(y:Chart):ℂ:=
 partDeriv (omega i) y j-∑a:Idx,gamma L j i a y*omega a y

lemma sum_delta(i:Idx)(f:Idx→ℂ):(∑a:Idx,delta i a*f a)=f i:=by
 rw [sum_eq_single i]
 · simp
 · intro j _ h;simp [delta,Ne.symm h]
 · simp

lemma connection_on_omega(i j:Idx)(y:Chart):
 (∑a:Idx,conn j i a y*omega a y)=
 -8*invPower 3 y*(zc j y*rot i y+zc i y*rot j y):=by
 have E(a:Idx):conn j i a y*omega a y=
 (-8*invPower 3 y)*(zc j y*(delta i a*rot a y)+zc i y*(delta j a*rot a y)-delta i j*(zc a y*rot a y)):=by
   unfold conn omega invPower
   rw [delta_symm j i]
   ring
 simp_rw [E,←mul_sum,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_delta,rot_tangent]
 ring

theorem actual_covOmega{L:ℝ}(hL:0<L)(j i:Idx)(y:Chart):
 covOmega L j i y=dOmega j i y:=by
 unfold covOmega
 simp_rw [actual_gamma hL]
 rw [omega_pd,connection_on_omega]
 unfold dOmega crossed
 ring

lemma dOmega_skew(i j:Idx)(y:Chart):dOmega j i y= -dOmega i j y:=by
 unfold dOmega crossed;rw [skew_swap i j];ring
lemma dOmega_diag(i:Idx)(y:Chart):dOmega i i y=0:=by simp [dOmega,skew_diag,crossed]

lemma crossed_smooth(i j:Idx)(y:Chart):DifferentiableAt ℝ (crossed i j) y:=by
 unfold crossed
 exact ((smooth_zc i y).mul (rot_smooth j y)).sub ((smooth_zc j y).mul (rot_smooth i y))
lemma crossed_pd(i j k:Idx)(y:Chart):
 partDeriv (crossed i j) y k=delta i k*rot j y+zc i y*skew j k-
 delta j k*rot i y-zc j y*skew i k:=by
 unfold crossed
 rw [pd_sub (fun x=>zc i x*rot j x) (fun x=>zc j x*rot i x) y k ((smooth_zc i y).mul (rot_smooth j y)) ((smooth_zc j y).mul (rot_smooth i y)),
  pd_mul (zc i) (rot j) y k (smooth_zc i y) (rot_smooth j y),pd_mul (zc j) (rot i) y k (smooth_zc j y) (rot_smooth i y),
  pd_zc,pd_zc,rot_pd,rot_pd]
 unfold delta
 ring

lemma dOmega_smooth(j i:Idx)(y:Chart):DifferentiableAt ℝ (dOmega j i) y:=by
 unfold dOmega
 exact (((smooth_inv 2 y).const_mul _).mul_const _).add
  (((smooth_inv 3 y).const_mul _).mul (crossed_smooth i j y))

lemma dOmega_pd(j i k:Idx)(y:Chart):
 partDeriv (dOmega j i) y k= -16*zc k y*invPower 3 y*skew i j-
  48*zc k y*invPower 4 y*crossed i j y+
  8*invPower 3 y*(delta i k*rot j y+zc i y*skew j k-delta j k*rot i y-zc j y*skew i k):=by
 unfold dOmega
 rw [pd_add (fun x=>4*invPower 2 x*skew i j) (fun x=>8*invPower 3 x*crossed i j x) y k (((smooth_inv 2 y).const_mul _).mul_const _)
  (((smooth_inv 3 y).const_mul _).mul (crossed_smooth i j y)),
  pd_mul (fun x=>4*invPower 2 x) (fun _=>skew i j) y k ((smooth_inv 2 y).const_mul _) (differentiableAt_const _),
  pd_mul (fun x=>8*invPower 3 x) (crossed i j) y k ((smooth_inv 3 y).const_mul _) (crossed_smooth i j y),
  pd_const _ _ _ _ (smooth_inv 2 y),pd_const _ _ _ _ (smooth_inv 3 y),
  pd_invPower,pd_invPower,crossed_pd]
 have Z:partDeriv (fun _:Chart=>skew i j) y k=0:=by simp [partDeriv]
 rw [Z]
 norm_num
 ring

#print axioms actual_covOmega
#print axioms dOmega_pd
end AdS5CFT4.Protected.KK.InternalTT
