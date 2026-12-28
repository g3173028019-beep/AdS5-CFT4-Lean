import AdS5CFT4.Localization.JacobiRankCertificate
/-! # The literal scalar denominator and its two ordinary source derivatives -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.JacobiRank

def normInv(n:ℕ)(t:ℝ):ℝ:=(t-1)⁻¹*((1+t)^(2*n+1))⁻¹
def delta(n:ℕ)(t:ℝ):ℝ:=1/(t-1)+(2*n+1:ℝ)/(t+1)
def delta1(n:ℕ)(t:ℝ):ℝ:= -1/(t-1)^2-(2*n+1:ℝ)/(t+1)^2

theorem normInv_D(n:ℕ){t:ℝ}(T:0<t)(H:t≠1):
    HasDerivAt (normInv n) (-delta n t*normInv n t) t:=by
  have N:t-1≠0:=sub_ne_zero.mpr H
  have S:1+t≠0:=by positivity
  have U:HasDerivAt (fun x:ℝ↦x-1) 1 t:=by simpa using (hasDerivAt_id' t).sub_const 1
  have V:HasDerivAt (fun x:ℝ↦1+x) 1 t:=by simpa [add_comm] using (hasDerivAt_id' t).const_add 1
  have I:=U.inv N
  have J:HasDerivAt (fun x:ℝ↦((1+x)^(2*n+1))⁻¹)
      (-(2*n+1:ℝ)*((1+t)^(2*n+2))⁻¹) t:=by
    have K:HasDerivAt (fun x:ℝ↦(1+x)^(2*n+1))
        ((2*n+1:ℝ)*(1+t)^(2*n)) t:=by
      convert V.pow (2*n+1) using 1 <;> push_cast <;> ring
    apply (K.inv (pow_ne_zero _ S)).congr_deriv
    rw [show 2*n+2=2*n+1+1 by omega,pow_succ,pow_succ]
    field_simp [S,pow_ne_zero _ S] <;>ring

  unfold normInv delta
  apply (I.mul J).congr_deriv
  simp only [Pi.inv_apply]
  rw [show 2*n+2=(2*n+1)+1 by omega,pow_succ]
  field_simp [N,S,pow_ne_zero _ S] <;>ring

theorem delta_D(n:ℕ){t:ℝ}(T:0<t)(H:t≠1):HasDerivAt (delta n) (delta1 n t) t:=by
  have U:HasDerivAt (fun x:ℝ↦x-1) 1 t:=by simpa using (hasDerivAt_id' t).sub_const 1
  have V:HasDerivAt (fun x:ℝ↦x+1) 1 t:=(hasDerivAt_id' t).add_const 1
  unfold delta delta1
  apply (((hasDerivAt_const t (1:ℝ)).fun_div U (sub_ne_zero.mpr H)).add
    ((hasDerivAt_const t (2*n+1:ℝ)).fun_div V (by positivity))).congr_deriv
  ring

theorem norm_plus(n:ℕ){t:ℝ}(T:0<t):
    normInv (n+1) t=normInv n t/(t+1)^2:=by
  unfold normInv
  rw [show 2*(n+1)+1=(2*n+1)+2 by omega,pow_add,add_comm t 1]
  field_simp [show 1+t≠0 by positivity,pow_ne_zero _ (show 1+t≠0 by positivity)] <;>ring

theorem norm_minus(n:ℕ){t:ℝ}(T:0<t):
    normInv n t=normInv (n+1) t*(t+1)^2:=by
  rw [norm_plus n T]
  field_simp [show t+1≠0 by positivity]

theorem delta_scaled(n:ℕ){t:ℝ}(T:0<t)(H:t≠1):
    q t*delta n t=(t-1)*(t+1)*deltaN (n:ℝ) t:=by
  unfold q delta deltaN
  field_simp [sub_ne_zero.mpr H,show t+1≠0 by positivity] <;>ring

theorem delta2_scaled(n:ℕ){t:ℝ}(T:0<t)(H:t≠1):
    q t*((delta n t)^2-delta1 n t)=
      (deltaN (n:ℝ) t)^2+(t+1)^2+(2*n+1:ℝ)*(t-1)^2:=by
  unfold delta delta1 q deltaN
  field_simp [sub_ne_zero.mpr H,show t+1≠0 by positivity] <;>ring

#print axioms normInv_D
#print axioms delta_D
#print axioms delta2_scaled
end AdS5CFT4.Localization.JacobiRank
