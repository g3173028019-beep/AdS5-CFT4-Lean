import AdS5CFT4.Protected.GlobalTwoFormCoexactHodge
import AdS5CFT4.Protected.GlobalTwoFormRadial
/-! Actual regular selected radial ground for every positive
angular curl p=n+2 and mass m. The three original first-order
equations, with the constrained time slot fixed, hold at
frequency m+p. This is not a complete high-radial spectrum. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm.Coexact
open Real Complex Finset
open AdS5CFT4.Protected.GlobalTwoForm
open AdS5CFT4.Protected.KK.ThreeForm (Slot)
def radial(p m:ℕ)(r:ℝ):ℝ:=Real.sin r^p*Real.cos r^m
def radialDer(p m:ℕ)(r:ℝ):ℝ:=((p:ℝ)/bScale r-m*bScale r)*radial p m r
def omega(p m:ℕ):ℝ:=(p:ℝ)+m
def F(p m:ℕ)(r:ℝ):ℂ:= -I*(radial p m r:ℂ)
def G(p m:ℕ)(r:ℝ):ℂ:= -(radial p m r:ℂ)/(bScale r:ℂ)
def H(p m:ℕ)(r:ℝ):ℂ:=radial p m r

theorem actual_higher_radial_deriv(p m:ℕ)(r:ℝ)(P:0<p)(M:0<m)(A:0<r)(B:r<π/2):
 HasDerivAt (radial p m) (radialDer p m r) r:=by
 obtain ⟨i,rfl⟩:∃i,p=i+1:=⟨p-1,by omega⟩
 obtain ⟨j,rfl⟩:∃j,m=j+1:=⟨m-1,by omega⟩
 have D:=((Real.hasDerivAt_sin r).pow (i+1)).mul ((Real.hasDerivAt_cos r).pow (j+1))
 have E:HasDerivAt (radial (i+1) (j+1)) _ r:=D
 convert E using 1
 unfold radialDer radial bScale
 simp only [Nat.add_one_sub_one,Nat.cast_succ,Pi.pow_apply]
 rw [pow_succ (Real.sin r) i,pow_succ (Real.cos r) j]
 generalize Real.sin r^i=s
 generalize Real.cos r^j=c
 field_simp [(cos_positive r A B).ne',(sin_positive r A B).ne']
 ring

theorem twoAll_scale(Y:Fin 3→ℂ)(k f g h:ℂ)(J:Slot):
 twoAll Y (k*f) (k*g) (k*h) J=k*twoAll Y f g h J:=by
 unfold twoAll
 rw [mul_sum]
 apply sum_congr rfl;intro i _
 unfold twoAlong;split_ifs <;>ring

theorem higher_algebraic(a b p m h:ℝ)(A:0<a)(B:0<b)(metric:a^2=1+b^2)
 (Y:Fin 3→ℂ)(J:Slot):
 let f:ℂ:= -I*(h:ℂ)
 let g:ℂ:= -(h:ℂ)/(b:ℂ)
 let dh:ℂ:=((p/b-m*b)*h:ℝ)
 let w:ℂ:=(p+m:ℝ)
 star a b (threeAll Y (I*w*g+I*dh) (I*w*h+(p:ℂ)*f) (dh+(p:ℂ)*g)) J=
 I*(m:ℂ)*twoAll Y f g h J:=by
 dsimp
 rw [actual_coexact_hodge a b A B,←twoAll_scale]
 have X:(a:ℂ)^2=1+(b:ℂ)^2:=by exact_mod_cast metric
 have N:(a:ℂ)≠0:=by exact_mod_cast A.ne'
 have K:(b:ℂ)≠0:=by exact_mod_cast B.ne'
 congr 1
 all_goals push_cast <;>field_simp [N,K] <;>ring_nf <;>simp [Complex.I_sq,X] <;>ring

theorem actual_higher_mode_row(p m:ℕ)(r:ℝ)(A:0<r)(B:r<π/2)(Y:Fin 3→ℂ)(J:Slot):
 star (aScale r) (bScale r)
   (threeAll Y (I*(omega p m:ℂ)*G p m r+I*(radialDer p m r:ℂ))
    (I*(omega p m:ℂ)*H p m r+(p:ℂ)*F p m r)
    ((radialDer p m r:ℂ)+(p:ℂ)*G p m r)) J=
 I*(m:ℂ)*twoAll Y (F p m r) (G p m r) (H p m r) J:=by
 simpa [omega,F,G,H,radialDer] using
 higher_algebraic (aScale r) (bScale r) (p:ℝ) (m:ℝ) (radial p m r)
  (a_positive r A B) (b_positive r A B) (original_metric_identity r A B) Y J

#print axioms actual_higher_radial_deriv
#print axioms actual_higher_mode_row
end AdS5CFT4.Protected.GlobalTwoForm.Coexact
