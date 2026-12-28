import AdS5CFT4.SUSY.AdSKosmannConnection
import AdS5CFT4.SUSY.SchurIIBKillingWave
/-! Literal directional derivatives of the original KSE wave and of
the covector appearing in the Kosmann gradient. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
def point(x:Boundary)(z:ℝ):XVec:=Fin.lastCases z x
def xPart(X:XVec):Boundary:=fun i=>X i.castSucc
lemma point_rad(x:Boundary)(z:ℝ):point x z rid=z:=rfl
lemma point_x(x:Boundary)(z:ℝ)(i:Fin 4):point x z i.castSucc=x i:=by rw [point, Fin.lastCases_castSucc]
lemma bx_add_smul(x y:Boundary)(a:V4)(t:ℝ):bx (x+t • y) a=bx x a+t • bx y a:=by
 unfold bx
 simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,Finset.sum_add_distrib,
       Finset.smul_sum,smul_smul]
lemma actual_lower_jet {L z:ℝ}(hz:z≠0)(X:XVec)(J:JMat)(a b:Fin 5)
 (f:ℝ→ℝ)(hf:f 0=X b)(h:HasDerivAt f (J a b) 0):
 HasDerivAt (fun t:ℝ=>L/(z+t*de a rid)*η b*f t)
   (dxLower L z X J a b) 0:=by
 have T:HasDerivAt (fun t:ℝ=>z+t*de a rid) (de a rid) 0:=by
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (de a rid)).const_add z)
 have F:HasDerivAt (fun t:ℝ=>L/(z+t*de a rid)) (-L*de a rid/z^2) 0:=by
  convert (hasDerivAt_const (0:ℝ) L).div T (by simpa using hz) using 1 <;> simp <;> ring
 convert (F.mul_const (η b)).mul h using 1 <;> simp [dxLower,hf] <;> ring
def waveDirection(a b:V4)(x:Boundary)(z:ℝ)(X:XVec):V4:=
 X rid • dRad a b x z+(z^(-1/2:ℝ):ℝ) • bx (xPart X) a
theorem actual_wave_direction(a b:V4)(x:Boundary){z:ℝ}(hz:0<z)(X:XVec):
 HasDerivAt (fun t:ℝ=>wave a b (x+t • xPart X) (z+t*X rid))
   (waveDirection a b x z X) 0:=by
 have T:HasDerivAt (fun t:ℝ=>z+t*X rid) (X rid) 0:=by
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (X rid)).const_add z)
 have D(q:ℝ):HasDerivAt (fun t:ℝ=>(z+t*X rid)^q) (X rid*q*z^(q-1)) 0:=by
  have E:z+0*X rid≠0:=by simpa using hz.ne'
  convert T.rpow_const (p:=q) (Or.inl E) using 1 <;>simp <;>ring
 have A:HasDerivAt (fun t:ℝ=>b+bx (x+t • xPart X) a) (bx (xPart X) a) 0:=by
  have E:(fun t:ℝ=>b+bx (x+t • xPart X) a)=(fun t:ℝ=>(b+bx x a)+t • bx (xPart X) a):=by
   funext t;rw [bx_add_smul,add_assoc]
  rw [E]
  have H:HasDerivAt (fun t:ℝ=>t • bx (xPart X) a) (bx (xPart X) a) 0:=by
   simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const (bx (xPart X) a)
  exact H.const_add (b+bx x a)
 unfold waveDirection wave dRad
 convert (((D (1/2)).smul_const a).add ((D (-1/2)).smul A)) using 1
 simp only [zero_mul,add_zero,zero_smul,add_zero,smul_smul,smul_add]
 module
def actualLie(L z:ℝ)(X:XVec)(J:JMat)(v dv:V4):V4:=
 dv+xConn z X *ᵥ v+covSpin L z X J *ᵥ v
theorem actualLie_read {L z:ℝ}(hL:0<L)(hz:0<z)(X:XVec)(J:JMat)(v dv:V4):
 actualLie L z X J v dv=dv+coordSpin J *ᵥ v:=by
 unfold actualLie
 rw [add_assoc,←Matrix.add_mulVec,spin_connection_cancel hL.ne' hz.ne']
theorem killing_read {L z:ℝ}(hL:0<L)(hz:0<z)(X:XVec)(J:JMat)(a b:Fin 5):
 covX L z X J a b+covX L z X J b a =
 η b*J a b+η a*J b a-2*η b*de a b*X rid/z:=by
 rw [actual_cov_read hL.ne' hz.ne',actual_cov_read hL.ne' hz.ne']
 have H:η b*de a b=η a*de b a:=by
  by_cases E:a=b
  · subst b;rfl
  · simp [de,E,Ne.symm E]
 linear_combination (X rid/z)*H
#print axioms actual_lower_jet
#print axioms actual_wave_direction
#print axioms actualLie_read
#print axioms killing_read
end AdS5CFT4.SUSY.IIBSpin.Kosmann
