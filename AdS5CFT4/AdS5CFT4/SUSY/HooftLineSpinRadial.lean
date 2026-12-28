import AdS5CFT4.SUSY.HooftLineSpinMass
/-! Actual unit AdS₂ part of the Weyl-rescaled magnetic line
geometry, ds²=(-dt²+dr²)/r²+dΩ², with coframe dt/r,dr/r.
The gamma basis is the same physical 10d Clifford frame. Spin
connection sign agrees with the independently checked F1
AdS₂ Dirac operator (no F1 RR term is used). -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.HooftSpin
open Dyon AdS5CFT4.SUSY.HooftLine
lemma radial_frame_torsion {r:ℝ}(h:0<r):
 -deriv (fun x:ℝ=>1/x) r+(-1/r)*(1/r)=0:=by
 have D:HasDerivAt (fun x:ℝ=>1/x) (-1/r^2) r:=by
  simpa [div_eq_mul_inv,neg_mul] using (hasDerivAt_inv h.ne')
 rw [D.deriv]
 field_simp [h.ne'] <;>ring
def adsConn(r:ℝ):M32:=(-1/(2*(r:ℂ))) • (T*X)
def adsDirac(r:ℝ)(v vt vr:V32):V32:=
 (-(r:ℂ)) • (T*ᵥ(vt+adsConn r*ᵥv))+(r:ℂ) • (X*ᵥvr)
theorem actual_ads_dirac {r:ℝ}(h:0<r)(v vt vr:V32):
 adsDirac r v vt vr=(-(r:ℂ)) • (T*ᵥvt)+(r:ℂ) • (X*ᵥvr)-(1/2:ℂ) • (X*ᵥv):=by
 have nz:(r:ℂ)≠0:=by exact_mod_cast h.ne'
 have TX:T*(T*X)= -X:=by rw [←mul_assoc,dg_sq 0,if_pos rfl,neg_mul,one_mul]
 unfold adsDirac adsConn
 simp only [Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,TX,Matrix.neg_mulVec,smul_neg,smul_add,smul_smul]
 rw [show -(r:ℂ)*(-1/(2*(r:ℂ)))=1/2 by field_simp [nz]]
 abel
def radFactor(p m u:ℝ)(v d:V32):V32:= -(X*ᵥ(ang p m u v d+yuk p v))
lemma X_ang_anti(p m u:ℝ)(v d:V32):
 ang p m u (X*ᵥv) (X*ᵥd)= -(X*ᵥang p m u v d):=by
 unfold ang
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
  dg_anti 2 1 (by decide),dg_anti 3 1 (by decide),Matrix.neg_mulVec,smul_neg]
 abel
lemma X_yuk_anti(p:ℝ)(v:V32):yuk p (X*ᵥv)= -(X*ᵥyuk p v):=by
 unfold yuk
 rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,dg_anti 4 1 (by decide),Matrix.neg_mulVec,smul_neg]
lemma X_involution(v:V32):X*ᵥ(X*ᵥv)=v:=by
 rw [Matrix.mulVec_mulVec,spaceSq 1 (by decide),Matrix.one_mulVec]
theorem actual_rad_factor_square(p m u:ℝ)(g dg:V32):
 radFactor p m u (-(X*ᵥg)) (-(X*ᵥdg))= -(ang p m u g dg+yuk p g):=by
 have A:ang p m u (-(X*ᵥg)) (-(X*ᵥdg))=X*ᵥang p m u g dg:=by
  rw [←neg_one_smul ℂ (X*ᵥg),←neg_one_smul ℂ (X*ᵥdg),ang_smul,X_ang_anti]
  simp only [smul_neg,neg_smul,one_smul,neg_neg]
 have Y0:yuk p (-(X*ᵥg))=X*ᵥyuk p g:=by
  unfold yuk
  rw [Matrix.mulVec_neg,smul_neg,show H*ᵥ(X*ᵥg)= -(X*ᵥ(H*ᵥg)) by
   rw [Matrix.mulVec_mulVec,dg_anti 4 1 (by decide),Matrix.neg_mulVec,←Matrix.mulVec_mulVec],
   smul_neg,neg_neg,Matrix.mulVec_smul]
 rw [radFactor,A,Y0,←Matrix.mulVec_add,X_involution]
/-- At zero line momentum actual original product Dirac equation
is equivalent to radial first-order evolution with this factor. -/
theorem actual_radial_equation {r:ℝ}(h:0<r)(p m u:ℝ)(v vr vu:V32):
 adsDirac r v 0 vr+ang p m u v vu+yuk p v=0 ↔
 (r:ℂ) • vr=(1/2:ℂ) • v+radFactor p m u v vu:=by
 have inj:Function.Injective (fun w:V32=>X*ᵥw):=by
  intro v w E
  simpa only [X_involution] using congrArg (fun x:V32=>X*ᵥx) E
 rw [←inj.eq_iff,Matrix.mulVec_zero,actual_ads_dirac h,Matrix.mulVec_zero,smul_zero,zero_add]
 simp only [Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul,X_involution,radFactor]
 constructor <;>intro E
 · linear_combination E
 · rw [E];abel
#print axioms radial_frame_torsion
#print axioms actual_ads_dirac
#print axioms actual_rad_factor_square
#print axioms actual_radial_equation
end AdS5CFT4.SUSY.IIBSpin.HooftSpin
