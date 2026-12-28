import AdS5CFT4.SUSY.HooftLineSpinRadial
import AdS5CFT4.SUSY.HooftLineFlatMetric
/-! Direct Weyl check from original flat polar geometry, rather
than declaring the product mass equation to be the starting point.
The actual measured transverse Gram has coframe dr,r du/√w,
2r√w dφ. Its torsion-free connection consists of the sphere pair
and ω_(u r)=du/√w, ω_(φ r)=2√w dφ. In Hermitian Cartan gauge
the original 4d Yukawa coefficient is i p/(2r). -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.HooftSpin
open Dyon AdS5CFT4.SUSY.HooftLine
lemma actual_flat_polar_torsion {u:ℝ}(h:0<u)(q:u<1)(r:ℝ):
 deriv (fun x=>x/spinA u) r-(1/spinA u)=0 ∧
 deriv (fun x=>2*x*spinA u) r-2*spinA u=0 ∧
 deriv (fun x=>2*r*spinA x) u+(1-2*u)*( -r/spinA u)=0:=by
 constructor
 · have D:HasDerivAt (fun x:ℝ=>x/spinA u) (1/spinA u) r:=
     (hasDerivAt_id r).div_const (spinA u)
   rw [D.deriv];ring
 constructor
 · have D:HasDerivAt (fun x:ℝ=>2*x*spinA u) (2*1*spinA u) r:=
     ((hasDerivAt_id r).const_mul 2).mul_const (spinA u)
   rw [D.deriv];ring
 · rw [((spinA_deriv h q).const_mul (2*r)).deriv,spinB]
   field_simp [(spinA_pos h q).ne'];ring
def flatConnU(u:ℝ):M32:=(1/(2*(spinA u:ℂ))) • (Y*X)
def flatConnPhi(u:ℝ):M32:=(spinA u:ℂ) • (Z*X)+spinConn u
def flatAngularExtra(r u:ℝ):M32:=
 ((spinA u:ℂ)/(r:ℂ)) • (Y*flatConnU u)+
 (1/(2*(r:ℂ)*(spinA u:ℂ))) • (Z*((spinA u:ℂ) • (Z*X)))
theorem actual_extra_connection {r u:ℝ}(hr:0<r)(h:0<u)(q:u<1):
 flatAngularExtra r u=(1/(r:ℂ)) • X:=by
 have A:(spinA u:ℂ)≠0:=by exact_mod_cast (spinA_pos h q).ne'
 have R:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
 unfold flatAngularExtra flatConnU
 simp only [mul_smul_comm,←mul_assoc,spaceSq 2 (by decide),spaceSq 3 (by decide),one_mul,smul_smul]
 rw [←add_smul]
 congr 1
 field_simp [A,R] <;>ring
def flatDirac(p m r u:ℝ)(v vt vr vu:V32):V32:=
 -(T*ᵥvt)+X*ᵥvr+(1/(r:ℂ)) • (X*ᵥv)+
 (1/(r:ℂ)) • (ang p m u v vu+yuk p v)
lemma flat_scale_deriv {r:ℝ}(h:0<r):
 HasDerivAt (fun x:ℝ=>x^(-3/2:ℝ)) ((-3/2)*r^(-5/2:ℝ)) r:=by
 convert Real.hasDerivAt_rpow_const (Or.inl h.ne') using 1 <;>norm_num
theorem actual_flat_Weyl_jet(p m u:ℝ){r:ℝ}(hr:0<r)(v vt vr vu:V32):
 let a:ℂ:=((r^(-3/2:ℝ):ℝ):ℂ)
 let b:ℂ:=((r^(-5/2:ℝ):ℝ):ℂ)
 flatDirac p m r u (a • v) (a • vt) (a • vr+((-3/2:ℂ)*b) • v) (a • vu)=
 b • (adsDirac r v vt vr+ang p m u v vu+yuk p v):=by
 dsimp only
 have nz:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
 have E:r^(-5/2:ℝ)*r=r^(-3/2:ℝ):=by rw [←Real.rpow_add_one hr.ne'];norm_num
 have EC:=congrArg Complex.ofReal E
 simp only [Complex.ofReal_mul] at EC
 have Y0:yuk p (((r^(-3/2:ℝ):ℝ):ℂ) • v)=((r^(-3/2:ℝ):ℝ):ℂ) • yuk p v:=by
  unfold yuk
  rw [Matrix.mulVec_smul,smul_smul,smul_smul,mul_comm]
 rw [flatDirac,actual_ads_dirac hr,ang_smul,Y0,←smul_add]
 simp only [Matrix.mulVec_smul,Matrix.mulVec_add,smul_add,smul_sub,smul_smul,smul_neg]
 rw [←EC]
 have H:(1/(r:ℂ))*(((r^(-5/2:ℝ):ℝ):ℂ)*(r:ℂ))=((r^(-5/2:ℝ):ℝ):ℂ):=by field_simp [nz]
 rw [H]
 module
#print axioms actual_flat_polar_torsion
#print axioms actual_extra_connection
#print axioms flat_scale_deriv
#print axioms actual_flat_Weyl_jet
end AdS5CFT4.SUSY.IIBSpin.HooftSpin
