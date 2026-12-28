import AdS5CFT4.Gauge.RNDiracReduction
import Mathlib.Analysis.Calculus.Deriv.Star
/-! Actual conserved radial Dirac flux for a real-frequency
helicity spinor on the charged throat, including Pauli coupling.
The indefinite current is a true Lorentzian spinor bilinear,
not the positive Euclidean norm. On the original 2-component
first-order row it is a genuine derivative identity. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Complex Matrix
def fluxBilinear(u:V2):ℂ:=star (u 0)*u 1+star (u 1)*u 0
def radialFlux(ell b z:ℝ)(u:V2):ℂ:= -((ell*b^3/z:ℝ):ℂ)*fluxBilinear u
theorem actual_indicial_rows(M Q K:ℝ)(u:V2):
    (indicial M Q K*ᵥu) 0=(M:ℂ)*u 0+I*((Q:ℂ)-K)*u 1 ∧
    (indicial M Q K*ᵥu) 1=I*((Q:ℂ)+K)*u 0-(M:ℂ)*u 1:=by
  constructor <;>norm_num [indicial,mulVec,dotProduct,Fin.sum_univ_two] <;>ring
def radialODE(ell b z e m q p ω k:ℝ)(s:Fin 2)(u du:V2):V2:=
  ((z/ell:ℝ):ℂ) • (radial2*ᵥdu)+reducedMat ell b z e m q p 0 ω k s*ᵥu
theorem actual_ode_equiv {ell b z:ℝ}(ep:0<ell)(bp:0<b)(zp:0<z)
    (e m q p ω k:ℝ)(s:Fin 2)(u du:V2):
    radialODE ell b z e m q p ω k s u du=0↔
      (z:ℂ) • du=(1/2:ℂ) • u+
        indicial (physicalM ell m) (physicalQ e q z ω) (physicalK ell b e p k s)*ᵥu:=by
  have L:(ell:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ep.ne'
  have T:=congrArg (fun M:M2=>M*ᵥu) (normalize_reduced (z:=z) ep bp e m q p 0 ω k s)
  simp only [Matrix.smul_mulVec,←Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,zero_sub] at T
  have R:(ell:ℂ) • (radial2*ᵥradialODE ell b z e m q p ω k s u du)=
      (z:ℂ) • du-((1/2:ℂ) • u+indicial (physicalM ell m) (physicalQ e q z ω) (physicalK ell b e p k s)*ᵥu):=by
    unfold radialODE
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,radial2_square,Matrix.one_mulVec,smul_add,smul_smul,T]
    push_cast
    rw [mul_div_cancel₀ _ L,neg_smul]
    abel
  constructor
  · intro E
    rw [E,Matrix.mulVec_zero,smul_zero] at R
    exact sub_eq_zero.mp R.symm
  · intro E
    rw [E,sub_self] at R
    have S:radial2*ᵥradialODE ell b z e m q p ω k s u du=0:=(smul_eq_zero.mp R).resolve_left L
    have A:=congrArg (fun x:V2=>radial2*ᵥx) S
    rw [Matrix.mulVec_mulVec,radial2_square,Matrix.one_mulVec,Matrix.mulVec_zero] at A
    exact A
theorem flux_bilinear_jet {z:ℝ}(zp:0<z)(M Q K:ℝ)(u du:ℝ→V2)
    (D:∀i:Fin 2,HasDerivAt (fun r=>u r i) (du z i) z)
    (Eq:(z:ℂ) • du z=(1/2:ℂ) • u z+indicial M Q K*ᵥu z):
    HasDerivAt (fun r=>fluxBilinear (u r)) (fluxBilinear (u z)/(z:ℂ)) z:=by
  have Z:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr zp.ne'
  have R:=actual_indicial_rows M Q K (u z)
  have E0:=congrFun Eq 0
  have E1:=congrFun Eq 1
  change (z:ℂ)*du z 0=(1/2:ℂ)*u z 0+(indicial M Q K*ᵥu z) 0 at E0
  change (z:ℂ)*du z 1=(1/2:ℂ)*u z 1+(indicial M Q K*ᵥu z) 1 at E1
  rw [R.1] at E0
  rw [R.2] at E1
  have A:du z 0=((1/2+(M:ℂ))*u z 0+I*((Q:ℂ)-K)*u z 1)/(z:ℂ):=by
    apply (eq_div_iff Z).2;linear_combination E0
  have B:du z 1=(I*((Q:ℂ)+K)*u z 0+(1/2-(M:ℂ))*u z 1)/(z:ℂ):=by
    apply (eq_div_iff Z).2;linear_combination E1
  unfold fluxBilinear
  apply (((D 0).star.fun_mul (D 1)).fun_add ((D 1).star.fun_mul (D 0))).congr_deriv
  rw [A,B]
  simp [Complex.conj_I,map_div,map_add,map_sub,map_mul]
  field_simp [Z];ring
theorem actual_flux_conserved {ell b z:ℝ}(ep:0<ell)(bp:0<b)(zp:0<z)(e m q p ω k:ℝ)(s:Fin 2)
    (u du:ℝ→V2)(D:∀i:Fin 2,HasDerivAt (fun r=>u r i) (du z i) z)
    (Eq:radialODE ell b z e m q p ω k s (u z) (du z)=0):
    HasDerivAt (fun r=>radialFlux ell b r (u r)) 0 z:=by
  have E:=(actual_ode_equiv ep bp zp e m q p ω k s _ _).1 Eq
  have F:=flux_bilinear_jet zp _ _ _ u du D E
  have Z:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr zp.ne'
  unfold radialFlux
  have R:HasDerivAt (fun r:ℝ=>-((ell*b^3/r:ℝ):ℂ)) ((ell:ℂ)*(b:ℂ)^3/(z:ℂ)^2) z:=by
    apply ((((hasDerivAt_const z (ell*b^3)).div (hasDerivAt_id' z) zp.ne').ofReal_comp).neg).congr_deriv
    push_cast;ring
  apply (R.fun_mul F).congr_deriv
  push_cast
  field_simp [Z];ring
#print axioms actual_ode_equiv
#print axioms flux_bilinear_jet
#print axioms actual_flux_conserved
end AdS5CFT4.Gauge.RNDirac
