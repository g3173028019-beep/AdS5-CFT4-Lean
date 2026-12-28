import AdS5CFT4.SUSY.IIBTauSuperpartnerDirac
import AdS5CFT4.SUSY.IIBTauSuperpartnerConnection
/-! An explicit source-free UV scalar profile δτ proportional
to z^4 in the physical Poincare chart (not an IR-normalizable
global solution). Its P-frame gradient and covariant Hessian
are measured by the actual radial inverse vielbein and spin/
vector connection. The Poincare supercharge on this fluctuation
generates a genuine light dilatino z^(7/2) branch. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin
set_option backward.isDefEq.respectTransparency false
def tauProfile(z:ℝ):ℝ:=z^4
def radialPReal(L z:ℝ)(i:Fin 5):ℝ:=if i=rid then 4*z^4/L else 0
def radialP(L z:ℝ)(i:Fin 5):ℂ:=(radialPReal L z i:ℂ)
def radialDPReal(L z:ℝ)(i j:Fin 5):ℝ:=if i=rid∧j=rid then 16*z^3/L else 0
def radialDP(L z:ℝ)(i j:Fin 5):ℂ:=(radialDPReal L z i j:ℂ)
lemma profile_deriv(z:ℝ):HasDerivAt tauProfile (4*z^3) z:=by
 unfold tauProfile
 convert hasDerivAt_pow 4 z using 1 <;>norm_num
lemma profile_curv(z:ℝ):HasDerivAt (fun t:ℝ=>4*t^3) (12*z^2) z:=by
 convert (hasDerivAt_pow 3 z).const_mul 4 using 1 <;>ring
theorem actual_massless_radial(z:ℝ)(hz:0<z):
 12*z^2-3/z*(4*z^3)=0:=by field_simp [hz.ne'];ring
theorem actual_frame_gradient(L z:ℝ)(i:Fin 5):
 radialPReal L z i=(z/L)*(if i=rid then 4*z^3 else 0):=by
 unfold radialPReal
 by_cases E:i=rid <;>simp [E] <;>ring
theorem actual_gradient_deriv(L z:ℝ)(j:Fin 5):
 HasDerivAt (fun t:ℝ=>radialPReal L t j) (radialDPReal L z rid j) z:=by
 by_cases E:j=rid
 · subst j
   convert ((hasDerivAt_pow 4 z).const_mul 4).div_const L using 1 <;>
    simp [radialPReal,radialDPReal] <;>ring
 · simpa [radialPReal,radialDPReal,E] using hasDerivAt_const z (0:ℝ)
def actualRadH(L z:ℝ)(i j:Fin 5):ℂ:=covH L z i (radialP L z) (radialDP L z i) j
theorem actual_Hessian_components{L z:ℝ}(hL:0<L)(hz:0<z)(i j:Fin 5):
 actualRadH L z i j=
 if i=j then (if i=rid then ((16*z^4/L^2:ℝ):ℂ) else ((-4*η i*z^4/L^2:ℝ):ℂ)) else 0:=by
 fin_cases i <;>fin_cases j <;>
 norm_num [actualRadH,covH,radialP,radialPReal,radialDP,radialDPReal,cCov,omMixed,om,η,de,rid,
    Fin.sum_univ_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
 push_cast <;> field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne',show (z:ℂ)≠0 by exact_mod_cast hz.ne'] <;>ring
theorem actual_Hessian_sym{L z:ℝ}(hL:0<L)(hz:0<z)(i j:Fin 5):
 actualRadH L z i j=actualRadH L z j i:=by
 rw [actual_Hessian_components hL hz,actual_Hessian_components hL hz]
 by_cases E:i=j
 · subst j;rfl
 · simp [E,Ne.symm E]
theorem actual_Hessian_wave{L z:ℝ}(hL:0<L)(hz:0<z):traceH (actualRadH L z)=0:=by
 unfold traceH
 simp_rw [actual_Hessian_components hL hz]
 norm_num [η,rid,Fin.sum_univ_succ]
 push_cast;ring
theorem radial_slash(L z:ℝ):slashA (radialP L z)=((4*z^4/L:ℝ):ℂ) • ag rid:=by
 unfold slashA radialP radialPReal
 simp only [ite_smul,Complex.ofReal_zero,zero_smul,apply_ite]
 simp [Finset.sum_ite_eq',Finset.sum_ite_eq,ag]
theorem conjugated_radial_seed(v:V16)(h:ag rid *ᵥ v= -v):
 ag rid *ᵥ majorana16 v=majorana16 v:=by
 have E:=majorana_chiral_adS_anti rid v
 change majorana16 (ag rid *ᵥ v)= -(ag rid *ᵥ majorana16 v) at E
 rw [h,show -v=(-1:ℂ) • v by simp,majorana16_smul] at E
 simpa using E.symm
theorem actual_normalizable_branch{L z:ℝ}(hL:0<L)(hz:0<z)(v:V16)(h:ag rid *ᵥ v= -v):
 lambdaImage (radialP L z) (majorana16 ((((z^(-1/2:ℝ)):ℝ):ℂ) • v))=
 ((4*Complex.I/(L:ℂ))*((z^(7/2:ℝ):ℝ):ℂ)) • majorana16 v:=by
 rw [lambdaImage,radial_slash,majorana16_smul,Complex.star_def,Complex.conj_ofReal,
     Matrix.smul_mulVec,Matrix.mulVec_smul,conjugated_radial_seed v h,smul_smul,smul_smul]
 have E:z^4*z^(-1/2:ℝ)=z^(7/2:ℝ):=by
  rw [←Real.rpow_natCast,←Real.rpow_add hz];congr 1;norm_num
 push_cast at E ⊢
 congr 1
 field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne']
 have E':z^4*z^(-(1/2):ℝ)=z^(7/2:ℝ):=by
   convert E using 2 <;>ring
 exact_mod_cast E'
theorem radial_actual_dilatino{L z:ℝ}(hL:0<L)(hz:0<z)(v:V16):
 physicalTenDilatino L (lambdaImage (radialP L z) (majorana16 v))
  (AImageJet L (radialP L z) (actualRadH L z) (majorana16 v))
  (SImageJet L (radialP L z) (majorana16 v))=0:=
 linearized_dilatino_image hL _ _ _ (actual_Hessian_sym hL hz) (actual_Hessian_wave hL hz)
#print axioms actual_frame_gradient
#print axioms actual_Hessian_components
#print axioms actual_normalizable_branch
#print axioms radial_actual_dilatino
end AdS5CFT4.SUSY.IIBSpin
