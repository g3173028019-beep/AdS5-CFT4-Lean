import AdS5CFT4.Moduli.CoulombScalarPhotonGeometry
/-! Restriction of the *original ordered trace* bosonic Lorentzian
density, not a postulated scalar-QED action. Exact coefficients
include both conjugate color entries and both ordered mixed labels.
The normalization e is defined by the actual Cartan kinetic term,
so no hidden generator factor is imposed on g. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Gauge Matrix LandauW Complex Finset
open scoped Matrix BigOperators

theorem star_full_charge(M:ℝ):star (fullCharge M)= -fullCharge M:=by
  rw [fullCharge,star_const,←const_neg]
  congr 1
  simp [Complex.star_def,map_mul]

theorem full_charge_squared(M:ℝ):fullCharge M^2= -(const ((M:ℂ)^2)):=by
  ext p
  change (Complex.I*(M:ℂ))^2= -((M:ℂ)^2)
  rw [mul_pow,Complex.I_sq];ring

theorem mass_pair(M:ℝ)(z:Smooth):
    (fullCharge M*z)*star (fullCharge M*z)=const ((M:ℂ)^2)*z*star z:=by
  rw [star_mul,star_full_charge]
  calc
    _= -(fullCharge M)^2*z*star z:=by ring
    _=_:=by rw [full_charge_squared];ring

theorem half_charge_squared(e:ℝ):halfCharge e^2= -(const ((e:ℂ)^2/4)):=by
  ext p
  change (Complex.I*(e:ℂ)/2)^2= -((e:ℂ)^2/4)
  rw [div_pow,mul_pow,Complex.I_sq];ring

theorem selected_cov_sum(e M:ℝ)(A:Space→Smooth)(hA:∀μ,star (A μ)=A μ)(μ:Space)(z:Smooth):
    (∑i:ScalarLabel,pair (cov continuum (photon e A) μ (scalarFields M z i))
      (cov continuum (photon e A) μ (scalarFields M z i)))=
      -2*chargedD e A μ z*star (chargedD e A μ z):=by
  have Z:cov continuum (photon e A) μ (0:Colour 2 Smooth)=0:=by simp [cov,bracket]
  have P:pair (0:Colour 2 Smooth) 0=0:=by simp [pair]
  simp [Fin.sum_univ_succ,scalarFields,actual_cov_vac,actual_cov_charged e A hA,actual_off_pair,Z,P]

theorem selected_comm_sum(M:ℝ)(z:Smooth):
    (∑i:ScalarLabel,∑j:ScalarLabel,
      pair (bracket (scalarFields M z i) (scalarFields M z j))
      (bracket (scalarFields M z i) (scalarFields M z j)))=
      -4*const ((M:ℂ)^2)*z*star z:=by
  have S:bracket (offRoot z) (vacuum M)= -bracket (vacuum M) (offRoot z):=by unfold bracket;abel
  have B0(X:Colour 2 Smooth):bracket X 0=0:=by simp [bracket]
  have B1(X:Colour 2 Smooth):bracket 0 X=0:=by simp [bracket]
  have B2(X:Colour 2 Smooth):bracket X X=0:=by simp [bracket]
  have P:pair (0:Colour 2 Smooth) 0=0:=by simp [pair]
  simp [Fin.sum_univ_succ,scalarFields,S,actual_w_mass_bracket,actual_off_pair,B0,B1,B2,P]
  calc
    _= -4*((fullCharge M*z)*star (fullCharge M*z)):=by rw [star_mul];ring
    _=_:=by rw [mass_pair];ring

def fieldWeight:Space→Smooth:=Gauge.lorentzWeight

theorem original_density_exact(e M:ℝ)(A:Space→Smooth)(hA:∀μ,star (A μ)=A μ)(z k:Smooth):
    density continuum k (weight fieldWeight) (pack (photon e A) (scalarFields M z))=
      k*((∑μ:Space,∑ν:Space,fieldWeight μ*fieldWeight ν*
        (2*(halfCharge e*photonF A μ ν)^2))-
        4*(∑μ:Space,fieldWeight μ*chargedD e A μ z*star (chargedD e A μ z))-
        4*const ((M:ℂ)^2)*z*star z):=by
  rw [density_components,selected_comm_sum]
  simp_rw [actual_cartan_F,actual_diagonal_pair,←Finset.mul_sum,selected_cov_sum e M A hA]
  have H:(∑μ:Space,fieldWeight μ*(-2*chargedD e A μ z*star (chargedD e A μ z)))=
      -2*(∑μ:Space,fieldWeight μ*chargedD e A μ z*star (chargedD e A μ z)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro μ _;ring
  rw [H]
  ring

def normalK(e:ℝ):Smooth:=const ((1/(2*e^2):ℝ):ℂ)
def scalarScale(e:ℝ):Smooth:=const ((e/Real.sqrt 2:ℝ):ℂ)

theorem scale_real(e:ℝ):star (scalarScale e)=scalarScale e:=by
  rw [scalarScale,star_const,Complex.star_def,Complex.conj_ofReal]

theorem charged_cov_scale(e:ℝ)(A:Space→Smooth)(μ:Space)(φ:Smooth):
    chargedD e A μ (scalarScale e*φ)=scalarScale e*chargedD e A μ φ:=by
  unfold chargedD D scalarScale
  rw [continuum.leibniz,show continuum.partialD μ (const ((e/Real.sqrt 2:ℝ):ℂ))=0 from d_constant _ _]
  ring

theorem photon_canonical_coeff {e:ℝ}(ep:0<e):
    normalK e*(2*(halfCharge e)^2)= -(const ((1/4:ℝ):ℂ)):=by
  ext p
  change ((1/(2*e^2):ℝ):ℂ)*(2*(Complex.I*(e:ℂ)/2)^2)= -((1/4:ℝ):ℂ)
  push_cast
  rw [div_pow,mul_pow,Complex.I_sq]
  field_simp [show (e:ℂ)≠0 by exact_mod_cast ep.ne'] <;>ring

theorem scalar_canonical_coeff {e:ℝ}(ep:0<e):
    normalK e*4*(scalarScale e)^2=1:=by
  ext p
  change (((1/(2*e^2):ℝ):ℂ)*4*((e/Real.sqrt 2:ℝ):ℂ)^2)=1
  have E:(e/Real.sqrt 2:ℝ)^2=e^2/2:=by rw [div_pow,Real.sq_sqrt (by norm_num)]
  rw [←Complex.ofReal_pow,E]
  push_cast
  field_simp [show (e:ℂ)≠0 by exact_mod_cast ep.ne'] <;>ring

theorem literal_canonical_scalar_QED {e:ℝ}(ep:0<e)(M:ℝ)
    (A:Space→Smooth)(hA:∀μ,star (A μ)=A μ)(φ:Smooth):
    density continuum (normalK e) (weight fieldWeight)
        (pack (photon e A) (scalarFields M (scalarScale e*φ)))=
      -(const ((1/4:ℝ):ℂ))*(∑μ:Space,∑ν:Space,fieldWeight μ*fieldWeight ν*(photonF A μ ν)^2)-
      (∑μ:Space,fieldWeight μ*chargedD e A μ φ*star (chargedD e A μ φ))-
      const ((M:ℂ)^2)*φ*star φ:=by
  rw [original_density_exact e M A hA]
  simp_rw [charged_cov_scale,star_mul,scale_real,mul_pow]
  have P:(∑μ:Space,∑ν:Space,fieldWeight μ*fieldWeight ν*
      (2*((halfCharge e)^2*(photonF A μ ν)^2)))=
      (2*(halfCharge e)^2)*(∑μ:Space,∑ν:Space,fieldWeight μ*fieldWeight ν*(photonF A μ ν)^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro μ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro ν _;ring
  have S:(∑μ:Space,fieldWeight μ*(scalarScale e*chargedD e A μ φ)*
      (star (chargedD e A μ φ)*scalarScale e))=
      (scalarScale e)^2*(∑μ:Space,fieldWeight μ*chargedD e A μ φ*star (chargedD e A μ φ)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro μ _;ring
  rw [P,S]
  calc
    _=(normalK e*(2*(halfCharge e)^2))*(∑μ:Space,∑ν:Space,fieldWeight μ*fieldWeight ν*(photonF A μ ν)^2)-
        (normalK e*4*(scalarScale e)^2)*
          ((∑μ:Space,fieldWeight μ*chargedD e A μ φ*star (chargedD e A μ φ))+const ((M:ℂ)^2)*φ*star φ):=by ring
    _=_:=by rw [photon_canonical_coeff ep,scalar_canonical_coeff ep,one_mul];ring

#print axioms selected_cov_sum
#print axioms original_density_exact
#print axioms literal_canonical_scalar_QED
end AdS5CFT4.Moduli.ScalarPhoton
