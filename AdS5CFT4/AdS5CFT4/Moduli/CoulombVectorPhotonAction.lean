import AdS5CFT4.Moduli.CoulombVectorPhotonGeometry
/-! Exact canonical charged Proca kinetic term, Pauli magnetic
coupling and four-root self-interaction, extracted from the
ungauge-fixed original compact finite-color density. No quadratic
background gauge-fixing operator is substituted for this action. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Gauge Matrix LandauW Complex Finset
open scoped Matrix BigOperators

def tensorSum(T:Space→Space→Smooth):Smooth:=
    ∑μ:Space,∑ν:Space,fieldWeight μ*fieldWeight ν*T μ ν
def vectorSum(T:Space→Smooth):Smooth:=∑μ:Space,fieldWeight μ*T μ

theorem tensor_add(F K:Space→Space→Smooth):
    tensorSum (fun μ ν=>F μ ν+K μ ν)=tensorSum F+tensorSum K:=by
  simp only [tensorSum,mul_add,Finset.sum_add_distrib]
theorem tensor_smul(a:Smooth)(F:Space→Space→Smooth):
    tensorSum (fun μ ν=>a*F μ ν)=a*tensorSum F:=by
  unfold tensorSum
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro μ _
  apply Finset.sum_congr rfl;intro ν _;ring
theorem tensor_sub(F K:Space→Space→Smooth):
    tensorSum (fun μ ν=>F μ ν-K μ ν)=tensorSum F-tensorSum K:=by
  simp only [tensorSum,mul_sub,Finset.sum_sub_distrib]

theorem vector_cov_sum(e M:ℝ)(A W:Space→Smooth)(μ:Space):
    (∑i:ScalarLabel,pair (cov continuum (vectorConnection e A W) μ (vectorScalar M i))
      (cov continuum (vectorConnection e A W) μ (vectorScalar M i)))=
      -2*const ((M:ℂ)^2)*W μ*star (W μ):=by
  have Z:cov continuum (vectorConnection e A W) μ (0:Colour 2 Smooth)=0:=by simp [cov,bracket]
  have P:pair (0:Colour 2 Smooth) 0=0:=by simp [pair]
  simp [Fin.sum_univ_succ,vectorScalar,Z,P,actual_vector_mass,actual_off_pair]
  calc
    _= -2*((fullCharge M*W μ)*star (fullCharge M*W μ)):=by rw [star_mul];ring
    _=_:=by rw [mass_pair];ring

theorem vector_internal_zero(M:ℝ)(i j:ScalarLabel):
    bracket (vectorScalar M i) (vectorScalar M j)=0:=by
  unfold vectorScalar
  split_ifs <;>simp [bracket]

theorem vector_original_density(e M:ℝ)(A W:Space→Smooth)(hA:∀μ,star (A μ)=A μ)(k:Smooth):
    density continuum k (weight fieldWeight) (pack (vectorConnection e A W) (vectorScalar M))=
      k*(tensorSum (fun μ ν=>2*(halfCharge e*photonF A μ ν+crossColor (W μ) (W ν))^2-
        2*chargedCurl e A W μ ν*star (chargedCurl e A W μ ν))-
        4*const ((M:ℂ)^2)*vectorSum (fun μ=>W μ*star (W μ))) :=by
  rw [density_components]
  simp_rw [actual_vector_curvature_pair e A W hA,←Finset.mul_sum,vector_cov_sum e M A W,
    vector_internal_zero,pair]
  simp only [zero_mul,Matrix.trace_zero,Finset.sum_const_zero,add_zero]
  have E:(∑μ:Space,fieldWeight μ*(-2*const ((M:ℂ)^2)*W μ*star (W μ)))=
      -2*const ((M:ℂ)^2)*vectorSum (fun μ=>W μ*star (W μ)):=by
    unfold vectorSum
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro μ _;ring
  rw [E]
  unfold tensorSum
  ring

theorem cross_scaled(e:ℝ)(z w:Smooth):
    crossColor (scalarScale e*z) (scalarScale e*w)=(scalarScale e)^2*crossColor z w:=by
  unfold crossColor
  simp_rw [star_mul,scale_real]
  ring

theorem curl_scaled(e:ℝ)(A W:Space→Smooth)(μ ν:Space):
    chargedCurl e A (fun μ=>scalarScale e*W μ) μ ν=scalarScale e*chargedCurl e A W μ ν:=by
  unfold chargedCurl
  rw [charged_cov_scale,charged_cov_scale]
  ring

theorem half_vector_coeff {e:ℝ}(ep:0<e):
    normalK e*2*(scalarScale e)^2=const ((1/2:ℝ):ℂ):=by
  have K:=scalar_canonical_coeff ep
  ext p
  change ev p (normalK e*2*scalarScale e^2)=ev p (const ((1/2:ℝ):ℂ))
  have J:=congrArg (ev p) K
  simp only [map_mul,map_ofNat,map_pow,map_one,eval_const,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at J ⊢
  linear_combination (1/2:ℂ)*J

theorem vector_quartic_coeff {e:ℝ}(ep:0<e):
    normalK e*2*(scalarScale e)^4=const ((e:ℂ)^2/4):=by
  rw [show normalK e*2*scalarScale e^4=(normalK e*2*scalarScale e^2)*scalarScale e^2 by ring,half_vector_coeff ep]
  ext p
  change ev p (const ((1/2:ℝ):ℂ)*scalarScale e^2)=ev p (const ((e:ℂ)^2/4))
  simp only [map_mul,map_pow,scalarScale,eval_const,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  have h:((Real.sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast Real.sq_sqrt (by norm_num:0≤(2:ℝ))
  rw [div_pow,h];ring

/-- Direct exact massive charged-vector action:
the mixed magnetic term has the independent g=2 Pauli coefficient,
not merely the minimal Proca covariant derivative. -/
theorem canonical_vector_action {e:ℝ}(ep:0<e)(M:ℝ)(A W:Space→Smooth)(hA:∀μ,star (A μ)=A μ):
    density continuum (normalK e) (weight fieldWeight)
       (pack (vectorConnection e A (fun μ=>scalarScale e*W μ)) (vectorScalar M))=
      -(const ((1/4:ℝ):ℂ))*tensorSum (fun μ ν=>(photonF A μ ν)^2)-
      const ((1/2:ℝ):ℂ)*tensorSum (fun μ ν=>chargedCurl e A W μ ν*star (chargedCurl e A W μ ν))+
      halfCharge e*tensorSum (fun μ ν=>photonF A μ ν*crossColor (W μ) (W ν))+
      const ((e:ℂ)^2/4)*tensorSum (fun μ ν=>(crossColor (W μ) (W ν))^2)-
      const ((M:ℂ)^2)*vectorSum (fun μ=>W μ*star (W μ)):=by
  rw [vector_original_density e M A _ hA]
  simp_rw [cross_scaled,curl_scaled,star_mul,scale_real]
  have Q:tensorSum (fun μ ν=>
       2*(halfCharge e*photonF A μ ν+(scalarScale e)^2*crossColor (W μ) (W ν))^2-
       2*(scalarScale e*chargedCurl e A W μ ν)*(star (chargedCurl e A W μ ν)*scalarScale e))=
      tensorSum (fun μ ν=>
        ((2*(halfCharge e)^2)*(photonF A μ ν)^2-
          (2*(scalarScale e)^2)*(chargedCurl e A W μ ν*star (chargedCurl e A W μ ν)))+
        (4*(halfCharge e)*(scalarScale e)^2)*(photonF A μ ν*crossColor (W μ) (W ν))+
        (2*(scalarScale e)^4)*(crossColor (W μ) (W ν))^2):=by
    congr 1
    funext μ ν;ring
  have P:vectorSum (fun μ=>scalarScale e*W μ*(star (W μ)*scalarScale e))=
      (scalarScale e)^2*vectorSum (fun μ=>W μ*star (W μ)):=by
    unfold vectorSum
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro μ _;ring
  rw [Q,P,tensor_add,tensor_add,tensor_sub,tensor_smul,tensor_smul,tensor_smul,tensor_smul]
  calc
    _=(normalK e*(2*(halfCharge e)^2))*tensorSum (fun μ ν=>(photonF A μ ν)^2)-
      (normalK e*2*(scalarScale e)^2)*tensorSum (fun μ ν=>chargedCurl e A W μ ν*star (chargedCurl e A W μ ν))+
      (normalK e*4*(scalarScale e)^2)*halfCharge e*tensorSum (fun μ ν=>photonF A μ ν*crossColor (W μ) (W ν))+
      (normalK e*2*(scalarScale e)^4)*tensorSum (fun μ ν=>(crossColor (W μ) (W ν))^2)-
      (normalK e*4*(scalarScale e)^2)*const ((M:ℂ)^2)*vectorSum (fun μ=>W μ*star (W μ)):=by ring
    _=_:=by
      rw [photon_canonical_coeff ep,half_vector_coeff ep,scalar_canonical_coeff ep,vector_quartic_coeff ep]
      simp only [one_mul]

#print axioms vector_original_density
#print axioms canonical_vector_action
end AdS5CFT4.Moduli.ScalarPhoton
