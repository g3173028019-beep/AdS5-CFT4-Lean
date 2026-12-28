import AdS5CFT4.Moduli.D5ThermalWrapped
/-! Fixed-charge latitude variation, including the actual induced
two-derivative contribution. The DBI electric field is eliminated
by its true stationary Legendre equation before varying the angle.
A genuine second derivative of the original reduced local Routhian
gives the homogeneous internal mode m² L²=12 on the *thermal*
worldsheet. No fixed-electric-field Hessian masquerades as a
fixed-charge result. -/
noncomputable section
namespace AdS5CFT4.Moduli.D5Thermal
open Real Set Filter Localization.D5Flux
open scoped Topology

def tensionJet(q θ:ℝ):ℝ:=4*(sin θ)^4*(balance θ-q)/tension θ q

theorem actual_tension_jet(q:ℝ){θ:ℝ}(T:θ∈Ioo (0:ℝ) π):
    HasDerivAt (fun u=>tension u q) (tensionJet q θ) θ:=by
  have P:0<energySq θ q:=by
    unfold energySq
    positivity [sin_pos_of_pos_of_lt_pi T.1 T.2]
  have K:=(energy_deriv q θ).sqrt P.ne'
  apply K.congr_deriv
  unfold tensionJet tension
  ring

theorem actual_saddle_jet(θ:ℝ):tensionJet (balance θ) θ=0:=by simp [tensionJet]

theorem actual_saddle_second{θ:ℝ}(T:θ∈Ioo (0:ℝ) π):
    HasDerivAt (tensionJet (balance θ)) (12*(sin θ)^3) θ:=by
  have p:=sin_pos_of_pos_of_lt_pi T.1 T.2
  have E:HasDerivAt (fun u=>4*(sin u)^4*(balance u-balance θ))
      (12*(sin θ)^6) θ:=by
    have H:=(((hasDerivAt_sin θ).pow 4).const_mul 4).mul
      ((balance_deriv θ).sub (hasDerivAt_const θ (balance θ)))
    apply H.congr_deriv
    simp
    ring
  have R:=actual_tension_jet (balance θ) T
  have Z:=E.div R (tension_pos T _).ne'
  apply Z.congr_deriv
  simp only [actual_saddle_jet,sub_self,mul_zero,sub_zero,saddle_tension (Ioo_subset_Icc_self T)]
  field_simp [p.ne']

def profileEnergy(f L θ ξ v w t:ℝ):ℝ:=
    localRouthian f L (θ+t*ξ) (t*v) (t*w) (balance θ)

def kineticCoeff(f L v w:ℝ):ℝ:=L^2*(f*w^2-v^2/f)
def areaPath(K t:ℝ):ℝ:=sqrt (1+t^2*K)
def areaJet(K t:ℝ):ℝ:=t*K/areaPath K t

theorem actual_profile_factor(f L θ ξ v w t:ℝ):
    profileEnergy f L θ ξ v w t=areaPath (kineticCoeff f L v w) t*tension (θ+t*ξ) (balance θ):=by
  unfold profileEnergy localRouthian relativeArea relativeSq areaPath kineticCoeff
  congr 2
  ring

theorem actual_area_jet(K t:ℝ)(h:0<1+t^2*K):
    HasDerivAt (areaPath K) (areaJet K t) t:=by
  have H:=((((hasDerivAt_id' t).pow 2).mul_const K).const_add 1).sqrt h.ne'
  apply H.congr_deriv
  unfold areaJet areaPath
  simp
  ring

theorem area_zero(K:ℝ):areaPath K 0=1:=by simp [areaPath]
theorem areaJet_zero(K:ℝ):areaJet K 0=0:=by simp [areaJet]

theorem actual_area_second(K:ℝ):HasDerivAt (areaJet K) K 0:=by
  have H:=((hasDerivAt_id' (0:ℝ)).mul_const K).div (actual_area_jet K 0 (by norm_num))
    (by rw [area_zero];norm_num)
  apply H.congr_deriv
  simp [area_zero,areaJet_zero]

def profileJet(f L θ ξ v w t:ℝ):ℝ:=
    areaJet (kineticCoeff f L v w) t*tension (θ+t*ξ) (balance θ)+
      areaPath (kineticCoeff f L v w) t*(ξ*tensionJet (balance θ) (θ+t*ξ))

theorem actual_profile_derivative(f L θ ξ v w t:ℝ)
    (T:θ+t*ξ∈Ioo (0:ℝ) π)(h:0<1+t^2*kineticCoeff f L v w):
    HasDerivAt (profileEnergy f L θ ξ v w) (profileJet f L θ ξ v w t) t:=by
  have A:=actual_area_jet (kineticCoeff f L v w) t h
  have B:=((actual_tension_jet (balance θ) T).comp t
    (((hasDerivAt_id' t).mul_const ξ).const_add θ))
  have H:=A.mul B
  rw [show profileEnergy f L θ ξ v w=
      fun t=>areaPath (kineticCoeff f L v w) t*tension (θ+t*ξ) (balance θ) from
    funext (actual_profile_factor f L θ ξ v w)]
  apply H.congr_deriv
  unfold profileJet
  simp only [Function.comp_apply]
  ring

theorem actual_profile_stationarity(f L θ ξ v w:ℝ):
    profileJet f L θ ξ v w 0=0:=by
  simp [profileJet,area_zero,areaJet_zero,actual_saddle_jet]

private theorem affine_jet(g:ℝ→ℝ){θ d ξ:ℝ}(G:HasDerivAt g d θ):
    HasDerivAt (fun t=>g (θ+t*ξ)) (d*ξ) 0:=by
  have C:HasDerivAt (fun t:ℝ=>θ+t*ξ) ξ 0:=by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const ξ).const_add θ
  have G2:=G.comp_of_eq 0 C (by ring : θ=θ+0*ξ)
  exact G2

theorem actual_profile_second(f L ξ v w:ℝ){θ:ℝ}(T:θ∈Ioo (0:ℝ) π):
    HasDerivAt (profileJet f L θ ξ v w)
      ((sin θ)^3*(12*ξ^2+kineticCoeff f L v w)) 0:=by
  let K:=kineticCoeff f L v w
  have A:HasDerivAt (areaJet K) K 0:=actual_area_second K
  have B:HasDerivAt (areaPath K) 0 0:=by
    simpa only [areaJet_zero] using actual_area_jet K 0 (by norm_num)
  have E0:HasDerivAt (fun u=>tension u (balance θ)) 0 θ:=by
    simpa only [actual_saddle_jet] using actual_tension_jet (balance θ) T
  have E:=affine_jet (fun u=>tension u (balance θ)) (ξ:=ξ) E0
  rw [zero_mul] at E
  have F0:=affine_jet (tensionJet (balance θ)) (ξ:=ξ) (actual_saddle_second T)
  have F:HasDerivAt (fun t=>ξ*tensionJet (balance θ) (θ+t*ξ))
      ((sin θ)^3*12*ξ^2) 0:=by
    apply (F0.const_mul ξ).congr_deriv
    ring
  have H:=(A.mul E).add (B.mul F)
  have Z:K*tension θ (balance θ)+0+(0+((sin θ)^3*12*ξ^2))=
      (sin θ)^3*(12*ξ^2+K):=by rw [saddle_tension (Ioo_subset_Icc_self T)];ring
  simp only [Pi.mul_apply,zero_mul,add_zero,Function.comp_apply,mul_zero,zero_add,
    area_zero,areaJet_zero,one_mul] at H
  have Q:K*tension θ (balance θ)+(sin θ)^3*12*ξ^2=(sin θ)^3*(12*ξ^2+K):=by
    rw [saddle_tension (Ioo_subset_Icc_self T)];ring
  rw [Q] at H
  exact H

/-- The actual derivative of the local Routhian derivative, not
only the formal Taylor jets. -/
theorem actual_profile_hessian(f L ξ v w:ℝ){θ:ℝ}(T:θ∈Ioo (0:ℝ) π):
    HasDerivAt (fun t=>deriv (profileEnergy f L θ ξ v w) t)
      ((sin θ)^3*(12*ξ^2+kineticCoeff f L v w)) 0:=by
  apply (actual_profile_second f L ξ v w T).congr_of_eventuallyEq
  have A:ContinuousAt (fun t:ℝ=>θ+t*ξ) 0:=by fun_prop
  have B:ContinuousAt (fun t:ℝ=>1+t^2*kineticCoeff f L v w) 0:=by fun_prop
  have U:∀ᶠ t:ℝ in 𝓝 0,θ+t*ξ∈Ioo (0:ℝ) π:=A.preimage_mem_nhds
    (Ioo_mem_nhds (by simpa using T.1) (by simpa using T.2))
  have V:∀ᶠ t:ℝ in 𝓝 0,0<1+t^2*kineticCoeff f L v w:=by
    change (fun t:ℝ=>1+t^2*kineticCoeff f L v w)⁻¹' Ioi (0:ℝ) ∈𝓝 0
    apply B.preimage_mem_nhds
    apply Ioi_mem_nhds
    norm_num
  filter_upwards [U,V] with t ht ht'
  exact (actual_profile_derivative f L θ ξ v w t ht ht').deriv

theorem selected_latitude_mass{f L θ:ℝ}(hf:f≠0)(Lp:0<L)(T:θ∈Ioo (0:ℝ) π)(ξ v w:ℝ):
    deriv (fun t=>deriv (profileEnergy f L θ ξ v w) t) 0=
      (sin θ)^3*L^2*(12/L^2*ξ^2+f*w^2-v^2/f):=by
  rw [(actual_profile_hessian f L ξ v w T).deriv]
  unfold kineticCoeff
  field_simp [Lp.ne',hf]
  ring

#print axioms actual_saddle_second
#print axioms actual_profile_hessian
#print axioms selected_latitude_mass
end AdS5CFT4.Moduli.D5Thermal
