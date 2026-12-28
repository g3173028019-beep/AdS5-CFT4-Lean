import AdS5CFT4.Moduli.D5GaugeSphereMode
import AdS5CFT4.Moduli.D5GaugeLegendre
/-! True fixed-electric-charge quadratic readout of the selected
S^4 Killing one-form gauge fluctuation. The exact determinant
and perturbed Legendre transform have already been verified;
the decomposable S^4 form has Gram3=0. The resulting local
quadratic coefficient is integrated with the actual round
S^4 measure, obtaining m²L²=6 on the thermal two-metric.
Keep the zero-temperature angle and actual electric prefactors. -/
noncomputable section
namespace AdS5CFT4.Moduli.D5Thermal.GaugeMode
open Real Set Filter Matrix Localization.D5Flux
open scoped Topology

def profile(θ U V t:ℝ):ℝ:=fixedEnergy θ (balance θ) (1+t^2*U) (t^2*V)

theorem actual_Q_saddle(θ:ℝ):fixedQ θ (balance θ)=(sin θ)^3*cos θ:=by
  unfold fixedQ potential
  ring

theorem actual_Qsq_saddle(θ:ℝ):
    (sin θ)^8+(fixedQ θ (balance θ))^2=(sin θ)^6:=by
  rw [actual_Q_saddle]
  linear_combination (sin θ)^6*(sin_sq_add_cos_sq θ)

theorem gaugeProfile_zero{θ:ℝ}(T:θ∈Ioo (0:ℝ) π)(U V:ℝ):
    profile θ U V 0=(sin θ)^3:=by
  simpa [profile] using (actual_electric_base T).2

theorem gaugeProfile_square{θ U V t:ℝ}(hs:0<1+t^2*U)(ha:0≤1+t^2*U+t^2*V):
    (profile θ U V t)^2-((sin θ)^3)^2=
      t^2*((sin θ)^8*(U+V)+(fixedQ θ (balance θ))^2*V/(1+t^2*U)):=by
  rw [profile,actual_fixedEnergy_square hs ha]
  have E:=actual_Qsq_saddle θ
  field_simp [hs.ne']
  linear_combination (1+t^2*U)*E

theorem profile_continuousAt{θ:ℝ}(T:θ∈Ioo (0:ℝ) π)(U V:ℝ):
    ContinuousAt (profile θ U V) 0:=by
  unfold profile fixedEnergy Wnorm
  fun_prop (disch:=norm_num)

theorem actual_profile_quadratic{θ:ℝ}(T:θ∈Ioo (0:ℝ) π)(U V:ℝ):
    Tendsto (fun t=> (profile θ U V t-profile θ U V 0)/t^2) (𝓝[≠] (0:ℝ))
      (𝓝 (((sin θ)^5*U+(sin θ)^3*V)/2)):=by
  have p:=sin_pos_of_pos_of_lt_pi T.1 T.2
  let F:=fun t:ℝ=>((sin θ)^8*(U+V)+(fixedQ θ (balance θ))^2*V/(1+t^2*U))/
      (profile θ U V t+(sin θ)^3)
  have A:=profile_continuousAt T U V
  have H0:=gaugeProfile_zero T U V
  have den0:profile θ U V 0+(sin θ)^3≠0:=by rw [H0];positivity
  have C:ContinuousAt F 0:=by
    dsimp [F]
    fun_prop (disch:=first | exact den0 | norm_num)
  have E:F 0=((sin θ)^5*U+(sin θ)^3*V)/2:=by
    dsimp [F]
    rw [H0]
    simp
    field_simp [p.ne']
    linear_combination (2*V)*actual_Qsq_saddle θ
  have G:=C.continuousWithinAt (s:={0}ᶜ)
  change Tendsto F (𝓝[≠] (0:ℝ)) (𝓝 (F 0)) at G
  rw [E] at G
  apply G.congr'
  have Scont:ContinuousAt (fun t:ℝ=>1+t^2*U) 0:=by fun_prop
  have Acont:ContinuousAt (fun t:ℝ=>1+t^2*U+t^2*V) 0:=by fun_prop
  have Spos:∀ᶠ t:ℝ in 𝓝 0,0<1+t^2*U:=by
    change (fun t:ℝ=>1+t^2*U)⁻¹' Ioi (0:ℝ) ∈ 𝓝 0
    exact Scont.preimage_mem_nhds (Ioi_mem_nhds (by norm_num))
  have Apos:∀ᶠ t:ℝ in 𝓝 0,0<1+t^2*U+t^2*V:=by
    change (fun t:ℝ=>1+t^2*U+t^2*V)⁻¹' Ioi (0:ℝ) ∈ 𝓝 0
    exact Acont.preimage_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [Spos.filter_mono nhdsWithin_le_nhds,Apos.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hu hn
  have tn:t≠0:=hn
  have N:profile θ U V t+(sin θ)^3≠0:=by
    have O:0≤profile θ U V t:=by unfold profile fixedEnergy Wnorm;positivity
    exact (add_pos_of_nonneg_of_pos O (pow_pos p _)).ne' 
  dsimp [F]
  rw [H0]
  apply (div_eq_div_iff N (pow_ne_zero 2 tn)).mpr
  have Q:=gaugeProfile_square (θ:=θ) ht hu.le
  linear_combination -Q

theorem actual_selected_coeff{f L θ:ℝ}(hf:f≠0)(Lp:0<L)(T:θ∈Ioo (0:ℝ) π)
    (u A B:ℝ)(p:V2):
    let R:=L*sin θ
    Tendsto (fun t=>
      (fixedEnergy θ (balance θ) (S R (2*u) t (a4 A B) b4)
        (crossFactor f R (2*u) t p (a4 A B) b4 (k4 A B))-(sin θ)^3)/t^2)
       (𝓝[≠] (0:ℝ)) (𝓝 ((sin θ)^3/(2*R^2)*
         (kinetic f p*Kweight A B+4*u^2/L^2*Dweight A B))):=by
  dsimp
  let R:=L*sin θ
  have rp:0<R:=mul_pos Lp (sin_pos_of_pos_of_lt_pi T.1 T.2)
  have pθ:=sin_pos_of_pos_of_lt_pi T.1 T.2
  obtain ⟨K,D,G⟩:=actual_internal_gram A B
  let U:=(2*u/R^2)^2*Dweight A B
  let V:=kinetic f p/R^2*Kweight A B
  have P:=actual_profile_quadratic T U V
  rw [gaugeProfile_zero T U V] at P
  have E:((sin θ)^5*U+(sin θ)^3*V)/2=
      (sin θ)^3/(2*R^2)*(kinetic f p*Kweight A B+4*u^2/L^2*Dweight A B):=by
    unfold U V R
    field_simp [Lp.ne',pθ.ne']
    ring
  rw [E] at P
  convert P using 1
  ext t
  simp only [profile,S,crossFactor,K,D,G,mul_zero,add_zero]
  rw [show 1+t^2*(2*u/(L*sin θ)^2)^2*Dweight A B=1+t^2*U by dsimp [U,R];ring,
    show t^2*(kinetic f p/(L*sin θ)^2)*Kweight A B=t^2*V by dsimp [V,R];ring]

/-- Angular K and dK integrals have already been evaluated on
the literal S^4 measure. Their ratio fixes the mass, with
no input spherical vector eigenvalue. -/
theorem actual_integrated_gauge_mode{L θ:ℝ}(Lp:0<L)(T:θ∈Ioo (0:ℝ) π)
    (v u:ℝ):
    (sin θ)^3/(2*(L*sin θ)^2)*(v*angularK+4*u^2/L^2*angularD)=
      (sin θ)^3/(2*(L*sin θ)^2)*angularK*(v+6/L^2*u^2):=by
  rw [actual_angularK,actual_angularD]
  ring

theorem actual_open_electric_metric{f θ:ℝ}(hf:f≠0)(T:θ∈Ioo (0:ℝ) π)(p:V2)(k:V4):
    (outer p k)ᵀ*electricInv f (cos θ)*outer p k=
      (kinetic f p/(sin θ)^2) • vecMulVec k k:=by
  have H:1-cos θ^2=sin θ^2:=by nlinarith [sin_sq_add_cos_sq θ]
  have P:0<sin θ:=sin_pos_of_pos_of_lt_pi T.1 T.2
  rw [actual_electric_contraction hf (by rw [H];positivity),H]

#print axioms actual_profile_quadratic
#print axioms actual_selected_coeff
#print axioms actual_integrated_gauge_mode
#print axioms actual_open_electric_metric
end AdS5CFT4.Moduli.D5Thermal.GaugeMode
