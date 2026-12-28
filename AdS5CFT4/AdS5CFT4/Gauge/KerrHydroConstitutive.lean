import AdS5CFT4.Gauge.KerrHydroFGReadout
import AdS5CFT4.Gauge.KerrHydroVorticity
/-! Classical holographically renormalized stress difference in
one fixed Einstein-universe frame. The local counterterms depend on
the common g0,g2 and therefore cancel in the state-minus-vacuum
difference. The Einstein FG readout ΔT=Δg4/(4πG5), and the BRSSS
stationary second-order constitutive expansion are physical inputs.
The actual mass-dependent Δg4, Landau frame, vorticity and curvature
were measured independently. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHydro
open Real Filter
open scoped Topology
def thermalStress(m b G:ℝ)(v w:Tangent):ℝ:=
  (fgResponse m b v w-fgResponse 0 b v w)/(4*π*G)
def pressure(m b G:ℝ):ℝ:=a m b/(16*π*G)
theorem stress_difference(m b G:ℝ)(v w:Tangent):
    thermalStress m b G v w=(a m b/4*background v w+m*oneform b v*oneform b w)/(4*π*G):=by
  unfold thermalStress fgResponse a
  ring
theorem actual_ideal_stress {m b g G:ℝ}(h:g^2*(1-b^2)=1)(v w:Tangent):
    thermalStress m b G v w=pressure m b G*(4*background (vel g b) v*background (vel g b) w+background v w):=by
  rw [stress_difference]
  have B(v:Tangent):background (vel g b) v= -g*oneform b v:=by simp [background,vel,oneform];ring
  rw [B,B]
  have Q:a m b*g^2=m:=by unfold a;linear_combination m*h
  have E:a m b/4*background v w+m*oneform b v*oneform b w=
      a m b/4*(4*(-g*oneform b v)*(-g*oneform b w)+background v w):=by
    linear_combination -oneform b v*oneform b w*Q
  rw [E]
  unfold pressure
  ring
theorem spatial_isotropy {m b g G:ℝ}(h:g^2*(1-b^2)=1)(i j:Fin 3):
    thermalStress m b G (rest g b i) (rest g b j)= if i=j then pressure m b G else 0:=by
  rw [actual_ideal_stress h]
  have K(k:Fin 3):background (vel g b) (rest g b k)=0:=by
    have E:=rest_orth g b k
    unfold background at *
    linear_combination E
  rw [K,K,rest_frame h]
  split_ifs <;>ring
theorem no_rotation_anisotropic_stress {m b g G:ℝ}(h:g^2*(1-b^2)=1):
    thermalStress m b G (rest g b 1) (rest g b 1)-
      thermalStress m b G (rest g b 0) (rest g b 0)=0:=by
  rw [spatial_isotropy h,spatial_isotropy h]
  simp
/-- Selected second-order BRSSS stress difference. The common
pressure drops out, σ=0 and κ's projected traceless contribution
is exactly zero. The (1−0) component difference also removes the
trace subtraction in ω^{<μ}{}_λ ω^{ν>λ}. Higher-derivative terms
must be separated in the expansion; this is an equality of its
second-order coefficient, not a fit at finite radius. -/
theorem rotation_coefficient_zero {m b g G κ lam3:ℝ}
    (h:g^2*(1-b^2)=1)(hb:b≠0)
    (constitutive:thermalStress m b G (rest g b 1) (rest g b 1)-
      thermalStress m b G (rest g b 0) (rest g b 0)=
      κ*(kappaTensor g b 1 1-kappaTensor g b 0 0)+
      lam3*(vortSquare g b 1 1-vortSquare g b 0 0)):
    lam3=0:=by
  rw [no_rotation_anisotropic_stress h,kappa_difference h,actual_vort_anisotropy,mul_zero,zero_add] at constitutive
  have H:g≠0:=by intro Z;rw [Z,zero_pow (by norm_num),zero_mul] at h;norm_num at h
  exact (mul_eq_zero.mp constitutive.symm).resolve_right (pow_ne_zero 2 (mul_ne_zero H hb))
/-- Actual annihilation of the dimension-two transport coefficient
in a high-temperature expansion, if the residual after leading
ideal and same-frame vacuum subtraction has the selected BRSSS
coefficient as its normalized asymptotic limit. No assumption that
higher derivatives vanish at finite m. -/
theorem asymptotic_rotation_zero {b g G κ lam3:ℝ}(h:g^2*(1-b^2)=1)(hb:b≠0)
    (scale:ℝ→ℝ)
    (constitutive:Tendsto (fun m:ℝ=>
      (thermalStress m b G (rest g b 1) (rest g b 1)-
       thermalStress m b G (rest g b 0) (rest g b 0))/scale m) atTop
      (𝓝 (κ*(kappaTensor g b 1 1-kappaTensor g b 0 0)+
        lam3*(vortSquare g b 1 1-vortSquare g b 0 0)))):lam3=0:=by
  have T:Tendsto (fun m:ℝ=>
      (thermalStress m b G (rest g b 1) (rest g b 1)-
       thermalStress m b G (rest g b 0) (rest g b 0))/scale m) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun m=>by dsimp only;rw [no_rotation_anisotropic_stress h,zero_div]
  have E:=tendsto_nhds_unique T constitutive
  rw [kappa_difference h,actual_vort_anisotropy,mul_zero,zero_add] at E
  have H:g≠0:=by intro Z;rw [Z,zero_pow (by norm_num),zero_mul] at h;norm_num at h
  exact (mul_eq_zero.mp E.symm).resolve_right (pow_ne_zero 2 (mul_ne_zero H hb))
#print axioms actual_ideal_stress
#print axioms rotation_coefficient_zero
#print axioms asymptotic_rotation_zero
end AdS5CFT4.Gauge.KerrHydro
