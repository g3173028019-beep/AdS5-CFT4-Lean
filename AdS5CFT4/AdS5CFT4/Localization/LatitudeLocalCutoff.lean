import AdS5CFT4.Localization.LatitudeLocalVertex
/-! # True finite-cutoff and UV integral of the polar latitude KK vertex
For every integer J≥2, the original two-dimensional F1 insertion
reduces to an actual derivative of (ξ q(ξ))^(J−1). The regular
extension at ξ=0 and real cutoff integration show that the
improper integral is 1/(J−1), not an imposed special-function
value. Restore the independent unit two-point KK normalization
of Giombi–Pestun Eq.5.10 and tension √λ/(2π); the signed polar
bulk one-point coefficient follows.
-/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudeLocalCutoff
open LatitudeLocalWorldsheet LatitudeLocalVertex LatitudeDisk

theorem u0(c:ℝ):u c 0=0:=by simp [u,q]
theorem u1 {c:ℝ}(C:0<c):u c 1=1:=by
  unfold u q
  simp only [mul_one,one_mul]
  field_simp [show 1+c≠0 by positivity] <;>ring

theorem regular_derivative {c z:ℝ}(D:1+c*z≠0){J:ℕ}(J0:2≤J):
    HasDerivAt (fun z ↦(u c z)^(J-1)/((J-1:ℕ):ℝ)) (regular c z J) z:=by
  have H:=((u_D D).pow (J-1)).div_const ((J-1:ℕ):ℝ)
  have M:((J-1:ℕ):ℝ)≠0:=by exact_mod_cast (show J-1≠0 by omega)
  apply H.congr_deriv
  unfold regular
  rw [show J-1-1=J-2 by omega]
  field_simp [M] <;>ring

theorem regular_cont {c:ℝ}(C:c∈Ioo (0:ℝ) 1)(J:ℕ):
    ContinuousOn (fun z ↦regular c z J) (Icc (0:ℝ) 1):=by
  have D:∀z∈Icc (0:ℝ) 1,1+c*z≠0:=fun z Z ↦by positivity [C.1,Z.1]
  have U:ContinuousOn (u c) (Icc (0:ℝ) 1):=by
    unfold u q
    exact continuous_id.continuousOn.mul
      ((continuous_const.add continuous_id).continuousOn.div
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn D)
  have V:ContinuousOn (uVel c) (Icc (0:ℝ) 1):=by
    have U0:Continuous (fun z:ℝ ↦c*(1+z^2)+2*z):=
      (continuous_const.mul (continuous_const.add (continuous_id.pow 2))).add (continuous_const.mul continuous_id)
    have V0:Continuous (fun z:ℝ ↦(1+c*z)^2):=
      (continuous_const.add (continuous_const.mul continuous_id)).pow 2
    exact U0.continuousOn.div V0.continuousOn (fun z Z ↦pow_ne_zero 2 (D z Z))
  exact (U.pow (J-2)).mul V

theorem regular_integral {c:ℝ}(C:c∈Ioo (0:ℝ) 1){J:ℕ}(J0:2≤J){a b:ℝ}
    (A:0≤a)(B:b≤1)(H:a≤b):
    (∫z in a..b,regular c z J)=((u c b)^(J-1)-(u c a)^(J-1))/((J-1:ℕ):ℝ):=by
  have Q:0≤b:=A.trans H
  have S:Icc a b⊆Icc (0:ℝ) 1:=Icc_subset_Icc A B
  have I:IntervalIntegrable (fun z ↦regular c z J) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le H]
    exact (regular_cont C J).mono S
  have E(z:ℝ)(Z:z∈uIcc a b):HasDerivAt (fun z ↦(u c z)^(J-1)/((J-1:ℕ):ℝ)) (regular c z J) z:=by
    rw [uIcc_of_le H] at Z
    exact regular_derivative (by positivity [C.1,A.trans Z.1]) J0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt E I]
  ring

theorem full_shape {c:ℝ}(C:c∈Ioo (0:ℝ) 1){J:ℕ}(J0:2≤J):
    (∫z in (0:ℝ)..1,regular c z J)=1/((J-1:ℕ):ℝ):=by
  rw [regular_integral C J0 le_rfl le_rfl zero_le_one,u1 C.1,u0]
  simp [show J-1≠0 by omega]

def cutoffVertex(c h e:ℝ)(J:ℕ)(eps:ℝ):ℝ:=
  ∫z in eps..1,∫t in (0:ℝ)..2*π,original c h z t e J

theorem cutoff_exact {c h e:ℝ}(C:c∈Ioo (0:ℝ) 1)(R:c^2+h^2=1)(E:e^2=1)(D:1-e*h≠0)
    {J:ℕ}(J0:2≤J){eps:ℝ}(U:0<eps)(V:eps≤1):
    cutoffVertex c h e J eps= -4*π*c*(e*c/(2*(1-e*h)))^J*
      (1-(u c eps)^(J-1))/((J-1:ℕ):ℝ):=by
  have Q:(cutoffVertex c h e J eps)=∫z in eps..1,
      (-4*π*c*(e*c/(2*(1-e*h)))^J)*regular c z J:=by
    unfold cutoffVertex
    rw [intervalIntegral.integral_of_le V,intervalIntegral.integral_of_le V,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z Z
    have Z0:z∈Ioo (0:ℝ) 1:=⟨U.trans Z.1,Z.2⟩
    simp_rw [actual_vertex C R Z0 E D J0]
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  rw [Q,intervalIntegral.integral_const_mul,regular_integral C J0 U.le le_rfl V,u1 C.1]
  rw [one_pow]
  ring

theorem cutoff_limit {c h e:ℝ}(C:c∈Ioo (0:ℝ) 1)(R:c^2+h^2=1)(E:e^2=1)(D:1-e*h≠0)
    {J:ℕ}(J0:2≤J):
    Tendsto (cutoffVertex c h e J) (𝓝[>] (0:ℝ))
      (𝓝 (-4*π*c*(e*c/(2*(1-e*h)))^J/((J-1:ℕ):ℝ))):=by
  have P:ContinuousAt (u c) 0:=(u_D (c:=c) (z:=0) (by simp)).continuousAt
  have H:=((tendsto_const_nhds (x:=(1:ℝ))).sub (P.tendsto.pow (J-1))).const_mul
    (-4*π*c*(e*c/(2*(1-e*h)))^J)
  rw [u0,zero_pow (show J-1≠0 by omega),sub_zero,mul_one] at H
  have K: Tendsto (fun eps ↦(-4*π*c*(e*c/(2*(1-e*h)))^J)*(1-u c eps^(J-1))/((J-1:ℕ):ℝ))
      (𝓝 (0:ℝ)) (𝓝 (-4*π*c*(e*c/(2*(1-e*h)))^J/((J-1:ℕ):ℝ))):=H.div_const _
  apply (K.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with eps U V
  exact (cutoff_exact C R E D J0 U.out V.le).symm

-- Unit two-point source normalization of Eq.5.10 is a physical input.
def normKK(J N:ℕ):ℝ:=(sqrt 2)^J*(J+1)/(4*N*sqrt J)
def bulkNormalized(c h e:ℝ)(J N:ℕ)(eps:ℝ):ℝ:=
  -1/(2*π)*(J:ℝ)*(J-1)/(J+1)*normKK J N*cutoffVertex c h e J eps

theorem polar_bulk {c h e:ℝ}(C:c∈Ioo (0:ℝ) 1)(R:c^2+h^2=1)(E:e^2=1)(D:1-e*h≠0)
    {J N:ℕ}(J0:2≤J)(N0:0<N):
    Tendsto (bulkNormalized c h e J N) (𝓝[>] (0:ℝ))
      (𝓝 (c*sqrt J/(2*N)*(sqrt 2)^J*(e*c/(2*(1-e*h)))^J)):=by
  have H:0<(J:ℝ):=by positivity
  have S:0<(sqrt (J:ℝ)):=sqrt_pos.2 H
  have M:0<((J-1:ℕ):ℝ):=by exact_mod_cast (show 0<J-1 by omega)
  have P:= (cutoff_limit C R E D J0).const_mul
    (-1/(2*π)*(J:ℝ)*(J-1)/(J+1)*normKK J N)
  unfold bulkNormalized
  convert P using 2
  unfold normKK
  rw [Nat.cast_sub (by omega : 1≤J),Nat.cast_one]
  field_simp [pi_ne_zero,M.ne',S.ne',show (N:ℝ)≠0 by positivity,show (J:ℝ)+1≠0 by positivity,
    show (J:ℝ)-1≠0 by linarith [show (2:ℝ)≤J by exact_mod_cast J0]]
  rw [sq_sqrt H.le]
  ring

#print axioms full_shape
#print axioms cutoff_exact
#print axioms polar_bulk
end AdS5CFT4.Localization.LatitudeLocalCutoff
