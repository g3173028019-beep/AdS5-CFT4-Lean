import AdS5CFT4.Perturbative.SL2LongChainRootLimit
import AdS5CFT4.Perturbative.SL2LongChainEnergyRemainder

/-! First finite-length correction of the *actual* asymptotic
finite-g SL(2) two-particle energy at fixed positive mode. Genuine
large-L roots and full physical phase, with controlled dispersion
remainder. This is not an exact finite-length wrapping result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Filter Set BES MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency true

theorem long_pair_energy_residual {g G:ℝ}(H:|g|≤G){n:ℕ}{p:ℕ→ℝ}
    (P:∀ᶠ L in atTop,longRoot g G n L (p L)):
    Tendsto (fun L:ℕ=>(L:ℝ)^3*((2*energy g (p L)-2)-4*g^2*(p L)^2)) atTop (𝓝 0):=by
  have A:=actual_long_root_first_limit H P
  have B: Tendsto p atTop (𝓝 (0:ℝ)):=(long_root_tends_zero H P).mono_right nhdsWithin_le_nhds
  have A3: Tendsto (fun L:ℕ=>(g^2/3+4*g^4)*((L:ℝ)*p L)^3) atTop (𝓝 ((g^2/3+4*g^4)*(2*π*(n:ℝ))^3)):=
    (A.pow 3).const_mul (g^2/3+4*g^4)
  have T: Tendsto (fun L:ℕ=>(g^2/3+4*g^4)*((L:ℝ)*p L)^3*p L) atTop (𝓝 0):=by
    simpa only [mul_zero] using A3.mul B
  apply squeeze_zero_norm' _ T
  filter_upwards [P] with L D
  have Q:=actual_pair_energy_quartic g (p L) D.2.1.le
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity :0≤(L:ℝ)^3),abs_sub_comm,abs_of_nonneg Q.1]
  exact (mul_le_mul_of_nonneg_left Q.2 (by positivity)).trans_eq (by ring)

theorem actual_long_pair_energy_second_limit {g G:ℝ}(H:|g|≤G){n:ℕ}{p:ℕ→ℝ}
    (P:∀ᶠ L in atTop,longRoot g G n L (p L)):
    Tendsto (fun L:ℕ=>(L:ℝ)*((L:ℝ)^2*(2*energy g (p L)-2)-4*g^2*(2*π*(n:ℝ))^2))
      atTop (𝓝 (-8*g^2*(2*π*(n:ℝ))^2)):=by
  let k:=2*π*(n:ℝ)
  have A:=actual_long_root_first_limit H P
  have B:=actual_long_root_second_limit H P
  have C:=B.mul (A.add tendsto_const_nhds (b:=k))
  have D:=long_pair_energy_residual H P
  have E:=D.add (C.const_mul (4*g^2))
  convert E using 1
  · funext L
    dsimp [k]
    ring
  · dsimp [k]
    ring

theorem actual_long_pair_energy_first_limit {g G:ℝ}(H:|g|≤G){n:ℕ}{p:ℕ→ℝ}
    (P:∀ᶠ L in atTop,longRoot g G n L (p L)):
    Tendsto (fun L:ℕ=>(L:ℝ)^2*(2*energy g (p L)-2))
      atTop (𝓝 (4*g^2*(2*π*(n:ℝ))^2)):=by
  let k:=2*π*(n:ℝ)
  have A:=actual_long_pair_energy_second_limit H P
  have B:Tendsto (fun L:ℕ=>(L:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have T:=A.mul B
  rw [mul_zero] at T
  have S:Tendsto (fun L:ℕ=>(L:ℝ)^2*(2*energy g (p L)-2)-4*g^2*k^2) atTop (𝓝 0):=by
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with L L0
    have N:(L:ℝ)≠0:=Nat.cast_ne_zero.mpr L0.ne'
    dsimp [k]
    field_simp [N]
  have E:=S.add tendsto_const_nhds (b:=4*g^2*k^2)
  simpa [k] using E

#print axioms actual_long_pair_energy_second_limit
#print axioms actual_long_pair_energy_first_limit
end AdS5CFT4.Perturbative.BetheFiniteG
