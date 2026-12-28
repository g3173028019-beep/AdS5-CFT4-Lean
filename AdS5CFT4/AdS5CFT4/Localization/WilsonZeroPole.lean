import AdS5CFT4.Localization.WilsonZeroPhysical
/-! At each of the actual finite-rank zeros, the protected logarithmic
response has a genuine simple pole with its nonzero physical residue.
Use the true derivative of the measured entire extension and its slope
limit, rather than assigning a formal pole to an algebraic denominator. -/
noncomputable section
open Real Complex Filter Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros
theorem D_cont (n:ℕ):Continuous (D n):=by
  unfold D value
  have P:Continuous (fun z:ℂ↦(cp n).eval ((scale n:ℂ)*z)):=
    (cp n).continuous.comp (continuous_const.mul continuous_id)
  have Q:Continuous (fun z:ℂ↦(cp n).derivative.eval ((scale n:ℂ)*z)):=
    (cp n).derivative.continuous.comp (continuous_const.mul continuous_id)
  fun_prop
theorem pole {n:ℕ}{z:ℂ}(H:W n z=0):
    Tendsto (fun w:ℂ↦(w-z)*response n w) (𝓝[≠] z) (𝓝 (z/(2*(π:ℂ)^2))):=by
  have D0:D n z≠0:=by rw [←(derives n z).deriv];exact (W_negative_simple H).2.2
  have L := (derives n z).tendsto_slope
  have S:Tendsto (fun w:ℂ↦W n w/(w-z)) (𝓝[≠] z) (𝓝 (D n z)):=by
    have Q:slope (W n) z=fun w:ℂ↦W n w/(w-z):=by
      funext w;unfold slope;rw [H,vsub_eq_sub,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]
    rw [Q] at L;exact L
  have B:Tendsto (D n) (𝓝[≠] z) (𝓝 (D n z)):=(D_cont n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have T:=B.div S D0
  have E:Tendsto (fun w:ℂ↦w/(2*(π:ℂ)^2)) (𝓝[≠] z) (𝓝 (z/(2*(π:ℂ)^2))):=
    (tendsto_id.mono_left nhdsWithin_le_nhds).div_const _
  have R:=E.mul T
  rw [div_self D0,mul_one] at R
  apply R.congr'
  filter_upwards [self_mem_nhdsWithin,S.eventually_ne D0] with w Wz NZ
  have A:w-z≠0:=sub_ne_zero.mpr Wz
  have B':W n w≠0:=fun h↦NZ (by rw [h,zero_div])
  unfold response
  have J:deriv (W n) w=D n w:=(derives n w).deriv
  rw [J]
  change w/(2*(π:ℂ)^2)*(D n w/(W n w/(w-z)))=(w-z)*(w/(2*(π:ℂ)^2)*(D n w/W n w))
  field_simp [A,B',show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero] <;> ring
theorem pole_nonzero {n:ℕ}{z:ℂ}(H:W n z=0):z/(2*(π:ℂ)^2)≠0:=by
  have J:z.re < 0:=(W_negative_simple H).2.1
  have N:z≠0:=by intro E;rw [E,Complex.zero_re] at J;exact (lt_irrefl _) J
  exact div_ne_zero N (mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast pi_ne_zero)))
#print axioms pole
#print axioms pole_nonzero
end AdS5CFT4.Localization.WilsonZeros
