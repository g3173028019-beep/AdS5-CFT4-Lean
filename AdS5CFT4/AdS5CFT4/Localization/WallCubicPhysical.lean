import AdS5CFT4.Localization.WallCubicDictionary
import AdS5CFT4.Localization.WallRadialPacket
/-! Glue the nonradial cubic packet by the original T[SU(3)] quiver
measure, not an independently assumed Fourier identification. Its
odd charge gives the nontrivial fourth-root S eigenphase at τ=i. -/
noncomputable section
open Complex Finset MeasureTheory
namespace AdS5CFT4.Localization.WallAngular
open WallCartan WallHyper WallRootLimit WallGaussianPair WallHemisphere WallObservable

def cubicPacket(s:ℂ)(x:C 3):ℂ:=cubic x*packet s x
def cubicHemisphere(s:ℂ):C 3→ℂ:=classFn (cubicPacket s)
theorem cubic_weyl(p:Equiv.Perm (Fin 3))(x:C 3):cubic (weyl p x)=cubic x:=by
  unfold cubic
  simp_rw [at_weyl]
  exact Equiv.sum_comp p (fun i↦(coord x i:ℂ)^3)
theorem cubic_alt(s:ℂ):Alt (cubicPacket s):=by
  intro p x;unfold cubicPacket;rw [cubic_weyl,alt_packet];ring
theorem cubic_i{s:ℂ}(S:0<s.re):Integrable (cubicPacket s):=by
  have H(x:C 3):(∑i:Fin 3,jet 3 s 0 (dir i) x 0)=iq^3*cubicPacket s x:=by
    unfold jet along cubicPacket cubic chi
    simp only [dir_inner,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,mul_pow,inner_zero_right,ofReal_zero,mul_zero,one_mul]
    rw [sum_mul,mul_sum];apply sum_congr rfl;intro i _;ring
  have A:=integrable_finsetSum (univ:Finset (Fin 3)) (fun i _↦jet_i 3 S 0 (dir i) 0)
  have K:Integrable (fun x↦iq^3*cubicPacket s x):=A.congr (Filter.Eventually.of_forall H)
  have Q:iq≠0:=mul_ne_zero (by unfold q;exact_mod_cast (mul_ne_zero (by norm_num) Real.pi_ne_zero)) Complex.I_ne_zero
  apply (K.const_mul (iq^3)⁻¹).congr
  filter_upwards with x
  rw [←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 3 Q),one_mul]

theorem actual_S{s:ℂ}(H:0<s.re)(m:C 3)(M:Function.Injective (coord m)):
    S (cubicHemisphere s) m=(s⁻¹)^4*(I/s)^3*cubicHemisphere s⁻¹ m:=by
  have Q:s≠0:=by intro E;rw [E] at H;simp at H
  have R:rad m≠0:=by unfold rad;exact_mod_cast Δ_nonzero M
  have A:=WallRadial.cleared_S (cubicPacket s) (cubic_alt s) (cubic_i H) m
  change I^3*rad m*S (cubicHemisphere s) m=(∫x,chi x m*(cubic x*packet s x)) at A
  rw [cubic_fourier H m] at A
  have B:z 3 s=s⁻¹:=by unfold z;rw [WallWeylSource.trace_dim (by decide : 0<3)];norm_num
  rw [B] at A
  unfold cubicHemisphere classFn cubicPacket at A ⊢
  change _=(s⁻¹)^4*(I/s)^3*((cubic m*packet s⁻¹ m)/rad m)
  field_simp [R,Q,pow_ne_zero _ Complex.I_ne_zero] at A ⊢
  linear_combination A

theorem selfdual(m:C 3)(M:Function.Injective (coord m)):
    S (cubicHemisphere 1) m= -I*cubicHemisphere 1 m:=by
  rw [actual_S (by norm_num) m M]
  norm_num [pow_succ,Complex.I_mul_I]

#print axioms actual_S
#print axioms selfdual
end AdS5CFT4.Localization.WallAngular
