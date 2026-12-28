import AdS5CFT4.Localization.WallRadialLaguerreTransform

/-! Full arbitrary-degree radial protection under the actual S-wall:
the genuinely measured finite Fourier moment sum and the independently
proved Laguerre polynomial composition identity now close without any
restriction to degree one or two. -/
noncomputable section
open MeasureTheory Complex Polynomial Finset
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.WallRadial
open WallCartan WallRootLimit WallGaussianPair WallGaussianLimit WallHemisphere WallObservable

def transformWeight (s:ℂ):ℂ:= -width s/s

lemma weight_phase {s:ℂ}(S:s≠0):1+transformWeight s=radialPhase s:=by
  unfold transformWeight radialPhase
  rw [width_eq]
  field_simp [S]
  ring

lemma radialPhase_ne_zero {s:ℂ}(S:s≠0):radialPhase s≠0:=by
  have H:=radialPhase_norm S
  exact norm_pos_iff.mp (by rw [H];norm_num)

lemma transformed_argument {s:ℂ}(S:s≠0)(q:ℂ):
    transformWeight s*(q/s)/(1+transformWeight s)=width s⁻¹*q:=by
  rw [weight_phase S]
  unfold transformWeight radialPhase
  rw [width_eq,width_inv]
  have R:conj s≠0:=(map_ne_zero (starRingEnd ℂ)).mpr S
  field_simp [S,R]
  ring

theorem protected_fourier_all {n:ℕ}(N:0<n)(k:ℕ){s:ℂ}(H:0<s.re)(m:C n):
    (∫x,chi x m*protectedPacket k s x)=
      (radialPhase s)^k*((LP n k).eval (width s⁻¹*(qrad m:ℂ))*base s m) := by
  have Z:s≠0:=JanusRadialCorrelation.b_nonzero H
  have U:1+transformWeight s≠0:=by rw [weight_phase Z];exact radialPhase_ne_zero Z
  rw [protected_fourier N k H m,LP_degree]
  simp_rw [momentClosed]
  have E(j:ℕ):
      (LP n k).coeff j*width s^j*((-1:ℂ)^j/s^j*(LP n j).eval ((qrad m:ℂ)/s)*base s m)=
        ((LP n k).coeff j*(transformWeight s)^j*(LP n j).eval ((qrad m:ℂ)/s))*base s m:=by
    unfold transformWeight
    rw [div_pow,neg_pow]
    ring
  simp_rw [E,←sum_mul]
  rw [transformed_eval n k _ _ U,transformed_argument Z,weight_phase Z]
  ring

/-- Genuine all-degree radial S-wall phase, with vacuum modular weight
and exact analytically continued coupling on the original Cartan. -/
theorem all_S {n:ℕ}(N:0<n)(k:ℕ){s:ℂ}(H:0<s.re)(m:C n)
    (M:Function.Injective (coord m)):
    S (protectedHemisphere k s) m=
      (s⁻¹)^(αc n)*(radialPhase s)^k*protectedHemisphere k s⁻¹ m := by
  have R:rad m≠0:=by unfold rad;exact_mod_cast WallHyper.Δ_nonzero M
  have D:=cleared_S (protectedPacket k s) (protected_alt k s) (protected_packet_i k H) m
  rw [protected_fourier_all N k H m] at D
  change Complex.I^(n.choose 2)*rad m*S (protectedHemisphere k s) m=_ at D
  unfold base at D
  change S (protectedHemisphere k s) m=(s⁻¹)^(αc n)*(radialPhase s)^k*
    ((LP n k).eval (width s⁻¹*(qrad m:ℂ))*packet s⁻¹ m/rad m)
  field_simp [R,pow_ne_zero _ Complex.I_ne_zero] at D ⊢
  linear_combination D

theorem all_selfdual {n:ℕ}(N:0<n)(k:ℕ)(m:C n)(M:Function.Injective (coord m)):
    S (protectedHemisphere k (1:ℂ)) m=(-1:ℂ)^k*protectedHemisphere k 1 m := by
  rw [all_S N k (by norm_num) m M]
  simp [radialPhase]

theorem all_tau {n:ℕ}(N:0<n)(k:ℕ){τ:ℂ}(H:0<τ.im)(m:C n)
    (M:Function.Injective (coord m)):
    S (protectedHemisphere k (coupling τ)) m=
      ((coupling τ)⁻¹)^(αc n)*(conj τ/τ)^k*
        protectedHemisphere k (coupling (-τ⁻¹)) m := by
  have Z:τ≠0:=by intro E;rw [E] at H;simp at H
  have E:(coupling τ)⁻¹=coupling (-τ⁻¹):=by
    simp [coupling,_root_.mul_inv_rev,Complex.inv_I,mul_comm]
  rw [all_S N k (coupling_pos H) m M,phase_tau Z,E]

#print axioms protected_fourier_all
#print axioms all_S
#print axioms all_selfdual
#print axioms all_tau
end AdS5CFT4.Localization.WallRadial
