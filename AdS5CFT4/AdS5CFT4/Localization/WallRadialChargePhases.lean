import AdS5CFT4.Localization.WallRadialPacket

/-! The first two nontrivial curvature-normal-ordered radial packets
(charge two and four) acquire their respective exact S phase, in the
original finite-rank T[SU(N)] gauging integral. The ordinary
Gaussian vacuum modular weight is factored out, so the remaining
phase has unit modulus at every physical complex coupling.
-/
noncomputable section
open MeasureTheory Complex Polynomial Finset
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.WallRadial
open WallCartan WallRootLimit WallGaussianPair WallGaussianLimit WallHemisphere WallObservable

def radialPhase (s : ℂ) : ℂ := -conj s/s

theorem radialPhase_norm {s : ℂ} (S : s≠0) : ‖radialPhase s‖=1 := by
  unfold radialPhase
  rw [norm_div,norm_neg,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr S)]

theorem first_point {n : ℕ} (s : ℂ) (m x : C n) :
    chi x m*protectedPacket 1 s x=width s*jet 1 s m x-αc n*jet 0 s m x := by
  unfold protectedPacket jet
  simp [LP_one]
  ring

theorem second_point {n : ℕ} (s : ℂ) (m x : C n) :
    chi x m*protectedPacket 2 s x=
      (width s)^2*jet 2 s m x-2*(αc n+1)*width s*jet 1 s m x+
       αc n*(αc n+1)*jet 0 s m x := by
  unfold protectedPacket jet
  simp [LP_two]
  ring

theorem first_fourier {n : ℕ} (N : 0<n) {s : ℂ} (H : 0<s.re) (m : C n) :
    (∫x,chi x m*protectedPacket 1 s x)=
      radialPhase s*((LP n 1).eval (width s⁻¹*(qrad m:ℂ))*base s m) := by
  simp_rw [first_point]
  rw [integral_sub ((jet_i 1 H m).const_mul _) ((jet_i 0 H m).const_mul _),
    integral_const_mul,integral_const_mul]
  change width s*moment 1 s m-αc n*moment 0 s m=_
  rw [all_moments N 1 H m,base_read N H m]
  unfold momentClosed radialPhase
  simp only [LP_one,eval_sub,eval_X,eval_C,pow_one,neg_smul]
  rw [width_eq, width_inv]
  have Z: s≠0:=JanusRadialCorrelation.b_nonzero H
  have C:conj s≠0:=(map_ne_zero (starRingEnd ℂ)).mpr Z
  field_simp [Z,C] <;> ring

theorem second_fourier {n : ℕ} (N : 0<n) {s : ℂ} (H : 0<s.re) (m : C n) :
    (∫x,chi x m*protectedPacket 2 s x)=
      (radialPhase s)^2*((LP n 2).eval (width s⁻¹*(qrad m:ℂ))*base s m) := by
  simp_rw [second_point]
  have A:=(jet_i 2 H m).const_mul ((width s)^2)
  have B:=(jet_i 1 H m).const_mul (2*(αc n+1)*width s)
  have C:=(jet_i 0 H m).const_mul (αc n*(αc n+1))
  have D:=integral_add (A.sub B) C
  simp only [Pi.sub_apply] at D
  rw [D,integral_sub A B,integral_const_mul,integral_const_mul,integral_const_mul]
  change (width s)^2*moment 2 s m-2*(αc n+1)*width s*moment 1 s m+
    αc n*(αc n+1)*moment 0 s m=_
  rw [all_moments N 2 H m,all_moments N 1 H m,base_read N H m]
  unfold momentClosed radialPhase
  simp only [LP_one,LP_two,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,pow_one]
  rw [width_eq,width_inv]
  have Z: s≠0:=JanusRadialCorrelation.b_nonzero H
  have C':conj s≠0:=(map_ne_zero (starRingEnd ℂ)).mpr Z
  field_simp [Z,C'] <;>ring

theorem first_S {n : ℕ} (N : 0<n) {s : ℂ} (H : 0<s.re) (m : C n)
    (M : Function.Injective (coord m)) :
    S (protectedHemisphere 1 s) m =
      (s⁻¹)^(αc n)*radialPhase s*protectedHemisphere 1 s⁻¹ m := by
  have R:rad m≠0:=by
    unfold rad
    exact_mod_cast WallHyper.Δ_nonzero M
  have D:=cleared_S (protectedPacket 1 s) (protected_alt 1 s) (protected_packet_i 1 H) m
  rw [first_fourier N H m] at D
  change Complex.I^(n.choose 2)*rad m*S (protectedHemisphere 1 s) m=_ at D
  unfold base at D
  unfold protectedHemisphere classFn protectedPacket
  change S (protectedHemisphere 1 s) m=(s⁻¹)^(αc n)*radialPhase s*
    ((LP n 1).eval (width s⁻¹*(qrad m:ℂ))*packet s⁻¹ m/rad m)
  field_simp [R,pow_ne_zero _ Complex.I_ne_zero] at D ⊢
  linear_combination D

theorem second_S {n : ℕ} (N : 0<n) {s : ℂ} (H : 0<s.re) (m : C n)
    (M : Function.Injective (coord m)) :
    S (protectedHemisphere 2 s) m =
      (s⁻¹)^(αc n)*(radialPhase s)^2*protectedHemisphere 2 s⁻¹ m := by
  have R:rad m≠0:=by unfold rad;exact_mod_cast WallHyper.Δ_nonzero M
  have D:=cleared_S (protectedPacket 2 s) (protected_alt 2 s) (protected_packet_i 2 H) m
  rw [second_fourier N H m] at D
  change Complex.I^(n.choose 2)*rad m*S (protectedHemisphere 2 s) m=_ at D
  unfold base at D
  change S (protectedHemisphere 2 s) m=(s⁻¹)^(αc n)*(radialPhase s)^2*
    ((LP n 2).eval (width s⁻¹*(qrad m:ℂ))*packet s⁻¹ m/rad m)
  field_simp [R,pow_ne_zero _ Complex.I_ne_zero] at D ⊢
  linear_combination D

theorem first_selfdual {n:ℕ}(N:0<n)(m:C n)(M:Function.Injective (coord m)) :
    S (protectedHemisphere 1 (1:ℂ)) m=-protectedHemisphere 1 1 m:=by
  rw [first_S N (by norm_num) m M]
  simp [radialPhase]

theorem second_selfdual {n:ℕ}(N:0<n)(m:C n)(M:Function.Injective (coord m)) :
    S (protectedHemisphere 2 (1:ℂ)) m=protectedHemisphere 2 1 m:=by
  rw [second_S N (by norm_num) m M]
  simp [radialPhase]

theorem phase_tau {τ:ℂ}(T:τ≠0) : radialPhase (coupling τ)=conj τ/τ:=by
  unfold radialPhase coupling
  simp only [map_mul,map_neg,conj_I,neg_neg]
  field_simp [Complex.I_ne_zero,T] <;>ring

#print axioms first_S
#print axioms second_S
#print axioms first_selfdual
#print axioms second_selfdual
end AdS5CFT4.Localization.WallRadial
