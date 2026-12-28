import AdS5CFT4.SUSY.RadialAngularProjection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Literal complex continuation of the true S³ zonal Gegenbauer harmonic.
The finite Fourier word has frequencies j−2k; its derivative growth is
bounded by j^n times exp(j |Im θ|), not by an assumed analytic block. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialAngular
open Real Complex Finset
open AdS5CFT4.Protected.GlobalCylinder
open scoped BigOperators

def frequency(j k:ℕ):ℝ:=(j:ℝ)-2*(k:ℝ)

def angularPhase(j k:ℕ)(θ:ℂ):ℂ:=Complex.exp (Complex.I*(frequency j k:ℂ)*θ)

def angularJet(j n:ℕ)(θ:ℂ):ℂ:=
  (∑k∈range (j+1),(Complex.I*(frequency j k:ℂ))^n*angularPhase j k θ)/(j+1:ℂ)

lemma actual_phase_norm(j k:ℕ)(θ:ℂ):‖angularPhase j k θ‖=Real.exp (-(frequency j k)*θ.im):=by
  rw [angularPhase,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

lemma frequency_bound(j k:ℕ)(K:k≤j):|frequency j k|≤j:=by
  unfold frequency
  rw [abs_le]
  have A:(k:ℝ)≤j:=by exact_mod_cast K
  constructor <;> linarith

lemma actual_phase_bound(j k:ℕ)(K:k≤j)(θ:ℂ):‖angularPhase j k θ‖≤Real.exp ((j:ℝ)*|θ.im|):=by
  rw [actual_phase_norm,Real.exp_le_exp]
  calc
    _≤|-(frequency j k)*θ.im|:=le_abs_self _
    _=|frequency j k| * |θ.im|:=by rw [abs_mul,abs_neg]
    _≤_:=mul_le_mul_of_nonneg_right (frequency_bound j k K) (abs_nonneg _)

theorem actual_angular_jet_bound(j n:ℕ)(θ:ℂ):
    ‖angularJet j n θ‖≤(j:ℝ)^n*Real.exp ((j:ℝ)*|θ.im|):=by
  unfold angularJet
  rw [norm_div,←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,
    Real.norm_of_nonneg (by positivity :0≤(j:ℝ)+1)]
  apply (div_le_iff₀ (by positivity :0<(j:ℝ)+1)).mpr
  calc
    _≤∑k∈range (j+1),‖(Complex.I*(frequency j k:ℂ))^n*angularPhase j k θ‖:=norm_sum_le _ _
    _≤∑k∈range (j+1),(j:ℝ)^n*Real.exp ((j:ℝ)*|θ.im|):=by
      apply sum_le_sum
      intro k hk
      have K:k≤j:=by have:=mem_range.mp hk;omega
      rw [norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (frequency_bound j k K) _) (actual_phase_bound j k K θ)
        (norm_nonneg _) (by positivity)
    _=_:=by simp;ring

theorem actual_angular_jet_deriv(j n:ℕ)(θ:ℂ):HasDerivAt (angularJet j n) (angularJet j (n+1) θ) θ:=by
  have A(k:ℕ):HasDerivAt (fun z=>angularPhase j k z) ((Complex.I*(frequency j k:ℂ))*angularPhase j k θ) θ:=by
    unfold angularPhase
    simpa [mul_comm (Complex.exp _) (Complex.I*(_ : ℂ))] using ((hasDerivAt_id θ).const_mul (Complex.I*(frequency j k:ℂ))).cexp
  have B(k:ℕ):HasDerivAt (fun z=>(Complex.I*(frequency j k:ℂ))^n*angularPhase j k z)
      ((Complex.I*(frequency j k:ℂ))^(n+1)*angularPhase j k θ) θ:=by
    convert (A k).const_mul ((Complex.I*(frequency j k:ℂ))^n) using 1
    rw [pow_succ];ring
  unfold angularJet
  convert (HasDerivAt.sum (u:=range (j+1)) (fun k _=>B k)).div_const (j+1:ℂ) using 1
  funext x
  simp only [Finset.sum_apply]

theorem actual_angular_real(j:ℕ)(θ:ℝ):angularJet j 0 θ=(angular j θ:ℂ):=by
  let z:ℂ:=Complex.exp ((θ:ℂ)*Complex.I)
  let w:ℂ:=Complex.exp ((-θ:ℝ)*Complex.I)
  have S:z+w=2*(Real.cos θ:ℂ):=by
    dsimp [z,w]
    rw [Complex.exp_mul_I,Complex.exp_mul_I]
    push_cast
    simp only [Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_cos,←Complex.ofReal_sin]
    ring
  have P:z*w=1:=by
    dsimp [z,w]
    rw [←Complex.exp_add]
    push_cast
    rw [show (θ:ℂ)*Complex.I+(-↑θ)*Complex.I=0 by ring,Complex.exp_zero]
  have E:=true_word S P j
  rw [gegenOne_cast] at E
  have F:∑k∈range (j+1),angularPhase j k θ=angularWord j z w:=by
    unfold angularWord
    apply sum_congr rfl
    intro k hk
    have K:k≤j:=by have:=mem_range.mp hk;omega
    unfold angularPhase z w frequency
    rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1
    push_cast [Nat.cast_sub K]
    ring
  unfold angularJet angular
  simp only [pow_zero,one_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  rw [F,E]

#print axioms actual_angular_jet_bound
#print axioms actual_angular_jet_deriv
#print axioms actual_angular_real
end AdS5CFT4.SUSY.RadialAngular
