import AdS5CFT4.Perturbative.DoubleLogLadderDiagonal
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Genuine convergent Laplace/Mellin transform of the
longitudinal ordered ladder in log-energy L=log s. The actual
Gamma moments give Catalan coefficients. Tonelli/Fubini of the
entire ladder series is justified for ω>0, 4a<ω². -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleLog
open Real Set Filter MeasureTheory
open scoped Topology

abbrev μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))

theorem catalan_factorial (n:ℕ) :
    (catalan n:ℝ)=((2*n).factorial:ℝ)/((n.factorial:ℝ)*((n+1).factorial:ℝ)):=by
  have H:=Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
  rw [show 2*n-n=n by omega] at H
  have C:=succ_mul_catalan_eq_centralBinom n
  unfold Nat.centralBinom at C
  rw [←C] at H
  have K:=congrArg (fun n:ℕ=>(n:ℝ)) H
  push_cast at K
  apply (eq_div_iff (by positivity)).mpr
  rw [Nat.factorial_succ]
  push_cast
  linear_combination K

theorem catalan_bound (n:ℕ) : (catalan n:ℝ)≤4^n:=by
  have H: catalan n≤n.centralBinom:=by
    rw [←succ_mul_catalan_eq_centralBinom]
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact_mod_cast H.trans (Nat.centralBinom_le_four_pow n)

def weight (a ω:ℝ) (n:ℕ) := (catalan n:ℝ)*(a/ω^2)^n/ω
def packet (a ω:ℝ) (n:ℕ) (L:ℝ) := term a L n*exp (-ω*L)

theorem moment_exact {ω:ℝ} (hw:0<ω) (k:ℕ) :
    (∫ L:ℝ,L^k*exp (-ω*L) ∂μ)=(k.factorial:ℝ)/ω^(k+1) := by
  simp_rw [←Real.rpow_natCast,neg_mul]
  rw [show (k:ℝ)=(k:ℝ)+1-1 by ring,integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hw,
    one_div,show (k:ℝ)+1=((k+1:ℕ):ℝ) by push_cast;ring,
    Real.rpow_natCast,Nat.cast_add,Nat.cast_one,Gamma_nat_eq_factorial]
  rw [show (k:ℝ)+1=((k+1:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast,inv_pow]
  ring

theorem packet_exact {a ω:ℝ} (ha:0≤a) (hw:0<ω) (n:ℕ) :
    (∫L,packet a ω n L ∂μ)=weight a ω n := by
  have E : packet a ω n =ᵐ[μ] fun L=>
      (a^n/((n.factorial:ℝ)*((n+1).factorial:ℝ)))*(L^(2*n)*exp (-ω*L)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    unfold packet
    rw [term_exact a L n (show 0<L from hL).le,mul_pow,pow_mul]
    ring
  rw [integral_congr_ae E,integral_const_mul,moment_exact hw]
  unfold weight
  rw [catalan_factorial]
  simp only [pow_succ,pow_mul,div_pow]
  ring

theorem packet_norm_mass {a ω:ℝ} (ha:0≤a) (hw:0<ω) (n:ℕ) :
    (∫L,‖packet a ω n L‖ ∂μ)=weight a ω n := by
  rw [←packet_exact ha hw]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  exact Real.norm_of_nonneg (mul_nonneg (term_nonneg ha (show 0<L from hL).le n) (exp_pos _).le)

theorem packet_L1 {a ω:ℝ} (ha:0≤a) (hw:0<ω) (n:ℕ) :
    Integrable (packet a ω n) μ := by
  by_cases H:a=0 ∧ n≠0
  · apply Integrable.congr (integrable_zero _ _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    unfold packet
    rw [term_exact a L n (show 0<L from hL).le,H.1,zero_mul,zero_pow H.2,zero_div,zero_mul]
    rfl
  · apply Integrable.of_integral_ne_zero
    rw [packet_exact ha hw]
    unfold weight
    rw [catalan_factorial]
    have P:0<(a/ω^2)^n:=by
      rcases eq_or_lt_of_le ha with Z|T
      · have N:n=0:=by by_contra N;exact H ⟨Z.symm,N⟩
        simp [N]
      · positivity
    positivity

theorem weight_summable {a ω:ℝ} (ha:0≤a) (hw:0<ω) (H:4*a<ω^2) :
    Summable (weight a ω) := by
  have P:0≤4*(a/ω^2):=by positivity
  have Q:4*(a/ω^2)<1:=by rw [←mul_div_assoc,div_lt_one (by positivity)];exact H
  apply Summable.of_nonneg_of_le (fun n=>by unfold weight;positivity) _ ((summable_geometric_of_lt_one P Q).div_const ω)
  intro n
  unfold weight
  rw [mul_pow]
  gcongr
  exact catalan_bound n

theorem actual_Mellin {a ω:ℝ} (ha:0≤a) (hw:0<ω) (H:4*a<ω^2) :
    (∫L,amplitude a L*exp (-ω*L) ∂μ)=∑'n,weight a ω n := by
  have E : (fun L=>amplitude a L*exp (-ω*L))=ᵐ[μ] fun L=>∑'n,packet a ω n L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact tsum_mul_right.symm
  have S : Summable (fun n=>∫ L,‖packet a ω n L‖ ∂μ):=by
    simp_rw [packet_norm_mass ha hw]
    exact weight_summable ha hw H
  rw [integral_congr_ae E,←integral_tsum_of_summable_integral_norm (packet_L1 ha hw) S]
  simp_rw [packet_exact ha hw]

#print axioms catalan_factorial
#print axioms packet_exact
#print axioms actual_Mellin
end AdS5CFT4.Perturbative.DoubleLog
