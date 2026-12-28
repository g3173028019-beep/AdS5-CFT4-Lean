import AdS5CFT4.Moduli.CoulombThermalHolonomyWinding
import AdS5CFT4.Moduli.CoulombFermionRestCount
/-! Genuine oscillator counting for the independently checked
massive W multiplet: eight bosonic occupations and eight fermionic
occupations (each 0 or 1). The spacetime eigenvalue and the color
phase are the original shifted roots. Quantization into the free
oscillator Fock spaces is the standard Gaussian input; no
interaction/Haar measure is assumed in the fixed-holonomy trace. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombFermion.Holonomy
open Complex Real Finset
open scoped BigOperators

def boseTrace(z:ℂ):ℂ:=∑'n:ℕ,z^n
def fermiTrace(z:ℂ):ℂ:=∑ n:Fin 2,z^n.val
def gradedFermi(z:ℂ):ℂ:=∑ n:Fin 2,(-z)^n.val

theorem genuine_boson_partition(z:ℂ)(hz:‖z‖<1):boseTrace z=(1-z)⁻¹:=
  (hasSum_geometric_of_norm_lt_one hz).tsum_eq

theorem genuine_fermion_partition(z:ℂ):fermiTrace z=1+z:=by simp [fermiTrace,Fin.sum_univ_two]
theorem genuine_graded_partition(z:ℂ):gradedFermi z=1-z:=by simp [gradedFermi,Fin.sum_univ_two,sub_eq_add_neg]

def multipletThermal(z:ℂ):ℂ:=(boseTrace z)^8*(fermiTrace z)^8
def multipletPeriodic(z:ℂ):ℂ:=(boseTrace z)^8*(gradedFermi z)^8

theorem genuine_periodic_cancellation(z:ℂ)(hz:‖z‖<1):
    multipletPeriodic z=1:=by
  have zn:1-z≠0:=by
    intro e
    have t:z=1:=by linear_combination -e
    rw [t,norm_one] at hz
    linarith
  rw [multipletPeriodic,genuine_boson_partition z hz,genuine_graded_partition,←mul_pow,inv_mul_cancel₀ zn,one_pow]

theorem thermal_one_root_log(r θ:ℝ)(hr:0≤r)(h:r<1):
    Real.log ‖multipletThermal (fugacity r θ)‖=8*thermalGain r θ:=by
  let z:=fugacity r θ
  have H:‖z‖<1:=by rw [fugacity_norm r θ hr];exact h
  have zn:1-z≠0:=by
    intro e
    have t:z=1:=by linear_combination -e
    rw [t,norm_one] at H
    linarith
  have zp:1+z≠0:=by
    intro e
    have t:z= -1:=by linear_combination e
    rw [t,norm_neg,norm_one] at H
    linarith
  rw [multipletThermal,genuine_boson_partition _ H,genuine_fermion_partition,norm_mul,norm_pow,norm_pow,norm_inv]
  rw [Real.log_mul (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr zn))) (pow_ne_zero _ (norm_ne_zero_iff.mpr zp)),
    Real.log_pow,Real.log_pow,Real.log_inv]
  unfold thermalGain
  ring

theorem root_fugacity_conj(r θ:ℝ):star (fugacity r θ)=fugacity r (-θ):=by
  unfold fugacity
  rw [star_mul,Complex.star_def,Complex.conj_ofReal,←Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg]
  rw [mul_comm]

theorem thermalGain_even(r θ:ℝ):thermalGain r (-θ)=thermalGain r θ:=by
  unfold thermalGain
  rw [←root_fugacity_conj]
  have A:1+star (fugacity r θ)=star (1+fugacity r θ):=by simp
  have B:1-star (fugacity r θ)=star (1-fugacity r θ):=by simp
  rw [A,B,norm_star,norm_star]

/-- Both oriented color roots are conjugate. A pair has log weight
16 times the real one-species thermal gain, as opposed to periodic
exact product 1. -/
theorem thermal_pair_log(r θ:ℝ)(hr:0≤r)(h:r<1):
    Real.log ‖multipletThermal (fugacity r θ)‖+
      Real.log ‖multipletThermal (fugacity r (-θ))‖=16*thermalGain r θ:=by
  rw [thermal_one_root_log r θ hr h,thermal_one_root_log r (-θ) hr h,thermalGain_even]
  ring

def rootReadout{N:ℕ}(r:Fin N→Fin N→ℝ)(θ:Fin N→ℝ):ℝ:=
    8*∑a:Fin N,∑b:Fin N,thermalGain (r a b) (θ a-θ b)

theorem finite_color_holonomy_max{N:ℕ}(r:Fin N→Fin N→ℝ)(θ:Fin N→ℝ)
    (hr:∀a b,0≤r a b)(h:∀a b,r a b<1):
    rootReadout r θ≤rootReadout r 0:=by
  unfold rootReadout
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum;intro a _
  apply sum_le_sum;intro b _
  simpa using actual_thermal_holonomy_max (r a b) (θ a-θ b) (hr a b) (h a b)

theorem finite_color_holonomy_strict{N:ℕ}(r:Fin N→Fin N→ℝ)(θ:Fin N→ℝ)
    (hr:∀a b,0≤r a b)(h:∀a b,r a b<1)(a b:Fin N)(hp:0<r a b)
    (hc:Real.cos (θ a-θ b)<1):
    rootReadout r θ<rootReadout r 0:=by
  unfold rootReadout
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply sum_lt_sum
  · intro i _
    apply sum_le_sum;intro j _
    simpa using actual_thermal_holonomy_max (r i j) (θ i-θ j) (hr i j) (h i j)
  · refine ⟨a,mem_univ _,?_⟩
    apply sum_lt_sum
    · intro j _
      simpa using actual_thermal_holonomy_max (r a j) (θ a-θ j) (hr a j) (h a j)
    · refine ⟨b,mem_univ _,?_⟩
      simpa using actual_thermal_holonomy_strict (r a b) (θ a-θ b) hp (h a b) hc

#print axioms genuine_periodic_cancellation
#print axioms thermal_one_root_log
#print axioms thermal_pair_log
#print axioms finite_color_holonomy_strict
end AdS5CFT4.Moduli.CoulombFermion.Holonomy
