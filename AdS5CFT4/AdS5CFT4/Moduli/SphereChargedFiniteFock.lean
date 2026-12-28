import AdS5CFT4.Moduli.SphereChargedSpecies
/-! Absolute ordinary thermal convergence at finite color
rank inside |χ|<1. The unrestricted full collection of actual
free bosonic/fermionic oscillators has an explicit finite product
cutoff and a finite limit. A color-singlet trace, as a positive
subtrace of that free oscillator space, is bounded above.
No interacting SYM partition-function construction is asserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedLetters
open Real Finset Filter Set
open scoped Topology

def degNat(j:ℕ)(i:Fin 6):ℕ:=
  ![(j+1)^2,4*(j+1)^2,(j+1)^2,2*(j+1)*(j+3),4*(j+1)*(j+2),4*(j+1)*(j+2)] i
theorem degNat_cast(j:ℕ)(i:Fin 6):(degNat j i:ℝ)=deg j i:=by
  fin_cases i <;>simp [degNat,deg] <;>push_cast <;>ring

def oscZ(b χ:ℝ)(j:ℕ)(i:Fin 6):ℝ:=if i∈boseSpecies then (1-fug b χ j i)⁻¹ else 1+fug b χ j i
def oscLog(b χ:ℝ)(j:ℕ)(i:Fin 6):ℝ:=if i∈boseSpecies then -log (1-fug b χ j i) else log (1+fug b χ j i)
def shellFreeLog(b χ:ℝ)(j:ℕ):ℝ:=∑i:Fin 6,deg j i*oscLog b χ j i
def fullCut(b χ:ℝ)(d K:ℕ):ℝ:=∏j∈Finset.range K,∏i:Fin 6,(oscZ b χ j i)^(d*degNat j i)
def fullPartition(b χ:ℝ)(d:ℕ):ℝ:=exp ((d:ℝ)*(∑'j,shellFreeLog b χ j))

theorem true_independent_oscillator{b χ:ℝ}(bp:0 < b)(H:|χ|<1)(j:ℕ)(i:Fin 6):
    (i∈boseSpecies → HasSum (fun m:ℕ=>fug b χ j i^m) (oscZ b χ j i)) ∧
    (i∉boseSpecies → (∑m:Fin 2,fug b χ j i^m.val)=oscZ b χ j i):=by
  have R:=fug_range bp H j i
  constructor
  · intro P
    rw [oscZ,if_pos P]
    exact hasSum_geometric_of_lt_one R.1.le R.2
  · intro P
    simp [oscZ,P,Fin.sum_univ_two]

theorem oscZ_positive{b χ:ℝ}(bp:0 < b)(H:|χ|<1)(j:ℕ)(i:Fin 6):0 < oscZ b χ j i:=by
  obtain ⟨P,Q⟩:=fug_range bp H j i
  unfold oscZ
  split
  · exact inv_pos.mpr (sub_pos.mpr Q)
  · positivity
theorem oscZ_log{b χ:ℝ}(bp:0 < b)(H:|χ|<1)(j:ℕ)(i:Fin 6):log (oscZ b χ j i)=oscLog b χ j i:=by
  unfold oscZ oscLog
  split <;>simp [* ,log_inv]

theorem uniform_log_bound{b χ:ℝ}(bp:0 < b)(H:|χ|<1)(j:ℕ)(i:Fin 6):
    0  ≤  oscLog b χ j i ∧ oscLog b χ j i ≤ fug b χ j i/(1-exp (-b*(2*(1-|χ|)))):=by
  let r:=exp (-b*(2*(1-|χ|)))
  let z:=fug b χ j i
  have Z0:0 < z:=(fug_range bp H j i).1
  have Z1:z<1:=(fug_range bp H j i).2
  have R0:0 < r:=exp_pos _
  have R1:r<1:=exp_lt_one_iff.mpr (by nlinarith only [mul_pos bp (sub_pos.mpr H)])
  have ZR:z ≤ r:=fug_uniform bp H j i
  have D:0 < 1-z:=sub_pos.mpr Z1
  have E:0 < 1-r:=sub_pos.mpr R1
  unfold oscLog
  by_cases iB:i∈boseSpecies
  · rw [if_pos iB]
    constructor
    · exact neg_nonneg.mpr (log_nonpos D.le (by linarith))
    · have K:=log_le_sub_one_of_pos (inv_pos.mpr D)
      rw [log_inv] at K
      have Q:(1-z)⁻¹-1=z/(1-z):=by field_simp [D.ne'] <;>ring
      rw [Q] at K
      exact K.trans (div_le_div_of_nonneg_left Z0.le E (sub_le_sub_left ZR _))
  · rw [if_neg iB]
    constructor
    · exact log_nonneg (by linarith)
    · have K:=log_le_sub_one_of_pos (show 0 < 1+z by positivity)
      have A:log (1+z) ≤ z:=by linarith
      exact A.trans ((le_div_iff₀ E).mpr (by nlinarith only [mul_nonneg Z0.le R0.le]))

theorem shell_freeLog_bound{b χ:ℝ}(bp:0 < b)(H:|χ|<1)(j:ℕ):
    0  ≤  shellFreeLog b χ j ∧ shellFreeLog b χ j ≤ 
      speciesTrace b χ j/(1-exp (-b*(2*(1-|χ|)))):=by
  unfold shellFreeLog speciesTrace
  constructor
  · exact Finset.sum_nonneg (fun i _=>mul_nonneg (deg_pos _ _).le (uniform_log_bound bp H j i).1)
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun i _=>by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left (uniform_log_bound bp H j i).2 (deg_pos _ _).le)

theorem actual_full_log_summable{b χ:ℝ}(bp:0 < b)(H:|χ|<1):Summable (shellFreeLog b χ):=by
  have S:Summable (fun j=>speciesTrace b χ j/(1-exp (-b*(2*(1-|χ|))))) :=
    (actual_species_sum (χ:=χ) bp).summable.div_const _
  exact S.of_nonneg_of_le (fun j=>(shell_freeLog_bound bp H j).1) (fun j=>(shell_freeLog_bound bp H j).2)

theorem actual_full_product{b χ:ℝ}(bp:0 < b)(H:|χ|<1)(d K:ℕ):
    fullCut b χ d K=exp ((d:ℝ)*(∑j∈Finset.range K,shellFreeLog b χ j)):=by
  unfold fullCut shellFreeLog
  simp_rw [Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  apply Finset.prod_congr rfl
  intro i hi
  rw [←oscZ_log bp H,←degNat_cast]
  have E:(d:ℝ)*((degNat j i:ℝ)*log (oscZ b χ j i))=(d*degNat j i:ℕ)*log (oscZ b χ j i):=by push_cast;ring
  rw [E,exp_nat_mul,exp_log (oscZ_positive bp H j i)]

theorem actual_finite_color_convergence{b χ:ℝ}(bp:0 < b)(H:|χ|<1)(d:ℕ):
    Tendsto (fullCut b χ d) atTop (𝓝 (fullPartition b χ d)):=by
  have S:=(actual_full_log_summable bp H).hasSum.tendsto_sum_nat
  have L:=Real.continuous_exp.continuousAt.tendsto.comp (S.const_mul (d:ℝ))
  unfold fullPartition
  apply L.congr'
  filter_upwards with K
  exact (actual_full_product bp H d K).symm

#print axioms true_independent_oscillator
#print axioms actual_full_product
#print axioms actual_finite_color_convergence
end AdS5CFT4.Moduli.ChargedLetters
