import AdS5CFT4.SUSY.ThermalLehmannFrequencyRead

/-! Actual thermal commutator spectral function at
finite coupling. It is the signed difference of the two
genuine positive Lehmann weights. Detailed balance binds
its sign, oddness and the finite-reference derivative
bound which is essential for the zero-frequency limit.
Hermitian regulated source and finite Z/reference
remain physical data, no continuum assumption. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set
open scoped Topology

def signedWeight(d:Data)(p:Pair):ℝ:=weight d p-weight d p.swap

lemma signedWeight_bound(d:Data)(p:Pair):‖signedWeight d p‖≤major d p:=by
  unfold signedWeight major
  exact (norm_sub_le _ _).trans_eq (by
    rw [Real.norm_of_nonneg (weight_nonneg d p),Real.norm_of_nonneg (weight_nonneg d p.swap)])

theorem actual_signed_absolute(d:Data):Summable (fun p=>‖signedWeight d p‖):=
  (major_summable d).of_nonneg_of_le (fun _=>norm_nonneg _) (signedWeight_bound d)

lemma signedWeight_swap(d:Data)(p:Pair):signedWeight d p.swap= -signedWeight d p:=by
  simp [signedWeight]

theorem signedWeight_physical(d:Data)(p:Pair):
    signedWeight d p=(1-exp (-d.beta*gap d p))*weight d p:=by
  unfold signedWeight
  rw [actual_weight_balance]
  ring

lemma positive_gap_signed(d:Data)(p:Pair)(P:0≤gap d p):0≤signedWeight d p:=by
  rw [signedWeight_physical]
  exact mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [d.beta_pos]) P))) (weight_nonneg d p)

lemma zero_gap_signed(d:Data)(p:Pair)(P:gap d p=0):signedWeight d p=0:=by
  rw [signedWeight_physical,P,mul_zero,exp_zero,sub_self,zero_mul]

def density(d:Data)(ω:ℝ):ℝ:=spectralMass d ω-spectralMass d (-ω)

theorem actual_density_balance(d:Data)(ω:ℝ):
    density d ω=(1-exp (-d.beta*ω))*spectralMass d ω:=by
  unfold density
  rw [actual_detailed_balance]
  ring

lemma density_odd(d:Data)(ω:ℝ):density d (-ω)= -density d ω:=by simp [density]

lemma density_nonneg(d:Data)(ω:ℝ)(P:0≤ω):0≤density d ω:=by
  rw [actual_density_balance]
  exact mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [d.beta_pos]) P))) (spectral_nonneg d ω)

lemma density_zero(d:Data):density d 0=0:=by simp [density]

def densityCell(d:Data)(p:Pair)(t:ℝ):ℂ:=(signedWeight d p:ℂ)*oscillation (gap d p) t

lemma real_cell_oscillation(d:Data)(p:Pair)(t:ℝ):cell d p t=(weight d p:ℂ)*oscillation (gap d p) t:=by
  unfold cell oscillation phase
  congr 2
  ring

def commutator(d:Data)(t:ℝ):ℂ:=correlator d t-correlator d (-(t:ℂ))

theorem actual_commutator_sum(d:Data)(t:ℝ):commutator d t=∑'p,densityCell d p t:=by
  unfold commutator correlator
  have K:∑'p:Pair,cell d p.swap (-(t:ℂ))=∑'p:Pair,cell d p (-(t:ℂ)):=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun p:Pair=>cell d p (-(t:ℂ)))
  rw [←K]
  have A:Summable (fun p=>cell d p t):=(actual_strip_absolute d _ (real_strip d t)).of_norm
  have B0:Summable (fun p=>cell d p (-(t:ℂ))):=by
    simpa only [Complex.ofReal_neg] using (actual_strip_absolute d _ (real_strip d (-t))).of_norm
  have B:Summable (fun p:Pair=>cell d p.swap (-(t:ℂ))):=(Equiv.prodComm ℕ ℕ).summable_iff.mpr B0
  rw [←A.tsum_sub B]
  apply tsum_congr
  intro p
  rw [real_cell_oscillation]
  unfold cell
  rw [phase_swap]
  unfold phase densityCell signedWeight oscillation
  push_cast
  have H: -Complex.I*(t:ℂ)*(gap d p:ℂ)= -Complex.I*(gap d p:ℂ)*t:=by ring
  rw [H]
  ring

lemma densityCell_norm(d:Data)(p:Pair)(t:ℝ):‖densityCell d p t‖=‖signedWeight d p‖:=by
  unfold densityCell
  rw [norm_mul,oscillation_norm,Complex.norm_real,mul_one]

-- Crucial bound for the zero-Matsubara response, not
-- an assumption of a nonzero spectral gap near ω=0.
theorem actual_static_weight_bound(d:Data)(p:Pair)(N:gap d p≠0):
    ‖signedWeight d p/gap d p‖≤d.beta*major d p:=by
  have posCase (q:Pair)(P:0<gap d q):‖signedWeight d q/gap d q‖≤d.beta*weight d q:=by
    rw [Real.norm_of_nonneg (div_nonneg (positive_gap_signed d q P.le) P.le),div_le_iff₀ P,
      signedWeight_physical]
    have H:1-exp (-d.beta*gap d q)≤d.beta*gap d q:=by linarith [Real.add_one_le_exp (-d.beta*gap d q)]
    nlinarith [mul_le_mul_of_nonneg_right H (weight_nonneg d q)]
  by_cases H:0<gap d p
  · exact (posCase p H).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (weight_nonneg d p.swap)) d.beta_pos.le)
  · have P:0<gap d p.swap:=by rw [gap_swap];exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt H) N)
    have K:=posCase p.swap P
    rw [signedWeight_swap,gap_swap,neg_div_neg_eq] at K
    exact K.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (weight_nonneg d p)) d.beta_pos.le)

#print axioms actual_density_balance
#print axioms actual_commutator_sum
#print axioms actual_static_weight_bound
end AdS5CFT4.SUSY.ThermalLehmann
