import AdS5CFT4.Perturbative.DefectTadpolePropagator
import AdS5CFT4.Perturbative.DefectKonishiTadpoleFunnel

/-! Planar one-loop holomorphic length-four Konishi one-point
tadpole in rank-jump D3-D5, physical convention x=λ/(16π²).
Use the actual measured two neighboring-field contractions and the
dimensionally regularized propagator combination, not a supplied
Konishi tadpole coefficient. Bulk eigenstate/normalization corrections
at one loop are separate; the planar lollipop vanishes as a physical
input (arXiv:1611.04603 §6.1/App.D). This is the raw polynomial
tadpole plus counterterm, not a full normalized defect OPE coefficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectKonishi
open Complex

def schemeConstant:ℝ := (Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2

def regulator(eps z:ℝ):ℂ :=
  -(1:ℂ)/(2*(eps:ℂ))+(schemeConstant:ℂ)-(Real.log z:ℂ)

/-- The common planar propagator prefactor is λ/(32π² z²).
Equal complex flavors subtract the easy propagator. The antisymmetric
projector −i ε_{ijl} t_l/z² is the negative classical commutator. -/
def rawTadpole(k:ℕ)(x eps z:ℝ):ℂ :=
  (x:ℂ)/(2*(z:ℂ)^2)*diagProp (k:ℝ) (regulator eps z)*amputateK k z -
  (x:ℂ)/2*skewProp (k:ℝ) (regulator eps z)*commutedK k z

theorem actual_rawTadpole(k:ℕ)(hk:2≤k)(x eps z:ℝ)(hz:z≠0):
    rawTadpole k x eps z=(x:ℂ)*
      (4+12*(regulator eps z+digamma (realA (k:ℝ))))*treeK k z:=by
  have J:=actual_prop_combinations (k:ℝ) (by exact_mod_cast hk) (regulator eps z)
  unfold rawTadpole
  rw [J.1,J.2,actual_amputateK k z hz,actual_commutedK]
  field_simp [Complex.ofReal_ne_zero.mpr hz] <;> ring

/-- MS source pole determined by the distinct bulk one-loop
Konishi dimension coefficient 12 (the earlier actual SU2 spin-chain
and SL2 Baxter state computations). -/
def counterMS(k:ℕ)(x eps z:ℝ):ℂ :=6*(x:ℂ)/(eps:ℂ)*treeK k z

def counterMSbar(k:ℕ)(x eps z:ℝ):ℂ :=
  counterMS k x eps z-12*(x:ℂ)*(schemeConstant:ℂ)*treeK k z

theorem actual_MS(k:ℕ)(hk:2≤k)(x eps z:ℝ)(he:eps≠0)(hz:z≠0):
    rawTadpole k x eps z+counterMS k x eps z=
      (x:ℂ)*(4+12*((schemeConstant:ℂ)-(Real.log z:ℂ)+digamma (realA (k:ℝ))))*treeK k z:=by
  rw [actual_rawTadpole k hk x eps z hz]
  unfold counterMS regulator
  field_simp [Complex.ofReal_ne_zero.mpr he] <;> ring

theorem actual_MSbar(k:ℕ)(hk:2≤k)(x eps z:ℝ)(he:eps≠0)(hz:z≠0):
    rawTadpole k x eps z+counterMSbar k x eps z=
      (x:ℂ)*(4+12*(digamma (realA (k:ℝ))-(Real.log z:ℂ)))*treeK k z:=by
  unfold counterMSbar
  rw [←add_sub_assoc,actual_MS k hk x eps z he hz]
  ring

theorem treeK_nonzero(k:ℕ)(hk:2≤k)(z:ℝ)(hz:z≠0):treeK k z≠0:=by
  rw [actual_treeK k z hz]
  have H:(2:ℝ)≤k:=by exact_mod_cast hk
  have N:(k:ℂ)≠0:=by exact_mod_cast (show k≠0 by omega)
  have P:(k:ℂ)^2-1≠0:=by
    have T:0<(k:ℝ)^2-1:=by nlinarith [sq_nonneg ((k:ℝ)-2)]
    exact_mod_cast T.ne'
  exact div_ne_zero (mul_ne_zero N P)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz)))

def relativeMSbar(k:ℕ)(x eps z:ℝ):ℂ :=
  (rawTadpole k x eps z+counterMSbar k x eps z)/treeK k z

theorem actual_relative(k:ℕ)(hk:2≤k)(x eps z:ℝ)(he:eps≠0)(hz:z≠0):
    relativeMSbar k x eps z=(x:ℂ)*(4+12*(digamma (realA (k:ℝ))-(Real.log z:ℂ))):=by
  unfold relativeMSbar
  rw [actual_MSbar k hk x eps z he hz,mul_div_cancel_right₀ _ (treeK_nonzero k hk z hz)]

/-- Exact relative change at two positive defect distances in the
selected one-loop correction (no unknown finite normalization enters).
It has the logarithm of a dimension shift +12 x, with the minus sign
required by spatial decay. -/
theorem physical_log_shift(k:ℕ)(hk:2≤k)(x eps z w:ℝ)(he:eps≠0)
    (hz:0<z)(hw:0<w):
    relativeMSbar k x eps z-relativeMSbar k x eps w=
      -12*(x:ℂ)*(Real.log (z/w):ℂ):=by
  rw [actual_relative k hk x eps z he hz.ne',actual_relative k hk x eps w he hw.ne',
    Real.log_div hz.ne' hw.ne',Complex.ofReal_sub]
  ring

#print axioms actual_rawTadpole
#print axioms actual_MSbar
#print axioms physical_log_shift
end AdS5CFT4.Perturbative.DefectKonishi
