import AdS5CFT4.SUSY.ThermalLehmannMeasure
import Mathlib.Analysis.Complex.Trigonometric

/-! The actual two-sided thermal Lehmann correlator is
absolutely summable throughout its closed complex-time
strip. Detailed balance proves its KMS reflection,
including both strip boundaries; no contour shift of
an unverified distribution is assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set
open scoped Topology ComplexConjugate

def phase(d:Data)(p:Pair)(z:ℂ):ℂ:= -Complex.I*z*(gap d p:ℂ)
def cell(d:Data)(p:Pair)(z:ℂ):ℂ:=(weight d p:ℂ)*Complex.exp (phase d p z)
def correlator(d:Data)(z:ℂ):ℂ:=∑'p,cell d p z

def closedStrip(d:Data)(z:ℂ):Prop:=-d.beta≤z.im∧z.im≤0

lemma cell_norm(d:Data)(p:Pair)(z:ℂ):‖cell d p z‖=weight d p*exp (z.im*gap d p):=by
  unfold cell phase
  rw [Complex.norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg d p)]
  simp [Complex.mul_re,Complex.mul_im]

def major(d:Data)(p:Pair):ℝ:=weight d p+weight d p.swap
lemma major_nonneg(d:Data)(p:Pair):0≤major d p:=add_nonneg (weight_nonneg d p) (weight_nonneg d p.swap)
lemma major_summable(d:Data):Summable (major d):=(actual_weight_summable d).add (swapWeight_summable d)

theorem actual_cell_strip_bound(d:Data)(p:Pair)(z:ℂ)(Z:closedStrip d z):
    ‖cell d p z‖≤major d p:=by
  rw [cell_norm]
  unfold major
  by_cases H:0≤gap d p
  · have J:exp (z.im*gap d p)≤1:=exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg Z.2 H)
    exact (mul_le_of_le_one_right (weight_nonneg d p) J).trans
      (le_add_of_nonneg_right (weight_nonneg d p.swap))
  · have J:exp (z.im*gap d p)≤exp (-d.beta*gap d p):=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_right Z.1 (le_of_not_ge H))
    have K:weight d p*exp (z.im*gap d p)≤exp (-d.beta*gap d p)*weight d p:=by
      simpa [mul_comm] using (mul_le_mul_of_nonneg_left J (weight_nonneg d p))
    rw [←actual_weight_balance] at K
    exact K.trans (le_add_of_nonneg_left (weight_nonneg d p))

theorem actual_strip_absolute(d:Data)(z:ℂ)(Z:closedStrip d z):Summable (fun p=>‖cell d p z‖):=
  (major_summable d).of_nonneg_of_le (fun _=>norm_nonneg _) (fun p=>actual_cell_strip_bound d p z Z)

lemma phase_KMS(d:Data)(p:Pair)(z:ℂ):
    phase d p (z-Complex.I*d.beta)=phase d p z+((-d.beta*gap d p:ℝ):ℂ):=by
  unfold phase
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma phase_swap(d:Data)(p:Pair)(z:ℂ):phase d p.swap (-z)=phase d p z:=by
  unfold phase
  rw [gap_swap]
  push_cast
  ring

theorem actual_KMS_cell(d:Data)(p:Pair)(z:ℂ):
    cell d p (z-Complex.I*d.beta)=cell d p.swap (-z):=by
  unfold cell
  rw [phase_KMS,phase_swap,Complex.exp_add,←Complex.ofReal_exp,actual_weight_balance]
  push_cast
  ring

lemma real_strip(d:Data)(t:ℝ):closedStrip d t:=by
  unfold closedStrip
  simp [d.beta_pos.le]

lemma lower_strip(d:Data)(t:ℝ):closedStrip d ((t:ℂ)-Complex.I*d.beta):=by
  unfold closedStrip
  simp [Complex.mul_im,d.beta_pos.le]

theorem actual_thermal_KMS(d:Data)(t:ℝ):
    Summable (fun p=>‖cell d p ((t:ℂ)-Complex.I*d.beta)‖) ∧
    Summable (fun p=>‖cell d p (-(t:ℂ))‖) ∧
    correlator d ((t:ℂ)-Complex.I*d.beta)=correlator d (-(t:ℂ)):=by
  refine ⟨actual_strip_absolute d _ (lower_strip d t),?_,?_⟩
  · simpa only [Complex.ofReal_neg] using actual_strip_absolute d _ (real_strip d (-t))
  · unfold correlator
    calc
      _=∑'p:Pair,cell d p.swap (-(t:ℂ)):=tsum_congr (fun p=>actual_KMS_cell d p t)
      _=_:=by
        let f:Pair→ℂ:=fun p=>cell d p (-(t:ℂ))
        have J:∑'p:Pair,f (Equiv.prodComm ℕ ℕ p)=∑'p:Pair,f p:=(Equiv.prodComm ℕ ℕ).tsum_eq f
        exact J

#print axioms actual_strip_absolute
#print axioms actual_KMS_cell
#print axioms actual_thermal_KMS
end AdS5CFT4.SUSY.ThermalLehmann
