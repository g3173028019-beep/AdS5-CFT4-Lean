import AdS5CFT4.SUSY.OTOCTraceCap
/-! The actual finite energy-regulated matrix trace has uniform
growth control throughout the closed thermal strip; establish it
from the absolute finite entry sums. -/
noncomputable section
open BigOperators Matrix Complex
namespace AdS5CFT4.SUSY.OTOC
variable {J:Type*} [Fintype J] [DecidableEq J]

def waveBound(d:TraceData J)(i j:J):ℝ:=
  Real.exp (d.β/4 * |d.E i-d.E j|)*‖d.W i j‖

lemma waveBound_nonneg(d:TraceData J)(i j:J):0≤waveBound d i j:=by unfold waveBound; positivity

theorem actual_wave_bound(d:TraceData J)(z:ℂ)(hz:|z.im|≤d.β/4)(i j:J):
    ‖wave d z i j‖≤waveBound d i j:=by
  unfold wave waveBound
  rw [norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,one_mul,sub_zero,zero_sub]
  have h₁:-(z.im*(d.E i-d.E j))≤|z.im*(d.E i-d.E j)|:=neg_le_abs _
  rw [abs_mul] at h₁
  calc
    _≤|z.im| * |d.E i-d.E j|:=by linarith
    _≤d.β/4 * |d.E i-d.E j|:=mul_le_mul_of_nonneg_right hz (abs_nonneg _)

def blockBound(d:TraceData J)(i j:J):ℝ:=
  ‖y d i‖*∑k:J,‖d.V i k‖*‖y d k‖*waveBound d k j

lemma blockBound_nonneg(d:TraceData J)(i j:J):0≤blockBound d i j:=by
  unfold blockBound
  exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k _=>
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (waveBound_nonneg _ _ _))

theorem actual_block_bound(d:TraceData J)(z:ℂ)(hz:|z.im|≤d.β/4)(i j:J):
    ‖block d z i j‖≤blockBound d i j:=by
  unfold block blockBound
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _≤∑k:J,‖d.V i k*y d k*wave d z k j‖:=norm_sum_le _ _
    _≤_:=by
      apply Finset.sum_le_sum
      intro k hk
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (actual_wave_bound d z hz k j)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

def stripGrowth(d:TraceData J):ℝ:=∑i:J,∑j:J,blockBound d i j*blockBound d j i

theorem actual_raw_growth(d:TraceData J)(z:ℂ)(hz:|z.im|≤d.β/4):
    ‖raw d z‖≤stripGrowth d:=by
  unfold raw stripGrowth
  rw [trace_read]
  calc
    _≤∑i:J,‖∑j:J,block d z i j*block d z j i‖:=norm_sum_le _ _
    _≤∑i:J,∑j:J,‖block d z i j*block d z j i‖:=
      Finset.sum_le_sum fun _ _=>norm_sum_le _ _
    _≤_:=by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul (actual_block_bound d z hz i j) (actual_block_bound d z hz j i)
        (norm_nonneg _) (blockBound_nonneg d i j)

theorem actual_physical_growth [Nonempty J](d:TraceData J)(z:ℂ)(hz:|z.im|≤d.β/4):
    ‖physical d z‖≤stripGrowth d/part d:=by
  unfold physical
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (part_pos d)]
  exact div_le_div_of_nonneg_right (actual_raw_growth d z hz) (part_pos d).le

theorem actual_physical_analytic(d:TraceData J):Differentiable ℂ (physical d):=by
  unfold physical
  exact (actual_analytic d).div_const _

#print axioms actual_raw_growth
#print axioms actual_physical_growth
#print axioms actual_physical_analytic
end AdS5CFT4.SUSY.OTOC
