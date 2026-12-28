import AdS5CFT4.SUSY.ThermalMatsubaraRead
import Mathlib.Analysis.Normed.Group.Tannery
import AdS5CFT4.SUSY.ThermalStaticScalar

/-! Genuine finite-reference static retarded limit.
Detailed balance cancels the small-frequency inverse
denominator, so no strict positive spectral gap is
assumed. The zero-Matsubara mismatch is precisely the
positive measure of all equal-energy transitions,
not just the diagonal matrix elements. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Complex Filter Set MeasureTheory
open scoped Topology

lemma static_resolvent_bound(d:Data)(p:Pair){η:ℝ}(P:0<η):
    ‖resolventCell d p (Complex.I*η)‖≤d.beta*major d p:=by
  by_cases H:gap d p=0
  · simp [resolventCell,zero_gap_signed d p H,mul_nonneg d.beta_pos.le (major_nonneg d p)]
  · have J:|gap d p|≤‖Complex.I*(η:ℂ)-(gap d p:ℂ)‖:=by
      simpa [Complex.mul_re,abs_neg] using Complex.abs_re_le_norm
        (Complex.I*(η:ℂ)-(gap d p:ℂ))
    have K : 0 < |gap d p| := abs_pos.mpr H
    calc
      _=|signedWeight d p|/‖Complex.I*(η:ℂ)-(gap d p:ℂ)‖:=by
        rw [resolventCell,norm_div,Complex.norm_real,Real.norm_eq_abs]
      _≤|signedWeight d p|/|gap d p|:=div_le_div_of_nonneg_left (abs_nonneg _) K J
      _=‖staticWeight d p‖:=by rw [staticWeight,norm_div,Real.norm_eq_abs,Real.norm_eq_abs]
      _≤_:=staticWeight_abs_bound d p

lemma static_resolvent_cell_limit(d:Data)(p:Pair):
    Tendsto (fun η:ℝ=>resolventCell d p (Complex.I*η)) (𝓝[>] 0)
      (𝓝 (-(staticWeight d p:ℂ))) :=by
  by_cases H:gap d p=0
  · simpa [resolventCell,staticWeight,H,zero_gap_signed d p H] using
      (tendsto_const_nhds : Tendsto (fun _:ℝ=>(0:ℂ)) (𝓝[>] 0) (𝓝 0))
  · exact scalar_resolvent_limit (signedWeight d p) (gap d p) H

def staticRetarded(d:Data):ℂ:= -((∑'p,staticWeight d p:ℝ):ℂ)

theorem actual_static_retarded_limit(d:Data):
    Tendsto (fun η:ℝ=>retarded d (Complex.I*η)) (𝓝[>] 0) (𝓝 (staticRetarded d)):=by
  have H:=tendsto_tsum_of_dominated_convergence ((major_summable d).mul_left d.beta)
    (static_resolvent_cell_limit d) (by
      filter_upwards [self_mem_nhdsWithin] with η E
      exact fun p=>static_resolvent_bound d p E)
  have K:(∑'p:Pair,-(staticWeight d p:ℂ))=staticRetarded d:=by
    rw [tsum_neg,←Complex.ofReal_tsum,staticRetarded]
  rw [K] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with η E
  exact (actual_retarded_response d (by simpa [Complex.mul_im] using E)).symm

theorem actual_thermal_static_mismatch(d:Data):
    matsubara d 0+staticRetarded d=(d.beta*spectralMass d 0:ℝ) ∧
      (matsubara d 0= -staticRetarded d ↔ spectralMass d 0=0):=by
  have H:matsubara d 0+staticRetarded d=(d.beta*spectralMass d 0:ℝ):=by
    rw [actual_matsubara_static,staticRetarded]
    ring
  refine ⟨H,?_⟩
  constructor
  · intro E
    rw [E,neg_add_cancel] at H
    have K:0=d.beta*spectralMass d 0:=by exact_mod_cast H
    exact (mul_eq_zero.mp K.symm).resolve_left (ne_of_gt d.beta_pos)
  · intro E
    rw [E,mul_zero,ofReal_zero] at H
    exact eq_neg_of_add_eq_zero_left H

#print axioms actual_static_retarded_limit
#print axioms actual_thermal_static_mismatch
end AdS5CFT4.SUSY.ThermalLehmann
