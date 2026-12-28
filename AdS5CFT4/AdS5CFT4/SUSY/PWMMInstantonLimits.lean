import AdS5CFT4.SUSY.PWMMInstantonCompact
import AdS5CFT4.SUSY.PWMMInstantonPotential
/-! Endpoint action primitive for two distinct fuzzy representations,
with true ordinary limiting integral (positive r), not a claim
that a pair of arbitrary vacua admits a BPS path. -/
noncomputable section
namespace AdS5CFT4.SUSY.PWMM.Instanton
open MeasureTheory Filter
open scoped Topology

def potentialC (s:ℝ):ℝ:=
  (A s^2*(1-D₁ s+D₂ s)+B s^2*(1-D₂ s+D₃ s)+D₁ s^2+D₂ s^2+D₃ s^2)/2

lemma compact_potential {r:ℝ}(H:0<r):potential r=potentialC (compact r):=by
  obtain ⟨a0,b0,d1,d2,d3⟩:=compact_profile H
  simp only [potential,potentialC,a0,b0,d1,d2,d3]

theorem endpoint_potential : potentialC 0=1/4 ∧ potentialC 1=1 := by
  have ⟨a0,b0,d10,d20,d30,a1,b1,d11,d21,d31⟩:=compact_endpoint_values
  constructor
  · norm_num [potentialC,a0,b0,d10,d20,d30]
  · norm_num [potentialC,a1,b1,d11,d21,d31,Real.sq_sqrt]

lemma continuous_potentialC {s:ℝ} (hf:f s≠0) (hg:g s≠0) : ContinuousAt potentialC s := by
  have FC:ContinuousAt f s:=by unfold f;fun_prop
  have GC:ContinuousAt g s:=by unfold g;fun_prop
  have AC:ContinuousAt A s:=((GC.div (FC.pow 2) (pow_ne_zero _ hf)).sqrt)
  have BC:ContinuousAt B s:=((((continuousAt_id.pow 3).mul FC).div (GC.pow 2) (pow_ne_zero _ hg)).sqrt)
  have DC:ContinuousAt D₁ s:=continuousAt_const.div (FC.const_mul 2) (by exact mul_ne_zero (by norm_num:(2:ℝ)≠0) hf)
  have FC3:ContinuousAt D₃ s:=continuousAt_id.neg.div (GC.const_mul 2) (by exact mul_ne_zero (by norm_num:(2:ℝ)≠0) hg)
  have EC:ContinuousAt D₂ s:=DC.neg.sub FC3
  have T1:ContinuousAt (fun r=>A r^2*(1-D₁ r+D₂ r)) s:=
    (AC.pow 2).mul ((continuousAt_const.sub DC).add EC)
  have T2:ContinuousAt (fun r=>B r^2*(1-D₂ r+D₃ r)) s:=
    (BC.pow 2).mul ((continuousAt_const.sub EC).add FC3)
  exact ((((T1.add T2).add (DC.pow 2)).add (EC.pow 2)).add (FC3.pow 2)).div_const 2


lemma continuous_potential0:ContinuousAt potentialC 0:=continuous_potentialC (by norm_num [f]) (by norm_num [g])
lemma continuous_potential1:ContinuousAt potentialC 1:=continuous_potentialC (by norm_num [f]) (by norm_num [g])

theorem potential_low:Tendsto potential (𝓝[>] (0:ℝ)) (𝓝 (1/4)) := by
  have C:=continuous_potential0.tendsto.comp compact_low
  rw [endpoint_potential.1] at C
  exact C.congr' (by
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)] with r hr
    exact (compact_potential hr).symm)

theorem potential_high:Tendsto potential atTop (𝓝 1) := by
  have C:=continuous_potential1.tendsto.comp compact_high
  rw [endpoint_potential.2] at C
  exact C.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (compact_potential hr).symm)

theorem total_radial_action :
    Tendsto (fun T:ℝ=>∫r in T⁻¹..T,velSq r/r) atTop (𝓝 (3/4)) := by
  have J:Tendsto (fun T:ℝ=>T⁻¹) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_inv_atTop_zero,by filter_upwards [eventually_gt_atTop (0:ℝ)] with T H;exact inv_pos.mpr H⟩
  have C:=potential_high.sub (potential_low.comp J)
  norm_num at C
  exact C.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T HT
    exact (finite_r_action (inv_pos.mpr HT) HT).symm)

#print axioms endpoint_potential
#print axioms total_radial_action
end AdS5CFT4.SUSY.PWMM.Instanton
