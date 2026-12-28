import AdS5CFT4.Gauge.STULongNeutralMatterUnique
import AdS5CFT4.Gauge.STULongNeutralSoundEnds
import AdS5CFT4.Gauge.STULongActualEvans
/-! A genuine nonzero source determinant at one explicitly
specified regular comparison frequency (neutral black D3).
The whole original coupled state, all six ingoing seeds and
the physical UV limits are the same as in the unequal-charge
construction. Not an estimate from a numerical determinant. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology
theorem neutral_evans_nonzero(B:IngoingBasis (0:Charge) 1 (fun i=>le_rfl) 2 4):
    sourceEvans B≠0:=by
  intro H
  obtain ⟨c,cn,C⟩:=(source_evans_zero_iff B).mp H
  let u:=horizonCombo B.u c
  let y:=horizonCombo B.y c
  have Y:AnalyticAt ℝ y 0:=ingoing_combo_analytic B c
  have J(r:ℝ)(hr:1<r):HasDerivAt u (physSlope (0:Charge) 1 (fun i=>le_rfl) 2 4 (r,u r)) r:=
    ingoing_combo_evolve B c hr
  have M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+B.δ)):=actual_ingoing_combo_match B c
  have S:=actual_combo_source_limit B c
  have R:=actual_combo_response_limit B c
  have D:=neutral_uv_ode u J
  have E:=neutral_sound_seed_zero B.δpos Y M J (by exact S) C
  have X(i:Fin 2):∀t∈Ioo (0:ℝ) 1,uvPhysicalState u t (nBFVal i)=0:=
    neutral_bf_zero B.δpos Y M D S R C i
  have Q(i:N):∀t∈Ioo (0:ℝ) 1,uvPhysicalState u t (nElVal i)=0:=
    neutral_el_zero B.δpos Y M D S R C i
  have val_zero(i:Fin 15)(W:weight i=0)(V:∀t∈Ioo (0:ℝ) 1,uvPhysicalState u t i=0):y 0 i=0:=by
    have T:=neutral_weight_zero_read B.δpos Y M i W
    have L:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),uvPhysicalState u t i/nPhase t=0:=by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with t ht
      rw [V t ht,zero_div]
    exact tendsto_nhds_unique_of_eventuallyEq T tendsto_const_nhds L
  apply cn
  funext i
  have H:=ingoing_combo_seed_read B c i
  change y 0 (valIndex i)=c i at H
  rw [←H]
  fin_cases i
  · exact E
  · exact val_zero _ rfl (X 0)
  · exact val_zero _ rfl (X 1)
  · exact val_zero _ rfl (Q 0)
  · exact val_zero _ rfl (Q 1)
  · exact val_zero _ rfl (Q 2)
theorem actual_neutral_comparison_exists:∃B:IngoingBasis (0:Charge) 1 (fun i=>le_rfl) 2 4,sourceEvans B≠0:=by
  have hp:(0:ℝ)<1:=by norm_num
  have qp:∀i:N,0≤(0:Charge) i:=fun _=>le_rfl
  have temp:0<2+STUTensor.s1 (0:Charge) 1-STUTensor.s3 (0:Charge) 1:=by
    norm_num [STUTensor.s1,STUTensor.s3,STUTensor.a]
  have hs:(0:ℝ)<(2:ℂ).re:=by norm_num
  have hk:(4:ℝ)≠0:=by norm_num
  obtain ⟨B⟩:=actual_ingoing_basis_exists hp qp temp hs hk
  have E:IngoingBasis (0:Charge) 1 (fun i=>le_rfl) 2 4:=by simpa using B
  exact ⟨E,neutral_evans_nonzero E⟩
#print axioms neutral_evans_nonzero
#print axioms actual_neutral_comparison_exists
end AdS5CFT4.Gauge.STULongDual
