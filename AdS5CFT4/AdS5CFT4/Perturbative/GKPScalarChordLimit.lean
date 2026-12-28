import AdS5CFT4.Perturbative.GKPScalarPhysicalChord

/-! The measured physical rapidity chord tends to the velocity response
at coincidence, jointly as the coupling and second endpoint move.
A single true thermal L¹ cap follows from actual finite-g vacuum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_pChord_limit{ι:Type*}{F:Filter ι}[F.IsCountablyGenerated]{a v:ι→ℝ}{g u:ℝ}
    (G:Tendsto a F (𝓝 g))(V:Tendsto v F (𝓝 u)):
    Tendsto (fun h=>pChord (a h) u (v h)) F (𝓝 (pChord g u u)):=by
  let C:=vacuumLocalCap g
  have C0:0≤C:=vacuumLocalCap_nonneg g
  have J:Tendsto (fun h=>∫t in Ioi (0:ℝ),physicalQuotient (a h) t*holeWeight t*chordCos u (v h) t) F
      (𝓝 (∫t in Ioi (0:ℝ),physicalQuotient g t*holeWeight t*chordCos u u t)):=by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun t=>C*holeWeight t)
    · exact Eventually.of_forall (fun h=>(pChord_L1 _ _ _).aestronglyMeasurable)
    · filter_upwards [G (actual_vacuum_locally_bounded g)] with h H
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (H t) (holeWeight_nonneg T)) (chordCos_bound _ _ _)
        (abs_nonneg _) (mul_nonneg C0 (holeWeight_nonneg T))).trans_eq (by ring)
    · exact holeWeight_L1.const_mul C
    · apply ae_of_all
      intro t
      exact (((actual_quotient_cont g t).comp G).mul_const (holeWeight t)).mul
        ((chordCos_cont_v u t).continuousAt.tendsto.comp V)
  unfold pChord
  exact (((G.pow 2).const_mul 8).mul J).const_sub 2

theorem actual_eChord_limit{ι:Type*}{F:Filter ι}[F.IsCountablyGenerated]{a v:ι→ℝ}{g u:ℝ}
    (G:Tendsto a F (𝓝 g))(V:Tendsto v F (𝓝 u)):
    Tendsto (fun h=>eChord (a h) u (v h)) F (𝓝 (eChord g u u)):=by
  let C:=vacuumLocalCap g
  have C0:0≤C:=vacuumLocalCap_nonneg g
  have J:Tendsto (fun h=>∫t in Ioi (0:ℝ),physicalQuotient (a h) (-t)*holeWeight t*chordSin u (v h) t) F
      (𝓝 (∫t in Ioi (0:ℝ),physicalQuotient g (-t)*holeWeight t*chordSin u u t)):=by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun t=>C*holeWeight t)
    · exact Eventually.of_forall (fun h=>(eChord_L1 _ _ _).aestronglyMeasurable)
    · filter_upwards [G (actual_vacuum_locally_bounded g)] with h H
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (H (-t)) (holeWeight_nonneg T)) (chordSin_bound _ _ _)
        (abs_nonneg _) (mul_nonneg C0 (holeWeight_nonneg T))).trans_eq (by ring)
    · exact holeWeight_L1.const_mul C
    · apply ae_of_all
      intro t
      exact (((actual_quotient_cont g (-t)).comp G).mul_const (holeWeight t)).mul
        ((chordSin_cont_v u t).continuousAt.tendsto.comp V)
  unfold eChord
  exact ((G.pow 2).const_mul 8).mul J

theorem pChord_diag_actual(g u:ℝ):pChord g u u=deriv (holeMomentum g) u:=by
  rw [(actual_GKP_momentum_derivative g u).deriv]
  unfold pChord holePder
  simp_rw [chordCos_diag]

theorem eChord_diag_actual(g u:ℝ):HasDerivAt (scalarHoleEnergy g) (eChord g u u) u:=by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have V:Tendsto (fun h:ℝ=>u+h) (𝓝[≠] 0) (𝓝 u):=by
    have T:Tendsto (fun h:ℝ=>h) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using T.const_add u
  have T:=actual_eChord_limit (a:=fun _:ℝ=>g) tendsto_const_nhds V
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with h H
  change h≠0 at H
  change eChord g u (u+h)=h⁻¹*(scalarHoleEnergy g (u+h)-scalarHoleEnergy g u)
  rw [actual_eChord,add_sub_cancel_left]
  field_simp [H]

#print axioms actual_pChord_limit
#print axioms actual_eChord_limit
#print axioms eChord_diag_actual
end AdS5CFT4.Perturbative.BES.Cusp
