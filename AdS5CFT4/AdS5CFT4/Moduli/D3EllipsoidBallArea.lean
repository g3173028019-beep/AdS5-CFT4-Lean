import AdS5CFT4.Moduli.D3EllipsoidBallTrial
/-! Actual finite-cutoff trial area comparison. The same coordinate z
cutoff gives the identical induced boundary ball radius sqrt(R²−ε²).
Only a trial upper bound on the selected admissible minimal area is
claimed; global minimizing surfaces in the singular wall are not
classified. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Set Filter Finset MeasureTheory Real
open scoped BigOperators Interval Topology

theorem areaBz_cont {L z:ℝ}{a:R6}(Lp:0<L)(an:∀ i,0≤a i)(az:∃i,a i=0)(zp:0<z):
    ContinuousAt (areaBz L a) z:=by
  let r:=areaRadius L a z
  have rp:0<r:=(areaRadius_spec Lp an az zp).1
  have D:=HasDerivAt.fun_sum (u:=(univ:Finset (Fin 6))) (fun i _=>eig_jet an rp i)
  have w:ContinuousAt (W a) r:=D.continuousAt
  have wp:0<W a r:=lt_of_lt_of_le (by norm_num) (scalar_trace_ge_six an rp)
  have b:ContinuousAt (radialB a) r:=((continuousAt_const.div w wp.ne').pow 2)
  exact b.comp (areaRadius_cont Lp an az zp)

theorem warp_density_cont {L z:ℝ}{a:R6}(Lp:0<L)(an:∀ i,0≤a i)(az:∃i,a i=0)(zp:0<z)(R:ℝ):
    ContinuousAt (warpBallDensity L R a) z:=by
  have H:=areaBz_cont Lp an az zp
  unfold warpBallDensity hemiRho
  fun_prop (disch := first | assumption | positivity)

theorem vac_density_cont {z:ℝ}(zp:0<z)(R:ℝ):ContinuousAt (vacBallDensity R) z:=by
  unfold vacBallDensity hemiRho
  fun_prop (disch := positivity)

def wallBallTrial (L R ε:ℝ)(a:R6):ℝ:=
    4*Real.pi*L^3*∫ z in ε..R,warpBallDensity L R a z

def vacBallTrial (L R ε:ℝ):ℝ:=
    4*Real.pi*L^3*∫ z in ε..R,vacBallDensity R z

theorem wall_ball_actual_integral {L R ε:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)
    (ep:0<ε)(lt:ε<R):
    ∫ _:BallAngle, (∫ z in ε..R,
       sqrt (actualAreaGram L a z (hemiRho R z) (deriv (hemiRho R) z)).det) ∂ballAngularMeasure =
      wallBallTrial L R ε a:=by
  rw [integral_const,ball_angular_area,smul_eq_mul]
  unfold wallBallTrial
  have B:(∫ z in ε..R,sqrt (actualAreaGram L a z (hemiRho R z) (deriv (hemiRho R) z)).det)=
     ∫ z in ε..R,L^3*warpBallDensity L R a z:=by
    apply intervalIntegral.integral_congr_Ioo_of_le lt.le
    intro z hz
    exact actual_hemisphere_density Lp an az (ep.trans hz.1) hz.2
  rw [B,intervalIntegral.integral_const_mul]
  ring

theorem wall_ball_strict_area {L R ε:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)
    (neq:∃i j,a i≠a j)(ep:0<ε)(lt:ε<R):
    wallBallTrial L R ε a<vacBallTrial L R ε:=by
  unfold wallBallTrial vacBallTrial
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt lt
  · exact fun z hz=>(warp_density_cont Lp an az (ep.trans_le hz.1) R).continuousWithinAt
  · exact fun z hz=>(vac_density_cont (ep.trans_le hz.1) R).continuousWithinAt
  · exact fun z hz=>warpBallDensity_le Lp an az (ep.trans hz.1) hz.2
  · exact ⟨ε,⟨le_rfl,lt.le⟩,strict_warpBallDensity Lp an az neq ep lt⟩

#print axioms wall_ball_actual_integral
#print axioms wall_ball_strict_area
end AdS5CFT4.Moduli.Ellipsoid
