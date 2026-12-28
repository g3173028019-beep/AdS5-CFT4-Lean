import AdS5CFT4.Gauge.VaidyaBallSharpResponse
/-! Physical area response on the original vacuum embedding, with
actual S² measure and vacuum subtraction. The order of operations is
the integrable difference at the shared embedding, followed by the
small dimensionless mass limit; no divergent separate UV integrals.
The fixed-embedding and differentiable stationary-family distinction
is explicit in the final entropy bridge. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Ball
open Real Set Filter MeasureTheory Matrix
open scoped Topology
open AdS5CFT4.Gauge.ThermalBall
def physicalExcess (L tb R m:ℝ) (p:ℝ→ℝ):ℝ:=
  ∫ _ : AdS5CFT4.Moduli.BallAngle,
    (∫t:ℝ in Ioo 0 1,
      (sqrt (Matrix.det (fun i j=>gram L tb R t (massFamily L R m p) i j:Matrix (Fin 3) (Fin 3) ℝ))-
       sqrt (Matrix.det (fun i j=>gram L tb R t (fun _=>0) i j:Matrix (Fin 3) (Fin 3) ℝ))))
    ∂AdS5CFT4.Moduli.ballAngularMeasure
theorem actual_excess {L R:ℝ} (lp:0<L) (rp:0<R) (tb:ℝ) {m:ℝ} (hm:0≤m) {p:ℝ→ℝ} (P:∀v,0≤p v):
    physicalExcess L tb R m p=4*Real.pi*L^3*areaExcess tb R m p:=by
  unfold physicalExcess areaExcess
  rw [integral_const,AdS5CFT4.Moduli.ball_angular_area,smul_eq_mul,mul_assoc (4*Real.pi)]
  congr 1
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  have Q:0≤q L tb R t (massFamily L R m p):=by rw [q_family lp rp ht];positivity [coef_nonneg (tb:=tb) (R:=R) ht P]
  have Q0:q L tb R t (fun _=>0)=1:=by simp [q,dimensionless]
  rw [physical_density lp rp ht _ Q,physical_density lp rp ht _ (by rw [Q0];norm_num),q_family lp rp ht,Q0,sqrt_one]
  unfold excess
  ring
theorem actual_sharp_entropy_response {L G R:ℝ} (lp:0<L) (gp:0<G) (rp:0<R) {tb:ℝ} (tp:0≤tb):
    Tendsto (fun m:ℝ=>physicalExcess L tb R m sharp/(4*G*m)) (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi*L^3/G*((1-(ang (front tb R))^5)/10))) :=by
  have H:=(quench_area_slope rp tp).const_mul (Real.pi*L^3/G)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with m hm
  have h0:0<m:=hm
  rw [actual_excess lp rp tb h0.le (fun v=>(sharp_bounds v).1)]
  ring
/-- The actual stationary-family derivative bridge: the HRT entropy
minus the area evaluated on the fixed vacuum critical embedding is
o(m) if the branch is differentiable with fixed-boundary first
variation zero. The o(m) condition is kept explicit rather than
asserting existence or global selection of such a Lorentzian branch. -/
theorem actual_HRT_first_response {L G R:ℝ} (lp:0<L) (gp:0<G) (rp:0<R) {tb:ℝ} (tp:0≤tb)
    {S:ℝ→ℝ}
    (stationary:Tendsto (fun m:ℝ=>(S m-physicalExcess L tb R m sharp/(4*G))/m)
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ))):
    Tendsto (fun m:ℝ=>S m/m) (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi*L^3/G*((1-(ang (front tb R))^5)/10))) :=by
  have H:=(actual_sharp_entropy_response lp gp rp tp).add stationary
  rw [add_zero] at H
  apply H.congr'
  filter_upwards with m
  ring
theorem first_relative_entropy {L G R:ℝ} (lp:0<L) (gp:0<G) (rp:0<R) {tb:ℝ} (tp:0≤tb)
    {S:ℝ→ℝ}
    (stationary:Tendsto (fun m:ℝ=>(S m-physicalExcess L tb R m sharp/(4*G))/m) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ))):
    Tendsto (fun m:ℝ=>(Real.pi*L^3*m/(10*G)-S m)/m) (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi*L^3/(10*G)*(ang (front tb R))^5)) :=by
  have H:=(actual_HRT_first_response lp gp rp tp stationary).const_sub (Real.pi*L^3/(10*G))
  rw [show Real.pi*L^3/(10*G)-Real.pi*L^3/G*((1-(ang (front tb R))^5)/10)=
    Real.pi*L^3/(10*G)*(ang (front tb R))^5 by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with m hm
  have h0:0<m:=hm
  field_simp [h0.ne',gp.ne'] <;> ring
#print axioms actual_excess
#print axioms actual_sharp_entropy_response
#print axioms actual_HRT_first_response
#print axioms first_relative_entropy
end AdS5CFT4.Gauge.Vaidya.Ball

