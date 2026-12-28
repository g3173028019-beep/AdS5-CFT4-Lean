import AdS5CFT4.Moduli.D3MagneticVectorLimit
/-! Absolute attraction coefficient and quartic limit. For the
weak determinant on a single root we use the already checked
one-plane operator; identifying an arbitrary orientation with
that operator is the physical SO(3) rotation covariance input,
not a further proof of the full one-loop operator spectrum. -/
noncomputable section
namespace AdS5CFT4.Moduli.MagneticPair.Vector
open Real Filter Set
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross D scale)
open scoped Topology

def vectorInteraction(gs α r:ℝ)(b c:Vec):ℝ:=
    kappaSq gs α*(Probe4.tension3 gs α)^2*Green6 r*exchangeCoeff b c

theorem actual_vector_force {gs α r:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r){b c:Vec}(h:b≠c):
    ∃ F:ℝ,HasDerivAt (fun r=>vectorInteraction gs α r b c) F r ∧ F<0:=by
  have J:HasDerivAt (fun r=>vectorInteraction gs α r b c)
      (π*(-1/(π^3*r^5))*exchangeCoeff b c) r:=by
    unfold vectorInteraction
    rw [absolute_D3_exchange_normal gp ap]
    exact (((literal_radial_green_derivative rp).const_mul π).mul_const _)
  exact ⟨_,J,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg pi_pos
    (div_neg_of_neg_of_pos (by norm_num : -(1:ℝ)<0) (by positivity))) (vector_strict_attraction h)⟩

def physicalPair(gs α M:ℝ)(A B:Vec)(t:ℝ):ℝ:=
    vectorInteraction gs α (2*π*α*M) (scale t (scale (2*π*α) A)) (scale t (scale (2*π*α) B))

theorem absolute_vector_quartic {gs α M:ℝ}(gp:0<gs)(ap:0<α)(Mp:0<M)(A B:Vec):
    Tendsto (fun t=>physicalPair gs α M A B t/t^4) (𝓝[≠] 0)
      (𝓝 ((D3BornInfeld.sq (A-B))^2/(16*π^2*M^4))):=by
  let C:=π*Green6 (2*π*α*M)
  have H:=((actual_vector_quartic (scale (2*π*α) A) (scale (2*π*α) B)).const_mul C)
  have E:C*((D3BornInfeld.sq (scale (2*π*α) A-scale (2*π*α) B))^2/4)=
      (D3BornInfeld.sq (A-B))^2/(16*π^2*M^4):=by
    unfold C Green6
    rw [scale_sub_pair,sq_scale]
    field_simp [Real.pi_ne_zero,ap.ne',Mp.ne']
    <;>ring
  rw [E] at H
  apply H.congr'
  filter_upwards [] with t
  unfold physicalPair vectorInteraction C
  rw [absolute_D3_exchange_normal gp ap]
  ring

/-- A conditional comparison to an arbitrary-direction one-loop
determinant (the needed spectral rotation statement is explicit).
The already checked weak-side integral is the one-plane root
operator evaluated at the norm of the physical vector difference. -/
theorem matches_rotated_weak_root {gs α M:ℝ}(gp:0<gs)(ap:0<α)(Mp:0<M)(A B:Vec)
    (oneLoop:ℝ→ℝ)
    (rotationCovariance:∀t,oneLoop t=Schwinger.singleRoot M (t*sqrt (D3BornInfeld.sq (A-B)))):
    Tendsto (fun t=>(physicalPair gs α M A B t-oneLoop t)/t^4) (𝓝[≠] 0) (𝓝 0):=by
  have Q:=MultiPhoton.scaled_root_quartic Mp (sqrt (D3BornInfeld.sq (A-B)))
  rw [show sqrt (D3BornInfeld.sq (A-B))^4=(D3BornInfeld.sq (A-B))^2 from by
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_sqrt (D3BornInfeld.sq_nonnegative _)]] at Q
  have H:=(absolute_vector_quartic gp ap Mp A B).sub Q
  simp only [sub_self] at H
  simpa only [sub_div,rotationCovariance] using H

#print axioms actual_vector_force
#print axioms absolute_vector_quartic
#print axioms matches_rotated_weak_root
end AdS5CFT4.Moduli.MagneticPair.Vector
