import AdS5CFT4.Localization.GiantOrientationD3Form
/-! Actual finite-cutoff D3 form in a regular projective patch. The
normal of c⋅Z−1=0 tends to the maximal giant as |c|→∞. Its form,
which is supplied from independent classical DBI and WZ variation,
converges to the Berry curvature derived from the measured finite-N
determinant. No identification of the full moduli space is used. -/
noncomputable section
open Complex Filter
open scoped Classical ComplexConjugate Topology
namespace AdS5CFT4.Localization.GiantOrientation
def model(N:ℕ)(δ:ℝ)(z u v:Chart):ℝ:=
  2*N*(1/norm2 z-δ/norm2 z^2)*(H u v).im+
  2*N*(-1/norm2 z^2+2*δ/norm2 z^3)*(conj (H z u)*H z v).im
lemma cutoff_model(N:ℕ){R:ℝ}(R0:R≠0)(z u v:Chart):
    pulled N R z u v=model N ((R⁻¹)^2) z u v:=by
  rw [physical_pullback N R0]
  unfold model
  field_simp [R0,(positive z).ne']
  <;> ring
lemma model_at_zero(N:ℕ)(z u v:Chart):
    model N 0 z u v=curvature N z u v:=by
  rw [measured_curvature]
  simp [model,kahler,Complex.sub_im,Complex.div_im,Complex.normSq_ofReal,pow_two,Complex.mul_im,Complex.mul_re]
  field_simp [(positive z).ne']
  <;> ring
theorem exact_orientation_dictionary(N:ℕ)(z u v:Chart):
    Tendsto (fun R:ℝ↦pulled N R z u v) atTop (𝓝 (curvature N z u v)):=by
  have C:ContinuousAt (fun δ:ℝ↦model N δ z u v) 0:=by
    unfold model;fun_prop
  have R:Tendsto (fun R:ℝ↦(R⁻¹)^2) atTop (𝓝 0):=by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  have L:=C.tendsto.comp R
  rw [model_at_zero] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R HR
  exact (cutoff_model N (by linarith) z u v).symm
/-- Actual diagonal Noether charges of independent D3 input (34).
In the maximal chart the total and each coordinate converge to the
desired projective rank-one moment matrix diagonal. -/
def charge(N:ℕ)(R:ℝ)(z:Chart)(i:Fin 3):ℝ:=
  normSq (scaled R (chart z) i)*fFull N (R^2*norm2 z)/2
lemma charge_actual(N:ℕ){R:ℝ}(R0:R≠0)(z:Chart)(i:Fin 3):
    charge N R z i=(N:ℝ)*normSq (chart z i)/norm2 z*(1-1/(R^2*norm2 z)):=by
  unfold charge fFull scaled
  rw [map_mul,Complex.normSq_ofReal]
  field_simp [R0,(positive z).ne']
  <;> ring
theorem charge_limit(N:ℕ)(z:Chart)(i:Fin 3):
    Tendsto (fun R:ℝ↦charge N R z i) atTop (𝓝 ((N:ℝ)*normSq (chart z i)/norm2 z)):=by
  have R:Tendsto (fun R:ℝ↦(R⁻¹)^2) atTop (𝓝 0):=by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  have H:=((tendsto_const_nhds (x:=(1:ℝ))).sub (R.div_const (norm2 z))).const_mul ((N:ℝ)*normSq (chart z i)/norm2 z)
  simp only [zero_div,sub_zero,mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R HR
  rw [charge_actual N (by linarith)]
  field_simp [show R≠0 by linarith,(positive z).ne']
  <;> ring
#print axioms exact_orientation_dictionary
#print axioms charge_limit
end AdS5CFT4.Localization.GiantOrientation
