import AdS5CFT4.Perturbative.Bethe334ColorNorms
import AdS5CFT4.Perturbative.Bethe334WaveRead

/-! Raw three-point coefficient in the selected mixed flavor
single-trace basis at finite U(N), and its true independent
two-point Gaussian normalization. The nonextremal leading
planar result is compared to the finite spin sewing endpoint.
This does not diagonalize interacting finite-N operator
mixing or assert protection of the non-BPS parent. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Bethe334
open Complex Real MvPolynomial MeasureTheory Filter
open AdS5CFT4.Protected.Gaussian (inner)
open AdS5CFT4.Protected.KonishiN1 (Ftrace Rtrace)
open scoped ComplexConjugate Topology

lemma scalar_inner{ι:Type*}[Fintype ι](c:ℂ)(F:MvPolynomial ι ℂ):
    inner (C c*F) (C c*F)=(conj c*c)*inner F F:=by
  unfold AdS5CFT4.Protected.Gaussian.inner
  simp only [map_mul,eval_C]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _=>by ring)

def parentNorm(N:ℕ)(z:ℂ):ℝ:=(inner (C (4*z)*parentColor N) (C (4*z)*parentColor N)).re
def cubicNorm(N:ℕ):ℝ:=(inner (Ftrace N+Rtrace N) (Ftrace N+Rtrace N)).re

theorem measured_parentNorm(N:ℕ)(z:ℂ)(hz:‖z‖=1):
    parentNorm N z=48*((N:ℝ)^4-(N:ℝ)^2):=by
  have E:conj (4*z)*(4*z)=16:=by
    rw [mul_comm,Complex.mul_conj',norm_mul,show ‖(4:ℂ)‖=4 by norm_num,hz,mul_one]
    norm_num
  unfold parentNorm
  rw [scalar_inner,E,measured_parentColor_norm]
  rw [show (16:ℂ)*(3*((N:ℂ)^4-(N:ℂ)^2))=((48*((N:ℝ)^4-(N:ℝ)^2):ℝ):ℂ) by push_cast;ring,Complex.ofReal_re]

theorem measured_cubicNorm(N:ℕ):cubicNorm N=2*((N:ℝ)^3+N):=by
  unfold cubicNorm
  rw [measured_symCube_norm]
  rw [show (2:ℂ)*((N:ℂ)^3+N)=((2*((N:ℝ)^3+N):ℝ):ℂ) by push_cast <;> ring,Complex.ofReal_re]

def normalizedSq(N:ℕ)(z:ℂ):ℝ:=‖rawThree N z‖^2/(parentNorm N z*cubicNorm N^2)

theorem measured_normalized_square(N:ℕ)(z:ℂ)(hN:2≤N)(hz:‖z‖=1):
    normalizedSq N z=((N:ℝ)^2-1)/(3*((N:ℝ)^2+1)^2):=by
  have H:2≤(N:ℝ):=by exact_mod_cast hN
  have hn:0<(N:ℝ):=by linarith
  have P:0<(N:ℝ)^2-1:=by nlinarith
  have Q:0<(N:ℝ)^4-(N:ℝ)^2:=by
    rw [show (N:ℝ)^4-(N:ℝ)^2=(N:ℝ)^2*((N:ℝ)^2-1) by ring]
    exact mul_pos (by positivity) P
  unfold normalizedSq
  rw [rawThree_exact,measured_parentNorm _ _ hz,measured_cubicNorm,norm_mul,norm_mul,
    show ‖(8:ℂ)‖=8 by norm_num,hz,mul_one,
    show (N:ℂ)^4-(N:ℂ)^2=(((N:ℝ)^4-(N:ℝ)^2:ℝ):ℂ) by push_cast <;> ring,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Q]
  rw [show (N:ℝ)^4-(N:ℝ)^2=(N:ℝ)^2*((N:ℝ)^2-1) by ring,
    show (N:ℝ)^3+N=(N:ℝ)*((N:ℝ)^2+1) by ring]
  field_simp [hn.ne',P.ne',show (N:ℝ)^2+1≠0 by positivity]
  ring

theorem scaled_normalized_square(N:ℕ)(z:ℂ)(hN:2≤N)(hz:‖z‖=1):
    (N:ℝ)^2*normalizedSq N z=(1-(N:ℝ)⁻¹^2)/(3*(1+(N:ℝ)⁻¹^2)^2):=by
  rw [measured_normalized_square N z hN hz]
  have H:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  field_simp [H.ne',show (N:ℝ)^2+1≠0 by positivity] <;> ring

theorem planar_squared_bridge(z:ℂ)(hz:‖z‖=1):
    Tendsto (fun N:ℕ=>(N:ℝ)^2*normalizedSq N z) atTop (𝓝 (1/3)):=
  by
    have L:Tendsto (fun N:ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0):=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have P:=L.pow 2
    have T:=((tendsto_const_nhds (x:=(1:ℝ))).sub P).div
      (((tendsto_const_nhds (x:=(1:ℝ))).add P).pow 2 |>.const_mul (3:ℝ))
      (by norm_num)
    have E:Tendsto (fun N:ℕ=>(1-(N:ℝ)⁻¹^2)/(3*(1+(N:ℝ)⁻¹^2)^2)) atTop (𝓝 (1/3)):=by
      change Tendsto (fun N:ℕ=>(1-(N:ℝ)⁻¹^2)/(3*(1+(N:ℝ)⁻¹^2)^2)) atTop
        (𝓝 ((1-0^2)/(3*(1+0^2)^2))) at T
      norm_num at T
      simpa only [inv_pow] using T
    exact E.congr' (by
      filter_upwards [eventually_ge_atTop (2:ℕ)] with N h
      exact (scaled_normalized_square N z h hz).symm)

theorem actual_planar_sewing_comparison(z:ℂ)(hz:‖z‖=1)(per:z^3=1)(N:z≠1):
    Tendsto (fun n:ℕ=>(n:ℝ)^2*normalizedSq n z) atTop
      (𝓝 (4*(‖AdS5CFT4.Perturbative.BetheTwo.sewn z z⁻¹ z⁻¹ 2 2‖^2/
        (4*AdS5CFT4.Perturbative.BetheTwo.siteNorm 2 z)))):=by
  rw [AdS5CFT4.Perturbative.BetheTwo.normalized_22 z hz per N]
  norm_num
  exact planar_squared_bridge z hz
#print axioms measured_normalized_square
#print axioms actual_planar_sewing_comparison
end AdS5CFT4.Perturbative.Bethe334
