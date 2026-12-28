import AdS5CFT4.Gauge.NeutralBFResponse
import AdS5CFT4.Moduli.D3Newton
/-! BF logarithmic-source canonical boundary normalization. The
selected real 20′ exponential generator diag(1,-1,0,0,0,0)
has Tr(D²)=2, so the original -Tr(T⁻¹dT)²/4 kinetic term is
-1/2 times the ordinary real scalar kinetic term. The EH factor
and true D3 quantization fix K, not a fit to the thermal flux. -/
noncomputable section
namespace AdS5CFT4.Gauge.NeutralScalar
open Real Complex Set Filter Matrix
open scoped Topology ComplexConjugate Matrix
def direction:Matrix (Fin 6) (Fin 6) ℝ:=diagonal ![1,-1,0,0,0,0]
theorem kinetic_trace:trace direction=0∧trace (direction*direction)=2:=by
  unfold direction
  rw [diagonal_mul_diagonal]
  norm_num [Matrix.trace,Fin.sum_univ_succ]
def kineticFactor(L G:ℝ):ℝ:=L^3/(16*π*G)
theorem selected_kinetic(L G d:ℝ):
    -kineticFactor L G/4*trace (direction*direction)*d=
    -(kineticFactor L G)/2*d:=by rw [kinetic_trace.2];ring
def boundaryAction (K r p u v t:ℝ):ℝ:=
   -K*p*v*t-K*(r^4-1)*(u+t*v)^2+
   K*(1-1/r^4)*(r^2*(u+t*v))^2/(2*Real.log r)
theorem actual_counterterm_jet {r:ℝ}(hr:1<r)(K p u v:ℝ):
    HasDerivAt (boundaryAction K r p u v)
       (K*(1-1/r^4)*(r^2*u/Real.log r-(2*r^2*u+r^3*p/P r))*(r^2*v)) 0:=by
  have A:HasDerivAt (fun t:ℝ=>u+t*v) v 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add u
  have D:=((((hasDerivAt_id' (0:ℝ)).const_mul (-K*p*v)).sub
    ((A.pow 2).const_mul (K*(r^4-1)))).add
    ((((A.const_mul (r^2)).pow 2).const_mul (K*(1-1/r^4))).div_const (2*Real.log r)))
  apply D.congr_deriv
  have R:r≠0:=by linarith
  have F0:r^4-1≠0:=by
    have T:1<r^4:=by simpa using pow_lt_pow_left₀ hr (by norm_num:0≤(1:ℝ)) (by norm_num:4≠0)
    exact sub_ne_zero.mpr T.ne'
  have J:Real.log r≠0:=(Real.log_pos hr).ne'
  unfold P F
  simp
  field_simp [R,F0,J] <;>ring
theorem actual_source_variation {K A B dA:ℝ}(Y D V:ℝ→ℝ)
    (U:Tendsto (fun r=>Y r-A*Real.log r) atTop (𝓝 B))
    (P0:Tendsto (fun r=>Real.log r*(D r-A)) atTop (𝓝 0))
    (H:Tendsto (fun r=>V r/Real.log r) atTop (𝓝 dA)):
    Tendsto (fun r=>K*(1-1/r^4)*(Y r/Real.log r-D r)*V r) atTop (𝓝 (K*B*dA)):=by
  have R:Tendsto (fun r:ℝ=>1-1/r^4) atTop (𝓝 1):=by
    have J:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 4).const_sub 1
    simpa [div_eq_mul_inv,inv_pow] using J
  have Z:=((R.const_mul K).mul (U.sub P0)).mul H
  simp only [mul_one,sub_zero] at Z
  apply Z.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  field_simp [(Real.log_pos hr).ne'] <;>ring
/-- Retarded convention ρ=−Im G_R. The response is the negative
Euclidean canonical derivative under the retarded readout; any
local real counterterms shift G_R only by a real constant here. -/
def bfRetarded(K scheme:ℝ)(A B:ℂ):ℂ:=-(K:ℂ)*(B/A)+(scheme:ℂ)
theorem actual_spectral_weight {k:ℝ}{q:ℂ}(M:Mode (-4) k q)(hq:q.re=0)
    (Ih:Incoming M){A B:ℂ}(hA:A≠0)
    (U:Tendsto (bfFinite M A) atTop (𝓝 B))
    (V:Tendsto (fun r:ℝ=>(r:ℂ)*uvDeriv M r) atTop (𝓝 A))
    (D:Tendsto (bfLogError M A) atTop (𝓝 0))(K scheme:ℝ):
    -(bfRetarded K scheme A B).im=K*(-q.im)*Complex.normSq Ih.H/Complex.normSq A:=by
  have H:=actual_bf_absorption M hq Ih U V D
  simp [Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re] at H
  unfold bfRetarded
  simp [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.div_im]
  have Q:Complex.normSq A≠0:=(Complex.normSq_pos.mpr hA).ne'
  field_simp [Q]
  linear_combination -K*H
theorem physical_kineticFactor {gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)
    (h10:0<G10)(h5:0<G5)(hr:0<r)(N:ℕ)
    (quantized:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:Moduli.EHZeroModeMatches L G10 G5):
    kineticFactor L G5=(N:ℝ)^2/(8*π^2):=by
  unfold kineticFactor
  have H:=Moduli.D3_five_newton_factor hg ha hL h10 h5 hr N quantized iib red
  have E:π*L^3=2*G5*(N:ℝ)^2:=by
    have Z:=(div_eq_iff (by positivity:8*G5≠0)).mp H
    linear_combination Z
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  linear_combination 8*π*E
theorem positive_absorption {k:ℝ}{q:ℂ}(M:Mode (-4) k q)(hq:q.re=0)(hw:q.im<0)
    (Ih:Incoming M)(hh:Ih.H≠0){A B:ℂ}(hA:A≠0)
    (U:Tendsto (bfFinite M A) atTop (𝓝 B))
    (V:Tendsto (fun r:ℝ=>(r:ℂ)*uvDeriv M r) atTop (𝓝 A))
    (D:Tendsto (bfLogError M A) atTop (𝓝 0)){K:ℝ}(hK:0<K)(scheme:ℝ):
    0< -(bfRetarded K scheme A B).im:=by
  rw [actual_spectral_weight M hq Ih hA U V D]
  exact div_pos (mul_pos (mul_pos hK (neg_pos.mpr hw)) (Complex.normSq_pos.mpr hh)) (Complex.normSq_pos.mpr hA)
#print axioms actual_counterterm_jet
#print axioms actual_source_variation
#print axioms actual_spectral_weight
#print axioms physical_kineticFactor
#print axioms positive_absorption
end AdS5CFT4.Gauge.NeutralScalar
