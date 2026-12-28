import AdS5CFT4.Gauge.RCurrent20Basis
import AdS5CFT4.Gauge.STUSumRuleScalarVEV
import AdS5CFT4.Gauge.NeutralBFNormalization
import AdS5CFT4.Gauge.STURCurrentAbsolute
/-! Match the actual two neutral STU scalar UV coefficients in the
true exact FG coordinate, canonical kinetic normalization and BF
log-squared-source convention. Distinguish the precisely derived
free OPE structure constants from the physical input of protected
continuation. No full quantum operator equivalence is claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrent20OPE
open Real Filter Set Finset Matrix
open AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STUSumRule
open scoped Topology BigOperators

def theta (Q:Charge)(u:ℝ)(a:Fin 2):ℝ:=
  -∑i:Flav,weight a i*logScalar Q u i
def thetaAmp (Q:Charge)(a:Fin 2):ℝ:=∑i:Flav,weight a i*Q i

theorem true_theta_uv (Q:Charge)(M:ℝ)(a:Fin 2):
    Tendsto (fun u=>theta Q u a/coordFG Q M u) (𝓝[>] (0:ℝ)) (𝓝 (thetaAmp Q a)):=by
  have A(i:Flav):= (actual_scalar_UV Q M i).const_mul (weight a i)
  have J:=((A 0).add (A 1)).add (A 2)
  have E:-(weight a 0*amplitude Q 0+weight a 1*amplitude Q 1+weight a 2*amplitude Q 2)=thetaAmp Q a:=by
    have S:=weight_trace a
    unfold amplitude thetaAmp
    norm_num [Fin.sum_univ_three] at S ⊢
    linear_combination -(S1 Q/3)*S
  have T:=J.neg
  rw [E] at T
  apply T.congr
  intro u; unfold theta
  norm_num [Fin.sum_univ_three]
  ring

/-- Each X_i occurs twice in the physical six by six scalar matrix;
orthonormality therefore reproduces the canonical −1/2 coefficient
of the original trace kinetic term. -/
def physDir(a:Fin 2):Matrix (Fin 6) (Fin 6) ℝ:=diagonal ![
  -weight a 0,-weight a 0,-weight a 1,-weight a 1,-weight a 2,-weight a 2]

theorem actual_scalar_kinetic (a b:Fin 2):
    trace (physDir a * physDir b)=if a=b then 2 else 0:=by
  have H:=weight_orthogonal a b
  unfold physDir
  rw [diagonal_mul_diagonal]
  norm_num [Matrix.trace,Fin.sum_univ_succ,Fin.sum_univ_three] at H ⊢
  by_cases h:a=b
  · rw [if_pos h] at H ⊢;linear_combination 2*H
  · rw [if_neg h] at H ⊢;linear_combination 2*H

def logSquaredProfile (A B r:ℝ):ℝ:=(-2*A)*log r+B

theorem actual_log_squared_jet (A B:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (logSquaredProfile A B) (-2*A/r) r:=by
  unfold logSquaredProfile
  convert ((Real.hasDerivAt_log rp.ne').const_mul (-2*A)).add_const B using 1 <;>ring

/-- Historical checked local BF renormalized work with ln r source,
after Euclidean sign reversal and coefficient −2 dα for the
source convention ln(z²)=−2 ln r. The finite term is exactly
2 κ B dα. For a physical nontrivial metric the additional work
must tend to zero; this is an explicit matching input. -/
theorem actual_log_squared_response {K A B dA:ℝ}(Y D V:ℝ→ℝ)
    (U:Tendsto (fun r=>Y r-(-2*A)*log r) atTop (𝓝 B))
    (P:Tendsto (fun r=>log r*(D r-(-2*A))) atTop (𝓝 0))
    (H:Tendsto (fun r=>V r/log r) atTop (𝓝 (-2*dA))):
    Tendsto (fun r=> -K*(1-1/r^4)*(Y r/log r-D r)*V r) atTop (𝓝 (2*K*B*dA)):=by
  have E:=AdS5CFT4.Gauge.NeutralScalar.actual_source_variation (K:=K) Y D V U P H
  convert E.neg using 2 <;>ring

theorem actual_model_response (K A B dA dB:ℝ):
    Tendsto (fun r=> -K*(1-1/r^4)*(logSquaredProfile A B r/log r-(-2*A))*
      logSquaredProfile dA dB r) atTop (𝓝 (2*K*B*dA)):=by
  apply actual_log_squared_response
  · apply tendsto_const_nhds.congr
    intro r;unfold logSquaredProfile;ring
  · simp
  · have T:=Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul dB
    have Q:=T.const_add (-2*dA)
    simp only [mul_zero,add_zero] at Q
    apply Q.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    unfold logSquaredProfile
    simp only [Pi.inv_apply]
    field_simp [(log_pos hr).ne'] <;>ring

/-- The free selected OPE coefficient has now been independently
calculated in RCurrent20Basis. Insert the canonical BF vev with
the named protection/operator identification input for moving this
coefficient to classical strong coupling. Its physical sign and
normalization match the previously independently measured UV
Maxwell tangent. -/
theorem selected_OPE_UV (Q:Charge)(G:ℝ)(i:Flav):
    4*π^2*(∑a:Fin 2,coefficient i a*(2*(1/(16*π*G))*thetaAmp Q a))=
      AdS5CFT4.Gauge.STURCurrent.ultraviolet Q G i:=by
  have P:(∑a:Fin 2,weight a i*thetaAmp Q a)=Q i-S1 Q/3:=by
    calc
      _=∑j:Flav,(∑a:Fin 2,weight a i*weight a j)*Q j:=by
        unfold thetaAmp
        norm_num [Fin.sum_univ_two,Fin.sum_univ_three]
        ring
      _=∑j:Flav,proj i j*Q j:=by simp_rw [actual_projector]
      _=_:=by fin_cases i <;>norm_num [proj,S1,Fin.sum_univ_three] <;>ring
  unfold coefficient AdS5CFT4.Gauge.STURCurrent.ultraviolet AdS5CFT4.Gauge.STURCurrent.a2
  norm_num [Fin.sum_univ_two] at P ⊢
  by_cases gp:G=0
  · simp [gp]
  · linear_combination (norm := field_simp [pi_ne_zero,gp] <;>ring) -(2/(16*π*G))*P

#print axioms true_theta_uv
#print axioms actual_scalar_kinetic
#print axioms actual_log_squared_response
#print axioms actual_model_response
#print axioms selected_OPE_UV
end AdS5CFT4.Gauge.RCurrent20OPE
