import Mathlib
noncomputable section
namespace AdS5CFT4.Protected.BFDoubleTraceSpectral
open Real Complex MeasureTheory Set Filter
open scoped Topology
/-- Scheme/pole-scale parametrization; A>0 is the absolute BF kinetic response. -/
def scaleC (A f:ℝ):ℝ:=2/(A*f^2)
def bare (A f:ℝ)(z:ℂ):ℂ:= -(1/(f:ℂ))-(A:ℂ)/2*z
def dressed (A f:ℝ)(z:ℂ):ℂ:=bare A f z/(1+(f:ℂ)*bare A f z)

theorem actual_neumann(G f:ℂ)(H:‖-f*G‖<1):HasSum (fun n:ℕ=>G*(-f*G)^n) (G/(1+f*G)):=by
 simpa [div_eq_mul_inv,sub_neg_eq_add] using (hasSum_geometric_of_norm_lt_one H).mul_left G
lemma den_eq (A f:ℝ)(hf:f≠0)(z:ℂ):1+(f:ℂ)*bare A f z= -(f:ℂ)*(A:ℂ)/2*z:=by
 unfold bare
 field_simp [show (f:ℂ)≠0 by exact_mod_cast hf] <;>ring

theorem actual_rational (A f:ℝ)(hA:A≠0)(hf:f≠0){z:ℂ}(hz:z≠0):
 dressed A f z=1/(f:ℂ)+(scaleC A f:ℂ)/z:=by
 rw [dressed,den_eq A f hf];unfold bare scaleC;push_cast
 field_simp [hz,show (A:ℂ)≠0 by exact_mod_cast hA,show (f:ℂ)≠0 by exact_mod_cast hf] <;>ring
/-- Actual source α+f A β=J and O=A β, with independent regular response β=R α. -/
theorem source_response (A f R J α β:ℝ)(hβ:β=R*α)(hJ:α+f*A*β=J)(hd:1+f*A*R≠0):
 A*β=J*(A*R/(1+f*A*R)):=by
 have H:(1+f*A*R)*α=J:=by rw [hβ] at hJ;linarith only [hJ,show (1+f*A*R)*α=α+f*A*(R*α) by ring]
 rw [hβ,←H,←mul_div_assoc];apply (eq_div_iff hd).2;ring

def poleScale (A f μ c:ℝ):ℝ:=μ*Real.exp (c+1/(A*f))
lemma bare_log_scale(A f μ c p:ℝ)(hA:0<A)(hf:f≠0)(hμ:0<μ)(hp:0<p):
 A*(c+Real.log (μ/p))= -(1/f)-A/2*Real.log (p^2/(poleScale A f μ c)^2):=by
 have S:0<poleScale A f μ c:=by unfold poleScale;positivity
 rw [Real.log_div hμ.ne' hp.ne',Real.log_div (pow_ne_zero _ hp.ne') (pow_ne_zero _ S.ne'),Real.log_pow,Real.log_pow,poleScale,Real.log_mul hμ.ne' (Real.exp_ne_zero _),Real.log_exp]
 field_simp [hA.ne',hf] <;>ring

def lower (M s:ℝ):ℂ:=(Real.log (s/M):ℂ)-Complex.I*(π:ℂ)
lemma lower_nonzero(M s:ℝ):lower M s≠0:=by
 intro H;have J:=congrArg Complex.im H;simp [lower,Complex.mul_im] at J

def continuum(A f M s:ℝ):ℝ:=scaleC A f/((Real.log (s/M))^2+π^2)
theorem actual_continuum(A f M s:ℝ)(hA:0<A)(hf:f≠0):
 (dressed A f (lower M s)).im/π=continuum A f M s:=by
 rw [actual_rational A f hA.ne' hf (lower_nonzero M s)]
 simp [continuum,lower,Complex.div_im,Complex.normSq_apply,Complex.mul_im,Complex.mul_re]
 field_simp [Real.pi_ne_zero,show 0<=(Real.log (s/M))^2 by positivity,show (Real.log (s/M))^2+π^2≠0 by positivity] <;>ring
lemma continuum_pos(A f M s:ℝ)(hA:0<A)(hf:f≠0):0<continuum A f M s:=by
 unfold continuum scaleC;positivity
/-- Historical genuine lower-side log limit is explicit input; no cold branch closure. -/
theorem actual_lower_limit(A f M s:ℝ)(hA:0<A)(hf:f≠0)
 (H:Tendsto (fun e:ℝ=>Complex.log ((-(s:ℂ)-Complex.I*(e:ℂ))/(M:ℂ))) (𝓝[>] 0) (𝓝 (lower M s))):
 Tendsto (fun e:ℝ=>(dressed A f (Complex.log ((-(s:ℂ)-Complex.I*(e:ℂ))/(M:ℂ)))).im/π) (𝓝[>] 0) (𝓝 (continuum A f M s)):=by
 have D:1+(f:ℂ)*bare A f (lower M s)≠0:=by
  rw [den_eq A f hf];exact mul_ne_zero (div_ne_zero (mul_ne_zero (neg_ne_zero.2 (by exact_mod_cast hf)) (by exact_mod_cast hA.ne')) (by norm_num)) (lower_nonzero M s)
 have C:ContinuousAt (dressed A f) (lower M s):=by unfold dressed bare;fun_prop (disch:=simpa [bare] using D)
 have J:=((Complex.continuous_im.continuousAt.tendsto.comp (C.tendsto.comp H))).div_const π
 rw [actual_continuum A f M s hA hf] at J
 exact J

def atom(A f M:ℝ):ℝ:=scaleC A f*M
/-- Genuine punctured simple pole in the Euclidean momentum² variable. -/
theorem actual_residue(A f M:ℝ)(hM:0<M):
 Tendsto (fun P:ℝ=>(P-M)*(scaleC A f/Real.log (P/M))) (𝓝[≠] M) (𝓝 (atom A f M)):=by
 have H:HasDerivAt (fun P:ℝ=>Real.log (P/M)) M⁻¹ M:=by
  convert ((hasDerivAt_id M).div_const M).log (div_ne_zero hM.ne' hM.ne') using 1
  all_goals simp only [id_eq,div_self hM.ne',div_one,one_div]
 have J:Tendsto (fun P:ℝ=>Real.log (P/M)/(P-M)) (𝓝[≠] M) (𝓝 M⁻¹):=by
  have E : slope (fun P:ℝ=>Real.log (P/M)) M = (fun P:ℝ=>Real.log (P/M)/(P-M)) := by
   funext P
   rw [slope_def_field]
   simp [hM.ne']
  rw [←E]
  exact H.tendsto_slope
 have K:=(J.inv₀ (inv_ne_zero hM.ne')).const_mul (scaleC A f)
 rw [inv_inv] at K;unfold atom
 apply K.congr';filter_upwards with P
 rw [inv_div];ring
/-- Independently measured BF K0 norm gives A/(2M), source value A κ. -/
theorem norm_atom_match(A f M norm:ℝ)(hA:0<A)(hf:f≠0)(hM:0<M)(H:norm=A/(2*M)):
 (A*(-1/(A*f)))^2/norm=atom A f M:=by
 rw [H];unfold atom scaleC
 field_simp [hA.ne',hf,hM.ne'] <;>ring

def logCauchy (s:ℝ):ℝ:=(s*(1+(π⁻¹*Real.log s)^2))⁻¹
lemma logCauchy_L1:IntegrableOn logCauchy (Ioi 0):=integrableOn_Ioi_zero_inv_mul_one_add_log_sq (inv_ne_zero Real.pi_ne_zero)
lemma logCauchy_total:(∫s in Ioi (0:ℝ),logCauchy s)=π^2:=by
 unfold logCauchy
 rw [integral_Ioi_zero_inv_mul_one_add_log_sq,abs_of_pos (inv_pos.2 Real.pi_pos)]
 field_simp [Real.pi_ne_zero] <;>ring
lemma actual_scale(A f M s:ℝ)(hM:0<M)(hs:0<s):
 continuum A f M s/s=(scaleC A f/(M*π^2))*logCauchy (M⁻¹*s):=by
 have E:M⁻¹*s=s/M:=by ring
 rw [E];unfold continuum logCauchy
 have K:(Real.log (s/M))^2+π^2≠0:=by positivity
 have J:1+(π⁻¹*Real.log (s/M))^2≠0:=by positivity
 field_simp [hM.ne',hs.ne',Real.pi_ne_zero,K,J] <;>ring

theorem actual_inverse_moment(A f M:ℝ)(hM:0<M):
 IntegrableOn (fun s=>continuum A f M s/s) (Ioi 0)∧
 (∫s in Ioi (0:ℝ),continuum A f M s/s)=scaleC A f:=by
 have J:IntegrableOn (fun s=>logCauchy (M⁻¹*s)) (Ioi 0):=
  (integrableOn_Ioi_comp_mul_left_iff logCauchy 0 (inv_pos.2 hM)).2 (by simpa using logCauchy_L1)
 have E:EqOn (fun s=>continuum A f M s/s) (fun s=>(scaleC A f/(M*π^2))*logCauchy (M⁻¹*s)) (Ioi 0):=fun s hs=>actual_scale A f M s hM hs
 refine ⟨?_,?_⟩
 · rw [integrableOn_congr_fun E measurableSet_Ioi]
   exact J.const_mul _
 · rw [setIntegral_congr_fun measurableSet_Ioi E,integral_const_mul,integral_comp_mul_left_Ioi logCauchy 0 (inv_pos.2 hM)]
   simp only [inv_inv,mul_zero,smul_eq_mul,logCauchy_total]
   field_simp [hM.ne',Real.pi_ne_zero] <;>ring

theorem zero_momentum_cancellation(A f M:ℝ)(hM:0<M):
 atom A f M/(-M)+(∫s in Ioi (0:ℝ),continuum A f M s/s)=0:=by
 rw [(actual_inverse_moment A f M hM).2];unfold atom
 field_simp [hM.ne'] <;>ring
#print axioms actual_neumann
#print axioms actual_rational
#print axioms source_response
#print axioms actual_continuum
#print axioms actual_lower_limit
#print axioms actual_residue
#print axioms norm_atom_match
#print axioms actual_inverse_moment
#print axioms zero_momentum_cancellation
end AdS5CFT4.Protected.BFDoubleTraceSpectral
