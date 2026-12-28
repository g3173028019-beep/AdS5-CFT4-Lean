import AdS5CFT4.Gauge.DilatinoExteriorBoundary
/-! Physical UV branch of the selected spinor under the actual EF
to static Lorentz boost. The regular-frame polarized coefficients
map with fourth root f and its reciprocal. A decaying standard
r²-rescaled static-frame spinor implies the exact no-source flux
conditions, with no differentiating asymptotic symbols. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoExterior
open Real Complex Filter Set Matrix AdS5CFT4.SUSY.SchurKK
open DilatinoPole
open RNDirac (gamma)
open AdS5CFT4.Moduli.Black (lapse)
open scoped Topology
def fourth(f:ℝ):ℝ:=Real.sqrt (Real.sqrt f)
theorem fourth_pos{f:ℝ}(hf:0<f):0<fourth f:=by unfold fourth;positivity
theorem fourth_sq{f:ℝ}(hf:0<f):fourth f^2=Real.sqrt f:=by unfold fourth;rw [sq_sqrt (Real.sqrt_nonneg _)]
theorem boost_radial{f:ℝ}(hf:0<f)(e:ℝ)(p q:ℂ):
    Γr f*ᵥpolar (e:ℂ) p q=polar (e:ℂ) q ((f:ℂ)*p) ∧
    ((Real.sqrt f:ℝ):ℂ)•(gamma 0*ᵥpolar (e:ℂ) ((fourth f:ℂ)*p) ((fourth f:ℂ)⁻¹*q))=
      polar (e:ℂ) ((fourth f:ℂ)*q) ((fourth f:ℂ)⁻¹*(f:ℂ)*p):=by
  constructor
  · unfold Γr polar
    simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,radial_P,radial_M,time_P,time_M,smul_smul,smul_neg]
    unfold a b
    push_cast
    module
  · have W:((fourth f:ℂ))^2=(Real.sqrt f:ℂ):=by exact_mod_cast fourth_sq hf
    have V:((Real.sqrt f:ℂ))^2=(f:ℂ):=by exact_mod_cast sq_sqrt hf.le
    have N:(fourth f:ℂ)≠0:=ofReal_ne_zero.mpr (fourth_pos hf).ne'
    have A:(Real.sqrt f:ℂ)*(fourth f:ℂ)⁻¹=(fourth f:ℂ):=by rw [←W,pow_two,mul_assoc,mul_inv_cancel₀ N,mul_one]
    have B:(Real.sqrt f:ℂ)*(fourth f:ℂ)=(fourth f:ℂ)⁻¹*(f:ℂ):=by
      rw [←V,←W];field_simp [N]
    unfold polar
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,radial_P,radial_M,smul_add,smul_smul]
    rw [←mul_assoc (Real.sqrt f:ℂ) (fourth f:ℂ)⁻¹ q,A,←mul_assoc (Real.sqrt f:ℂ) (fourth f:ℂ) p,B]
    abel
/-- Static-frame physical component coefficients, including measured
overall radial half-density and boost. -/
def staticP{L H m k e:ℝ}{s:ℂ}(M:Mode L H m k e s)(r:ℝ):ℂ:=
  (amp L r:ℂ)*(fourth (lapse L H r):ℂ)*M.p r
def staticQ{L H m k e:ℝ}{s:ℂ}(M:Mode L H m k e s)(r:ℝ):ℂ:=
  (amp L r:ℂ)*(fourth (lapse L H r):ℂ)⁻¹*M.q r
structure PhysicalUV{L H m k e:ℝ}{s:ℂ}(M:Mode L H m k e s) where
  P : Tendsto (fun r:ℝ=>(r:ℂ)^2*staticP M r) atTop (𝓝 0)
  Q : Tendsto (fun r:ℝ=>(r:ℂ)^2*staticQ M r) atTop (𝓝 0)
theorem amp_sq {L r:ℝ}(hl:0<L)(hr:0<r):(amp L r)^2=(L/r)^3:=by
  unfold amp ThermalDilatino.outer
  rw [show (Real.sqrt (L/r)^3)^2=(Real.sqrt (L/r)^2)^3 by ring,sq_sqrt (by positivity)]
theorem static_norm_P{L H m k e:ℝ}{s:ℂ}(M:Mode L H m k e s)
    (hl:0<L)(hh:0<H){r:ℝ}(hr:H<r):
    sq ((r:ℂ)^2*staticP M r)=L^3*r*Real.sqrt (lapse L H r)*sq (M.p r):=by
  unfold staticP
  rw [show (r:ℂ)^2*((amp L r:ℂ)*(fourth (lapse L H r):ℂ)*M.p r)=
      ((r^2*amp L r*fourth (lapse L H r):ℝ):ℂ)*M.p r by push_cast;ring,sq_real_mul,
    mul_pow,mul_pow,amp_sq hl (hh.trans hr),fourth_sq (lapse_pos hl hh hr)]
  field_simp [(hh.trans hr).ne'] <;>ring
theorem static_norm_Q{L H m k e:ℝ}{s:ℂ}(M:Mode L H m k e s)
    (hl:0<L)(hh:0<H){r:ℝ}(hr:H<r):
    sq ((r:ℂ)^2*staticQ M r)=L^3*r/Real.sqrt (lapse L H r)*sq (M.q r):=by
  unfold staticQ
  rw [show (r:ℂ)^2*((amp L r:ℂ)*(fourth (lapse L H r):ℂ)⁻¹*M.q r)=
      ((r^2*amp L r*(fourth (lapse L H r))⁻¹:ℝ):ℂ)*M.q r by push_cast;ring,sq_real_mul,
    mul_pow,mul_pow,amp_sq hl (hh.trans hr),inv_pow,fourth_sq (lapse_pos hl hh hr)]
  field_simp [(hh.trans hr).ne',(sqrt_pos.mpr (lapse_pos hl hh hr)).ne'] <;>ring
theorem sq_tendsto_zero{α:Type*}{F:Filter α}{z:α→ℂ}(h:Tendsto (fun x=>sq (z x)) F (𝓝 0)):
    Tendsto z F (𝓝 0):=by
  have J:Tendsto (fun x=>Real.sqrt (sq (z x))) F (𝓝 0):=by
    simpa [Function.comp_def] using continuous_sqrt.continuousAt.tendsto.comp h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply J.congr
  intro x
  have S:sq (z x)=‖z x‖^2:=by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];unfold sq;ring
  rw [S,Real.sqrt_sq (norm_nonneg _)]
theorem physical_uv{L H m k e:ℝ}{s:ℂ}{M:Mode L H m k e s}(hl:0<L)(hh:0<H)(U:PhysicalUV M):UVData M:=by
  have P:Tendsto (fun r:ℝ=>sq ((r:ℂ)^2*staticP M r)) atTop (𝓝 0):=by
    simpa [sq,Function.comp_def] using sq_cont.continuousAt.tendsto.comp U.P
  have Q:Tendsto (fun r:ℝ=>sq ((r:ℂ)^2*staticQ M r)) atTop (𝓝 0):=by
    simpa [sq,Function.comp_def] using sq_cont.continuousAt.tendsto.comp U.Q
  have X:∀r≥2*H, Real.sqrt (lapse L H r)≤r/L ∧ r/(2*L)≤Real.sqrt (lapse L H r):=by
    intro r hr
    have rp:0<r:=by linarith
    have h2:H<r:=by linarith
    have f:=lapse_pos hl hh h2
    have A:(Real.sqrt (lapse L H r))^2=lapse L H r:=sq_sqrt f.le
    have U:=lapse_upper hl (H:=H) (r:=r)
    have D: r^2/(4*L^2)≤lapse L H r:=by
      unfold lapse
      have X:(H^2)^2≤(r^2/4)^2:=by
        have Y:H^2≤r^2/4:=by nlinarith
        exact pow_le_pow_left₀ (_root_.sq_nonneg H) Y 2
      apply (div_le_div_iff₀ (by positivity:0<4*L^2) (by positivity:0<L^2)).mpr
      field_simp [hl.ne',rp.ne'] <;>nlinarith
    have S:0≤r/L:=by positivity
    have T:0≤r/(2*L):=by positivity
    constructor
    · have E:(r/L)^2=r^2/L^2:=by ring
      rw [←E] at U
      simpa [sq_sqrt,Real.sqrt_sq S] using Real.sqrt_le_sqrt U
    · have E:(r/(2*L))^2=r^2/(4*L^2):=by ring
      rw [←E] at D
      simpa [Real.sqrt_sq T] using Real.sqrt_le_sqrt D
  have P0:Tendsto (fun r:ℝ=>sq ((r:ℂ)^2*staticP M r)/(L^2/2)) atTop (𝓝 0):=by
    simpa using P.div_const (L^2/2)
  have Q0:Tendsto (fun r:ℝ=>sq ((r:ℂ)^2*staticQ M r)/L^4) atTop (𝓝 0):=by
    simpa using Q.div_const (L^4)
  constructor <;> apply sq_tendsto_zero
  · apply squeeze_zero' (Filter.Eventually.of_forall (fun _=>sq_nonneg _)) _ P0
    filter_upwards [eventually_ge_atTop (2*H)] with r hr
    have p:0<r:=by linarith
    have A:=static_norm_P M hl hh (show H<r by linarith)
    rw [sq_real_mul]
    -- lower static coefficient L²/2 times r²
    have K:=mul_le_mul_of_nonneg_left (X r hr).2 (show 0≤L^3*r by positivity)
    rw [show L^3*r*(r/(2*L))=L^2/2*r^2 by field_simp [hl.ne'] <;>ring] at K
    have KK:=mul_le_mul_of_nonneg_right K (sq_nonneg (M.p r))
    rw [←A] at KK
    exact (le_div_iff₀ (show 0<L^2/2 by positivity)).mpr (by nlinarith only [KK])
  · apply squeeze_zero' (Filter.Eventually.of_forall (fun _=>sq_nonneg _)) _ Q0
    filter_upwards [eventually_ge_atTop (2*H)] with r hr
    have p:0<r:=by linarith
    have A:=static_norm_Q M hl hh (show H<r by linarith)
    have F:=sqrt_pos.mpr (lapse_pos hl hh (show H<r by linarith))
    have K:L^4≤L^3*r/Real.sqrt (lapse L H r):=by
      apply (le_div_iff₀ F).mpr
      have Z:=mul_le_mul_of_nonneg_left (X r hr).1 (show 0≤L^4 by positivity)
      rw [show L^4*(r/L)=L^3*r by field_simp [hl.ne'] <;>ring] at Z
      exact Z
    have KK:=mul_le_mul_of_nonneg_right K (sq_nonneg (M.q r))
    rw [←A] at KK
    exact (le_div_iff₀ (show 0<L^4 by positivity)).mpr (by simpa [mul_comm] using KK)
#print axioms boost_radial
#print axioms physical_uv
end AdS5CFT4.Gauge.DilatinoExterior
