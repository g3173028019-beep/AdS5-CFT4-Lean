import AdS5CFT4.Gauge.NullPlaneKernel
import AdS5CFT4.Moduli.LLMPoissonMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! True Lebesgue mass of the AdS5 null-plane kernel. Reuse the
previously checked universal two-dimensional radial Haar formula
from LLM, not its different physical kernel. Exact radial primitive
gives unit mass and fourth-power tail. Genuine Haar scaling and
dominated convergence then provide the boundary approximation
for arbitrary bounded continuous null-plane cut data. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullPlane
open Real MeasureTheory Filter Set
open scoped Topology
def radial (z r:ℝ):ℝ:=2/π*z^4/(r^2+z^2)^3
def poisson (z:ℝ) (p:ℂ):ℝ:=radial z ‖p‖
theorem poisson_components (z:ℝ) (p:ℂ):poisson z p=K p.re p.im z:=by
  unfold poisson radial K AdS5CFT4.Moduli.LLM.den
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring
theorem radial_positive {z:ℝ} (zp:0<z) (r:ℝ):0<radial z r:=by unfold radial;positivity
def primitive (z r:ℝ):ℝ:= -z^4/(2*π*(r^2+z^2)^2)
theorem radial_primitive_jet {z:ℝ} (zp:0<z) (r:ℝ):
    HasDerivAt (primitive z) (r*radial z r) r:=by
  have A:0<r^2+z^2:=by positivity
  have D:=(((hasDerivAt_id' r).fun_pow 2).add_const (z^2)).fun_pow 2
  apply ((hasDerivAt_const r (-z^4)).fun_div (D.const_mul (2*π)) (by positivity)).congr_deriv
  unfold radial
  field_simp [A.ne',pi_ne_zero] <;>ring
theorem primitive_top (z:ℝ):Tendsto (primitive z) atTop (𝓝 0):=by
  have P:Tendsto (fun r:ℝ=>r^2+z^2) atTop atTop:=tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (n:=2) (by decide))
  have S:Tendsto (fun r:ℝ=>(r^2+z^2)^2) atTop atTop:=(tendsto_pow_atTop (n:=2) (by decide)).comp P
  have H:= (tendsto_inv_atTop_zero.comp S).const_mul (-z^4/(2*π))
  simp only [mul_zero] at H
  apply H.congr
  intro r;dsimp [primitive];simp only [div_eq_mul_inv,mul_inv_rev];ring
theorem radial_int {z R:ℝ} (zp:0<z) (hR:0≤R):
    IntegrableOn (fun r=>r*radial z r) (Ioi R) ∧
      (∫r:ℝ in Ioi R,r*radial z r)=z^4/(2*π*(R^2+z^2)^2):=by
  have D:=radial_primitive_jet zp
  have N(r:ℝ)(hr:r∈Ioi R):0≤r*radial z r:=mul_nonneg (hR.trans hr.le) (radial_positive zp r).le
  have I:=integrableOn_Ioi_deriv_of_nonneg (D R).continuousAt.continuousWithinAt (fun r _=>D r) N (primitive_top z)
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto (D R).continuousAt.continuousWithinAt (fun r _=>D r) I (primitive_top z)
  exact ⟨I,E.trans (by unfold primitive;ring)⟩
theorem poisson_integrable {z:ℝ} (zp:0<z):Integrable (poisson z):=by
  apply (integrable_fun_norm_addHaar (volume:Measure ℂ)).mpr
  simpa only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul] using (radial_int zp (R:=0) le_rfl).1
theorem poisson_mass {z:ℝ} (zp:0<z):(∫p:ℂ,poisson z p)=1:=by
  rw [show poisson z=fun p:ℂ=>radial z ‖p‖ from rfl,AdS5CFT4.Moduli.LLM.planar_radial,(radial_int zp (R:=0) le_rfl).2]
  field_simp [zp.ne',pi_ne_zero] <;>ring
theorem poisson_tail {z R:ℝ} (zp:0<z) (hR:0≤R):
    (∫ p : ℂ in {p | R<‖p‖},poisson z p)=z^4/(R^2+z^2)^2:=by
  have M:MeasurableSet {p:ℂ|R<‖p‖}:=(isOpen_lt continuous_const continuous_norm).measurableSet
  rw [←integral_indicator M]
  have E:({p:ℂ|R<‖p‖}.indicator (poisson z))=fun p:ℂ=>((Ioi R).indicator (radial z)) ‖p‖:=rfl
  rw [E,AdS5CFT4.Moduli.LLM.planar_radial]
  have Q:(fun t:ℝ=>t*(Ioi R).indicator (radial z) t)=(Ioi R).indicator (fun t=>t*radial z t):=by
    funext t;by_cases ht:R<t <;>simp [Set.indicator,ht]
  rw [Q,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right hR,(radial_int zp hR).2]
  have H:0<R^2+z^2:=by positivity
  field_simp [H.ne',pi_ne_zero] <;>ring
theorem scaling {z:ℝ} (zp:0<z) (p:ℂ):poisson z (z • p)=poisson 1 p/z^2:=by
  unfold poisson radial
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos zp]
  have A:0<‖p‖^2+1:=by positivity
  have B:0<(z*‖p‖)^2+z^2:=by positivity
  field_simp [zp.ne',A.ne',B.ne',pi_ne_zero] <;> ring
def extension (b:ℂ→ℝ) (z:ℝ) (x:ℂ):ℝ:=∫p:ℂ,poisson z p*b (x-p)
theorem extension_scaled {z:ℝ} (zp:0<z) (b:ℂ→ℝ) (x:ℂ):
    extension b z x=∫p:ℂ,poisson 1 p*b (x-z • p):=by
  have A:=Measure.integral_comp_smul_of_nonneg (volume:Measure ℂ)
    (fun p:ℂ=>poisson z p*b (x-p)) z (hR:=zp.le)
  simp only [Complex.finrank_real_complex,smul_eq_mul] at A
  simp_rw [scaling zp,div_eq_mul_inv] at A
  have E:(fun p:ℂ=>poisson 1 p*(z^2)⁻¹*b (x-z • p))=fun p=>(z^2)⁻¹*(poisson 1 p*b (x-z • p)):=by
    funext p;ring
  rw [E,integral_const_mul] at A
  unfold extension
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ zp.ne')) A).symm
theorem extension_boundary {b:ℂ→ℝ} (B:Continuous b) {M:ℝ} (hM:0≤M) (bound:∀x,‖b x‖≤M) (x:ℂ):
    Tendsto (fun z=>extension b z x) (𝓝[>] (0:ℝ)) (𝓝 (b x)):=by
  have I:Integrable (fun p:ℂ=>M*poisson 1 p):=(poisson_integrable one_pos).const_mul M
  have meas(z:ℝ):AEStronglyMeasurable (fun p:ℂ=>poisson 1 p*b (x-z • p)) volume:=by
    have C:Continuous (poisson 1):=by unfold poisson radial;fun_prop (disch:=first|exact pi_ne_zero|intro p;positivity)
    exact (C.mul (B.comp (by fun_prop))).aestronglyMeasurable
  have dom(z:ℝ):∀ᵐ p:ℂ,‖poisson 1 p*b (x-z • p)‖≤M*poisson 1 p:=by
    filter_upwards with p
    rw [norm_mul,Real.norm_of_nonneg (show 0≤poisson 1 p from (radial_positive one_pos _).le),mul_comm M]
    exact mul_le_mul_of_nonneg_left (bound _) (show 0≤poisson 1 p from (radial_positive one_pos _).le)
  have point(p:ℂ):Tendsto (fun z:ℝ=>poisson 1 p*b (x-z • p)) (𝓝[>] (0:ℝ)) (𝓝 (poisson 1 p*b x)):=by
    have C:ContinuousAt (fun z:ℝ=>poisson 1 p*b (x-z • p)) 0:=by fun_prop
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=volume) (F:=fun z p=>poisson 1 p*b (x-z • p))
    (f:=fun p:ℂ=>poisson 1 p*b x) (fun p=>M*poisson 1 p)
    (Eventually.of_forall meas) (Eventually.of_forall dom) I (Eventually.of_forall point)
  rw [integral_mul_const,poisson_mass one_pos,one_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (extension_scaled hz b x).symm
#print axioms poisson_mass
#print axioms poisson_tail
#print axioms extension_boundary
end AdS5CFT4.Gauge.NullPlane

