import AdS5CFT4.Protected.ContactParameters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-! # Exact positive angular Green integral without a contour prescription
Stereographic t=tan(θ/2) gives an ordinary rational integral. The two
positive beta moments yield the invariant expression for every A>|B|. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Set Filter Contact

private lemma beta13 : beta (1/2) (3/2)=π/2 := by
  unfold beta
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
  norm_num [Gamma_two];nlinarith [sq_sqrt pi_pos.le]

private lemma beta31 : beta (3/2) (1/2)=π/2 := by
  unfold beta;rw [mul_comm,add_comm];exact beta13

lemma rational_half {M:ℝ} (hM:0<M) :
    (∫ t in Ioi (0:ℝ),(1+t^2)/(M+t^2)^2)=π/4*(M^(-(3/2:ℝ))+M^(-(1/2:ℝ))) := by
  have H:=radial_power (u:=1/2) (v:=3/2) (by norm_num) (by norm_num) hM
  have J:=radial_power (u:=3/2) (v:=1/2) (by norm_num) (by norm_num) hM
  rw [beta13] at H;rw [beta31] at J
  norm_num [Real.rpow_neg_eq_inv_rpow] at H J
  let f:=fun t:ℝ=>((M+t^2)^2)⁻¹
  have I:Integrable f rayMeasure:=by
    apply Integrable.of_integral_ne_zero
    change (∫ t in Ioi (0:ℝ),((M+t^2)^2)⁻¹)≠0
    rw [H];positivity
  have K:Integrable (fun t:ℝ=>t^2*f t) rayMeasure:=by
    apply Integrable.of_integral_ne_zero
    change (∫ t in Ioi (0:ℝ),t^2*((M+t^2)^2)⁻¹)≠0
    rw [J];positivity
  have eq (t:ℝ):(1+t^2)/(M+t^2)^2=f t+t^2*f t := by unfold f;ring
  simp_rw [eq];rw [integral_add I K];unfold f;rw [H,J]
  simp only [Real.rpow_neg_eq_inv_rpow];ring

private def theta (t:ℝ):=2*arctan t
private lemma theta_im : theta '' univ=Ioo (-π) π := by
  ext z;constructor
  · rintro ⟨t,_,rfl⟩;unfold theta;constructor <;> linarith [arctan_lt_pi_div_two t,neg_pi_div_two_lt_arctan t]
  · intro hz;refine ⟨tan (z/2),mem_univ _,?_⟩
    unfold theta;rw [arctan_tan (by linarith [hz.1]) (by linarith [hz.2])];ring
private lemma thetaCos (t:ℝ):cos (theta t)=(1-t^2)/(1+t^2) := by
  rw [theta,cos_two_mul,cos_arctan,div_pow,sq_sqrt (by positivity)]
  field_simp [show 1+t^2≠0 by positivity];ring

private lemma even_line (g:ℝ→ℝ):(∫ t:ℝ,g |t|)=2*∫ t in Ioi (0:ℝ),g t := by
  change (∫ t:ℝ,g ‖t‖)=_
  rw [integral_fun_norm_addHaar volume,Real.volume_real_ball (by norm_num),Module.finrank_self]
  norm_num [smul_eq_mul]

theorem angular_scaled {A B:ℝ} (h₁:0<A-B) (h₂:0<A+B) :
    (∫ θ in Ioo (-π) π,((A-B*cos θ)^2)⁻¹)=
     π/(A+B)^2*(((A-B)/(A+B))^(-(3/2:ℝ))+((A-B)/(A+B))^(-(1/2:ℝ))) := by
  let a:=A-B;let b:=A+B;let M:=a/b
  have hM:0<M:=div_pos h₁ h₂
  have chart:=integral_image_eq_integral_abs_deriv_smul (s:=(univ:Set ℝ)) (f:=theta)
    (f':=fun t=>2*(1/(1+t^2))) MeasurableSet.univ
    (fun t _=>((Real.hasDerivAt_arctan t).const_mul 2).hasDerivWithinAt)
    (fun t _ p _ e=> arctan_strictMono.injective (mul_left_cancel₀ (by norm_num:(2:ℝ)≠0) e))
    (fun θ=>((A-B*cos θ)^2)⁻¹)
  rw [theta_im,setIntegral_univ] at chart
  rw [chart]
  have E (t:ℝ): |2*(1/(1+t^2))| • ((A-B*cos (theta t))^2)⁻¹=
      (2/b^2)*((1+|t|^2)/(M+|t|^2)^2) := by
    rw [abs_of_pos (by positivity),thetaCos,sq_abs,smul_eq_mul]
    have h:0<M+t^2:=by positivity
    have l:0<1+t^2:=by positivity
    have eq:A-B*((1-t^2)/(1+t^2))=b*(M+t^2)/(1+t^2):=by
      unfold M b a;field_simp [h₂.ne',l.ne'];ring
    rw [eq];field_simp [h₂.ne',show b≠0 from h₂.ne',h.ne',l.ne'] <;> ring
  simp_rw [E];rw [integral_const_mul,even_line (fun t:ℝ=>(1+t^2)/(M+t^2)^2),rational_half hM];unfold M a b;ring
end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.angular_scaled
