import AdS5CFT4.Localization.AbelianABJMCircleAction
import AdS5CFT4.Localization.CircleLocalEight
/-! # Gauge-dressed actual rank-one gradients and free eight-scalar comparison
Local derivative of exp(-iσ/k)Y equals the dressed original
covariant derivative when the independently varied diagonal BF
field sets B=dσ/k. Compute true one-direction derivatives of
arbitrary smooth paths (with actual derivative hypotheses) rather
than assign a gauge-invariant jet. At k=1 the compact 2π photon
period acts trivially on these dressed fields. The old 4/3
global orbit/homeomorphism of the rank-one model C⁴/μ_k is not
re-proved here. Independently identify the original four complex
kinetic form with the eight real scalar kinetic form derived
from untwisted 4d periodic compactification by a literal
normalization of each real/imaginary pair. Only the local bosonic
free kinetic sector is compared, not its full quantum RG flow.
-/
noncomputable section
open Real Complex Finset
namespace AdS5CFT4.Localization.AbelianABJMCircleKinetic
open CircleReduction CircleLocalEight CircleWilsonHolonomy CircleDualPhoton AbelianABJMCircleAction

def dress(k σ:ℝ)(Y:ℂ):ℂ:=phase (-σ/k)*Y
theorem phase_jet{θ:ℝ→ℝ}{t q:ℝ}(D:HasDerivAt θ q t):
    HasDerivAt (fun x↦phase (θ x)) (Complex.I*(q:ℂ)*phase (θ t)) t:=by
  unfold phase
  have H:=((D.ofReal_comp).const_mul Complex.I).cexp
  simpa [mul_comm,mul_left_comm,mul_assoc] using H
theorem phase_norm_one(x:ℝ):‖phase x‖=1:=by
  unfold phase
  rw [mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I x
theorem phase_normSq_one(x:ℝ):Complex.normSq (phase x)=1:=by
  rw [Complex.normSq_eq_norm_sq,phase_norm_one,one_pow]
theorem actual_dress_derivative(k:ℝ){σ:ℝ→ℝ}{Y:ℝ→ℂ}{t s:ℝ}{g:ℂ}
    (S:HasDerivAt σ s t)(D:HasDerivAt Y g t):
    HasDerivAt (fun x↦dress k (σ x) (Y x))
      (phase (-σ t/k)*(g-Complex.I*(s/k:ℝ)*Y t)) t:=by
  have H:=(phase_jet (S.neg.div_const k)).mul D
  unfold dress
  convert H using 1
  simp only [Pi.neg_apply,Complex.ofReal_div,Complex.ofReal_neg]
  ring

def dressedGradient(k σ:ℝ)(s:V3)(Y:C4)(G:C4Jet):C4Jet:=
  fun I μ↦phase (-σ/k)*cov (fun μ↦s μ/k) Y G I μ
theorem actual_direction(k σ:ℝ)(s:V3)(Y:C4)(G:C4Jet)
    (I:Fin 4)(μ:Fin 3)(U:ℝ→ℝ)(V:ℝ→ℂ)
    (U0:U 0=σ)(V0:V 0=Y I)(U1:HasDerivAt U (s μ) 0)(V1:HasDerivAt V (G I μ) 0):
    HasDerivAt (fun t↦dress k (U t) (V t)) (dressedGradient k σ s Y G I μ) 0:=by
  have D:=actual_dress_derivative k U1 V1
  rw [U0,V0] at D
  simpa [dressedGradient,cov] using D
theorem true_dressed_kinetic(k σ:ℝ)(s:V3)(Y:C4)(G:C4Jet):
    matterLag (fun μ↦s μ/k) Y G=freeLag (dressedGradient k σ s Y G):=by
  unfold matterLag freeLag dressedGradient
  simp only [Complex.normSq_mul,phase_normSq_one,one_mul]
theorem unit_period_dress(σ:ℝ)(n:ℤ)(Y:ℂ):dress 1 (σ+2*Real.pi*n) Y=dress 1 σ Y:=by
  unfold dress
  simp only [div_one]
  rw [show -(σ+2*Real.pi*n)= -σ+2*Real.pi*((-n:ℤ):ℝ) by push_cast;ring,
    phase_add,phase_period,mul_one]

/-- Canonical real→complex kinetic pairing, with the physically
derived squared Abelian coupling e3. -/
def complexCoordinates(e3:ℝ)(v:Grad8):C4Jet:=fun I μ↦
  (⟨v (Fin.castAdd 4 I) μ,v (Fin.natAdd 4 I) μ⟩:ℂ)/(Real.sqrt (2*e3):ℂ)
theorem coordinate_norm{e3:ℝ}(E:0<e3)(v:Grad8)(I:Fin 4)(μ:Fin 3):
    Complex.normSq (complexCoordinates e3 v I μ)=
      (v (Fin.castAdd 4 I) μ^2+v (Fin.natAdd 4 I) μ^2)/(2*e3):=by
  unfold complexCoordinates
  rw [Complex.normSq_div,Complex.normSq_ofReal,Real.mul_self_sqrt (by positivity)]
  simp [Complex.normSq_apply]
  ring
theorem exact_complex_kinetic{e3:ℝ}(E:0<e3)(v:Grad8):
    freeLag (complexCoordinates e3 v)= -kinetic8 v/(2*e3):=by
  unfold freeLag kinetic8 norm3
  simp_rw [coordinate_norm E]
  change -(∑I:Fin 4,∑μ:Fin 3,eta3 μ*
      ((v (Fin.castAdd 4 I) μ^2+v (Fin.natAdd 4 I) μ^2)/(2*e3)))=
    -(∑I:Fin (4+4),∑μ:Fin 3,eta3 μ*v I μ^2)/(2*e3)
  rw [Fin.sum_univ_add]
  simp_rw [←mul_div_assoc,←Finset.sum_div,mul_add,Finset.sum_add_distrib]
  ring

def realCoordinates(e3:ℝ)(G:C4Jet):Grad8:=
  Fin.append (fun I μ↦Real.sqrt (2*e3)*(G I μ).re)
    (fun I μ↦Real.sqrt (2*e3)*(G I μ).im)
theorem real_complex_inverse{e3:ℝ}(E:0<e3)(G:C4Jet):
    complexCoordinates e3 (realCoordinates e3 G)=G:=by
  funext I μ
  unfold complexCoordinates realCoordinates
  rw [Fin.append_left,Fin.append_right]
  have N:Real.sqrt (2*e3)≠0:=by positivity
  generalize hA : Real.sqrt (2*e3)=a at *
  apply Complex.ext <;> simp [Complex.div_re,Complex.div_im,Complex.normSq_ofReal] <;> field_simp [N] <;>ring

theorem local_abjm_kinetic{e3:ℝ}(E:0<e3)(σ:ℝ)(s f:V3)(Y:C4)(G:C4Jet):
    firstOrderLag 1 s f s Y G=
      -kinetic8 (realCoordinates e3 (dressedGradient 1 σ s Y G))/(2*e3):=by
  have K:=actual_eliminated (show (1:ℝ)≠0 by norm_num) f s Y G
  simp only [div_one,show (fun μ↦s μ)=s by rfl] at K
  have H:=exact_complex_kinetic E (realCoordinates e3 (dressedGradient 1 σ s Y G))
  rw [real_complex_inverse E] at H
  calc _ = matterLag s Y G := K
       _ = freeLag (dressedGradient 1 σ s Y G) := by simpa using true_dressed_kinetic 1 σ s Y G
       _ = _ := H
theorem matched_compactification{e3 L:ℝ}(E:0<e3)(L0:L≠0)(w s:V3)(u:gradients)(Y:C4)(f:V3):
    firstOrderLag 1 0 f 0 Y (complexCoordinates e3 (eight e3 L w s u))=
      dualLag e3 L 0 w s u:=by
  have H:=actual_eliminated (show (1:ℝ)≠0 by norm_num) f 0 Y (complexCoordinates e3 (eight e3 L w s u))
  rw [show (fun μ:Fin 3↦(0:V3) μ/1)=0 by funext μ;simp [Pi.zero_apply]] at H
  rw [H,matterLag]
  have A:cov 0 Y (complexCoordinates e3 (eight e3 L w s u))=complexCoordinates e3 (eight e3 L w s u):=by
    funext I μ;simp [cov,Pi.zero_apply]
  rw [A,exact_complex_kinetic E,literal_eight E.ne' L0]

#print axioms actual_direction
#print axioms true_dressed_kinetic
#print axioms unit_period_dress
#print axioms exact_complex_kinetic
#print axioms real_complex_inverse
#print axioms local_abjm_kinetic
#print axioms matched_compactification
end AdS5CFT4.Localization.AbelianABJMCircleKinetic
