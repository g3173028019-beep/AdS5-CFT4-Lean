import AdS5CFT4.Protected.PenroseSphereVolume
import AdS5CFT4.Protected.PenroseCartesianLimit
import AdS5CFT4.Protected.PenroseAngularNorm
/-! Match the actual curved chart density and charge-normalized
sphere wave to the two exact Cartesian densities. Induced surface
volume is sqrt(det G), and transverse rescaling has Jacobian J⁻².
The chart excludes the phase-degenerate circle-radius-zero edge. -/
noncomputable section
namespace AdS5CFT4.Protected.PenroseSphere
open Real Finset
open scoped ComplexConjugate
def scaleBack(n:ℕ)(b:R4):V:=fun i=>b i/sqrt (J n)
def z0(r:V)(φ:ℝ):ℂ:=⟨chart r φ (.inl 0),chart r φ (.inl 1)⟩
def z1(r:V)(φ:ℝ):ℂ:=⟨chart r φ (.inr 0),chart r φ (.inr 1)⟩
lemma true_radial(n:ℕ)(b:R4):
 radial (scaleBack n b)=1-q b/J n:=by
 unfold radial dot scaleBack q
 rw [div_eq_mul_inv]
 have H:=sqrt_pos.mpr (Jpos n)
 have K(i:Fin 4):b i/sqrt (J n)*(b i/sqrt (J n))=b i^2*(J n)⁻¹:=by
   rw [←pow_two,div_pow,sq_sqrt (Jpos n).le,div_eq_mul_inv]
 simp_rw [K,←sum_mul]
lemma positive_radial(n:ℕ)(b:R4)(H:q b<J n):0<radial (scaleBack n b):=by
 rw [true_radial];exact sub_pos.mpr ((div_lt_one (Jpos n)).mpr H)

lemma true_z0(r:V)(φ:ℝ)(H:0<radial r):Complex.normSq (z0 r φ)=radial r:=by
 simp [z0,chart,Complex.normSq_apply]
 rw [show sqrt (radial r)*cos φ*(sqrt (radial r)*cos φ)+
   sqrt (radial r)*sin φ*(sqrt (radial r)*sin φ)=
   sqrt (radial r)^2*(cos φ^2+sin φ^2) by ring,cos_sq_add_sin_sq,mul_one,sq_sqrt H.le]
lemma true_z1(n:ℕ)(b:R4)(φ:ℝ):Complex.normSq (z1 (scaleBack n b) φ)=q1 b/J n:=by
 simp [z1,chart,scaleBack,Complex.normSq_apply,q1]
 rw [←pow_two,←pow_two,div_pow,div_pow,sq_sqrt (Jpos n).le]
 ring

def groundNorm(n:ℕ):ℝ:=2*π^3/((J n+1)*(J n+2))
def firstNorm(n:ℕ):ℝ:=groundNorm n/(J n+3)
theorem true_ground_norm(n:ℕ):
 (∫s:RoundFive.S,(conj (wave (n+1) 0 0 s.val))*wave (n+1) 0 0 s.val ∂RoundFive.angular)=
   (groundNorm n:ℂ):=by
 rw [actual_ground_norm]
 unfold groundNorm J
 push_cast
 ring

theorem true_first_norm(n:ℕ):
 (∫s:RoundFive.S,(conj (wave (n+1) 1 0 s.val))*wave (n+1) 1 0 s.val ∂RoundFive.angular)=
   (firstNorm n:ℂ):=by
 rw [actual_first_norm]
 unfold firstNorm groundNorm J
 push_cast
 field_simp <;>ring

def jac(n:ℕ):ℝ:=(sqrt (J n))⁻¹^4
lemma jac_exact(n:ℕ):jac n=(J n)⁻¹^2:=by
 unfold jac
 rw [inv_pow,show 4=2*2 by norm_num,pow_mul,sq_sqrt (Jpos n).le,inv_pow]

theorem chart_ground(n:ℕ)(b:R4)(φ:ℝ)(H:q b<J n):
 2*π*jac n*sqrt ((metric (scaleBack n b) φ).det)*
 (Complex.normSq (z0 (scaleBack n b) φ))^(n+1)/groundNorm n=ground n b:=by
 have P:=positive_radial n b H
 rw [chart_volume _ _ P,sqrt_one,true_z0 _ _ P,true_radial,jac_exact]
 unfold ground coef shape groundNorm
 rw [if_pos H.le]
 field_simp [ne_of_gt (Jpos n),Real.pi_ne_zero] <;>ring

theorem chart_first(n:ℕ)(b:R4)(φ:ℝ)(H:q b<J n):
 2*π*jac n*sqrt ((metric (scaleBack n b) φ).det)*
 (Complex.normSq (z0 (scaleBack n b) φ))^(n+1)*
 Complex.normSq (z1 (scaleBack n b) φ)/firstNorm n=excited n b:=by
 rw [true_z1,excited,←chart_ground n b φ H]
 unfold firstNorm groundNorm
 field_simp [ne_of_gt (Jpos n),Real.pi_ne_zero] <;>ring

#print axioms true_ground_norm
#print axioms chart_ground
#print axioms chart_first
end AdS5CFT4.Protected.PenroseSphere
