import AdS5CFT4.Protected.ContactParameters
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
/-! Actual continuous Plancherel spectral integrals in Euclidean AdS5.
The physical Plancherel measure/eigenvalue for a transverse
(Δ;j_L,j_R) field is the source input of arXiv:1410.3273
(3.2), (C.13–C.14). Let x=Δ−2. Polynomial measure is a
linear combination of three moments of (λ²+x²)^(-s).
This leaf reduces each literal unbounded integral to Gamma functions
by the *already established generic real Beta/Feynman parameter theorem*,
reused from the contact integral work. The continuation is an explicit
Gamma ratio with the removable zero from the inverse Gamma function.
Not a claim of a derivation of the whole Plancherel theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKWeyl
open Real MeasureTheory Set

/-- n=0,1,2 will be used; s>n+1/2 is the initial real convergence strip. -/
def spectralMoment (x:ℝ)(n:ℕ)(s:ℝ):ℝ:=
  ∫ t in Ioi 0,t^(2*n)*(t^2+x^2)^(-s)

def half (n:ℕ):ℝ:=(n:ℝ)+1/2

/-- Continuation written with 1/Γ(s)=s/Γ(s+1), making the
removable zero at s=0 explicit. -/
def regularFactor (x:ℝ)(n:ℕ)(s:ℝ):ℝ:=
  (x^2)^(half n-s)*Gamma (half n)*Gamma (s-half n)/(2*Gamma (s+1))

def continuedMoment (x:ℝ)(n:ℕ)(s:ℝ):ℝ:=s*regularFactor x n s

theorem moment_beta {x s:ℝ}(xp:0<x)(n:ℕ)(hs:half n<s):
    spectralMoment x n s =
    (x^2)^(half n-s)*Gamma (half n)*Gamma (s-half n)/(2*Gamma s):=by
  have hp:0<half n:=by unfold half;positivity
  have h:=AdS5CFT4.Protected.Witten.Contact.radial_power hp (sub_pos.mpr hs)
    (show 0<x^2 by positivity)
  have f (t:ℝ)(ht:t∈Ioi 0):
      t^(2*half n-1)*(x^2+t^2)^(-(half n+(s-half n))) =
      t^(2*n)*(t^2+x^2)^(-s):=by
    rw [show 2*half n-1=((2*n:ℕ):ℝ) by unfold half;push_cast;ring,
      rpow_natCast,show half n+(s-half n)=s by ring,add_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi f] at h
  unfold spectralMoment
  rw [h]
  unfold AdS5CFT4.Protected.Witten.Contact.beta
  rw [show -(s-half n)=half n-s by ring,show half n+(s-half n)=s by ring]
  ring

theorem moment_integrable {x s:ℝ}(xp:0<x)(n:ℕ)(hs:half n<s):
    IntegrableOn (fun t:ℝ=>t^(2*n)*(t^2+x^2)^(-s)) (Ioi 0):=by
  have hp:0<half n:=by unfold half;positivity
  have h:0<spectralMoment x n s:=by
    rw [moment_beta xp n hs]
    have hn:0<s-half n:=sub_pos.mpr hs
    have sp:0<s:=hp.trans hs
    positivity
  by_contra bad
  have h0:spectralMoment x n s=0:= by unfold spectralMoment;exact integral_undef bad
  linarith

theorem continuation_matches_strip {x s:ℝ}(xp:0<x)(n:ℕ)(hs:half n<s):
    continuedMoment x n s=spectralMoment x n s:=by
  rw [moment_beta xp n hs]
  unfold continuedMoment regularFactor
  have sp:0<s:=lt_trans (by unfold half;positivity) hs
  rw [Real.Gamma_add_one sp.ne']
  field_simp [(Gamma_pos_of_pos sp).ne']
  <;> ring

/-- Gamma is real-differentiable at a negative half integer: it is
not a pole. Use the complex Gamma extension already in Mathlib. -/
lemma gamma_neg_half_diff (n:ℕ):DifferentiableAt ℝ Gamma (-half n):=by
  have notPole : ∀ m:ℕ, ((-half n:ℝ):ℂ)≠-(m:ℂ):=by
    intro m hm
    have h:=congrArg Complex.re hm
    simp [half] at h
    have e:(2:ℝ)*(n:ℝ)+1=2*(m:ℝ):=by linarith
    have e':2*n+1=2*m:=by exact_mod_cast e
    omega
  have h:=(Complex.differentiableAt_Gamma _ notPole).hasDerivAt.real_of_complex
  simpa [Complex.Gamma_ofReal] using h.differentiableAt

set_option maxHeartbeats 800000 in
theorem continued_moment_derivative {x:ℝ}(xp:0<x)(n:ℕ):
    HasDerivAt (continuedMoment x n) (regularFactor x n 0) 0:=by
  have hp:0<half n:=by unfold half;positivity
  have hk:DifferentiableAt ℝ (fun s:ℝ=>Gamma (s-half n)) 0:=by
    have h:DifferentiableAt ℝ Gamma (0-half n):=by rw [zero_sub]; exact gamma_neg_half_diff n
    apply DifferentiableAt.fun_comp' (f:=fun s:ℝ=>s-half n) (g:=Gamma)
    · exact h
    · fun_prop
  have hg:DifferentiableAt ℝ (fun s:ℝ=>Gamma (s+1)) 0:=by
    have h:DifferentiableAt ℝ Gamma ((0:ℝ)+1):=by rw [zero_add]; exact (Real.hasDerivAt_Gamma_of_pos one_pos).differentiableAt
    apply DifferentiableAt.fun_comp' (f:=fun s:ℝ=>s+1) (g:=Gamma)
    · exact h
    · fun_prop
  have h:DifferentiableAt ℝ (regularFactor x n) 0:=by
    unfold regularFactor
    apply DifferentiableAt.div
    · apply DifferentiableAt.mul
      · apply DifferentiableAt.mul
        · apply DifferentiableAt.rpow (f:=fun _ : ℝ=>x^2) (g:=fun s:ℝ=>half n-s)
          · fun_prop
          · fun_prop
          · positivity
        · fun_prop
      · exact hk
    · exact hg.const_mul _
    · change 2*Gamma ((0:ℝ)+1)≠0
      rw [zero_add,Gamma_one]
      norm_num
  have d:=(hasDerivAt_id (0:ℝ)).mul h.hasDerivAt
  have e:(id:ℝ→ℝ)*regularFactor x n=continuedMoment x n:=rfl
  rw [e] at d
  simpa using d

#print axioms continuation_matches_strip
#print axioms continued_moment_derivative
end AdS5CFT4.Moduli.KKWeyl
