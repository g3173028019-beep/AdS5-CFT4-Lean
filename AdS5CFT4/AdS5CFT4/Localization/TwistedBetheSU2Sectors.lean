import AdS5CFT4.Localization.TwistedBetheSU2Jacobian
/-! All three nontrivial standard SU(2) torsion sectors:
separation 1/2, τ/2, (1+τ)/2. Their selected actual
Jacobian is the previously differentiated exponentiated system.
This is not a claim that the nonstandard index sectors vanish. -/
noncomputable section
open Complex
namespace AdS5CFT4.Localization.TwistedBethe
open DefectIndexTheta
def separation(τ:ℂ)(k:Fin 3):ℂ:=![1/2,τ/2,(1+τ)/2] k
theorem halfPeriod {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(k:Fin 3):
    kernel τ δ (-separation τ k)=kernel τ δ (separation τ k):=by
  fin_cases k
  · have E:=kernelOne τ δ (-(1/2:ℂ))
    norm_num [separation] at E ⊢
    exact E.symm
  · have E:=kernelTau T δ B (-(τ/2))
    simp [separation] at *
    rw [show -(τ/2)+τ=τ/2 by ring] at E
    exact E.symm
  · have E:=kernelTau T δ B (-((1+τ)/2))
    have F:=kernelOne τ δ (-((1+τ)/2)+τ)
    change kernel τ δ (-((1+τ)/2))=kernel τ δ ((1+τ)/2)
    rw [show -((1+τ)/2)+τ+1=(1+τ)/2 by ring] at F
    exact E.symm.trans F.symm
def multiplierCoord (τ:ℂ)(δ:Fin 3→ℂ)(k:Fin 3):ℂ:=
    Complex.log (kernel τ δ (separation τ k))/(2*(Real.pi:ℂ)*Complex.I)
theorem actual_multiplier {τ:ℂ}{δ:Fin 3→ℂ}(k:Fin 3)(R:nonpole τ δ (separation τ k)):
    exp2 (multiplierCoord τ δ k)=kernel τ δ (separation τ k):=by
  unfold exp2 multiplierCoord
  have P:2*(Real.pi:ℂ)*Complex.I≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [show 2*(Real.pi:ℂ)*Complex.I*(Complex.log (kernel τ δ (separation τ k))/(2*(Real.pi:ℂ)*Complex.I))=Complex.log (kernel τ δ (separation τ k)) by field_simp [P],
    Complex.exp_log (nonpole_ne R)]
theorem selected_jacobian {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(k:Fin 3)
    (R:nonpole τ δ (separation τ k)):
    q0 τ δ (separation τ k/2) (multiplierCoord τ δ k)=1 ∧
    q1 τ δ (separation τ k/2) (multiplierCoord τ δ k)=1 ∧
    (jac τ δ (separation τ k/2) (multiplierCoord τ δ k)).det=
      -8*(Real.pi:ℂ)*Complex.I*L τ δ (separation τ k):=by
  have A:2*(separation τ k/2)=separation τ k:=by ring
  have C:-2*(separation τ k/2)= -separation τ k:=by rw [neg_mul,A]
  have E:=actual_multiplier k R
  have F:=halfPeriod T δ B k
  constructor
  · unfold q0;rw [A,E,div_self (nonpole_ne R)]
  constructor
  · unfold q1;rw [C,E,F,div_self (nonpole_ne R)]
  · have U:nonpole τ δ (2*(separation τ k/2)):=by simpa only [A] using R
    have V:exp2 (multiplierCoord τ δ k)=kernel τ δ (2*(separation τ k/2)):=by simpa only [A] using E
    have G:exp2 (multiplierCoord τ δ k)=kernel τ δ (-2*(separation τ k/2)):=by
      rw [C,F,E]
    rw [actual_jacobian T δ _ _ U V G,A]
#print axioms selected_jacobian
end AdS5CFT4.Localization.TwistedBethe
