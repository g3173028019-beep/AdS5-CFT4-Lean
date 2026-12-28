import AdS5CFT4.Localization.WallCartan
/-! # Gluing two Weyl alternants as *operators*, not a formal δ² integral
Lebesgue measure on the traceless Cartan is self-dual in the 2π convention.
The integrals are ordinary tested integrals for alternating Schwartz
packets. The square of the Weyl lift has the sign appropriate to the
removed Weyl denominator. -/
open Real Matrix Finset MeasureTheory
open scoped FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section
namespace AdS5CFT4.Localization.WallGlue
open WallCartan
def reduced {n:ℕ}(f:C n→ℂ)(m:C n):=(∫x:C n,kernel m x*f x)/(n.factorial:ℂ)
theorem integral_l1 {n:ℕ}(f:C n→ℂ)(h:Integrable f)(F:Alt f)(m:C n):reduced f m=(𝓕⁻ f) m:=by
  let j:=fun (p:Equiv.Perm (Fin n)) (x:C n) ↦eps p*chi (weyl p x) m*f x
  have I(p:Equiv.Perm (Fin n)):Integrable (j p):=by
    have K:Integrable (fun x:C n ↦chi (weyl p x) m*f x):=by
      apply h.norm.mono' (((chi_cont m).comp (weyl p).continuous).aestronglyMeasurable.mul h.aestronglyMeasurable)
      exact .of_forall fun x ↦by change ‖chi (weyl p x) m*f x‖≤‖f x‖;rw [norm_mul,chi_norm,one_mul]
    simpa only [j,mul_assoc] using K.const_mul (eps p)
  have J (p:Equiv.Perm (Fin n)):(∫x:C n,j p x)=(𝓕⁻ f) m:=by
    have X (x:C n):j p x=chi (weyl p x) m*f (weyl p x):=by rw [F];unfold j;ring
    simp_rw [X];rw [(weyl p).measurePreserving.integral_comp (weyl p).toHomeomorph.measurableEmbedding (fun x:C n ↦chi x m*f x),WallCartan.fourier]
  have A(x:C n):kernel m x*f x=∑p,j p x:=by rw [expansion,Finset.sum_mul]
  unfold reduced;simp_rw [A];rw [integral_finsetSum _ (fun p _ ↦I p)]
  simp [J,Fintype.card_perm,Nat.factorial_ne_zero]
theorem integral {n:ℕ}(f:𝓢(C n,ℂ))(F:Alt f)(m:C n):reduced f m=(𝓕⁻ f) m:=by
  rw [integral_l1 _ f.integrable F];exact congrFun (SchwartzMap.fourierInv_coe f).symm m
def lift {n:ℕ}(f:𝓢(C n,ℂ)):𝓢(C n,ℂ):=(Complex.I^(n.choose 2))⁻¹ • 𝓕⁻ f
theorem alt_inv {n:ℕ}(f:𝓢(C n,ℂ))(F:Alt f):Alt (⇑(𝓕⁻ f : 𝓢(C n,ℂ))):=by
  intro p x
  rw [show (⇑(𝓕⁻ f : 𝓢(C n,ℂ)):C n→ℂ)=𝓕⁻ (f:C n→ℂ) from SchwartzMap.fourierInv_coe f,
      ←Real.fourierInv_comp_linearIsometry (weyl p)]
  have H:(f:C n→ℂ) ∘ weyl p=fun t ↦eps p*f t:=funext fun t ↦F p t
  rw [H,Real.fourierInv_eq',Real.fourierInv_eq']
  simpa [smul_eq_mul,mul_left_comm,mul_assoc,mul_comm] using
    integral_const_mul (eps p) (fun v:C n ↦Complex.exp ((↑(2*π*(inner ℝ v x))*Complex.I))*f v)
theorem alt_lift {n:ℕ}(f:𝓢(C n,ℂ))(H:Alt f):Alt (lift f):=by
  intro p x;unfold lift;simp [SchwartzMap.smul_apply,smul_eq_mul,alt_inv f H p x];ring
theorem square {n:ℕ}(f:𝓢(C n,ℂ))(m:C n):lift (lift f) m=(-1:ℂ)^(n.choose 2)*f (-m):=by
  have X:(𝓕⁻ (𝓕⁻ f)) m=f (-m):=by
    calc _=(𝓕 (𝓕⁻ f)) (-m):=by
           rfl
         _=_:=by rw [FourierTransform.fourier_fourierInv_eq]
  unfold lift;rw [FourierTransform.fourierInv_smul]
  simp only [SchwartzMap.smul_apply,smul_eq_mul,X]
  have S:(Complex.I^(n.choose 2))⁻¹*(Complex.I^(n.choose 2))⁻¹=(-1:ℂ)^(n.choose 2):=by
    rw [←mul_inv,←mul_pow,Complex.I_mul_I,←inv_pow,inv_neg,inv_one]
  rw [←mul_assoc,S]
#print axioms integral
#print axioms square
end AdS5CFT4.Localization.WallGlue
