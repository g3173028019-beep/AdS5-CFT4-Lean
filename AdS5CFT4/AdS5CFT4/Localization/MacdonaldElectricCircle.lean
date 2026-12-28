import AdS5CFT4.Localization.MacdonaldLaurentScale
import AdS5CFT4.Localization.SchurGasSpectrum
/-! # Genuine compact measured coefficient for any Laurent polynomial
The relative U(2) holonomy is a unit-circle phase. Its Fourier
constant coefficient is exactly its circle integral, including
the actual entire finite Pochhammer root weight. -/
open LaurentPolynomial Finset Complex MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine
def phase(x:ℝ):ℂ:=Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
def evalCircle(x:ℝ):LP→+*ℂ:=LaurentPolynomial.eval₂ Complex.ofRealHom
    (Units.mk0 (phase x) (Complex.exp_ne_zero _))
theorem phase_norm(x:ℝ):‖phase x‖=1:=by unfold phase;exact norm_exp_ofReal_mul_I _
theorem eval_T(x:ℝ)(d:ℤ):evalCircle x (T d)=Complex.exp ((d:ℂ)*(2*Real.pi*Complex.I)*(x:ℂ)):=by
  unfold evalCircle
  rw [eval₂_T,Units.val_zpow_eq_zpow_val]
  change (phase x)^d=_
  unfold phase
  rw [←Complex.exp_mul_intCast]
  congr 1
  push_cast;ring
theorem eval_C(x a:ℝ):evalCircle x (C a)=(a:ℂ):=by simp [evalCircle]
theorem eval_continuous(P:LP):Continuous (fun x:ℝ↦evalCircle x P):=by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ=>simp_rw [map_add];exact hP.add hQ
  | C_mul_T d a=>simp_rw [map_mul,eval_C,eval_T];fun_prop
theorem eval_integrable(P:LP):Integrable (fun x:ℝ↦evalCircle x P) SchurGas.circle:=by
  unfold SchurGas.circle
  exact (eval_continuous P).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
theorem eval_actual_ct(P:LP):
    (∫x,evalCircle x P ∂SchurGas.circle)=(P.coeff 0:ℂ):=by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ=>
    simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Complex.ofReal_add]
    rw [integral_add (eval_integrable P) (eval_integrable Q),hP,hQ]
  | C_mul_T d a=>
    simp_rw [map_mul,eval_C,eval_T]
    have H:∀x:ℝ,Complex.exp ((d:ℂ)*(2*Real.pi*Complex.I)*(x:ℂ))=
      SchurGas.orbit d x*conj (SchurGas.orbit 0 x):=by
      intro x;rw [SchurGas.orbit_mixed];simp
    simp_rw [H]
    rw [integral_const_mul,SchurGas.orthogonality,←single_eq_C_mul_T,AddMonoidAlgebra.coeff_single_apply]
    by_cases D:d=0 <;> simp [D]
theorem eval_plus(q:ℝ)(j:ℕ)(x:ℝ):evalCircle x (1-C (q^j)*T 1)=1-(q^j:ℝ)*phase x:=by
  simp only [map_sub,map_mul,map_one,eval_C]
  have H:evalCircle x (T 1)=phase x:=by
    rw [eval_T];unfold phase;norm_num;congr 1;push_cast;ring
  rw [H]
theorem phase_conj(x:ℝ):conj (phase x)= (phase x)⁻¹:=by
  unfold phase
  rw [←Complex.exp_conj,←Complex.exp_neg]
  congr 1
  rw [map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring
theorem eval_negative(q:ℝ)(j:ℕ)(x:ℝ):evalCircle x (1-C (q^j)*T (-1))=
    conj (1-(q^j:ℝ)*phase x):=by
  simp only [map_sub,map_mul,map_one,eval_C,map_pow,Complex.conj_ofReal,phase_conj]
  have H:evalCircle x (T (-1))=(phase x)⁻¹:=by
    unfold evalCircle
    rw [eval₂_T,Units.val_zpow_eq_zpow_val]
    change phase x^(-1:ℤ)=(phase x)⁻¹
    simp
  rw [H]
  push_cast
  rfl
theorem weight_actual(q:ℝ)(m:ℕ)(x:ℝ):
    evalCircle x (compactWeight q m)=((∏j∈range m,‖1-(q^j:ℝ)*phase x‖^2:ℝ):ℂ):=by
  unfold compactWeight posProd negProd
  rw [map_mul,map_prod,map_prod,←prod_mul_distrib]
  simp only [Nat.add_zero,eval_plus,eval_negative,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_prod]
theorem circle_phase_ne_one{x:ℝ}(hx:x∈Ioo (0:ℝ) 1):phase x≠1:=by
  intro H
  obtain ⟨n,E⟩:=Complex.exp_eq_one_iff.mp H
  have J:=congrArg Complex.im E
  simp [Complex.mul_im] at J
  have Hx:x=(n:ℝ):=by nlinarith [Real.pi_pos]
  have A:0<n:=by exact_mod_cast (show 0<(n:ℝ) by simpa [←Hx] using hx.1)
  have B:n<1:=by exact_mod_cast (show (n:ℝ)<1 by simpa [←Hx] using hx.2)
  omega
theorem actual_weight_positive{q:ℝ}(hq:0<q)(hq1:q<1)(m:ℕ)(x:ℝ)(hx:x∈Ioo (0:ℝ) 1):
    0<∏j∈range m,‖1-(q^j:ℝ)*phase x‖^2:=by
  apply prod_pos;intro j hj
  have H:1-(q^j:ℝ)*phase x≠0:=by
    intro E
    have J:(q^j:ℝ)*phase x=1:=by linear_combination -E
    by_cases Z:j=0
    · subst j;simp at J;exact circle_phase_ne_one hx J
    · have L:‖(q^j:ℝ)*phase x‖<1:=by
        rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact pow_lt_one₀ hq.le hq1 Z
      rw [J,norm_one] at L;exact (lt_irrefl 1 L)
  exact pow_pos (norm_pos_iff.mpr H) _
theorem actual_vacuum_ct_pos{q:ℝ}(hq:0<q)(hq1:q<1)(m:ℕ):
    0<(compactWeight q m).coeff 0:=by
  have H:=eval_actual_ct (compactWeight q m)
  have I:=eval_integrable (compactWeight q m)
  let w:ℝ→ℝ:=fun x↦∏j∈range m,‖1-(q^j:ℝ)*phase x‖^2
  have Ew(x:ℝ):(evalCircle x (compactWeight q m)).re=w x:=by rw [weight_actual,Complex.ofReal_re]
  have J:Integrable w SchurGas.circle:=I.re.congr (Filter.Eventually.of_forall Ew)
  have K:∫x,w x ∂SchurGas.circle=(compactWeight q m).coeff 0:=by
    simp_rw [←Ew]
    have P:=integral_re I
    change (∫x,(evalCircle x (compactWeight q m)).re ∂SchurGas.circle)=
      (∫x,evalCircle x (compactWeight q m) ∂SchurGas.circle).re at P
    rw [P,H,Complex.ofReal_re]
  rw [←K]
  apply (integral_pos_iff_support_of_nonneg (fun x↦by unfold w;positivity) J).2
  apply lt_of_lt_of_le _ (measure_mono (s:=Ioo (0:ℝ) 1) (fun x hx↦(actual_weight_positive hq hq1 m x hx).ne'))
  rw [SchurGas.circle,Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo (0:ℝ) 1⊆Ioc 0 1 from Ioo_subset_Ioc_self),Real.volume_Ioo]
  norm_num
#print axioms eval_actual_ct
#print axioms actual_vacuum_ct_pos
end AdS5CFT4.Localization.MacdonaldLine
