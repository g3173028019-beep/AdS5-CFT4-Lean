import AdS5CFT4.Localization.RectangleMidpointPartial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Ordinary real-line absolute integrability of the actual arbitrary
width Lorentz product. Uniform bounds allow both signs of the
intermediate strength, including the open parameter neighborhood. -/
noncomputable section
open Real MeasureTheory Finset
namespace AdS5CFT4.Localization.RectangleMidpoint
def lor(A d:ℝ):ℝ:=(d^2+A^2)⁻¹
def weight(A B d:ℝ):ℝ:=1-B*lor A d
theorem lor_integrable {A:ℝ}(A0:0<A)(b:ℝ):Integrable (fun x↦lor A (x-b)):=by
  have H:Integrable (fun x:ℝ↦(1+((A⁻¹)*x)^2)⁻¹):=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero A0.ne')
  have K:Integrable (fun x:ℝ↦(A^2)⁻¹*(1+(A⁻¹*(x-b))^2)⁻¹):=(H.comp_sub_right b).const_mul _
  convert K using 1
  funext x
  unfold lor
  have J:0<(x-b)^2+A^2:=by positivity
  have L:0<(1+(A⁻¹*(x-b))^2):=by positivity
  field_simp [A0.ne',J.ne',L.ne'] <;>ring
theorem lor_range {A:ℝ}(A0:0<A)(d:ℝ):0≤lor A d ∧ lor A d≤(A^2)⁻¹:=by
  unfold lor
  refine ⟨by positivity,inv_anti₀ (by positivity) (by linarith [sq_nonneg d])⟩
def factorBound(A B:ℝ):ℝ:=1+|B| *(A^2)⁻¹
theorem factorBound_ge {A:ℝ}(A0:0<A)(B:ℝ):1≤factorBound A B:=by unfold factorBound;exact le_add_of_nonneg_right (by positivity)
theorem weight_bound {A:ℝ}(A0:0<A)(B d:ℝ):|weight A B d| ≤factorBound A B:=by
  unfold weight factorBound
  calc _ ≤ abs (1:ℝ)+abs (B*lor A d):=abs_sub _ _
       _=1+|B| *lor A d:=by rw [abs_one,abs_mul,abs_of_nonneg (lor_range A0 d).1]
       _≤_:=add_le_add le_rfl (mul_le_mul_of_nonneg_left (lor_range A0 d).2 (abs_nonneg B))
theorem product_bound {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(x:ℝ)(s:Finset (Fin N)):
    |∏i∈s,weight A B (x-a i)| ≤(factorBound A B)^s.card:=by
  rw [Finset.abs_prod,←prod_const]
  exact Finset.prod_le_prod₀ (fun i _↦abs_nonneg _) (fun i _↦weight_bound A0 B _)
theorem complement_bound {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(x:ℝ)(s:Finset (Fin N)):
    |(∏i∈s,weight A B (x-a i))-1| ≤(factorBound A B)^s.card*|B| *(∑i∈s,lor A (x-a i)):=by
  have C:=factorBound_ge A0 B
  have CP:∀n:ℕ,0≤(factorBound A B)^n:=fun n↦pow_nonneg (by linarith) _
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih=>
    rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi,pow_succ]
    rw [show weight A B (x-a i)*(∏j∈s,weight A B (x-a j))-1=
      (weight A B (x-a i)-1)+weight A B (x-a i)*((∏j∈s,weight A B (x-a j))-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,show weight A B (x-a i)-1= -B*lor A (x-a i) by unfold weight;ring,
      abs_mul,abs_neg,abs_of_nonneg (lor_range A0 _).1]
    have H:=mul_le_mul (weight_bound A0 B (x-a i)) ih (abs_nonneg _) (by linarith :0≤factorBound A B)
    have K:1≤(factorBound A B)^s.card*factorBound A B:=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ C) C
    have J:=mul_le_mul_of_nonneg_right K (mul_nonneg (abs_nonneg B) (lor_range A0 (x-a i)).1)
    have S:((factorBound A B)^s.card*factorBound A B*|B|)*(∑j∈s,lor A (x-a j))=
      factorBound A B*((factorBound A B)^s.card*|B| *(∑j∈s,lor A (x-a j))):=by ring
    rw [mul_add,S]
    nlinarith [H,J]
theorem kernel_cont {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ):
    Continuous (productKernel A B a):=by
  unfold productKernel
  refine (continuous_finsetProd (univ:Finset (Fin N)) (fun i _↦?_)).sub continuous_const
  have D:Continuous (fun x:ℝ↦(x-a i)^2+A^2):=by fun_prop
  exact continuous_const.sub (continuous_const.div D (fun x↦by change (x-a i)^2+A^2≠0;positivity))
theorem kernel_integrable {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ):Integrable (productKernel A B a):=by
  have H:=((integrable_finsetSum (s:=(univ:Finset (Fin N))) (fun i _↦lor_integrable A0 (a i))).const_mul
    ((factorBound A B)^N*|B|))
  apply H.mono' (kernel_cont A0 B a).aestronglyMeasurable
  filter_upwards with x
  simpa [productKernel,weight,lor,div_eq_mul_inv,Real.norm_eq_abs] using complement_bound A0 B a x univ
#print axioms kernel_integrable
end AdS5CFT4.Localization.RectangleMidpoint
