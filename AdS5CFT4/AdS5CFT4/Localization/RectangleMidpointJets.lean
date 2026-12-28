import AdS5CFT4.Localization.RectangleMidpointBounds
/-! Actual derivative in Lorentz half-width A at fixed independent
strength B and fixed Cartan colors. A strict positive-width
neighborhood provides a common integrable envelope, even if the
underlying edge factor is positive only at the physical point. -/
noncomputable section
open Real Filter MeasureTheory Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.RectangleMidpoint
def weightD(A B d:ℝ):ℝ:=2*A*B*(lor A d)^2
theorem weight_deriv {A:ℝ}(A0:0<A)(B d:ℝ):
    HasDerivAt (fun A↦weight A B d) (weightD A B d) A:=by
  have J:0<d^2+A^2:=by positivity
  have H:=(((hasDerivAt_id A).pow 2).const_add (d^2))
  unfold weight weightD lor
  convert ((H.inv J.ne').const_mul B).const_sub 1 using 1
  simp [Pi.pow_apply,id_eq]
  field_simp [J.ne'] <;>simp only [Pi.pow_apply,id_eq] <;>ring
def productJet{N:ℕ}(A B:ℝ)(a:Fin N→ℝ)(x:ℝ):ℝ:=
  ∑i:Fin N,weightD A B (x-a i)*(∏j∈univ.erase i,weight A B (x-a j))
theorem product_deriv {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(x:ℝ):
    HasDerivAt (fun A↦productKernel A B a x) (productJet A B a x) A:=by
  have D:=HasDerivAt.fun_finsetProd (u:=univ) (fun i _↦weight_deriv A0 B (x-a i))
  unfold productKernel productJet
  convert D.sub_const 1 using 1 <;>simp [weight,lor,div_eq_mul_inv,mul_comm]
theorem lor_local {A A':ℝ}(A0:0<A)(H:A/2≤A')(x:ℝ):
    0≤lor A' x ∧ lor A' x≤4*lor A x:=by
  have P:0<A':=by linarith
  unfold lor
  have D:0<x^2+A^2:=by positivity
  have D':0<x^2+A'^2:=by positivity
  refine ⟨by positivity,?_⟩
  rw [←div_eq_mul_inv,←one_div]
  apply (div_le_div_iff₀ D' D).mpr
  nlinarith [mul_le_mul H H (by positivity:0≤A/2) P.le,sq_nonneg x]
def localFactorBound(A B:ℝ):ℝ:=1+4*abs (B) *(A^2)⁻¹
theorem localFactorBound_ge {A:ℝ}(A0:0<A)(B:ℝ):1≤ localFactorBound A B:=by unfold localFactorBound;exact le_add_of_nonneg_right (by positivity)
theorem local_weight {A A':ℝ}(A0:0<A)(H:A/2≤A')(B d:ℝ):
    abs (weight A' B d) ≤ localFactorBound A B:=by
  unfold weight localFactorBound
  have V:=lor_local A0 H d
  calc _ ≤ abs (1:ℝ)+abs (B*lor A' d):=abs_sub _ _
       _=1+abs (B) *lor A' d:=by rw [abs_one,abs_mul,abs_of_nonneg V.1]
       _≤1+abs (B) *(4*lor A d):=add_le_add le_rfl (mul_le_mul_of_nonneg_left V.2 (abs_nonneg B))
       _≤_:=by have J:=mul_le_mul_of_nonneg_left (lor_range A0 d).2 (show 0≤4*abs (B) by positivity);nlinarith
theorem local_deriv {A A':ℝ}(A0:0<A)(H:A/2≤A')(H1:A'≤2*A)(B d:ℝ):
    abs (weightD A' B d) ≤64*A*abs (B) *(lor A d)^2:=by
  have P:0<A':=by linarith
  have V:=lor_local A0 H d
  unfold weightD
  simp only [abs_mul,abs_pow,abs_of_nonneg P.le,abs_of_nonneg V.1,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  have K:=mul_le_mul V.2 V.2 V.1 (mul_nonneg (by norm_num) (lor_range A0 d).1)
  have J:=mul_le_mul (show 2*A'≤4*A by linarith) (le_refl (abs B)) (abs_nonneg _) (by positivity :0≤4*A)
  rw [pow_two (lor A' d)]
  calc _≤(4*A*abs B)*((4*lor A d)*(4*lor A d)):=mul_le_mul J K (mul_nonneg V.1 V.1) (by positivity)
       _=_:=by ring
def major{N:ℕ}(A B:ℝ)(a:Fin N→ℝ)(x:ℝ):ℝ:=
  (64*A*abs (B) *(localFactorBound A B)^N)*(∑i:Fin N,(lor A (x-a i))^2)
theorem major_bound {N:ℕ}{A A':ℝ}(A0:0<A)(H:A/2≤A')(H1:A'≤2*A)(B:ℝ)(a:Fin N→ℝ)(x:ℝ):
    abs (productJet A' B a x) ≤ major A B a x:=by
  have P:=localFactorBound_ge A0 B
  have C:0≤ localFactorBound A B:=by linarith
  unfold productJet major
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum;intro i _
  rw [abs_mul,Finset.abs_prod]
  have W:∏j∈univ.erase i,abs (weight A' B (x-a j))≤
      ∏j∈univ.erase i,localFactorBound A B:=
    Finset.prod_le_prod₀ (fun _ _↦abs_nonneg _) (fun j _↦local_weight A0 H B (x-a j))
  have K:abs (weightD A' B (x-a i))*(∏j∈univ.erase i,abs (weight A' B (x-a j)))≤
      (64*A*abs B*(lor A (x-a i))^2)*(∏j∈univ.erase i,localFactorBound A B):=
    mul_le_mul (local_deriv A0 H H1 B _) W (Finset.prod_nonneg (fun _ _↦abs_nonneg _)) (by positivity)
  have J:(∏j∈univ.erase i,localFactorBound A B)≤(localFactorBound A B)^N:=by
    rw [prod_const]
    exact pow_le_pow_right₀ P (by simp)
  have R:=K.trans (mul_le_mul_of_nonneg_left J (show 0≤64*A*abs B*(lor A (x-a i))^2 by positivity))
  convert R using 1 <;>ring

theorem lor_square_integrable {A:ℝ}(A0:0<A)(b:ℝ):Integrable (fun x↦(lor A (x-b))^2):=by
  apply ((lor_integrable A0 b).const_mul (A^2)⁻¹).mono'
  · unfold lor
    have C:Continuous (fun x:ℝ↦(x-b)^2+A^2):=by fun_prop
    exact ((C.inv₀ (fun x↦by change (x-b)^2+A^2≠0;positivity)).pow 2).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
    exact mul_le_mul_of_nonneg_right (lor_range A0 _).2 (lor_range A0 _).1
theorem major_integrable {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ):Integrable (major A B a):=by
  have I:Integrable (fun x:ℝ↦∑i:Fin N,(lor A (x-a i))^2):=integrable_finsetSum univ (fun i _↦lor_square_integrable A0 (a i))
  exact I.const_mul _
theorem productJet_cont {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ):Continuous (productJet A B a):=by
  have L(i:Fin N):Continuous (fun x↦lor A (x-a i)):=by
    unfold lor
    have C:Continuous (fun x:ℝ↦(x-a i)^2+A^2):=by fun_prop
    exact C.inv₀ (fun x↦by change (x-a i)^2+A^2≠0;positivity)
  unfold productJet weightD weight
  exact continuous_finsetSum (univ:Finset (Fin N)) (fun i _↦(continuous_const.mul ((L i).pow 2)).mul
    (continuous_finsetProd (univ.erase i) (fun j _↦continuous_const.sub (continuous_const.mul (L j)))))
theorem actual_measured_jet {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ):
    HasDerivAt (fun t↦∫x:ℝ,productKernel t B a x) (∫x:ℝ,productJet A B a x) A:=by
  have S:(Icc (A/2) (2*A))∈𝓝 A:=Icc_mem_nhds (by linarith) (by linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun t x↦productKernel t B a x)
    (F':=fun t x↦productJet t B a x) S
      (by filter_upwards [S] with t T;exact (kernel_cont (by linarith [T.1] :0<t) B a).aestronglyMeasurable)
      (kernel_integrable A0 B a) (productJet_cont A0 B a).aestronglyMeasurable
      (Eventually.of_forall fun x t T↦by rw [Real.norm_eq_abs];exact major_bound A0 T.1 T.2 B a x)
      (major_integrable A0 B a) (Eventually.of_forall fun x t T↦product_deriv (by linarith [T.1] :0<t) B a x)).2
#print axioms actual_measured_jet
end AdS5CFT4.Localization.RectangleMidpoint
