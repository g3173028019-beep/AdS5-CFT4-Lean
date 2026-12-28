import AdS5CFT4.Localization.RectangleMidpointBinding
/-! Real form of the actual original reduced rectangular integrand at
the midpoint of the strip. The correction is the measured width
derivative, with no pole displacement term silently discarded. -/
noncomputable section
open Real Complex Finset MeasureTheory
namespace AdS5CFT4.Localization.RectangleMidpoint
open InstantonRectangle RectangleRank
theorem shifted_chart{N:ℕ}(p q x:ℝ)(a:Fin N→ℝ)(i j:Fin N):
    shifted a i j (chart p q (x-a i))=chart p q (x-a j):=by
  unfold shifted chart
  push_cast
  ring
theorem edge_chart_product{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(a:Fin N→ℝ)(i:Fin N)(S:Finset (Fin N))(x:ℝ):
    edgeProd p q a i S (chart p q (x-a i))=
      ((∏j∈S,weight (width p q) (strength p q) (x-a j):ℝ):ℂ):=by
  unfold edgeProd
  push_cast
  apply prod_congr rfl;intro j _
  rw [shifted_chart,chart_edge P Q]
  unfold realEdge weight lorentz lor
  ring
theorem correction_chart{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(a:Fin N→ℝ)(i:Fin N)(S:Finset (Fin N))(x:ℝ):
    (I*correctionSum p q a i S (chart p q (x-a i))).re=
      ∑j∈S,(width p q)*(lor (width p q) (x-a j))^2*
        ∏k∈S.erase j,weight (width p q) (strength p q) (x-a k):=by
  unfold correctionSum
  rw [mul_sum,Complex.re_sum]
  apply sum_congr rfl;intro j J
  rw [←mul_assoc,edge_chart_product P Q,shifted_chart,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,chart_simple P Q]
  unfold lorentz lor
  ring
theorem chart_reduced{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(a:Fin N→ℝ)(i:Fin N)(x:ℝ):
    (reduced p q a i (chart p q (x-a i))).re-(coeff p q).re=
      (coeff p q).re*productKernel (width p q) (strength p q) a x+
      (corr p q/(2*(strength p q:ℂ))).re*productJet (width p q) (strength p q) a x:=by
  have C:(coeff p q).im=0:=by unfold coeff;simp [Complex.div_im,pow_two,Complex.mul_re,Complex.mul_im]
  have R:(corr p q).im=0:=by unfold corr;simp [Complex.div_im,pow_two,Complex.mul_im]
  have B0:0<strength p q:=by unfold strength;positivity
  have B':(strength p q:ℂ)≠0:=by exact_mod_cast B0.ne'
  unfold reduced
  rw [Complex.add_re,edge_chart_product P Q,Complex.mul_re,C,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    mul_comm I (corr p q),mul_assoc,Complex.mul_re,R,zero_mul,sub_zero,correction_chart P Q]
  unfold productKernel productJet weightD weight lor
  have D:(corr p q/(2*(strength p q:ℂ))).re* (2*strength p q)=(corr p q).re:=by
    have E:corr p q/(2*(strength p q:ℂ))*(2*(strength p q:ℂ))=corr p q:=by field_simp [B']
    have J:=congrArg Complex.re E
    simpa [Complex.mul_re,Complex.mul_im] using J
  simp_rw [div_eq_mul_inv,mul_sum]
  have K:(∑i:Fin N,(corr p q/(2*(strength p q:ℂ))).re*(2*width p q*strength p q*
    ((x-a i)^2+(width p q)^2)⁻¹ ^ 2*∏j∈univ.erase i,(1-strength p q*((x-a j)^2+(width p q)^2)⁻¹)))=
    (corr p q).re*∑i:Fin N,width p q*((x-a i)^2+(width p q)^2)⁻¹ ^2*
      ∏j∈univ.erase i,(1-strength p q*((x-a j)^2+(width p q)^2)⁻¹):=by
    rw [mul_sum]
    apply sum_congr rfl;intro j _
    linear_combination (width p q*((x-a j)^2+(width p q)^2)⁻¹ ^2*
      ∏k∈univ.erase j,(1-strength p q*((x-a k)^2+(width p q)^2)⁻¹))*D
  simp only [div_eq_mul_inv] at K
  rw [K,mul_sum]
  ring
theorem productJet_integrable {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ):
    Integrable (productJet A B a):=by
  apply (major_integrable A0 B a).mono' (productJet_cont A0 B a).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact major_bound A0 (by linarith) (by linarith) B a x
theorem chart_integral{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(a:Fin N→ℝ)(i:Fin N):
    (∫x:ℝ,(reduced p q a i (chart p q (x-a i))).re-(coeff p q).re)/(2*Real.pi)=smoothReadout p q a:=by
  simp_rw [chart_reduced P Q a i]
  rw [integral_add ((kernel_integrable (width_pos P Q) (strength p q) a).const_mul _)
    ((productJet_integrable (width_pos P Q) (strength p q) a).const_mul _),
    integral_const_mul,integral_const_mul]
  rfl
#print axioms chart_integral
end AdS5CFT4.Localization.RectangleMidpoint
