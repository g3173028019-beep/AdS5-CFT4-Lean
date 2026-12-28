import AdS5CFT4.Localization.DefectTopMoment
/-! # First protected defect primaries from the actual positive Gram form
At any L>0 the real moment functional is strictly positive on every
nonzero polynomial square. The degree-one and degree-two monic
primaries are explicitly orthogonalized. Physical twisting and
area-derivative factors use Giombi–Komatsu, 1802.05201 eqs 3.13,
3.16, 6.21, and are separate from the actual analytic measure.
At strong coupling the normalized 112 coefficient tends to √2. -/
open Real Filter Set MeasureTheory Polynomial
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectTopOPE
open DefectTopSaddle DefectTopMoment
theorem weight_pos {L y:ℝ}(H:0< L)(Y:y∈Ioo (-1:ℝ) 1):0<weight L y:=by
  have P:0<1-y^2:=by
    have A:0<1-y:=sub_pos.mpr Y.2
    have B:0<1+y:=by linarith [Y.1]
    nlinarith only [mul_pos A B]
  exact sinh_pos_iff.mpr (mul_pos H (sqrt_pos.mpr P))
theorem nonzero_eval {L:ℝ}(H:0< L){p:ℝ[X]}(P:p≠0):
    ∃y∈Ioo (-1:ℝ) 1,p.eval (sqrt L*y)≠0:=by
  by_contra! N
  have A:0<sqrt L:=sqrt_pos.mpr H
  have S:Ioo (-sqrt L) (sqrt L) ⊆ {x:ℝ|p.IsRoot x}:=by
    intro x X
    have V:x/sqrt L∈Ioo (-1:ℝ) 1:=by
      constructor
      · exact (lt_div_iff₀ A).mpr (by simpa using X.1)
      · exact (div_lt_iff₀ A).mpr (by simpa using X.2)
    have K:=N (x/sqrt L) V
    change p.eval x=0
    convert K using 2 <;>field_simp [A.ne']
  exact P (Polynomial.eq_zero_of_infinite_isRoot p ((Ioo_infinite (by linarith : -sqrt L<sqrt L)).mono S))
theorem gram_positive {L:ℝ}(H:0< L){p:ℝ[X]}(P:p≠0):0<polyEval L (p^2):=by
  unfold polyEval
  apply div_pos _ (Jpos H)
  let f:ℝ→ℝ:=fun y ↦(p.eval (sqrt L*y))^2*weight L y
  have E: (fun y:ℝ ↦(p^2).eval (sqrt L*y)*weight L y)=f:=by funext y;simp [f]
  rw [E]
  have C:Continuous f:=by unfold f weight;fun_prop
  have I:Integrable f:=actual_L1 L (by fun_prop)
  apply (integral_pos_iff_support_of_nonneg (fun y ↦mul_nonneg (sq_nonneg _) (sinh_nonneg_iff.mpr (mul_nonneg H.le (sqrt_nonneg _)))) I).mpr
  obtain ⟨y,Y,V⟩:=nonzero_eval H P
  exact (isOpen_ne_fun C continuous_const).measure_pos (μ:=volume)
    ⟨y,(mul_pos (sq_pos_of_ne_zero V) (weight_pos H Y)).ne'⟩
theorem polyEval_Xpow (L:ℝ)(n:ℕ):polyEval L (X^n)=(sqrt L)^n*J L n/J L 0:=by
  rw [←show (monomial n 1:ℝ[X])=X^n by simp [←C_mul_X_pow_eq_monomial],polyEval_monomial,one_mul]
theorem polyEval_one {L:ℝ}(H:0< L):polyEval L 1=1:=by
  rw [←pow_zero X,polyEval_Xpow,pow_zero,one_mul,div_self (Jpos H).ne']
theorem polyEval_sub (L:ℝ)(p q:ℝ[X]):
    polyEval L (p-q)=polyEval L p-polyEval L q:=by
  unfold polyEval;simp only [eval_sub,sub_mul]
  rw [integral_sub (actual_L1 L (by fun_prop)) (actual_L1 L (by fun_prop)),sub_div]
theorem polyEval_C_mul (L c:ℝ)(p:ℝ[X]):polyEval L (C c*p)=c*polyEval L p:=by
  unfold polyEval;simp only [eval_mul,eval_C,mul_assoc,integral_const_mul];ring
theorem polyEval_C {L:ℝ}(H:0< L)(c:ℝ):polyEval L (C c)=c:=by
  rw [←mul_one (C c),polyEval_C_mul,polyEval_one H,mul_one]
theorem J_odd (L:ℝ)(k:ℕ):J L (2*k+1)=0:=by
  let f:ℝ→ℝ:=fun y ↦y^(2*k+1)*weight L y
  have I:=Measure.integral_comp_mul_left f (-1:ℝ)
  have E(y:ℝ):f ((-1:ℝ)*y)= -f y:=by
    have P:(-y)^(2*k+1)= -(y^(2*k+1)):=by
      calc _= ((-y)^2)^k*(-y):=by rw [pow_succ,pow_mul]
           _= _:=by rw [neg_sq,←pow_mul,show y^(2*k+1)=y^(2*k)*y by rw [pow_succ]];ring
    unfold f weight;rw [neg_one_mul,P,neg_sq];ring
  simp_rw [E,integral_neg] at I
  change -(J L (2*k+1))=|(-1:ℝ)⁻¹| *J L (2*k+1) at I
  norm_num at I;linarith
theorem odd (L:ℝ)(k:ℕ):polyEval L (X^(2*k+1))=0:=by rw [polyEval_Xpow,J_odd,mul_zero,zero_div]
def m₂(L:ℝ):ℝ:=polyEval L (X^2)
def m₄(L:ℝ):ℝ:=polyEval L (X^4)
def P₂(L:ℝ):ℝ[X]:=X^2-C (m₂ L)
def V(L:ℝ):ℝ:=m₄ L-(m₂ L)^2
theorem P₂_ne (L:ℝ):P₂ L≠0:=by
  intro N
  have Q:=congrArg (fun p:ℝ[X] ↦p.coeff 2) N
  simp [P₂] at Q
theorem m₂_pos {L:ℝ}(H:0< L):0< m₂ L:=gram_positive H X_ne_zero
theorem P₂_mean {L:ℝ}(H:0< L):polyEval L (P₂ L)=0:=by
  unfold P₂;rw [polyEval_sub,polyEval_C H];unfold m₂;ring
theorem P₂_cross (L:ℝ):polyEval L (X*P₂ L)=0:=by
  unfold P₂
  rw [show X*(X^2-C (m₂ L))=X^3-C (m₂ L)*X by ring,polyEval_sub,polyEval_C_mul]
  rw [show (3:ℕ)=2*1+1 by decide,odd]
  have E:polyEval L X=0:=by simpa using odd L 0
  rw [E];ring
theorem P₂_norm {L:ℝ}(H:0< L):polyEval L ((P₂ L)^2)=V L:=by
  have E:(P₂ L)^2=X^4-C (2*m₂ L)*X^2+C ((m₂ L)^2):=by
    unfold P₂;simp only [map_mul,map_pow,map_ofNat];ring
  rw [E,polyEval_add,polyEval_sub,polyEval_C_mul,polyEval_C H]
  unfold V m₂ m₄;ring
theorem Vpos {L:ℝ}(H:0< L):0<V L:=by
  rw [←P₂_norm H];exact gram_positive H (P₂_ne L)
theorem P₂_three {L:ℝ}(H:0< L):polyEval L (X^2*P₂ L)=V L:=by
  rw [show X^2*P₂ L=X^4-C (m₂ L)*X^2 by unfold P₂;ring,polyEval_sub,polyEval_C_mul]
  unfold V m₂ m₄;ring
def C112(L:ℝ):ℝ:=sqrt (V L)/m₂ L
theorem actual_112 {L:ℝ}(H:0< L):
    polyEval L (X^2*P₂ L)/(m₂ L*sqrt (polyEval L ((P₂ L)^2)))=C112 L:=by
  rw [P₂_three H,P₂_norm H,C112]
  have S:sqrt (V L)^2=V L:=sq_sqrt (Vpos H).le
  have A:0<sqrt (V L):=sqrt_pos.mpr (Vpos H)
  calc V L/(m₂ L*sqrt (V L))=(sqrt (V L))^2/(m₂ L*sqrt (V L)):=congrArg (fun z:ℝ ↦z/(m₂ L*sqrt (V L))) S.symm
       _=sqrt (V L)/m₂ L:=by field_simp [A.ne',(m₂_pos H).ne'] <;> ring
theorem moment2_value:tiltedMoment 2 0=1:=by
  have E:=tiltedMoment_recurrence 0 0
  norm_num [tiltedMoment_zero] at E ⊢;exact E
theorem moment4_value:tiltedMoment 4 0=3:=by
  have E:=tiltedMoment_recurrence 2 0
  norm_num [moment2_value] at E ⊢;exact E
theorem m₂_limit:Tendsto m₂ atTop (𝓝 1):=by
  change Tendsto (fun L:ℝ ↦polyEval L (X^2)) atTop (𝓝 1)
  simp_rw [polyEval_Xpow];rw [←moment2_value];exact ratio_limit 2
theorem m₄_limit:Tendsto m₄ atTop (𝓝 3):=by
  change Tendsto (fun L:ℝ ↦polyEval L (X^4)) atTop (𝓝 3)
  simp_rw [polyEval_Xpow];rw [←moment4_value];exact ratio_limit 4
theorem Vlimit:Tendsto V atTop (𝓝 2):=by
  change Tendsto (fun L:ℝ ↦m₄ L-(m₂ L)^2) atTop (𝓝 2)
  convert m₄_limit.sub (m₂_limit.pow 2) using 1 <;> norm_num
theorem OPE_limit:Tendsto C112 atTop (𝓝 (sqrt 2)):=by
  change Tendsto (fun L:ℝ ↦sqrt (V L)/m₂ L) atTop (𝓝 (sqrt 2))
  have H:=Vlimit.sqrt.div m₂_limit (by norm_num)
  convert H using 1 <;> simp
def scalarNorm (L:ℝ):ℝ:=2*(L/(2*π))^2*(J L 2/J L 0)
theorem norm_scaled {L:ℝ}(H:0< L):scalarNorm L/L=m₂ L/(2*π^2):=by
  unfold scalarNorm m₂;rw [polyEval_Xpow,sq_sqrt H.le]
  by_cases Z:J L 0=0
  · simp [Z]
  · field_simp [H.ne',pi_ne_zero,Z] <;> ring
theorem norm_limit:Tendsto (fun L:ℝ ↦scalarNorm L/L) atTop (𝓝 (1/(2*π^2))):=by
  apply (m₂_limit.div_const (2*π^2)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
  exact (norm_scaled H).symm
#print axioms gram_positive
#print axioms actual_112
#print axioms OPE_limit
#print axioms norm_limit
end AdS5CFT4.Localization.DefectTopOPE
