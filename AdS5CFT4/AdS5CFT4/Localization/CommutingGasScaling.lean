import AdS5CFT4.Localization.CommutingGasMeasure
/-! # Exact radial scaling and Gaussian moments at finite N
The physical Jastrow factor is homogeneous of degree N(N−1).
A real Euclidean change of variables fixes the complete radial
Laplace transform and all normalized radial moments, regardless
of the nontrivial angular distribution. This does not imply
individual finite-N eigenvalues are on a shell.
-/
open Real Complex Finset MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CommutingGasScaling
open CommutingOrbitGram CommutingGasMeasure

abbrev distinct(n:ℕ):= {p:Fin n×Fin n // p.1≠p.2}
def splitPairs(n:ℕ):(Pair n ⊕ Pair n)≃distinct n where
  toFun
    | Sum.inl p => ⟨(lo p,hi p),(ordered p).ne⟩
    | Sum.inr p => ⟨(hi p,lo p),(ordered p).ne.symm⟩
  invFun p:=if H:p.val.1<p.val.2 then Sum.inl ⟨p.val,H⟩
    else Sum.inr ⟨(p.val.2,p.val.1),lt_of_le_of_ne (le_of_not_gt H) p.property.symm⟩
  left_inv p:=by
    cases p with
    | inl p=>simp only [dite_true,ordered];simp [lo,hi] <;>rfl
    | inr p=>
      have N:¬hi p<lo p:=not_lt_of_gt (ordered p)
      change ¬p.val.2<p.val.1 at N
      simp [N,lo,hi] <;>rfl
  right_inv p:=by
    by_cases H:p.val.1<p.val.2 <;>simp [H,lo,hi]
theorem count_twice(n:ℕ):2*count n=n*n-n:=by
  have H:=Fintype.card_congr (splitPairs n)
  have E:Fintype.card (distinct n)=(Finset.univ:Finset (Fin n)).offDiag.card:=by
    apply Fintype.card_of_subtype
    intro p;simp [Finset.mem_offDiag]
  rw [Fintype.card_sum,E,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin] at H
  unfold count;omega
theorem shape_real(n:ℕ): (shape n:ℝ)=((n:ℝ)^2+5*n)/2:=by
  have H:=count_twice n
  have N:n≤n*n:=by
    by_cases H:n=0
    · simp [H]
    · simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (Nat.one_le_iff_ne_zero.mpr H)
  have E:2*(count n:ℝ)=(n:ℝ)*(n:ℝ)-(n:ℝ):=by
    have K:=congrArg (fun k:ℕ ↦(k:ℝ)) H
    simpa [Nat.cast_sub N] using K
  unfold shape;push_cast;nlinarith only [E]

theorem jac_scale{n:ℕ}(a:ℝ)(x:V n):jacobian (a•x)=a^(2*count n)*jacobian x:=by
  unfold jacobian
  have E(p:Pair n):(∑i:Fin 6,((a•x) (hi p,i)-(a•x) (lo p,i))^2)=
      a^2*∑i:Fin 6,(x (hi p,i)-x (lo p,i))^2:=by
    rw [mul_sum]
    apply sum_congr rfl;intro i _
    change (a*x (hi p,i)-a*x (lo p,i))^2=_;ring
  simp_rw [E,prod_mul_distrib,prod_const,pow_mul,count,card_univ]

theorem moment_scale{n k:ℕ}{b:ℝ}(B:0<b)(x:V n):
    moment k 1 (sqrt b•x)=(sqrt b)^(2*(count n+k))*moment k b x:=by
  have A:=sqrt_pos.mpr B
  unfold moment S
  rw [jac_scale,norm_smul,Real.norm_eq_abs,abs_of_pos A,mul_pow,sq_sqrt B.le]
  rw [show 2*(count n+k)=2*count n+2*k by ring,pow_add,pow_mul (sqrt b) 2 k,sq_sqrt B.le]
  ring

theorem scaling(n k:ℕ){b:ℝ}(B:0<b):Z n k b=Z n k 1/b^(shape n+k):=by
  have A:=sqrt_pos.mpr B
  have H:=Measure.integral_comp_smul_of_nonneg (volume:Measure (V n)) (moment (n:=n) k 1) (R:=sqrt b) (hR:=A.le)
  simp_rw [moment_scale B,integral_const_mul] at H
  have D:Module.finrank ℝ (V n)=6*n:=by simp [V,Fintype.card_prod,mul_comm]
  rw [D,show 6*n=2*(3*n) by ring] at H
  simp_rw [pow_mul (sqrt b) 2,sq_sqrt B.le] at H
  simp only [smul_eq_mul] at H
  change b^(count n+k)*Z n k b=(b^(3*n))⁻¹*Z n k 1 at H
  have K:(b^(count n+k))≠0:=pow_ne_zero _ B.ne'
  calc Z n k b=(b^(count n+k))⁻¹*(b^(count n+k)*Z n k b):=by field_simp [K]
    _=(b^(count n+k))⁻¹*((b^(3*n))⁻¹*Z n k 1):=by rw [H]
    _=Z n k 1/b^(shape n+k):=by
      unfold shape
      rw [show 3*n+count n+k=3*n+(count n+k) by omega,pow_add]
      simp only [div_eq_mul_inv,mul_inv]
      ring

theorem point_derivative{n k:ℕ}(a:ℝ)(x:V n):
    HasDerivAt (fun b ↦moment k b x) (-moment (k+1) a x) a:=by
  unfold moment
  have D:=(((hasDerivAt_id a).const_mul (-(S x))).exp).const_mul (jacobian x*(S x)^k)
  convert D using 1
  · funext b;simp only [id_eq];rw [show -b*S x= -(S x)*b by ring]
  · simp only [id_eq];rw [pow_succ,show -a*S x= -(S x)*a by ring];ring

theorem normalized_laplace(n:ℕ){s:ℝ}(S0:0≤s):
   (∫x:V n,Real.exp (-s*S x)*moment 0 1 x)/Z n 0 1=1/(1+s)^shape n:=by
  have H:(fun x:V n ↦Real.exp (-s*S x)*moment 0 1 x)=moment 0 (1+s):=by
    funext x;unfold moment
    calc _=jacobian x*(S x)^0*(Real.exp (-s*S x)*Real.exp (-1*S x)):=by ring
      _=_:=by rw [←Real.exp_add,show -s*S x+-1*S x= -(1+s)*S x by ring]
  rw [H]
  change Z n 0 (1+s)/Z n 0 1=_
  rw [scaling n 0 (by linarith:0<1+s)]
  simp only [add_zero]
  have J:=Z_pos n (a:=1) (by norm_num)
  field_simp [J.ne',show 1+s≠0 by linarith]

#print axioms count_twice
#print axioms shape_real
#print axioms scaling
#print axioms normalized_laplace
end AdS5CFT4.Localization.CommutingGasScaling
