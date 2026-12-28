import AdS5CFT4.Perturbative.QSCAsymptoticJetUniqueness

/-! A genuine even analytic scalar shift with
exponent 2k whose difference is O(w^(2k+1)) cannot
have a nonzero coefficient precisely at that
resonance. Reuse the actual divided-residual
uniqueness theorem in its zero-source vector case. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter
open scoped Topology

theorem zero_source_operator(z:ℂ)(a:Fin 4)(v:Vec4):
    (coeffOperator 0 0 0 z*ᵥv) a=z*v a:=by
  rw [coeffOperator_apply]
  simp

theorem zeroSource_resonant_center(B G:ℂ→Vec4)(k:ℕ)(K:0<k)
    (A:EvenAnalytic B)(C:EvenAnalytic G)
    (F:∀w a,actualResidual (fun _=>0) (fun _=>0) 0 (2*(k:ℂ)) B w a=w^(2*k+1)*G w a):
    G 0=0:=by
  let p:ℂ→Vec4:=fun _=>0
  let h:ℂ:=2*(k:ℂ)
  have P:=constant_even_analytic (0:Vec4)
  have h0:h≠0:=mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr K.ne')
  have B0:B 0=0:=by
    funext a
    have H:HasDerivAt (fun w:ℂ=>w^(2*k+1)) 0 0:=by
      have J:=hasDerivAt_pow (2*k+1) (0:ℂ)
      simpa [show 2*k+1-1=2*k by omega,zero_pow (by omega:2*k≠0)] using J
    have J:HasDerivAt (fun w:ℂ=>w^(2*k+1)*G w a) 0 0:=by
      simpa [zero_pow (by omega:2*k+1≠0)] using H.fun_mul (C.2 a).differentiableAt.hasDerivAt
    have E:HasDerivAt (fun w=>actualResidual p p 0 h B w a) 0 0:=by
      change HasDerivAt (fun w=>actualResidual (fun _=>0) (fun _=>0) 0 (2*(k:ℂ)) B w a) 0 0
      simp_rw [F]
      exact J
    have L:HasDerivAt (fun w=>actualResidual p p 0 h B w a) (-I*(h*B 0 a)) 0:=by
      simpa only [p,zero_source_operator] using residual_constant_plus p p 0 h B P P A a
    have N:=L.unique E
    exact (mul_eq_zero.mp ((mul_eq_zero.mp N).resolve_left (neg_ne_zero.mpr I_ne_zero))).resolve_left h0
  let S:ColumnSeed p p 0 h 0 k:=⟨B,A,B0,G,C,F⟩
  let T:ColumnSeed p p 0 h 0 k:=⟨p,P,rfl,p,P,fun w a=>by
    unfold actualResidual symResidual shiftedField p
    simp⟩
  have NR(n:ℕ)(N:0<n)(N1:n<k):det (coeffOperator 0 0 0 (h-2*(n:ℂ)))≠0:=by
    have H:h-2*(n:ℂ)≠0:=by
      intro J
      have V:=congrArg Complex.re J
      unfold h at V
      norm_num [Complex.mul_re,Complex.sub_re] at V
      have N0:(n:ℝ)<(k:ℝ):=by exact_mod_cast N1
      linarith
    refine coeffOperator_det 0 0 0 0 (1:Mat4) (by simp) ?_ _ (fun _=>H)
    simp [exponentMatrix]
  obtain ⟨J,JA,JF⟩:=seed_difference_to_order S T P P
    NR (k-1) (by omega)
  have J0(w:ℂ)(a:Fin 4):S.B w a-T.B w a=w^(2*k)*J w a:=by
    have E:=JF w a
    rwa [show k-1+1=k by omega] at E
  funext a
  have L:=divided_difference_residual S T k le_rfl J J0 a
  have L0:(fun w=>actualResidual p p 0 0 J w a)=ᶠ[𝓝 0] (fun w=>w*G w a):=by
    simpa only [h,sub_self,Nat.sub_self,Nat.mul_zero,Nat.zero_add,pow_one,S,T,p,Pi.zero_apply,sub_zero] using L
  have V:HasDerivAt (fun w:ℂ=>w*G w a) (G 0 a) 0:=by
    simpa using (hasDerivAt_id' (x:=(0:ℂ))).fun_mul (C.2 a).differentiableAt.hasDerivAt
  have V0:=V.congr_of_eventuallyEq L0
  have H:HasDerivAt (fun w=>actualResidual p p 0 0 J w a) 0 0:=by
    simpa [p,zero_source_operator] using residual_constant_plus p p (0:Vec4) 0 J P P JA a
  exact V0.unique H

#print axioms zeroSource_resonant_center
end AdS5CFT4.Perturbative.QSC.MixedQ
