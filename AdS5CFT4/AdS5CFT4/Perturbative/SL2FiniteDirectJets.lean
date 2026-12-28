import AdS5CFT4.Perturbative.SL2GeneralFinitePhysical

/-! Actual strict derivatives in a general real normed domain, evaluated
at the weak-coupling origin. This route uses only explicit square-root,
trigonometric and product jets, not a large ContDiff composition.
The physical momentum and rapidity definitions are unchanged. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Finite
open Real Filter BES MagnonRep BetheFiniteG

variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
variable {x:X}{f g p t:X→ℝ}{df dg dp dt:X→L[ℝ]ℝ}

theorem weak_zero_mul (F:HasStrictFDerivAt f (0:X→L[ℝ]ℝ) x)(F0:f x=0)(G:HasStrictFDerivAt g dg x):
    HasStrictFDerivAt (fun z=>f z*g z) (0:X→L[ℝ]ℝ) x:=by
  simpa only [F0,zero_smul,smul_zero,add_zero] using F.fun_mul G

theorem weak_product_zero (F:HasStrictFDerivAt f df x)(F0:f x=0)
    (G:HasStrictFDerivAt g dg x)(G0:g x=0):
    HasStrictFDerivAt (fun z=>f z*g z) (0:X→L[ℝ]ℝ) x:=by
  simpa only [F0,G0,zero_smul,add_zero] using F.fun_mul G

theorem momentum_strict_jet (T:HasStrictFDerivAt t dt x):
    ∃d:X→L[ℝ]ℝ,HasStrictFDerivAt (fun z=>momentum (t z)) d x:=by
  have A:=(((T.const_mul 2).arctan).const_mul 2).const_sub π
  exact ⟨_,A⟩

theorem halfSin_strict_jet (P:HasStrictFDerivAt p dp x):
    ∃d:X→L[ℝ]ℝ,HasStrictFDerivAt (fun z=>Real.sin (p z/2)) d x:=by
  have A:HasStrictFDerivAt (fun z=>p z/2) ((1/2:ℝ) • dp) x:=by
    convert P.const_mul (1/2:ℝ) using 1
    funext y;ring
  exact ⟨_,A.sin⟩

theorem energy_strict_zero (G:HasStrictFDerivAt g dg x)(G0:g x=0)(P:HasStrictFDerivAt p dp x):
    HasStrictFDerivAt (fun z=>energy (g z) (p z)) (0:X→L[ℝ]ℝ) x:=by
  have A:HasStrictFDerivAt (fun z=>g z^2) (0:X→L[ℝ]ℝ) x:=by
    simpa only [G0,Nat.reduceSub,pow_one,nsmul_zero,zero_smul] using G.pow 2
  obtain ⟨ds,S⟩:=halfSin_strict_jet P
  have A':HasStrictFDerivAt (fun z=>16*g z^2) (0:X→L[ℝ]ℝ) x:=by simpa only [smul_zero] using A.const_mul 16
  have V:16*g x^2=0:=by rw [G0];norm_num
  have B:=weak_zero_mul A' V (S.pow 2)
  have C:=B.const_add 1
  have N:1+16*g x^2*Real.sin (p x/2)^2≠0:=by rw [G0];norm_num
  have D:=C.sqrt N
  simpa only [energy,smul_zero] using D

theorem physicalU_strict_jet (G:HasStrictFDerivAt g dg x)(G0:g x=0)(T:HasStrictFDerivAt t dt x):
    HasStrictFDerivAt (fun z=>physicalU (g z) (t z)) dt x:=by
  obtain ⟨d,P⟩:=momentum_strict_jet T
  have E:=energy_strict_zero G G0 P
  have H:=E.fun_mul T
  unfold physicalU
  simpa only [G0,energy,zero_pow (by decide:2≠0),mul_zero,zero_mul,add_zero,Real.sqrt_one,one_smul,smul_zero] using H

theorem amplitude_strict_jet (G:HasStrictFDerivAt g dg x)(G0:g x=0)(P:HasStrictFDerivAt p dp x):
    ∃d:X→L[ℝ]ℝ,HasStrictFDerivAt (fun z=>amplitude (g z) (p z)) d x:=by
  obtain ⟨ds,S⟩:=halfSin_strict_jet P
  have E:=energy_strict_zero G G0 P
  have D:=E.const_add 1
  have N:1+energy (g x) (p x)≠0:=by rw [G0];simp [energy]
  have I:=((hasStrictDerivAt_inv N).comp_hasStrictFDerivAt x D)
  have Q:∃d:X→L[ℝ]ℝ,HasStrictFDerivAt (fun z=>4*Real.sin (p z/2)/(1+energy (g z) (p z))) d x:=by
    have A:=(S.const_mul 4).fun_mul I
    exact ⟨_,by simpa only [div_eq_mul_inv,Function.comp_apply] using A⟩
  obtain ⟨dq,J⟩:=Q
  exact ⟨_,G.fun_mul J⟩

#print axioms physicalU_strict_jet
#print axioms amplitude_strict_jet
end AdS5CFT4.Perturbative.SL2.Finite
