import AdS5CFT4.Perturbative.QSCHahnGaudinPolynomial
import AdS5CFT4.Perturbative.QSCHahnGaudinJacobian
/-! # Actual Gaudin rows from variation of the finite-spin Baxter equation.
Differentiating the physical monic Baxter equation in its spectral
variable at a real root fixes the diagonal entry. All omitted-root
polynomials are true independent root variations. This calculation
uses no prediction for the spin-chain norm. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Finset Polynomial
open scoped BigOperators

def transferT(n:ℕ)(z:ℂ):ℂ:=2*z^2-(n:ℂ)*(n+1:ℂ)-1/2
def baxterD(n:ℕ)(f:ℂ→ℂ)(z:ℂ):ℂ:=(z+I/2)^2*f (z+I)+(z-I/2)^2*f (z-I)-transferT n z*f z
def rootA(n:ℕ)(i:Fin n):ℂ:=(rootC n i+I/2)^2*mQ n (rootC n i+I)
def rootB(n:ℕ)(i:Fin n):ℂ:=(rootC n i-I/2)^2*mQ n (rootC n i-I)

theorem shift_im_ne(n:ℕ)(i:Fin n): (rootC n i+I).im≠0 ∧ (rootC n i-I).im≠0:=by
  simp [Complex.add_im,Complex.sub_im,rootC_real]
theorem rootA_ne(n:ℕ)(i:Fin n):rootA n i≠0:=by
  apply mul_ne_zero (pow_ne_zero _ ?_) (mQ_nonreal_ne _ (shift_im_ne n i).1)
  intro E
  have H:=congrArg Complex.im E
  norm_num [Complex.add_im,Complex.div_im,rootC_real] at H

theorem rootB_neg(n:ℕ)(i:Fin n):rootB n i= -rootA n i:=by
  have H:=mQ_baxter n (rootC n i)
  rw [mQ_root,mul_zero] at H
  change rootA n i+rootB n i=0 at H
  linear_combination H

theorem inverse_shift (x a:ℝ)(H:0 < a):
    ((x:ℂ)+I*a)⁻¹-((x:ℂ)-I*a)⁻¹= -I*((2*a/(x^2+a^2):ℝ):ℂ):=by
  have A:(x:ℂ)+I*a≠0:=by
    intro E
    have K:=congrArg Complex.im E
    simp [Complex.add_im,Complex.mul_im] at K
    linarith
  have B:(x:ℂ)-I*a≠0:=by
    intro E
    have K:=congrArg Complex.im E
    simp [Complex.sub_im,Complex.mul_im] at K
    linarith
  have C0:(x^2+a^2:ℝ)≠0:=by positivity
  push_cast
  field_simp [A,B,show (x:ℂ)^2+(a:ℂ)^2≠0 by exact_mod_cast C0]
  ring_nf
  simp [I_sq,sub_eq_add_neg]

theorem inverse_shift_root(n:ℕ)(i j:Fin n):
    (rootC n i+I-rootC n j)⁻¹-(rootC n i-I-rootC n j)⁻¹=
      -I*(gaudinWeight (rootOrder n) i j:ℂ):=by
  have H:=inverse_shift (rootOrder n i-rootOrder n j) 1 (by norm_num)
  push_cast at H
  unfold rootC gaudinWeight
  push_cast
  convert H using 2 <;> ring

theorem inverse_drive(n:ℕ)(i:Fin n):
    2/(rootC n i+I/2)-2/(rootC n i-I/2)=
      -I*(gaudinDrive (rootOrder n) i:ℂ):=by
  have H:=inverse_shift (rootOrder n i) (1/2) (by norm_num)
  unfold rootC gaudinDrive
  push_cast at H ⊢
  rw [show (I:ℂ)*(1/2)=I/2 by ring] at H
  have E:=congrArg (fun x:ℂ=>2*x) H
  change 2*(_-_)=2*_ at E
  simp only [mul_sub,div_eq_mul_inv] at ⊢
  convert E using 1 <;> ring

theorem mQ_baxter_jet(n:ℕ)(z:ℂ):
    2*(z+I/2)*mQ n (z+I)+(z+I/2)^2*qJet n (z+I)+
    (2*(z-I/2)*mQ n (z-I)+(z-I/2)^2*qJet n (z-I))=
    4*z*mQ n z+transferT n z*qJet n z:=by
  let p:Polynomial ℂ:=∏i:Fin n,(X-C (rootC n i))
  have P(w:ℂ):p.eval w=mQ n w:=by simp [p,mQ,eval_prod]
  have J(w:ℂ):p.derivative.eval w=qJet n w:=by
    simp [p,Polynomial.derivative_prod_finset,qJet,omitQ]
    change (Polynomial.evalRingHom w) (∑i:Fin n,∏j∈univ.erase i,(X-C (rootC n j)))=_
    rw [map_sum]
    refine sum_congr rfl fun i _=>?_
    change (∏j∈univ.erase i,(X-C (rootC n j))).eval w=_
    simp [eval_prod]
  have E:(X+C (I/2))^2*p.comp (X+C I)+(X-C (I/2))^2*p.comp (X-C I)=
      (C 2*X^2-C ((n:ℂ)*(n+1:ℂ))-C (1/2))*p:=by
    apply Polynomial.funext
    intro w
    simpa [eval_comp,P] using mQ_baxter n w
  have H:=congrArg (fun f:Polynomial ℂ=>f.derivative.eval z) E
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_comp,derivative_pow,
    derivative_X,derivative_C,eval_add,eval_sub,eval_mul,eval_pow,eval_comp,
    eval_X,eval_C,eval_one,eval_zero,eval_natCast,P,J,one_mul,zero_mul,zero_add,add_zero,sub_zero] at H
  unfold transferT
  norm_num at H
  linear_combination H

theorem rootA_drive(n:ℕ)(i:Fin n):
    transferT n (rootC n i)*qJet n (rootC n i)=
      -I*rootA n i*((gaudinDrive (rootOrder n) i:ℂ)+
        ∑j:Fin n,(gaudinWeight (rootOrder n) i j:ℂ)):=by
  let z:=rootC n i
  have H:=mQ_baxter_jet n z
  rw [show mQ n z=0 from mQ_root n i,mul_zero,zero_add,
    qJet_log n (shift_im_ne n i).1,qJet_log n (shift_im_ne n i).2] at H
  change 2*(z+I/2)*mQ n (z+I)+(z+I/2)^2*(mQ n (z+I)*∑j:Fin n,(z+I-rootC n j)⁻¹)+
      (2*(z-I/2)*mQ n (z-I)+(z-I/2)^2*(mQ n (z-I)*∑j:Fin n,(z-I-rootC n j)⁻¹))=
      transferT n z*qJet n z at H
  have A:(z+I/2)≠0:=by
    intro E
    have K:=congrArg Complex.im E
    norm_num [z,Complex.add_im,Complex.div_im,rootC_real] at K
  have B:(z-I/2)≠0:=by
    intro E
    have K:=congrArg Complex.im E
    norm_num [z,Complex.sub_im,Complex.div_im,rootC_real] at K
  have J:transferT n z*qJet n z=
      rootA n i*(2/(z+I/2)+∑j:Fin n,(z+I-rootC n j)⁻¹)+
      rootB n i*(2/(z-I/2)+∑j:Fin n,(z-I-rootC n j)⁻¹):=by
    rw [←H]
    unfold rootA rootB
    change _=(z+I/2)^2*mQ n (z+I)*_+(z-I/2)^2*mQ n (z-I)*_
    have cancel(a q:ℂ)(N:a≠0):a^2*q*(2/a)=2*a*q:=by
      field_simp [N] <;> ring
    rw [mul_add ((z+I/2)^2*mQ n (z+I)),mul_add ((z-I/2)^2*mQ n (z-I)),cancel _ _ A,cancel _ _ B]
    ring
  change transferT n z*qJet n z=_
  rw [J,rootB_neg]
  have F:(∑j:Fin n,(z+I-rootC n j)⁻¹)-(∑j:Fin n,(z-I-rootC n j)⁻¹)=
      -I*(∑j:Fin n,(gaudinWeight (rootOrder n) i j:ℂ)):=by
    rw [←sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun j _=>inverse_shift_root n i j
  have G:=inverse_drive n i
  change 2/(z+I/2)-2/(z-I/2)=_ at G
  linear_combination rootA n i*F+rootA n i*G

theorem actual_baxter_gaudin_row(n:ℕ)(i j:Fin n):
    baxterD n (omitQ n j) (rootC n i)=
      I*rootA n i*(gaudinMatrix (rootOrder n) i j:ℂ):=by
  unfold baxterD
  rw [omitQ_quotient n j (shift_im_ne n i).1,omitQ_quotient n j (shift_im_ne n i).2]
  have E: (rootC n i+I/2)^2*(mQ n (rootC n i+I)/(rootC n i+I-rootC n j))+
      (rootC n i-I/2)^2*(mQ n (rootC n i-I)/(rootC n i-I-rootC n j))=
      -I*rootA n i*(gaudinWeight (rootOrder n) i j:ℂ):=by
    simp only [div_eq_mul_inv,←mul_assoc]
    change rootA n i*(rootC n i+I-rootC n j)⁻¹+
      rootB n i*(rootC n i-I-rootC n j)⁻¹=_
    rw [rootB_neg]
    linear_combination rootA n i*inverse_shift_root n i j
  rw [E]
  by_cases H:i=j
  · subst j
    rw [←qJet_root,rootA_drive]
    simp [gaudinMatrix,Complex.ofReal_sum]
    ring
  · rw [omitQ_off n H,mul_zero,sub_zero]
    simp [gaudinMatrix,H]
end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.actual_baxter_gaudin_row
