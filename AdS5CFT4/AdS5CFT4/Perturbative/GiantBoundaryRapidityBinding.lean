import AdS5CFT4.Perturbative.GiantBoundarySourceScattering

/-! Actual physical real rapidity parameterization of the previously
verified four-flavor scattering and boundary reflection. The tensor
parameters are opposite (−i/2,+i/2); rephasing precisely corrects
the conjugate scattering block. Scalar prefactors are measured, not
omitted as though the original S and K were bare polynomials. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantBoundary
open Complex

def mom(u:ℝ):ℂ:=((u:ℂ)+I/2)/((u:ℂ)-I/2)

theorem shift_minus_ne(u:ℝ):(u:ℂ)-I/2≠0:=by
  intro E
  have H:=congrArg Complex.im E
  norm_num [Complex.div_im] at H

theorem shift_plus_ne(u:ℝ):(u:ℂ)+I/2≠0:=by
  intro E
  have H:=congrArg Complex.im E
  norm_num [Complex.div_im] at H

theorem mom_ne(u:ℝ):mom u≠0:=div_ne_zero (shift_plus_ne u) (shift_minus_ne u)

theorem scaled_minus_ne(u:ℝ):(u:ℂ)*2-I≠0:=by
  intro E
  have F:((u:ℂ)-I/2)*2=0:=by linear_combination E
  exact (mul_ne_zero (shift_minus_ne u) (by norm_num)) F

theorem scaled_plus_ne(u:ℝ):(u:ℂ)*2+I≠0:=by
  intro E
  have F:((u:ℂ)+I/2)*2=0:=by linear_combination E
  exact (mul_ne_zero (shift_plus_ne u) (by norm_num)) F

theorem mom_sub_one(u:ℝ):mom u-1=I/((u:ℂ)-I/2):=by
  unfold mom
  field_simp [shift_minus_ne u,scaled_minus_ne u]
  <;> ring
theorem mom_ne_one(u:ℝ):mom u≠1:=by
  intro E
  have T:=mom_sub_one u
  rw [E,sub_self] at T
  exact (div_ne_zero I_ne_zero (shift_minus_ne u)) T.symm

theorem Inum_ne(u v:ℝ):Inum (mom u) (mom v)≠0:=
  mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (mom_ne_one u))) (sub_ne_zero.mpr (mom_ne_one v))

theorem rapidity_ratio(u v:ℝ):Pnum (mom u) (mom v)=Inum (mom u) (mom v)*(((u-v:ℝ):ℂ)/I):=by
  unfold Pnum Inum
  rw [mom_sub_one,mom_sub_one]
  unfold mom
  push_cast
  field_simp [shift_minus_ne u,shift_minus_ne v,I_ne_zero,scaled_minus_ne u,scaled_minus_ne v,show 2*(v:ℂ)-I≠0 by rw [mul_comm];exact scaled_minus_ne v]
  <;> ring

theorem physical_den_ne(u v:ℝ):den (mom u) (mom v)≠0:=by
  have A:=num_D (mom u) (mom v)
  rw [rapidity_ratio] at A
  intro E
  rw [E,sub_zero] at A
  have F:(Inum (mom u) (mom v))*(1-(((u-v:ℝ):ℂ)/I))=0:=by linear_combination A
  have N:(1-(((u-v:ℝ):ℂ)/I))≠0:=by
    intro H
    have Q:=congrArg Complex.re (show (((u-v:ℝ):ℂ)/I)=1 by linear_combination -H)
    norm_num [Complex.div_re] at Q
  exact (mul_ne_zero (Inum_ne u v) N) F

def sScale(u v:ℝ):ℂ:=(Inum (mom u) (mom v)/I)^2/(-(den (mom u) (mom v)*den (mom v) (mom u)))
def polynomialS(u v:ℝ)(f:PairWave):PairWave:=gaugeSign (tensorR I (((u-v:ℝ):ℂ)) (gaugeSign f))

theorem actual_S_scaled(u v:ℝ)(f:PairWave)(a b:Flavor):
    factorSource (mom u) (mom v) f a b=sScale u v*polynomialS u v f a b:=by
  unfold factorSource sScale polynomialS gaugeSign tensorR rL rR
  rw [rapidity_ratio]
  field_simp [I_ne_zero,physical_den_ne u v,physical_den_ne v u] <;> ring

def kScale(u:ℝ):ℂ:=(mom u)⁻¹/(((u:ℂ)-I/2)*((u:ℂ)+I/2))
def polynomialK(u:ℝ)(f:PairWave):PairWave:=tensorK (-I/2) (I/2) (u:ℂ) f
def actualK(u:ℝ)(f:PairWave):PairWave:=fun a b=>kFactor (mom u) a*f a b

theorem actual_K_scaled(u:ℝ)(f:PairWave)(a b:Flavor):
    actualK u f a b=kScale u*polynomialK u f a b:=by
  have A:((u:ℂ)-I/2)≠0:=shift_minus_ne u
  have B:((u:ℂ)+I/2)≠0:=shift_plus_ne u
  have L0:dK (-I/2) (u:ℂ) 0=(u:ℂ)-I/2:=by simp [dK] <;> ring
  have L1:dK (-I/2) (u:ℂ) 1= -((u:ℂ)+I/2):=by simp [dK] <;> ring
  have R0:dK (I/2) (u:ℂ) 0=(u:ℂ)+I/2:=by simp [dK] <;> ring
  have R1:dK (I/2) (u:ℂ) 1= -((u:ℂ)-I/2):=by simp [dK] <;> ring
  unfold actualK kScale polynomialK tensorK kL kR
  have M:(mom u)⁻¹=((u:ℂ)-I/2)/((u:ℂ)+I/2):=by unfold mom;rw [inv_div]
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [kFactor,L0,L1,R0,R1,M] <;>
    field_simp [A,B,scaled_minus_ne u,scaled_plus_ne u] <;> ring

#print axioms physical_den_ne
#print axioms actual_S_scaled
#print axioms actual_K_scaled
end AdS5CFT4.Perturbative.GiantBoundary
