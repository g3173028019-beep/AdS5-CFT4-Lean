import AdS5CFT4.Perturbative.MagnonNumberShell
import AdS5CFT4.Perturbative.PPWaveTranslation
/-! # Positive measured inner product on actual graded symmetric waves.
Each exterior basis vector has the standard positive orthogonal slot,
and the two commuting oscillators reuse the genuine measured Bargmann
Gram. The result is positive on every nonzero degree shell, with
creation and annihilation adjoints before the short-algebra reduction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
open MvPolynomial Complex
open AdS5CFT4.Protected.Gaussian (inner inner_coeff inner_norm self_pos)
open AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
def waveInner (f g:Wave):ℂ:=inner (f false false) (g false false)+inner (f false true) (g false true)+
  inner (f true false) (g true false)+inner (f true true) (g true true)
theorem waveInner_conj (f g:Wave):conj (waveInner f g)=waveInner g f:=by simp [waveInner,map_add,inner_conj]
theorem gram_nonneg (p:Poly):0≤(inner p p).re:=by rw [inner_norm,Complex.ofReal_re];positivity
theorem waveInner_positive (f:Wave) (F:f≠0):0<(waveInner f f).re:=by
  by_contra! H
  simp only [waveInner,Complex.add_re] at H
  have A:=gram_nonneg (f false false)
  have B:=gram_nonneg (f false true)
  have C:=gram_nonneg (f true false)
  have D:=gram_nonneg (f true true)
  have Z₁:f false false=0:=by by_contra N;linarith [self_pos _ N]
  have Z₂:f false true=0:=by by_contra N;linarith [self_pos _ N]
  have Z₃:f true false=0:=by by_contra N;linarith [self_pos _ N]
  have Z₄:f true true=0:=by by_contra N;linarith [self_pos _ N]
  exact F (by funext x y;cases x <;>cases y <;>simp_all)
theorem gram_scalar_left (p q:Poly) (a:ℂ):inner (C a*p) q=conj a*inner p q:=by
  calc _=conj (inner q (C a*p)):=by rw [inner_conj]
       _=conj a*conj (inner q p):=by rw [PPWave.gram_scalar_right,map_mul]
       _=_:=by rw [inner_conj]
theorem gram_neg_left (p q:Poly):inner (-p) q= -inner p q:=by
  rw [←show C (-1:ℂ)*p= -p by simp,gram_scalar_left]
  simp
theorem gram_neg_right (p q:Poly):inner p (-q)= -inner p q:=by
  rw [←show C (-1:ℂ)*q= -q by simp,PPWave.gram_scalar_right]
  simp
theorem gram_zero_left (q:Poly):inner (0:Poly) q=0:=by simp [inner_coeff]
theorem gram_zero_right (q:Poly):inner q (0:Poly)=0:=by simp [inner_coeff]
theorem actual_adjoint_reverse (i:Bool) (p q:Poly):inner (pderiv i p) q=inner p (X i*q):=by
  have H:=congrArg conj (actual_adjoint i q p)
  simpa only [inner_conj] using H.symm
theorem waveInner_lin_left (a b:ℂ) (f h g:Wave):
    waveInner (lin a b f h) g=conj a*waveInner f g+conj b*waveInner h g:=by
  simp only [waveInner,lin,BargmannTransport.inner_add_left,gram_scalar_left];ring
theorem waveInner_lin_right (a b:ℂ) (f g h:Wave):
    waveInner f (lin a b g h)=a*waveInner f g+b*waveInner f h:=by
  simp only [waveInner,lin,BargmannTransport.inner_add_right,PPWave.gram_scalar_right];ring
theorem actual_A_B_adjoint (i a:Bool) (f g:Wave):waveInner (Aop i a f) g=waveInner f (Bop a i g):=by
  cases i <;>simp [waveInner,Aop,Bop,theta,erase,sign,gram_zero_left,gram_zero_right,
    gram_neg_left,gram_neg_right,actual_adjoint_reverse,mul_neg] <;>ring
theorem actual_B_A_adjoint (a i:Bool) (f g:Wave):waveInner (Bop a i f) g=waveInner f (Aop i a g):=by
  have H:=congrArg conj (actual_A_B_adjoint i a g f)
  simpa only [waveInner_conj] using H.symm
theorem actual_op_adjoint (a b:ℂ) (i j k l:Bool) (f g:Wave):
    waveInner (op a b i j k l f) g=waveInner f (op (conj b) (conj a) l k j i g):=by
  simp only [op,waveInner_lin_left,waveInner_lin_right,actual_A_B_adjoint,actual_B_A_adjoint]
  ring
theorem sg_conj (i:Bool):conj (sg i)=sg i:=by cases i <;>simp [sg]
theorem genuine_short_unitary (a b:ℂ) (i j:Bool) (f g:Wave):
    waveInner (qop a b i j f) g=waveInner f (sop (conj b) (conj a) j i g):=by
  unfold qop sop
  rw [actual_op_adjoint,map_mul,map_mul,sg_conj,sg_conj]
  rw [show conj b*sg i*sg j=conj b*sg j*sg i by ring]
end AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
#print axioms AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc.waveInner_positive
#print axioms AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc.genuine_short_unitary
