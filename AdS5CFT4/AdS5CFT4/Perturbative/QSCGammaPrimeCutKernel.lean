import AdS5CFT4.Perturbative.QSCGammaPrimeContour

/-! Isolate the actual simple Cauchy pole of Γ′ (4.9).
The symmetric Γ kernel of (4.34) is genuinely regular across
the real spectral cut, not merely formally symmetrized. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.GammaPrime
open Complex Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def safeStrip:Set ℂ:={t | |t.im| < 1}

theorem pos_re_noPole{z:ℂ}(Z:0<z.re)(n:ℕ):z≠ -(n:ℂ):=by
  intro E
  rw [E,Complex.neg_re,Complex.natCast_re] at Z
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem digamma_posRe_holomorphic{z:ℂ}(Z:0<z.re):DifferentiableAt ℂ digamma z:=by
  let U:Set ℂ:={v|0<v.re}
  have O:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have A:DifferentiableOn ℂ Gamma U:=fun w W=>
    (differentiableAt_Gamma w (pos_re_noPole W)).differentiableWithinAt
  have B:AnalyticAt ℂ Gamma z:=A.analyticAt (O.mem_nhds Z)
  unfold digamma logDeriv
  exact B.deriv.differentiableAt.div B.differentiableAt (Gamma_ne_zero (pos_re_noPole Z))

def symKernel(t:ℂ):ℂ:=(digamma (I*t+1)+digamma (-I*t+1))/(4*Real.pi)

theorem sym_kernel_holomorphicAt{t:ℂ}(T:t∈safeStrip):DifferentiableAt ℂ symKernel t:=by
  have T':|t.im|<1:=T
  obtain ⟨L,R⟩:=abs_lt.mp T'
  have A:0<(I*t+1).re:=by simp [Complex.add_re,Complex.mul_re];linarith
  have B:0<(-I*t+1).re:=by simp [Complex.add_re,Complex.mul_re];linarith
  have DA:DifferentiableAt ℂ (fun v=>digamma (I*v+1)) t:=
    DifferentiableAt.comp (f:=fun v:ℂ=>I*v+1) (g:=digamma) t (digamma_posRe_holomorphic A) (by fun_prop)
  have DB:DifferentiableAt ℂ (fun v=>digamma (-I*v+1)) t:=
    DifferentiableAt.comp (f:=fun v:ℂ=>-I*v+1) (g:=digamma) t (digamma_posRe_holomorphic B) (by fun_prop)
  exact (DA.add DB).div_const _

theorem strip_minus_noPole{t:ℂ}(T:t∈safeStrip)(N:t≠0)(n:ℕ):-I*t≠ -(n:ℂ):=by
  intro E
  have A:=congrArg Complex.re E
  simp [Complex.mul_re] at A
  have B:|t.im|<1:=T
  have L:-(1:ℝ)<t.im:=(abs_lt.mp B).1
  have k:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith)
  have Z:n=0:=by omega
  rw [Z,Nat.cast_zero,neg_zero] at E
  exact N ((mul_eq_zero.mp E).resolve_left (neg_ne_zero.mpr I_ne_zero))

theorem kernel_pole_split{t:ℂ}(T:t∈safeStrip)(N:t≠0):
    kernel t=symKernel t+1/(4*Real.pi*I*t):=by
  have A:=digamma_apply_add_one (-I*t) (strip_minus_noPole T N)
  unfold kernel symKernel
  rw [A]
  field_simp [N,I_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

#print axioms sym_kernel_holomorphicAt
#print axioms kernel_pole_split
end AdS5CFT4.Perturbative.QSC.GammaPrime
