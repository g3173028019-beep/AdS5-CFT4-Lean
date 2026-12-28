import AdS5CFT4.Perturbative.CircularFluctSpectrum

/-! # Real physical growing eigenperturbations

A negative characteristic frequency square has an actual smooth,
periodic, growing real perturbation. These are the genuine derivatives
of the normalized radial/common/relative angle mode fields, and their
five linear residuals vanish. No Schrödinger energy eigenvalue is inferred. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CircularFluct
open Complex Real
def field (c n f:ℂ) (t s:ℝ) := (c*mode n f t s).re

def fieldJet (c n f:ℂ) (t s:ℝ) : Jet :=
  ⟨field c n f t s,field (c*(-I*f)) n f t s,
   field (c*(I*n)) n f t s,field (c*δ n f) n f t s⟩

theorem field_tau (c n f:ℂ) (t s:ℝ) :
    HasDerivAt (fun τ=>field c n f τ s) (field (c*(-I*f)) n f t s) t := by
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((mode_tau n f t s).const_mul c) using 1
  · rfl
  · unfold field;congr 1;ring

theorem field_sigma (c n f:ℂ) (t s:ℝ) :
    HasDerivAt (fun σ=>field c n f t σ) (field (c*(I*n)) n f t s) s := by
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((mode_sigma n f t s).const_mul c) using 1
  · rfl
  · unfold field;congr 1;ring

theorem real_actual_box (c n f:ℂ) (t s:ℝ) :
    deriv (fun τ=>deriv (fun u=>field c n f u s) τ) t -
      deriv (fun σ=>deriv (fun u=>field c n f t u) σ) s =
      (fieldJet c n f t s).box := by
  simp_rw [(field_tau c n f _ _).deriv,(field_sigma c n f _ _).deriv]
  rw [(field_tau _ n f _ _).deriv,(field_sigma _ n f _ _).deriv]
  unfold fieldJet field δ
  rw [←Complex.sub_re]
  congr 1
  linear_combination c*(f^2-n^2)*mode n f t s*I_sq

def eulerLinear (ω m:ℝ) (r a b:Jet) :=
  (r.box+2*(ω*b.dt-m*a.ds),
   a.box+2*m*r.ds,
   b.box-2*ω*r.dt)
def virLinear (ω m:ℝ) (r a b:Jet) :=
  (ω*a.ds+m*b.dt-2*ω*m*r.q,ω*a.dt+m*b.ds)

theorem scale_re (r:ℝ) (z:ℂ) : ((r:ℂ)*z).re=r*z.re := by simp [Complex.mul_re]

theorem fields_solve (ω m:ℝ) (n f:ℂ) (h:δ n f≠0)
    (C:char ω m n f=0) (t s:ℝ) :
    eulerLinear ω m (fieldJet 1 n f t s) (fieldJet (A m n f) n f t s) (fieldJet (B ω n f) n f t s)=(0,0,0) ∧
    virLinear ω m (fieldJet 1 n f t s) (fieldJet (A m n f) n f t s) (fieldJet (B ω n f) n f t s)=(0,0) := by
  obtain ⟨R,P,Q,V,U⟩:=(Fourier_system ω m n f h).2 C
  have apply_field (z:ℂ) (Z:z=0) : (z*mode n f t s).re=0 := by rw [Z,zero_mul];rfl
  have r : (δ n f*mode n f t s+2*((ω:ℂ)*B ω n f*(-I*f)*mode n f t s-(m:ℂ)*A m n f*(I*n)*mode n f t s)).re=0 := by
    have H:=apply_field _ R
    convert H using 1 <;> congr 1 <;> ring
  have p : (((A m n f)*δ n f)*mode n f t s+2*(m:ℂ)*(I*n)*mode n f t s).re=0 := by
    have H:=apply_field _ P
    convert H using 1 <;> congr 1 <;> ring
  have q : (((B ω n f)*δ n f)*mode n f t s-2*(ω:ℂ)*(-I*f)*mode n f t s).re=0 := by
    have H:=apply_field _ Q
    convert H using 1 <;> congr 1 <;> ring
  have u : ((ω:ℂ)*A m n f*(I*n)*mode n f t s+(m:ℂ)*B ω n f*(-I*f)*mode n f t s-2*(ω:ℂ)*m*mode n f t s).re=0 := by
    have H:=apply_field _ U
    convert H using 1 <;> congr 1 <;> ring
  have v : ((ω:ℂ)*A m n f*(-I*f)*mode n f t s+(m:ℂ)*B ω n f*(I*n)*mode n f t s).re=0 := by
    have M : (ω:ℂ)*A m n f*(-I*f)*mode n f t s+(m:ℂ)*B ω n f*(I*n)*mode n f t s=0 := by
      linear_combination I*mode n f t s*V
    simp [M]
  simp only [eulerLinear,virLinear,fieldJet,field,one_mul,Prod.mk.injEq]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  · have E := r
    simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,ofNat_re,ofNat_im,zero_mul,mul_zero,sub_zero] at E ⊢
    linear_combination E
  · have E := p
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,ofNat_re,ofNat_im,zero_mul,mul_zero,sub_zero] at E ⊢
    linear_combination E
  · have E := q
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,ofNat_re,ofNat_im,zero_mul,mul_zero,sub_zero] at E ⊢
    linear_combination E
  · have E := u
    simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,ofNat_re,ofNat_im,zero_mul,mul_zero,sub_zero] at E ⊢
    linear_combination E
  · have E := v
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,ofNat_re,ofNat_im,zero_mul,mul_zero,sub_zero] at E ⊢
    linear_combination E

theorem growing_radial (n q t s:ℝ) : field 1 n (I*q) t s=Real.exp (q*t)*Real.cos (n*s) := by
  unfold field mode
  have E : I*((n:ℂ)*s-I*(q:ℂ)*t)=(q*t:ℝ)+((n*s:ℝ):ℂ)*I := by
    push_cast
    linear_combination -(q:ℂ)*t*I_sq
  rw [one_mul,E,Complex.exp_add,←Complex.ofReal_exp,scale_re,Complex.exp_ofReal_mul_I_re]

theorem field_closed (c f:ℂ) (n:ℤ) (t s:ℝ) :
    field c n f t (s+2*π)=field c n f t s := by
  have E : I*((n:ℂ)*((s+2*π:ℝ):ℂ)-f*t)=I*((n:ℂ)*s-f*t)+(n:ℂ)*(2*π*I) := by
    push_cast
    ring
  unfold field mode
  rw [E,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem growing_mode {ω m:ℝ} (w:0<ω) (n:ℤ) (N:n≠0) (H:(n:ℝ)^2<4*m^2) :
    ∃ q:ℝ,0<q ∧ (∀ t,field 1 n (I*q) t 0=Real.exp (q*t)) ∧
      ∀ t s,eulerLinear ω m (fieldJet 1 n (I*q) t s)
        (fieldJet (A m n (I*q)) n (I*q) t s) (fieldJet (B ω n (I*q)) n (I*q) t s)=(0,0,0) ∧
      virLinear ω m (fieldJet 1 n (I*q) t s)
        (fieldJet (A m n (I*q)) n (I*q) t s) (fieldJet (B ω n (I*q)) n (I*q) t s)=(0,0) := by
  have M:m≠0:=by intro M;rw [M] at H;nlinarith
  have N':(n:ℝ)≠0:=by exact_mod_cast N
  have L:low ω m n<0:=(unstable_iff w m N').2 H
  let q:=Real.sqrt (-low ω m n)
  have q0:0<q:=Real.sqrt_pos.2 (neg_pos.2 L)
  have qs:q^2= -low ω m n:=Real.sq_sqrt (neg_nonneg.2 L.le)
  have f2:(I*(q:ℂ))^2=(low ω m n:ℂ) := by
    rw [mul_pow,I_sq,←Complex.ofReal_pow,qs]
    push_cast;ring
  have F:=root_mode w N' M (I*q) (Or.inl f2)
  refine ⟨q,q0,?_,?_⟩
  · intro t
    simpa using growing_radial n q t 0
  · intro t s
    exact fields_solve ω m n (I*q) F.1 F.2 t s

end AdS5CFT4.Perturbative.CircularFluct
#print axioms AdS5CFT4.Perturbative.CircularFluct.real_actual_box
#print axioms AdS5CFT4.Perturbative.CircularFluct.fields_solve
#print axioms AdS5CFT4.Perturbative.CircularFluct.growing_radial

#print axioms AdS5CFT4.Perturbative.CircularFluct.growing_mode
