import AdS5CFT4.Localization.OneBoxSector
/-! # Original all-colour one-box Nekrasov mass Hessian
At physical round-sphere equivariant parameters ε₁=ε₂=1, shifted
mass 1+im, and distinct real Cartan entries, the genuine fixed-point
formula evaluated on the entire one-box sector equals the original
finite colour sum with all denominators independently nonzero.
The mass derivative is an ordinary real source Hessian of its real
part, not an expansion fitted from SU(2).
-/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.OneBox
open EllipsoidInstantonCorner EllipsoidInstantonSectors

def shifted(m:ℝ):ℂ:=1+Complex.I*(m:ℂ)
def ratio(m d:ℝ):ℂ:=(((d:ℂ)+Complex.I)^2-(m:ℂ)^2)/((d:ℂ)*((d:ℂ)+2*Complex.I))
def colour{N:ℕ}(a:Fin N→ℝ)(m:ℝ):ℂ:=∑i:Fin N,∏j∈univ.erase i,ratio m (a j-a i)

theorem factor_self(m:ℝ):factor 1 1 (shifted m) 1=-(m:ℂ)^2:=by
  unfold factor shifted
  norm_num
  ring_nf
  rw [Complex.I_sq]
  ring

theorem factor_other(m d:ℝ)(D:d≠0):
    factor 1 1 (shifted m) (2-Complex.I*(d:ℂ))=ratio m d:=by
  have A:(d:ℂ)≠0:=by exact_mod_cast D
  have B:(d:ℂ)+2*Complex.I≠0:=by
    intro H
    have E:=congrArg Complex.im H
    norm_num at E
  have C:(2:ℂ)-Complex.I*(d:ℂ)≠0:=by
    intro H
    have E:=congrArg Complex.re H
    norm_num [Complex.mul_re] at E
  have E:Complex.I*(d:ℂ)≠0:=mul_ne_zero Complex.I_ne_zero A
  unfold factor shifted ratio
  norm_num
  field_simp [A,B,C,E]
  ring_nf
  rw [show Complex.I^3=-Complex.I by calc
    _ = Complex.I^2*Complex.I := by ring
    _ = _ := by rw [Complex.I_sq];ring,
    show Complex.I^4=1 by rw [show Complex.I^4=(Complex.I^2)^2 by ring,Complex.I_sq];norm_num]
  ring

theorem fixedPoint_one{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(i:Fin N)(m:ℝ):
    fixedPoint a (singleton i) 1 1 (shifted m)=-(m:ℂ)^2*(∏j∈univ.erase i,ratio m (a j-a i)):=by
  unfold fixedPoint
  rw [prod_eq_single i]
  · simp only [singleton,if_true,prod_singleton]
    change (∏j:Fin N,factor 1 1 (shifted m) (weight a (singleton i) 1 1 i j (0,0)))=_
    rw [←prod_erase_mul _ _ (mem_univ i)]
    rw [actual_weight,if_pos (rfl:i=i),factor_self]
    rw [mul_comm]
    congr 1
    apply prod_congr rfl
    intro j J
    have H:j≠i:=(mem_erase.mp J).1
    rw [actual_weight,if_neg H]
    rw [show (2:ℂ)+Complex.I*((a i-a j:ℝ):ℂ)=2-Complex.I*((a j-a i:ℝ):ℂ) by push_cast;ring]
    exact factor_other m _ (sub_ne_zero.mpr (A.ne H))
  · intro j _ J
    simp [singleton,J]
  · simp

theorem actual_oneBox{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(m:ℝ):
    coefficient a 1 1 (shifted m) 1=-(m:ℂ)^2*colour a m:=by
  rw [coefficient_one]
  simp_rw [fixedPoint_one a A]
  unfold colour
  rw [mul_sum]

theorem colour_smooth{N:ℕ}(a:Fin N→ℝ):ContDiff ℝ 2 (fun m:ℝ↦(colour a m).re):=by
  change ContDiff ℝ 2 (Complex.reCLM ∘ colour a)
  apply Complex.reCLM.contDiff.comp
  unfold colour ratio
  change ContDiff ℝ 2 (fun m:ℝ↦ ∑i:Fin N, ∏j∈univ.erase i,
    ((((a j-a i:ℝ):ℂ)+Complex.I)^2-(Complex.ofRealCLM m)^2)/(((a j-a i:ℝ):ℂ)*(((a j-a i:ℝ):ℂ)+2*Complex.I)))
  fun_prop

def rawHessian{N:ℕ}(a:Fin N→ℝ):ℝ:=-2*(colour a 0).re

theorem mass_hessian_formula(f:ℝ→ℝ)(D:ContDiff ℝ 2 f):
    deriv (deriv (fun m:ℝ↦ -m^2*f m)) 0= -2*f 0:=by
  have A(t:ℝ):HasDerivAt f (deriv f t) t:=(D.differentiable (by norm_num) t).hasDerivAt
  have B(t:ℝ):HasDerivAt (deriv f) (deriv (deriv f) t) t:=D.differentiable_deriv_two t |>.hasDerivAt
  have E:deriv (fun m:ℝ↦ -m^2*f m)=(fun m:ℝ↦ -2*m*f m-m^2*deriv f m):=by
    funext t
    have H:=(((hasDerivAt_id' t).pow 2).neg.mul (A t)).deriv
    change deriv (fun m:ℝ↦ -m^2*f m) t = _ at H
    rw [H]
    simp
    ring
  rw [E]
  have H:=((((hasDerivAt_id' (0:ℝ)).const_mul (-2)).mul (A 0)).sub
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul (B 0))).deriv
  change deriv (fun m:ℝ↦ -2*m*f m-m^2*deriv f m) 0=_ at H
  simpa using H

theorem mass_hessian{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a):
    deriv (deriv (fun m:ℝ↦(coefficient a 1 1 (shifted m) 1).re)) 0=rawHessian a:=by
  have H:(fun m:ℝ↦(coefficient a 1 1 (shifted m) 1).re)=(fun m:ℝ↦ -m^2*(colour a m).re):=by
    funext m
    rw [actual_oneBox a A m]
    push_cast
    simp [Complex.mul_re, pow_two]
  rw [H]
  exact mass_hessian_formula _ (colour_smooth a)

#print axioms actual_oneBox
#print axioms mass_hessian
end AdS5CFT4.Localization.OneBox
