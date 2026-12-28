import AdS5CFT4.Protected.GlobalQuarticDerivativeGround
/-! A genuine selected quartic EFT field-coordinate equivalence
check, not a new free coupling: φ=χ+cχ³ changes the canonical
kinetic/mass action at first order by −3c χ²(∇χ)²−c m²χ⁴.
Boundary conditions and the ordinary perturbative Legendre rule
are physical inputs. Independently measure those terms in the
original normalized BF ground Fock state. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic
open Real MeasureTheory Finset AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Moduli.Global (area3 unit3_area)
open scoped Interval

lemma field_jet {f:ℝ→ℝ}{x d c:ℝ}(hf:HasDerivAt f d x):
 HasDerivAt (fun t=>f t+c*f t^3) ((1+3*c*f x^2)*d) x:=by
 convert hf.add ((hf.pow 3).const_mul c) using 1
 ring

/-- Canonical scalar kinetic contraction d may have either Lorentz
sign; the genuine field Jacobian is squared, not stipulated. -/
def substitutedDensity(m2 χ d c:ℝ):ℝ:=
 -(1/2)*(1+3*c*χ^2)^2*d-m2/2*(χ+c*χ^3)^2

theorem actual_linear_redefinition(m2 χ d:ℝ):
 HasDerivAt (substitutedDensity m2 χ d) (-3*χ^2*d-m2*χ^4) 0:=by
 have A:=((((hasDerivAt_id' (0:ℝ)).const_mul 3).mul_const (χ^2)).const_add 1).pow 2
 have B:=(((hasDerivAt_id' (0:ℝ)).mul_const (χ^3)).const_add χ).pow 2
 convert ((A.const_mul (-(1/2))).mul_const d).sub (B.const_mul (m2/2)) using 1
 · rfl
 · simp;ring

def plainPairCoeff(k:Fin 3):ℝ:=if k=1 then 2 else 1
def mixedDerivativeFourth(x:ℝ)(f:State):State:=fun m=>
 ∑i:Fin 3,∑j:Fin 3,plainPairCoeff i*pairCoeff x j*normalWord (i.val+j.val) f m

/-- Original quartic product of the scalar square and verified
derivative quadratic. Its actual normal-word convolution differs
from both previous quartic cases. -/
lemma actual_mixed_two_read(x:ℝ):
 read 2 (mixedDerivativeFourth x (basis 2))=16*x-4:=by
 rw [actual_read]
 unfold mixedDerivativeFourth
 have H:sqrt (2:ℝ)*sqrt 2=2:=by rw [←pow_two,sq_sqrt (by norm_num)]
 norm_num [plainPairCoeff,pairCoeff,normalWord,Function.iterate_succ_apply',basis,a,ad,Fin.sum_univ_three,H]
 ring

lemma actual_mixed_radial:
 (∫x in (0:ℝ)..1,x*(1-x)*(16*x-4))=2/3:=by
 let F:=fun t:ℝ=> -2*t^2+(20/3)*t^3-4*t^4
 have H(t:ℝ):HasDerivAt F (t*(1-t)*(16*t-4)) t:=by
   have D:=(((hasDerivAt_pow 2 t).const_mul (-2)).add
     ((hasDerivAt_pow 3 t).const_mul (20/3))).sub ((hasDerivAt_pow 4 t).const_mul 4)
   convert D using 1 <;>ring
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>H x) (by apply Continuous.intervalIntegrable;fun_prop)]
 norm_num [F]

def mixedContact(L:ℝ):ℝ:=area3.real Set.univ*
 (∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L 2 x^4*(4/L^2)*
 read 2 (mixedDerivativeFourth x (basis 2)))

theorem measured_mixed_derivative {L:ℝ}(hL:0<L):
 mixedContact L=2/(3*π^2*L^3):=by
 have E:(∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L 2 x^4*(4/L^2)*
     read 2 (mixedDerivativeFourth x (basis 2)))=
   ((L^5/2)*(normFactor L 2)^2*(4/L^2))*(∫x in (0:ℝ)..1,x*(1-x)*(16*x-4)):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    dsimp only
    rw [true_quartic_integrand hL (by norm_num:2≤(2:ℝ)) hx.1 hx.2,actual_mixed_two_read]
    norm_num
    ring
 unfold mixedContact
 rw [E,actual_mixed_radial,actual_norm_factor hL (by norm_num:2≤(2:ℝ)),unit3_area]
 field_simp [hL.ne',Real.pi_ne_zero]
 ring

/-- At BF m²=−4/L² the two original first-order matrix elements
cancel for precisely the field-coordinate change above. -/
theorem actual_redundant_contact {L:ℝ}(hL:0<L):
 -3*mixedContact L-(-4/L^2)*expected 2*quarticVolume L 2=0:=by
 rw [measured_mixed_derivative hL,ground_expectations.2.2,measured_quartic hL (by norm_num:2≤(2:ℝ))]
 field_simp [hL.ne',Real.pi_ne_zero]
 ring

#print axioms field_jet
#print axioms actual_linear_redefinition
#print axioms actual_mixed_two_read
#print axioms actual_redundant_contact
end AdS5CFT4.Protected.GlobalQuartic
