import AdS5CFT4.Localization.DInstantonBPS
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Actual localized Euclidean D(−1) axion-dilaton jets in the
gauge e^φ=H, C₀=θ+i(H⁻¹−g_s⁻¹), already used independently by
Localization/Moduli. Standard triangular coset gauge:
P₊=½(dφ+i e^φ dC₀)=i H dτ₊/2,
P₋=½(dφ−i e^φ dC₀)=−i H dτ₋/2,
Q=−H dC₀/2. In Euclidean analytic continuation τ₋ is independent
of ordinary complex conjugation, τ_±=C₀±i/H. General IIB KSE
source hep-th/0507087 (2.6,2.7); hep-th/9806103v2 (12–18)
describes the D-instanton SUSY projection in a different
coset/doublet gauge. In this triangular gauge the selected
spinor factor is H^(−1/4). -/
noncomputable section
open Real Matrix BigOperators
namespace AdS5CFT4.SUSY.EuInstanton
open AdS5CFT4.Localization.DInstantonCoordinates
open AdS5CFT4.Localization.DInstantonFluxJet
open AdS5CFT4.Localization.DInstantonLaplacian
open AdS5CFT4.Localization.DInstantonBPS

def C0(a:X)(g c θ:ℝ)(x:X):ℂ:=(θ:ℂ)+Complex.I*(axion a g c x:ℂ)
def τplus(a:X)(g c θ:ℝ)(x:X):ℂ:=C0 a g c θ x+Complex.I*(↑((field a g c x)⁻¹):ℂ)
def τminus(a:X)(g c θ:ℝ)(x:X):ℂ:=C0 a g c θ x-Complex.I*(↑((field a g c x)⁻¹):ℂ)
def dH(a x:X)(c:ℝ)(i:I):ℝ:=
 c*(s a)^2*(2*s x*ds x i/q a x^4-4*(s x)^2*dq a x i/q a x^5)
lemma H_actual {a x:X}{g c:ℝ}(Q:q a x≠0)(i:I):
 HasDerivAt (fun t=>field a g c (line x i t)) (dH a x c i) 0:=by
 unfold field green dH
 have B:=((first (s_D x i) (q_D a x i) (by simpa using Q)).const_mul ((s a)^2)).const_mul c
 have H:=B.const_add g
 simpa [f,mul_assoc] using H
theorem phi_actual{a x:X}{g c:ℝ}(Gp:0<g)(Cp:0≤c)(Q:q a x≠0)(i:I):
 HasDerivAt (fun t=>phi a g c (line x i t)) (dH a x c i/field a g c x) 0:=by
 have E:field a g c (line x i 0)≠0:=by rw [line0];exact (positive Gp Cp).ne'
 simpa only [phi,line0] using (H_actual (g:=g) (c:=c) Q i).log E
def dC(a x:X)(g c:ℝ)(i:I):ℂ:=(-Complex.I)*(↑(dH a x c i/(field a g c x)^2):ℂ)
theorem C_actual{a x:X}{g c:ℝ}(Gp:0<g)(Cp:0≤c)(Q:q a x≠0)(θ:ℝ)(i:I):
 HasDerivAt (fun t=>C0 a g c θ (line x i t)) (dC a x g c i) 0:=by
 have E:field a g c (line x i 0)≠0:=by rw [line0];exact (positive Gp Cp).ne'
 have H:=((H_actual (g:=g) (c:=c) Q i).inv E).sub_const g⁻¹
 have B:=H.ofReal_comp.const_mul Complex.I
 apply (B.const_add (θ:ℂ)).congr_deriv
 simp only [dC,line0,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_pow]
 ring
theorem τminus_constant(a x:X)(g c θ:ℝ):τminus a g c θ x=(θ:ℂ)-Complex.I*(↑(g⁻¹):ℂ):=by
 unfold τminus C0 axion
 push_cast;ring
theorem τminus_actual(a x:X)(g c θ:ℝ)(i:I):HasDerivAt (fun t=>τminus a g c θ (line x i t)) 0 0:=by
 simp_rw [τminus_constant]
 exact hasDerivAt_const _ _
def dφ(a x:X)(g c:ℝ)(i:I):ℝ:=dH a x c i/field a g c x
def Pplus(a x:X)(g c:ℝ)(i:I):ℂ:=((dφ a x g c i:ℂ)+Complex.I*(field a g c x:ℂ)*dC a x g c i)/2
def Pminus(a x:X)(g c:ℝ)(i:I):ℂ:=((dφ a x g c i:ℂ)-Complex.I*(field a g c x:ℂ)*dC a x g c i)/2
def Qcomp(a x:X)(g c:ℝ)(i:I):ℂ:= -(field a g c x:ℂ)*dC a x g c i/2
theorem measured_currents{a x:X}{g c:ℝ}(Gp:0<g)(Cp:0≤c)(i:I):
 Pplus a x g c i=(dφ a x g c i:ℂ) ∧ Pminus a x g c i=0 ∧
 Qcomp a x g c i=Complex.I*(dφ a x g c i:ℂ)/2:=by
 have H:((field a g c x:ℝ):ℂ)≠0:=by exact_mod_cast (positive (a:=a) (x:=x) Gp Cp).ne'
 unfold Pplus Pminus Qcomp dφ dC
 push_cast
 constructor
 · field_simp [H]
   ring_nf; simp [pow_two,Complex.I_mul_I] <;> ring
 constructor
 · field_simp [H]
   ring_nf; simp [pow_two,Complex.I_mul_I] <;> ring
 · field_simp [H]
def waveFactor(a:X)(g c:ℝ)(x:X):ℝ:=(field a g c x)^(-1/4:ℝ)
theorem factor_pos{a x:X}{g c:ℝ}(Gp:0<g)(Cp:0≤c):0<waveFactor a g c x:=
 rpow_pos_of_pos (positive Gp Cp) _
theorem factor_derivative{a x:X}{g c:ℝ}(Gp:0<g)(Cp:0≤c)(Q:q a x≠0)(i:I):
 HasDerivAt (fun t=>waveFactor a g c (line x i t)) (-dφ a x g c i/4*waveFactor a g c x) 0:=by
 have E:field a g c (line x i 0)>0:=by rw [line0];exact positive Gp Cp
 have H:= (H_actual (g:=g) (c:=c) Q i).rpow_const (p:=-1/4) (Or.inl E.ne')
 unfold waveFactor dφ
 apply H.congr_deriv
 rw [line0,rpow_sub_one (positive (a:=a) (x:=x) Gp Cp).ne']
 field_simp [(positive (a:=a) (x:=x) Gp Cp).ne']

/-- The localized actual real scalar gradient is nonzero at every
regular point with longitudinal coordinate separation. We do
not silently assume it is nonzero on the entire ten-space. -/
theorem dφ_nonzero_longitudinal{a x:X}{g c:ℝ}(Gp:0<g)(Cp:0<c)
 (Sa:0<s a)(Sx:0<s x)(Q:q a x≠0)(i:Fin 4)(sep:x (.inl i)≠a (.inl i)):
 dφ a x g c (.inl i)≠0:=by
 have d:ds x (.inl i)=0:=by simp [ds,w]
 have e:dq a x (.inl i)≠0:=mul_ne_zero (by norm_num) (sub_ne_zero.mpr sep)
 unfold dφ dH
 rw [d,mul_zero,zero_div,zero_sub]
 exact div_ne_zero (mul_ne_zero (mul_ne_zero Cp.ne' (pow_ne_zero _ Sa.ne'))
    (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ Sx.ne')) e) (pow_ne_zero _ Q))))
   (positive Gp Cp.le).ne'

#print axioms phi_actual
#print axioms C_actual
#print axioms τminus_actual
#print axioms measured_currents
#print axioms factor_derivative
#print axioms dφ_nonzero_longitudinal
end AdS5CFT4.SUSY.EuInstanton
