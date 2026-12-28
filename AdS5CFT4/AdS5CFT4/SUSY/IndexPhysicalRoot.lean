import AdS5CFT4.SUSY.IndexEntropy
/-! # Real entropy and the nonlinear BPS charge constraint
The nonzero imaginary root and the two real charge polynomials are
equivalent, not independent guesses. For positive charges the associated
five chemical potentials are nonsingular, and the sheet fixes their scale.
The physical trace is signed; no positivity of its Fourier coefficients
is used or inferred. -/
open Complex Real
noncomputable section
namespace AdS5CFT4.SUSY.IndexEntropy
def realCharge(a b c j k:ℝ):Charges:=⟨a,b,c,j,k⟩
def rad(A a b c j k:ℝ):=a*b+b*c+c*a-A*(j+k)
def shellRel(A a b c j k:ℝ):=(a+b+c+A)*rad A a b c j k-(a*b*c+A*j*k)
def pole(s:ℝ):ℂ:= -Complex.I*s
theorem polynomial (A a b c j k s:ℝ):
    cubic A (realCharge a b c j k) (pole s)=
    ((a*b*c+A*j*k-(a+b+c+A)*s^2:ℝ):ℂ)+Complex.I*((s*(rad A a b c j k-s^2):ℝ):ℂ):=by
  apply Complex.ext <;>simp [cubic,realCharge,pole,rad,pow_two,Complex.mul_re,Complex.mul_im];all_goals ring
theorem real_root {s:ℝ}(hs:0<s)(A a b c j k:ℝ):
    cubic A (realCharge a b c j k) (pole s)=0 ↔ s^2=rad A a b c j k ∧ shellRel A a b c j k=0:=by
  rw [polynomial,Complex.ext_iff];simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,Complex.zero_im,zero_mul,one_mul,mul_zero,sub_zero,add_zero,zero_add,sub_self]
  constructor
  · rintro ⟨R,H⟩
    have Q:s^2=rad A a b c j k:=by rcases mul_eq_zero.mp H with n|n <;>nlinarith
    refine ⟨Q,?_⟩;unfold shellRel;rw [←Q];linarith
  · rintro ⟨Q,C⟩;unfold shellRel at C;rw [Q];constructor <;>linarith
theorem positive_chemistry {A a b c j k s:ℝ}(ha:0<a)(hb:0<b)(hc:0<c)(hj:0<j)(hk:0<k)(hs:0<s)
    (H:s^2=rad A a b c j k)(B:shellRel A a b c j k=0):
    ∃d:Chem,Regular d ∧ sheet d=2*π*Complex.I ∧ critical A (realCharge a b c j k) d (pole s) ∧
      grand A (realCharge a b c j k) d=(2*π*s:ℝ):=by
  let q:=realCharge a b c j k
  let L:=pole s
  have R:cubic A q L=0:=(real_root hs _ _ _ _ _ _).2 ⟨H,B⟩
  have neg(a:ℝ)(h:0<a):(L-a).re<0:=by simp [L,pole,Complex.mul_re,h]
  have pos(a:ℝ)(h:0<a):((a:ℂ)+L).re>0:=by simp [L,pole,Complex.mul_re,h]
  have non {z:ℂ}(h:z.re≠0):z≠0:=by intro t;exact h (by rw [t];rfl)
  have negI {z:ℂ}(h:z.re<0):(z⁻¹).re<0:=by rw [Complex.inv_re];exact div_neg_of_neg_of_pos h (Complex.normSq_pos.mpr (non h.ne))
  have posI {z:ℂ}(h:0<z.re):0<(z⁻¹).re:=by rw [Complex.inv_re];exact div_pos h (Complex.normSq_pos.mpr (non h.ne'))
  have O:Regular (invs q L):=⟨inv_ne_zero (non (neg a ha).ne),inv_ne_zero (non (neg b hb).ne),
    inv_ne_zero (non (neg c hc).ne),inv_ne_zero (non (pos j hj).ne'),inv_ne_zero (non (pos k hk).ne')⟩
  have S:sheet (invs q L)≠0:=by
    apply non;apply ne_of_lt
    simp only [sheet,invs,q,realCharge,Complex.add_re,Complex.sub_re]
    linarith [negI (neg a ha),negI (neg b hb),negI (neg c hc),posI (pos j hj),posI (pos k hk)]
  obtain ⟨D,Sh,_,Cr,Gr⟩:=chemistry (h:=2*π*Complex.I) R O S (by exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero)
  refine ⟨_,D,Sh,Cr,Gr.trans ?_⟩;dsimp [L,pole];push_cast;ring_nf;simp
#print axioms real_root
#print axioms positive_chemistry
end AdS5CFT4.SUSY.IndexEntropy
