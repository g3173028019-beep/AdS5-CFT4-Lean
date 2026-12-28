import AdS5CFT4.Perturbative.S4MirrorPolePolynomials
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! # Genuine local Laurent principal part at q=iQ
Invert the actual polynomial denominator to cubic order using proved
coefficient identities. Exact divisibility by X⁴ supplies a rational
regular remainder, not a formal residue obtained by guessing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Polynomial Filter
open scoped Topology

theorem pim_real_ne(t:ℝ):pim (t:ℂ)≠0:=by
  have E:pim (t:ℂ)=((35*t^4/12+65*t^2/24+9/64:ℝ):ℂ):=by unfold pim;push_cast;ring
  rw [E]
  exact_mod_cast (show (35*t^4/12+65*t^2/24+9/64:ℝ)≠0 by positivity)
theorem Aminus_real_ne(t:ℝ):Aminus (t:ℂ)≠0:=by
  rw [Aminus_p,show (t:ℂ)-1/2=((t-1/2:ℝ):ℂ) by push_cast;ring]
  exact mul_ne_zero (by norm_num) (pim_real_ne _)
theorem Aplus_real_ne(t:ℝ):Aplus (t:ℂ)≠0:=by
  rw [Aplus_p,show (t:ℂ)+1/2=((t+1/2:ℝ):ℂ) by push_cast;ring]
  exact mul_ne_zero (by norm_num) (pim_real_ne _)
theorem d0_real_ne {q:ℝ}(Q:q≠0):d0 (q:ℂ)≠0:=by
  unfold d0
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (by exact_mod_cast Q)) (Aminus_real_ne q)) (Aplus_real_ne q)) (by norm_num)

def a0(q:ℂ):ℂ:=n0 q/d0 q
def a1(q:ℂ):ℂ:=(n1 q-d1 q*a0 q)/d0 q
def a2(q:ℂ):ℂ:=(n2 q-d1 q*a1 q-d2 q*a0 q)/d0 q
def a3(q:ℂ):ℂ:=(n3 q-d1 q*a2 q-d2 q*a1 q-d3 q*a0 q)/d0 q

theorem jet0 {q:ℂ}(D0:d0 q≠0):d0 q*a0 q=n0 q:=by unfold a0;field_simp [D0]
theorem jet1 {q:ℂ}(D0:d0 q≠0):d0 q*a1 q+d1 q*a0 q=n1 q:=by unfold a1;field_simp [D0] <;>ring
theorem jet2 {q:ℂ}(D0:d0 q≠0):d0 q*a2 q+d1 q*a1 q+d2 q*a0 q=n2 q:=by unfold a2;field_simp [D0] <;>ring
theorem jet3 {q:ℂ}(D0:d0 q≠0):d0 q*a3 q+d1 q*a2 q+d2 q*a1 q+d3 q*a0 q=n3 q:=by
  unfold a3
  field_simp [D0] <;>ring

def jetPoly(q:ℂ):Polynomial ℂ:=mk5 (a0 q) (a1 q) (a2 q) (a3 q) 0

theorem jet_dvd {q:ℂ}(D0:d0 q≠0):X^4∣numerator q-denominator q*jetPoly q:=by
  rw [Polynomial.X_pow_dvd_iff]
  intro b hb
  interval_cases b
  · simp only [coeff_sub,mul_coeff_zero,nc0,dc0,jetPoly,mk5_c0,jet0 D0,sub_self]
  · simp only [coeff_sub,mul_coeff_one,nc1,dc0,dc1,jetPoly,mk5_c0,mk5_c1,jet1 D0,sub_self]
  · simp only [coeff_sub,coeff_two,nc2,dc0,dc1,dc2,jetPoly,mk5_c0,mk5_c1,mk5_c2,jet2 D0,sub_self]
  · simp only [coeff_sub,coeff_three,nc3,dc0,dc1,dc2,dc3,jetPoly,mk5_c0,mk5_c1,mk5_c2,mk5_c3,jet3 D0,sub_self]

/-- Exact local principal part: the remainder is a polynomial divided
by a polynomial nonzero at h=0. The h⁻¹ coefficient is a₃. -/
theorem rational_jet {q:ℂ}(D0:d0 q≠0):∃U:Polynomial ℂ,
    ∀h:ℂ,(denominator q).eval h≠0→
      (numerator q).eval h/(denominator q).eval h=
        a0 q+a1 q*h+a2 q*h^2+a3 q*h^3+h^4*(U.eval h/(denominator q).eval h):=by
  obtain ⟨U,H⟩:=jet_dvd D0
  refine ⟨U,?_⟩
  intro h N
  have E:=congrArg (fun p:Polynomial ℂ=>p.eval h) H
  simp only [eval_sub,eval_mul,eval_pow,eval_X,jetPoly,mk5_eval,zero_mul,add_zero] at E
  field_simp [N]
  linear_combination E

theorem D_imag(Q h:ℂ):D Q (I*(Q+h))= -h*(2*Q+h):=by
  unfold D
  ring_nf
  rw [I_sq]
  ring
theorem regularized(Q h:ℂ)(H:h≠0)(N:(denominator Q).eval h≠0):
    rationalKernel Q (I*(Q+h))=
      ((numerator Q).eval h/(denominator Q).eval h)/h^4:=by
  have A:D Q (I*(Q+h))^4*R Q (I*(Q+h))=h^4*(denominator Q).eval h:=by
    rw [D_imag,denominator_eval]
    ring
  unfold rationalKernel
  rw [←numerator_eval,A]
  field_simp [H,N] <;>ring

theorem denominator_zero(Q:ℂ):(denominator Q).eval 0=d0 Q:=by
  rw [←coeff_zero_eq_eval_zero,dc0]
theorem denominator_near {Q:ℂ}(D0:d0 Q≠0):∀ᶠ h:ℂ in 𝓝 0,(denominator Q).eval h≠0:=by
  have C:Continuous (fun h:ℂ=>(denominator Q).eval h):=continuous_iff_continuousAt.mpr
    (fun h=>((denominator Q).hasDerivAt h).continuousAt)
  exact C.continuousAt.eventually_ne (by rwa [denominator_zero])

theorem actual_principal_part {Q:ℝ}(P:0<Q):∃U:Polynomial ℂ,
    (∀ᶠ h:ℂ in 𝓝 0,(denominator Q).eval h≠0) ∧
    (∀h:ℂ,h≠0→(denominator Q).eval h≠0→
      rationalKernel Q (I*((Q:ℂ)+h))=
      a0 Q/h^4+a1 Q/h^3+a2 Q/h^2+a3 Q/h+U.eval h/(denominator Q).eval h):=by
  have D0:=d0_real_ne P.ne'
  obtain ⟨U,H⟩:=rational_jet D0
  refine ⟨U,denominator_near D0,?_⟩
  intro h A N
  rw [regularized _ _ A N,H h N]
  field_simp [A,N] <;>ring

/-- Restore the actual q-plane coordinate z=q−iQ. Its coefficient
of 1/z is i a3, with a rational regular remainder. Thus a positively
oriented dq/(2π) residue readout multiplies it by i, producing −a3. -/
theorem q_principal_part {Q:ℝ}(P:0<Q):∃U:Polynomial ℂ,
    ∀z:ℂ,z≠0→(denominator Q).eval (-I*z)≠0→
      rationalKernel Q (I*(Q:ℂ)+z)=
       a0 Q*I^4/z^4+a1 Q*I^3/z^3+a2 Q*I^2/z^2+I*a3 Q/z+
         U.eval (-I*z)/(denominator Q).eval (-I*z):=by
  obtain ⟨U,_,H⟩:=actual_principal_part P
  refine ⟨U,?_⟩
  intro z Z N
  have W:(-I*z:ℂ)≠0:=mul_ne_zero (neg_ne_zero.mpr I_ne_zero) Z
  have J:=H (-I*z) W N
  rw [show I*((Q:ℂ)+(-I*z))=I*(Q:ℂ)+z by ring_nf;rw [I_sq];ring] at J
  have E:(-I*z:ℂ)⁻¹=I/z:=by field_simp [I_ne_zero,Z] <;>ring_nf <;>simp [I_sq] <;>ring
  rw [J]
  simp only [div_eq_mul_inv,←inv_pow,E]
  ring

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_principal_part
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.q_principal_part
