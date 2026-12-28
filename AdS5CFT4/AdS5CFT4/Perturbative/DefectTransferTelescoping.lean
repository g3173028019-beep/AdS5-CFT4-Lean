import Mathlib

/-! Exact arbitrary-rank finite auxiliary sum for the L=4 Konishi
two-root transfer. At the physical weak root u²=1/12, and its
physical first shift (u²)'=4/3, the rational T-sum has elementary
telescoping certificates. These are derived from the literal term
and its moving-root derivative, not fitted in k. The connection
to actual radical and Bethe jets is in separate modules. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTransfer
open Finset

def d(s a:ℝ):ℝ := (s+(a-1/2)^2)*(s+(a+1/2)^2)
def den(t:ℝ):ℝ := t^2+1/12
def boundary(k:ℕ):ℝ := den ((k:ℝ)/2)

def atom0(a:ℝ):ℝ := a^4/d (1/12) a
def atom1(a:ℝ):ℝ :=
  4*a^2/d (1/12) a-
  (4/3)*a^4*(2*(1/12)+(a-1/2)^2+(a+1/2)^2)/(d (1/12) a)^2

def F0(t:ℝ):ℝ := t/den t
def F1(t:ℝ):ℝ := -(4/3)*t/den t+(4/9)*t/(den t)^2

theorem den_pos(t:ℝ):0<den t:=by unfold den;positivity

theorem atom0_certificate(a:ℝ):
    atom0 a=1-(F0 (a+1/2)-F0 (a-1/2))/3:=by
  unfold atom0 d F0 den
  field_simp [show (1/12:ℝ)+(a-1/2)^2≠0 by positivity,
    show (1/12:ℝ)+(a+1/2)^2≠0 by positivity,
    show (a-1/2)^2+1/12≠0 by positivity,show (a+1/2)^2+1/12≠0 by positivity]
  <;>ring

theorem atom1_certificate(a:ℝ):
    atom1 a=F1 (a+1/2)-F1 (a-1/2):=by
  unfold atom1 d F1 den
  field_simp [show (1/12:ℝ)+(a-1/2)^2≠0 by positivity,
    show (1/12:ℝ)+(a+1/2)^2≠0 by positivity,
    show (a-1/2)^2+1/12≠0 by positivity,show (a+1/2)^2+1/12≠0 by positivity]
  <;>ring

def aSite(k j:ℕ):ℝ := (j:ℝ)-((k:ℝ)-1)/2

def S0(k:ℕ):ℝ := ∑ j∈range k,atom0 (aSite k j)
def S1(k:ℕ):ℝ := ∑ j∈range k,atom1 (aSite k j)

theorem site_minus(k j:ℕ):aSite k j-1/2=(j:ℝ)-(k:ℝ)/2:=by unfold aSite;ring
theorem site_plus(k j:ℕ):aSite k j+1/2=((j+1:ℕ):ℝ)-(k:ℝ)/2:=by unfold aSite;push_cast;ring

theorem telescoping_site(k:ℕ)(f:ℝ→ℝ):
    ∑ j∈range k,(f (aSite k j+1/2)-f (aSite k j-1/2))=
      f ((k:ℝ)/2)-f (-(k:ℝ)/2):=by
  simp_rw [site_plus,site_minus]
  have H:=Finset.sum_range_sub (fun j:ℕ=>f ((j:ℝ)-(k:ℝ)/2)) k
  convert H using 1 <;>congr 1 <;>push_cast <;>ring

theorem F0_boundary(k:ℕ):
    F0 ((k:ℝ)/2)-F0 (-(k:ℝ)/2)=(k:ℝ)/boundary k:=by
  unfold F0 boundary den
  ring_nf

theorem F1_boundary(k:ℕ):
    F1 ((k:ℝ)/2)-F1 (-(k:ℝ)/2)=
      -(4/3)*(k:ℝ)/boundary k+(4/9)*(k:ℝ)/(boundary k)^2:=by
  unfold F1 boundary den
  ring_nf

theorem sum0_exact(k:ℕ):S0 k=(k:ℝ)-(1/3)*(k:ℝ)/boundary k:=by
  unfold S0
  simp_rw [atom0_certificate]
  rw [sum_sub_distrib,←sum_div,telescoping_site k F0,F0_boundary]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  ring

theorem sum1_exact(k:ℕ):
    S1 k= -(4/3)*(k:ℝ)/boundary k+(4/9)*(k:ℝ)/(boundary k)^2:=by
  unfold S1
  simp_rw [atom1_certificate]
  rw [telescoping_site k F1,F1_boundary]

theorem actual_boundary0(k:ℕ):
    boundary k*S0 k=(k:ℝ)*((k:ℝ)^2-1)/4:=by
  rw [sum0_exact]
  have H:(boundary k)≠0:=(den_pos _).ne'
  field_simp [H]
  unfold boundary den
  ring

theorem actual_boundary1(k:ℕ):
    boundary k*S1 k+(4/3)*S0 k=0:=by
  rw [sum0_exact,sum1_exact]
  have H:(boundary k)≠0:=(den_pos _).ne'
  field_simp [H]
  ring

#print axioms atom0_certificate
#print axioms atom1_certificate
#print axioms actual_boundary0
#print axioms actual_boundary1
end AdS5CFT4.Perturbative.DefectTransfer
