import AdS5CFT4.Perturbative.KonishiRealPeriods

/-! # Four-loop Konishi mirror input and a uniform partial-fraction certificate

Bajnok–Janik arXiv:0807.0399 (67) supplies the leading on-shell
antisymmetric mirror supertrace, not the physical SU(2) bound-state
Hamiltonian. The rational function here includes its minus sign and
excludes g⁸ and the integration measure dq/(2π). New derivation below:
uniform decomposition into four central moments and two moving quartics.
All denominators are held polynomial until the final regularity check. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Konishi
set_option linter.unusedSimpArgs false

def peak (h x : ℝ) :=9*x^2+6*(3*h^2-1)*x+(3*h^2+1)^2
def raw (Q x : ℝ) := -147456*Q^2*(3*(x+Q^2)-4)^2/
  ((x+Q^2)^4*peak (Q-1) x*peak (Q+1) x)
def dm (q : ℝ) :=3*q^2+3*q+1
def f0 (q : ℝ) :=3*q^2+1
def W (q : ℝ) :=dm q*dm (-q)
def scaleD (q : ℝ) :=f0 q*W q^4

def c1 (q : ℝ) := f0 q*(-7776*q^2*(243*q^10-1053*q^8+1269*q^6-531*q^4+69*q^2-1))
def c2 (q : ℝ) := f0 q*W q*(-15552*q^2*(27*q^8-81*q^6+81*q^4-26*q^2+2))
def c3 (q : ℝ) := f0 q*W q^2*(13824*q^2*(3*q^2-2)*(3*q^2-1))
def c4 (q : ℝ) := f0 q*W q^3*(-9216*q^2)
def u (q : ℝ) := dm (-q)^4*(-17496*q*(q+1)*(18*q^5+36*q^4+6*q^3-18*q^2-9*q-1))
def b (q : ℝ) := dm (-q)^4*(-5832*q^2*(q+1)*(3*q^2+9*q+4)*(18*q^4+18*q^3-24*q^2-30*q-7))
def linear (Q x : ℝ) :=u Q*x+b Q
def central (Q x : ℝ) :=
  c1 Q/(x+Q^2)+c2 Q/(x+Q^2)^2+c3 Q/(x+Q^2)^3+c4 Q/(x+Q^2)^4
def expansion (Q x : ℝ) :=(central Q x+linear Q x/peak (Q+1) x+linear (-Q) x/peak (Q-1) x)/scaleD Q

theorem always_pos (q : ℝ) : 0<dm q:=by unfold dm;nlinarith [sq_nonneg (2*q+1)]
theorem scale_pos (q : ℝ) : 0<scaleD q:=by unfold scaleD W f0;have:=always_pos q;have:=always_pos (-q);positivity

set_option maxHeartbeats 1500000 in
theorem partial_certificate (Q x : ℝ) :
    (-147456*Q^2*(3*(x+Q^2)-4)^2)*scaleD Q=
    (c1 Q*(x+Q^2)^3+c2 Q*(x+Q^2)^2+c3 Q*(x+Q^2)+c4 Q)*peak (Q-1) x*peak (Q+1) x+
    (x+Q^2)^4*(linear Q x*peak (Q-1) x+linear (-Q) x*peak (Q+1) x):=by
  unfold scaleD c1 c2 c3 c4 linear u b f0 W dm peak;ring

theorem partial_fractions {Q x : ℝ} (A : x+Q^2≠0) (P : peak (Q+1) x≠0) (M : peak (Q-1) x≠0) :
    raw Q x=expansion Q x:=by
  have E:=partial_certificate Q x
  unfold raw expansion central;field_simp [A,P,M,(scale_pos Q).ne'];linear_combination E

/-- Q=1 has real apparent poles q=±1/√3. Do not integrate the generic
formula across them blindly: the numerator cancels the entire quartic.
This continuation is continuous and agrees everywhere off the two points. -/
def oneRaw (x : ℝ) := -147456/((x+1)^4*peak 2 x)
theorem one_cancel {x : ℝ} (A : x+1≠0) (P : peak 2 x≠0) (H : 3*x-1≠0) :
    raw 1 x=oneRaw x:=by
  have F : peak (1-1) x=(3*x-1)^2:=by unfold peak;ring
  unfold raw oneRaw;rw [F];norm_num;field_simp [A,P,H];ring

theorem one_expansion {x : ℝ} (A : x+1≠0) (P : peak 2 x≠0) :
    oneRaw x=(central 1 x+linear 1 x/peak 2 x)/scaleD 1:=by
  have F : peak 2 x=9*x^2+66*x+169:=by unfold peak;ring
  have X : -147456*scaleD 1=(c1 1*(x+1)^3+c2 1*(x+1)^2+c3 1*(x+1)+c4 1)*peak 2 x+
        linear 1 x*(x+1)^4:=by
    rw [F];norm_num [c1,c2,c3,c4,linear,scaleD,u,b,W,dm,f0];ring
  unfold oneRaw central;simp only [one_pow];field_simp [A,P,(scale_pos 1).ne'];linear_combination X

end AdS5CFT4.Perturbative.Konishi
#print axioms AdS5CFT4.Perturbative.Konishi.partial_fractions
#print axioms AdS5CFT4.Perturbative.Konishi.one_expansion
