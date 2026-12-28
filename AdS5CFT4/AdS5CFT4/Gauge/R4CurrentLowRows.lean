import AdS5CFT4.Gauge.R4TrailingFrame
/-! arXiv:1804.01912 (3.72),(3.73). The higher-derivative
10d Maxwell/five-form reduction is physical input. Here we select the
terms linear in iωhat at O(γ); all q², ω² and higher jets drop.
The real h0,h1,C denote coefficients of i*ωhat, not the whole
complex frequency-dependent fields. Polynomial derivation from the
two distinct original rows, not a fitted conductivity. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Current
open Real Set
def f(u:ℝ):ℝ:=1-u^2
def d(u:ℝ):ℝ:= -1+u^2
def P(u:ℝ):ℝ:=3900-23846*u^2+675*u^4
def Q(u:ℝ):ℝ:=3900-36702*u^2+20895*u^4

/-- Eq.3.72 multiplied by 24 u²(-1+u²) after taking linear frequency. -/
def row72(u h0D h1D h1DD C:ℝ):ℝ:=
  24*u^2*(d u*h1DD+2*u*h1D)-96*C-u^3*d u*P u*h0D
/-- Eq.3.73 with its actual independent RR derivative terms. -/
def row73(u h0D h1D h1DD C CD CDD:ℝ):ℝ:=
  24*u^2*(d u*h1DD+2*u*h1D)+48*C-
  u^2*(u*d u*Q u*h0D-24*(2*u*CD+d u*CDD))
def rrOp(u C CD CDD:ℝ):ℝ:=f u*CDD-2*u*CD-6*C/u^2
def rrSrc(u:ℝ):ℝ:=1685*u^5/2-1607*u^3/3
theorem interior_f {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):0<f u:=by
  unfold f;nlinarith [mul_pos hu.1 (sub_pos.mpr hu.2)]
/-- Subtraction of the actual equations eliminates the gauge jet,
leaving the inhomogeneous RR radial equation. -/
theorem actual_difference {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)
    (h j C CD CDD:ℝ):
    row72 u (1/f u) h j C=0∧row73 u (1/f u) h j C CD CDD=0 ↔
    row72 u (1/f u) h j C=0∧rrOp u C CD CDD=rrSrc u:=by
  have U:u≠0:=hu.1.ne'
  have F:f u≠0:=(interior_f hu).ne'
  have E:row73 u (1/f u) h j C CD CDD-row72 u (1/f u) h j C=
      -(24*u^2)*(rrOp u C CD CDD-rrSrc u):=by
    unfold row72 row73 rrOp rrSrc P Q
    have de:d u= -(f u):=by unfold d f;ring
    rw [de]
    field_simp [U,F] <;> ring
  have V:24*u^2≠0:=by positivity
  constructor
  · rintro ⟨A,B⟩
    refine ⟨A,?_⟩
    rw [A,B,sub_zero] at E
    exact sub_eq_zero.mp ((mul_eq_zero.mp E.symm).resolve_left (neg_ne_zero.mpr V))
  · rintro ⟨A,B⟩
    rw [A,B,sub_self,mul_zero,sub_zero] at E
    exact ⟨A,E⟩

def rrSol(u:ℝ):ℝ:=95*u^3/8-337*u^5/12
def rrD(u:ℝ):ℝ:=285*u^2/8-1685*u^4/12
def rrDD(u:ℝ):ℝ:=285*u/4-1685*u^3/3
def phase1(u:ℝ):ℝ:=1265*u/8+575*u^3/8-15*u^5/16
def phase1D(u:ℝ):ℝ:=1265/8+1725*u^2/8-75*u^4/16
def phase1DD(u:ℝ):ℝ:=1725*u/4-75*u^3/4
theorem actual_rr_jet (u:ℝ):HasDerivAt rrSol (rrD u) u ∧
    HasDerivAt rrD (rrDD u) u:=by
  constructor
  · have h:=(((hasDerivAt_pow 3 u).const_mul 95).div_const 8).sub
        (((hasDerivAt_pow 5 u).const_mul 337).div_const 12)
    convert h using 1
    · rfl
    · unfold rrD;norm_num;ring
  · have h:=(((hasDerivAt_pow 2 u).const_mul 285).div_const 8).sub
        (((hasDerivAt_pow 4 u).const_mul 1685).div_const 12)
    convert h using 1
    · rfl
    · unfold rrDD;norm_num;ring
theorem actual_phase1_jet (u:ℝ):HasDerivAt phase1 (phase1D u) u ∧
    HasDerivAt phase1D (phase1DD u) u:=by
  constructor
  · have h:=(((hasDerivAt_id' u).const_mul 1265).div_const 8).add
        (((hasDerivAt_pow 3 u).const_mul 575).div_const 8) |>.sub
        (((hasDerivAt_pow 5 u).const_mul 15).div_const 16)
    convert h using 1
    · rfl
    · unfold phase1D;norm_num;ring
  · have h:=((hasDerivAt_const u (1265/8:ℝ)).add
        (((hasDerivAt_pow 2 u).const_mul 1725).div_const 8)).sub
        (((hasDerivAt_pow 4 u).const_mul 75).div_const 16)
    convert h using 1
    · rfl
    · unfold phase1DD;norm_num;ring
theorem actual_rr_eq {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    rrOp u (rrSol u) (deriv rrSol u) (deriv (deriv rrSol) u)=rrSrc u:=by
  have E:deriv rrSol=rrD:=funext fun x=>(actual_rr_jet x).1.deriv
  rw [E,(actual_rr_jet u).2.deriv]
  unfold rrOp rrSol rrD rrDD rrSrc f
  field_simp [hu.1.ne'] <;>ring
theorem actual_coupled_rows {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    row72 u (1/f u) (deriv phase1 u) (deriv (deriv phase1) u) (rrSol u)=0 ∧
    row73 u (1/f u) (deriv phase1 u) (deriv (deriv phase1) u) (rrSol u)
      (deriv rrSol u) (deriv (deriv rrSol) u)=0:=by
  apply (actual_difference hu _ _ _ _ _).mpr
  refine ⟨?_,actual_rr_eq hu⟩
  have E:deriv phase1=phase1D:=funext fun x=>(actual_phase1_jet x).1.deriv
  rw [E,(actual_phase1_jet u).2.deriv]
  unfold row72 d P f phase1D phase1DD rrSol
  field_simp [(interior_f hu).ne',show 1-u^2≠0 from (interior_f hu).ne'] <;>ring
theorem actual_rr_factor {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    rrSol u=(95*u^3/8-959*u^5/24+337*u^7/12)/f u:=by
  field_simp [(interior_f hu).ne']
  unfold rrSol f;ring
#print axioms actual_difference
#print axioms actual_rr_eq
#print axioms actual_coupled_rows
#print axioms actual_rr_factor
end AdS5CFT4.Gauge.R4Current
