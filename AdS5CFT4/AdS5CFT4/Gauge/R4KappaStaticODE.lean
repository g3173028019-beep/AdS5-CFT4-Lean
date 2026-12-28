import AdS5CFT4.Gauge.R4CurrentLowUnique
/-! Buchel--Paulos arXiv:0806.0788 Eq3.21, supplied original
higher-derivative order-reduced tensor equation at w=0.
Select static squared momentum p=k² at *fixed r0*; physical T
is restored later. Write φ=1+p a+γ b+γ p c in the horizon-unit
normalization, and z=c−ab. All derivatives below are genuine
real radial derivatives, not a finite-q or finite-γ solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Kappa
open Real Set
open AdS5CFT4.Gauge.R4Current (f interior_f actual_f_jet)

def op(u first second:ℝ):ℝ:=second-(u^2+1)/(u*f u)*first
def PA(u:ℝ):ℝ:=3171*u^4+2306*u^2-600
def PB0(u:ℝ):ℝ:=50*u-275*u^5+225*u^7
def PBq(u:ℝ):ℝ:= -300+3456*u^2-6560*u^4+3404*u^6
def q0(u:ℝ):ℝ:=1/(u*f u)
def src0(u:ℝ):ℝ:= -u*PB0 u/(4*(f u)^2)
def srcMix(u a aD:ℝ):ℝ:=-(u*PA u*aD+u/(f u)^2*(PB0 u*a+PBq u))/4
def srcLog(u aD bD:ℝ):ℝ:= -((u*PA u+8*bD)*aD+u/(f u)^2*PBq u)/4

def a(u:ℝ):ℝ:=log 2-log (1+u)
def aD(u:ℝ):ℝ:= -1/(1+u)
def aDD(u:ℝ):ℝ:=1/(1+u)^2
def b(u:ℝ):ℝ:=25/8-25*u^4/16-25*u^6/16
def bD(u:ℝ):ℝ:= -25*u^3/4-75*u^5/8
def bDD(u:ℝ):ℝ:= -75*u^2/4-375*u^4/8
theorem a_jet {u:ℝ}(hu: -1<u):
    HasDerivAt a (aD u) u∧HasDerivAt aD (aDD u) u:=by
  have P:1+u≠0:=by linarith
  have D:= (hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id' u)
  constructor
  · have J:=(hasDerivAt_const u (log 2)).sub (D.log P)
    convert J using 1
    · rfl
    · unfold aD;simp [Pi.add_apply];ring
  · have J:=(hasDerivAt_const u (-1:ℝ)).div D P
    convert J using 1
    · rfl
    · unfold aDD;simp [Pi.add_apply]
theorem b_jet (u:ℝ):
    HasDerivAt b (bD u) u∧HasDerivAt bD (bDD u) u:=by
  constructor
  · have J:=(((hasDerivAt_const u (25/8:ℝ)).sub
      (((hasDerivAt_pow 4 u).const_mul 25).div_const 16)).sub
      (((hasDerivAt_pow 6 u).const_mul 25).div_const 16))
    convert J using 1
    · rfl
    · unfold bD;norm_num;ring
  · have J:=(((hasDerivAt_pow 3 u).const_mul (-25)).div_const 4).sub
       (((hasDerivAt_pow 5 u).const_mul 75).div_const 8)
    convert J using 1
    · rfl
    · unfold bDD;norm_num;ring

theorem original_lower_rows {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    op u (aD u) (aDD u)=q0 u ∧ op u (bD u) (bDD u)=src0 u:=by
  have P:1+u≠0:=by linarith [hu.1]
  have F:= (interior_f hu).ne'
  constructor
  · unfold op aD aDD q0;field_simp [P,hu.1.ne',F];unfold f;ring
  · unfold op bD bDD src0 PB0;field_simp [hu.1.ne',F];unfold f;ring

def zPoly(u:ℝ):ℝ:=43*u^6/2-65*u^5+135*u^4/2-250*u^3/3+
  195*u^2/2-175*u
def z(u:ℝ):ℝ:=zPoly u-zPoly 1+175*(log (1+u)-log 2)
def zD(u:ℝ):ℝ:=129*u^5-325*u^4+270*u^3-250*u^2+195*u-175+175/(1+u)
def zDD(u:ℝ):ℝ:=645*u^4-1300*u^3+810*u^2-500*u+195-175/(1+u)^2
theorem z_jet {u:ℝ}(hu: -1<u):
    HasDerivAt z (zD u) u ∧ HasDerivAt zD (zDD u) u:=by
  have N:1+u≠0:=by linarith
  have D:=(hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id' u)
  have L:HasDerivAt (fun t:ℝ=>log (1+t)) (1/(1+u)) u:=by
    convert D.log N using 1 <;>simp [Pi.add_apply]
  have P:=((((((hasDerivAt_pow 6 u).const_mul 43).div_const 2).sub
      ((hasDerivAt_pow 5 u).const_mul 65)).add
      (((hasDerivAt_pow 4 u).const_mul 135).div_const 2)).sub
      (((hasDerivAt_pow 3 u).const_mul 250).div_const 3)).add
      (((hasDerivAt_pow 2 u).const_mul 195).div_const 2) |>.sub
      ((hasDerivAt_id' u).const_mul 175)
  constructor
  · have J:=(P.sub_const (zPoly 1)).add ((L.sub_const (log 2)).const_mul 175)
    convert J using 1
    · rfl
    · unfold zD;norm_num;ring
  · have J:=((((((hasDerivAt_pow 5 u).const_mul 129).sub
      ((hasDerivAt_pow 4 u).const_mul 325)).add
      ((hasDerivAt_pow 3 u).const_mul 270)).sub
      ((hasDerivAt_pow 2 u).const_mul 250)).add
      ((hasDerivAt_id' u).const_mul 195)).sub_const 175 |>.add
      ((hasDerivAt_const u (175:ℝ)).div D N)
    convert J using 1
    · rfl
    · unfold zDD;simp [Pi.add_apply];ring

theorem actual_log_equation {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    op u (zD u) (zDD u)=srcLog u (aD u) (bD u):=by
  have P:1+u≠0:=by linarith [hu.1]
  have F:=(interior_f hu).ne'
  unfold op zD zDD srcLog PA PBq aD bD
  field_simp [P,hu.1.ne',F] <;>unfold f <;>ring

def c(u:ℝ):ℝ:=a u*b u+z u
def cD(u:ℝ):ℝ:=aD u*b u+a u*bD u+zD u
def cDD(u:ℝ):ℝ:=aDD u*b u+2*aD u*bD u+a u*bDD u+zDD u
theorem actual_c_jet {u:ℝ}(hu: -1<u):
    HasDerivAt c (cD u) u∧HasDerivAt cD (cDD u) u:=by
  have A:=a_jet hu
  have B:=b_jet u
  have Z:=z_jet hu
  constructor
  · exact (A.1.fun_mul B.1).add Z.1
  · convert ((A.2.fun_mul B.1).add (A.1.fun_mul B.2)).add Z.2 using 1
    · rfl
    · unfold cDD;ring
/-- Actual mixed coefficient of Eq3.21, using the independently
checked lower rows and log-variable differential identity. -/
theorem original_mixed_row {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    op u (cD u) (cDD u)-b u/(u*f u)=srcMix u (a u) (aD u):=by
  have A:op u (cD u) (cDD u)=
      op u (aD u) (aDD u)*b u+a u*op u (bD u) (bDD u)+
      2*aD u*bD u+op u (zD u) (zDD u):=by
    unfold op cD cDD;ring
  rw [A,(original_lower_rows hu).1,(original_lower_rows hu).2,actual_log_equation hu]
  unfold q0 src0 srcLog srcMix;ring
theorem horizon_unit_coefficients:
    a 1=0∧b 1=0∧c 1=0:=by
  have H:a 1=0:=by norm_num [a]
  have B:b 1=0:=by norm_num [b]
  refine ⟨H,B,?_⟩
  norm_num [c,H,B,z]
#print axioms original_lower_rows
#print axioms actual_log_equation
#print axioms actual_c_jet
#print axioms original_mixed_row
#print axioms horizon_unit_coefficients
end AdS5CFT4.Gauge.R4Kappa
