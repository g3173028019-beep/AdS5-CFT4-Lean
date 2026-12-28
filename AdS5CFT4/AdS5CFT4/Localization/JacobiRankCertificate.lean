import Mathlib
/-! # Independent all-rank Jacobi recurrence: finite coefficient certificate
The actual Jacobi numerator can be written as the Nth coefficient
of P^(N−2)V_N with a single real scalar denominator. After clearing
the exact radial Euler residual, it is an Euler total derivative in
the polynomial variable X. This finite certificate is independently
verified by real polynomial normalization; CAS exploration only
suggested it and no numerical rank samples are used in the theorem.
-/
noncomputable section
open Polynomial
namespace AdS5CFT4.Localization.JacobiRank

def P(t:ℝ):ℝ[X]:=(1+X)*(X+C (t^2))
def Pt(t:ℝ):ℝ[X]:=C (2*t)*(1+X)
def Ptt:ℝ[X]:=C 2*(1+X)

def A(N t:ℝ):ℝ:=t*(3*t^2+8*N*t-3)
def At(N t:ℝ):ℝ:=9*t^2+16*N*t-3
def Att(N t:ℝ):ℝ:=18*t+16*N
def B(N t:ℝ):ℝ:=t^2*(3*t^2-8*N*t-3)
def Bt(N t:ℝ):ℝ:=12*t^3-24*N*t^2-6*t
def Btt(N t:ℝ):ℝ:=36*t^2-48*N*t-6

def V(N t:ℝ):ℝ[X]:=C (N*(N-1)/2)*(1+X)^3*(C (A N t)*X+C (B N t))
def Vt(N t:ℝ):ℝ[X]:=C (N*(N-1)/2)*(1+X)^3*(C (At N t)*X+C (Bt N t))
def Vtt(N t:ℝ):ℝ[X]:=C (N*(N-1)/2)*(1+X)^3*(C (Att N t)*X+C (Btt N t))
def F1(N t:ℝ):ℝ[X]:=C (N-2)*Pt t*V N t+P t*Vt N t
def F2(N t:ℝ):ℝ[X]:=C ((N-2)*(N-3))*(Pt t)^2*V N t+
    C (2*(N-2))*P t*Pt t*Vt N t+C (N-2)*P t*Ptt*V N t+(P t)^2*Vtt N t

def q(t:ℝ):ℝ:=(t-1)^2*(t+1)^2
def deltaN(N t:ℝ):ℝ:=(t+1)+(2*N+1)*(t-1)
def R1(N t:ℝ):ℝ:=2*t*q t-2*t^2*(t-1)*(t+1)*deltaN N t
def R0(N t:ℝ):ℝ:=t^2*((deltaN N t)^2+(t+1)^2+(2*N+1)*(t-1)^2)-
    2*t*(t-1)*(t+1)*deltaN N t

def resid(N t:ℝ):ℝ[X]:=
    C (N*(N-1)*(t-1)^2)*(P t)^3*V (N+1) t-
      C (2*(N^2-1)*q t)*X*(P t)^2*V N t+
      C (N*(N+1)*q t*(t+1)^2)*X^2*P t*V (N-1) t-
      X*(C (q t*t^2)*F2 N t+C (R1 N t)*P t*F1 N t+C (R0 N t)*(P t)^2*V N t)

def u0(N t:ℝ):ℝ:=-N*t^5*(t-3)*(t-1)^2*(3*t+1)+8*N^2*t^6*(t-1)^2
def u1(N t:ℝ):ℝ:=-t^3*(t+1)*(6*t^5+25*t^4-24*t^3+30*t^2+10*t-15)+
   N*t^3*(t-1)*(41*t^4+48*t^3-2*t^2-32*t+9)-8*N^2*t^4*(t-1)^2*(5*t+3)
def u2(N t:ℝ):ℝ:=-t*(t+1)*(9*t^6-32*t^5+31*t^4+48*t^3+31*t^2-32*t+9)-
   N*t^2*(t-1)^2*(t+1)*(37*t^2+110*t+37)+56*N^2*t^3*(t-1)^2*(t+1)
def u3(N t:ℝ):ℝ:=(t+1)*(15*t^5-10*t^4-30*t^3+24*t^2-25*t-6)-
    N*t*(t-1)*(9*t^4-32*t^3-2*t^2+48*t+41)-8*N^2*t^2*(t-1)^2*(3*t+5)
def u4(N t:ℝ):ℝ:=N*(t-1)^2*(t+3)*(3*t-1)+8*N^2*t*(t-1)^2
def U(N t:ℝ):ℝ[X]:=C (N*t*(N-1)/2)*(1+X)^4*
   (C (u0 N t)+C (u1 N t)*X+C (u2 N t)*X^2+C (u3 N t)*X^3+C (u4 N t)*X^4)


def Y : ℝ[X] := 1+X
def Z (t:ℝ):ℝ[X]:=X+C (t^2)
def v (N t:ℝ):ℝ[X]:=C (A N t)*X+C (B N t)
def vt (N t:ℝ):ℝ[X]:=C (At N t)*X+C (Bt N t)
def vtt (N t:ℝ):ℝ[X]:=C (Att N t)*X+C (Btt N t)
def f1 (N t:ℝ):ℝ[X]:=C ((N-2)*2*t)*v N t+Z t*vt N t
def f2 (N t:ℝ):ℝ[X]:=C ((N-2)*(N-3)*4*t^2)*v N t+C (4*(N-2)*t)*Z t*vt N t+
    C (2*(N-2))*Z t*v N t+(Z t)^2*vtt N t
def u (N t:ℝ):ℝ[X]:=C (u0 N t)+C (u1 N t)*X+C (u2 N t)*X^2+C (u3 N t)*X^3+C (u4 N t)*X^4

def reducedR (N t:ℝ):ℝ[X]:=
  C (N*(N+1)*(t-1)^2)*Y^2*(Z t)^3*v (N+1) t-
  C (2*(N^2-1)*q t)*X*Y*(Z t)^2*v N t+
  C ((N+1)*(N-2)*q t*(t+1)^2)*X^2*Z t*v (N-1) t-
  X*Y*(C (q t*t^2)*f2 N t+C (R1 N t)*Z t*f1 N t+C (R0 N t)*(Z t)^2*v N t)

def reducedC (N t:ℝ):ℝ[X]:=
  C t*(C (N-3)*X*(Y+Z t)*u N t+Y*Z t*X*(u N t).derivative+
    C 4*Z t*X*u N t-C (N+1)*Y*Z t*u N t)

theorem resid_factor(N t:ℝ):resid N t=C (N*(N-1)/2)*Y^4*reducedR N t:=by
  apply Polynomial.funext
  intro x
  simp only [resid,F1,F2,P,Pt,Ptt,V,Vt,Vtt,reducedR,f1,f2,Y,Z,v,vt,vtt,eval_add,eval_sub,
    eval_mul,eval_C,eval_X,eval_one,eval_pow]
  ring

theorem cert_factor(N t:ℝ):
    C (N-3)*X*(P t).derivative*U N t+P t*X*(U N t).derivative-
      C (N+1)*P t*U N t=C (N*(N-1)/2)*Y^4*reducedC N t:=by
  apply Polynomial.funext
  intro x
  simp only [reducedC,U,P,Y,Z,u,derivative_add,derivative_mul,derivative_pow,
    derivative_C,derivative_one,derivative_X,zero_add,add_zero,zero_mul,mul_zero,one_mul,mul_one,
    eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_pow,eval_natCast]
  norm_num
  ring
def r_0(N t:ℝ):ℝ:=(N*(B (N+1) t)*(t)^6*((-1+t))^2*(1+N))
def c_0(N t:ℝ):ℝ:=(-1*(u0 N t)*(t)^3*(1+N))
theorem rc_0(N t:ℝ):r_0 N t=c_0 N t:=by
  simp only [r_0,c_0,A,At,Att,B,Bt,Btt,q,R1,R0,deltaN,u0,u1,u2,u3,u4]
  ring

def r_1(N t:ℝ):ℝ:=((-1*(B N t)*(t)^3*((-4*(R1 N t))+((R0 N t)*t)+(2*N*(R1 N t))+(18*(q t)*t)+(-18*N*(q t)*t)+(6*(q t)*t*(N)^2)))+(-1*(Bt N t)*(t)^4*((R1 N t)+(-8*(q t)*t)+(4*N*(q t)*t)))+(-1*(Btt N t)*(q t)*(t)^6)+(N*(A (N+1) t)*(t)^6*((-1+t))^2*(1+N))+(N*(B (N+1) t)*(t)^4*((-1+t))^2*(1+N)*(3+(2*(t)^2))))
def c_1(N t:ℝ):ℝ:=((-4*t*(u0 N t))+(-1*N*(u1 N t)*(t)^3))
theorem rc_1(N t:ℝ):r_1 N t=c_1 N t:=by
  simp only [r_1,c_1,A,At,Att,B,Bt,Btt,q,R1,R0,deltaN,u0,u1,u2,u3,u4]
  ring

def r_2(N t:ℝ):ℝ:=((-1*(A N t)*(t)^3*((-4*(R1 N t))+((R0 N t)*t)+(2*N*(R1 N t))+(18*(q t)*t)+(-18*N*(q t)*t)+(6*(q t)*t*(N)^2)))+(-1*(At N t)*(t)^4*((R1 N t)+(-8*(q t)*t)+(4*N*(q t)*t)))+(-1*(Att N t)*(q t)*(t)^6)+(-1*(B N t)*t*((-4*(R1 N t))+((R0 N t)*(t)^3)+(-8*(q t)*t)+(-4*(R1 N t)*(t)^2)+(2*N*(R1 N t))+(2*(R0 N t)*t)+(18*(q t)*(t)^3)+(-18*N*(q t)*(t)^3)+(2*N*(q t)*t)+(2*N*(R1 N t)*(t)^2)+(4*(q t)*t*(N)^2)+(6*(q t)*(N)^2*(t)^3)))+(-1*(Bt N t)*(t)^2*((2*(R1 N t))+((R1 N t)*(t)^2)+(-8*(q t)*t)+(-8*(q t)*(t)^3)+(4*N*(q t)*t)+(4*N*(q t)*(t)^3)))+(-1*(Btt N t)*(q t)*(t)^4*(2+(t)^2))+(N*(A (N+1) t)*(t)^4*((-1+t))^2*(1+N)*(3+(2*(t)^2)))+(N*(B (N+1) t)*(t)^2*((-1+t))^2*(1+N)*(3+(t)^4+(6*(t)^2)))+((B (N-1) t)*(q t)*(t)^2*((1+t))^2*(1+N)*(-2+N)))
def c_2(N t:ℝ):ℝ:=((t*(u0 N t)*(-3+N))+(t*(u1 N t)*(-3+(t)^2))+(-1*(u2 N t)*(t)^3*(-1+N)))
theorem rc_2(N t:ℝ):r_2 N t=c_2 N t:=by
  simp only [r_2,c_2,A,At,Att,B,Bt,Btt,q,R1,R0,deltaN,u0,u1,u2,u3,u4]
  ring

def r_3(N t:ℝ):ℝ:=(((B N t)*((-1*(R0 N t))+(2*(q t))+(-2*(q t)*(N)^2)+(-2*(R0 N t)*(t)^2)+(4*(R1 N t)*t)+(8*(q t)*(t)^2)+(-4*(q t)*(N)^2*(t)^2)+(-2*N*(q t)*(t)^2)+(-2*N*(R1 N t)*t)))+((Bt N t)*((-1*(R1 N t))+(-2*(R1 N t)*(t)^2)+(8*(q t)*(t)^3)+(-4*N*(q t)*(t)^3)))+(-1*(A N t)*t*((-4*(R1 N t))+((R0 N t)*(t)^3)+(-8*(q t)*t)+(-4*(R1 N t)*(t)^2)+(2*N*(R1 N t))+(2*(R0 N t)*t)+(18*(q t)*(t)^3)+(-18*N*(q t)*(t)^3)+(2*N*(q t)*t)+(2*N*(R1 N t)*(t)^2)+(4*(q t)*t*(N)^2)+(6*(q t)*(N)^2*(t)^3)))+(-1*(At N t)*(t)^2*((2*(R1 N t))+((R1 N t)*(t)^2)+(-8*(q t)*t)+(-8*(q t)*(t)^3)+(4*N*(q t)*t)+(4*N*(q t)*(t)^3)))+(-1*(Att N t)*(q t)*(t)^4*(2+(t)^2))+(-1*(Btt N t)*(q t)*(t)^2*(1+(2*(t)^2)))+(N*(B (N+1) t)*((-1+t))^2*(1+N)*(1+(3*(t)^4)+(6*(t)^2)))+((B (N-1) t)*(q t)*((1+t))^2*(1+N)*(-2+N))+(N*(A (N+1) t)*(t)^2*((-1+t))^2*(1+N)*(3+(t)^4+(6*(t)^2)))+((A (N-1) t)*(q t)*(t)^2*((1+t))^2*(1+N)*(-2+N)))
def c_3(N t:ℝ):ℝ:=((t*(u1 N t)*(-2+N))+(-1*(u3 N t)*(t)^3*(-2+N))+(2*t*(u2 N t)*(1+t)*(-1+t)))
theorem rc_3(N t:ℝ):r_3 N t=c_3 N t:=by
  simp only [r_3,c_3,A,At,Att,B,Bt,Btt,q,R1,R0,deltaN,u0,u1,u2,u3,u4]
  ring

def r_4(N t:ℝ):ℝ:=(((A N t)*((-1*(R0 N t))+(2*(q t))+(-2*(q t)*(N)^2)+(-2*(R0 N t)*(t)^2)+(4*(R1 N t)*t)+(8*(q t)*(t)^2)+(-4*(q t)*(N)^2*(t)^2)+(-2*N*(q t)*(t)^2)+(-2*N*(R1 N t)*t)))+((At N t)*((-1*(R1 N t))+(-2*(R1 N t)*(t)^2)+(8*(q t)*(t)^3)+(-4*N*(q t)*(t)^3)))+((B N t)*((-1*(R0 N t))+(2*(q t))+(-2*(q t)*(N)^2)))+(-1*(Bt N t)*(R1 N t))+(-1*(Btt N t)*(q t)*(t)^2)+(-1*(Att N t)*(q t)*(t)^2*(1+(2*(t)^2)))+(N*(A (N+1) t)*((-1+t))^2*(1+N)*(1+(3*(t)^4)+(6*(t)^2)))+(N*(B (N+1) t)*((-1+t))^2*(1+N)*(2+(3*(t)^2)))+((A (N-1) t)*(q t)*((1+t))^2*(1+N)*(-2+N)))
def c_4(N t:ℝ):ℝ:=((t*(u2 N t)*(-1+N))+(t*(u3 N t)*(-1+(3*(t)^2)))+(-1*(u4 N t)*(t)^3*(-3+N)))
theorem rc_4(N t:ℝ):r_4 N t=c_4 N t:=by
  simp only [r_4,c_4,A,At,Att,B,Bt,Btt,q,R1,R0,deltaN,u0,u1,u2,u3,u4]
  ring

def r_5(N t:ℝ):ℝ:=(((A N t)*((-1*(R0 N t))+(2*(q t))+(-2*(q t)*(N)^2)))+(-1*(At N t)*(R1 N t))+(-1*(Att N t)*(q t)*(t)^2)+(N*(B (N+1) t)*((-1+t))^2*(1+N))+(N*(A (N+1) t)*((-1+t))^2*(1+N)*(2+(3*(t)^2))))
def c_5(N t:ℝ):ℝ:=((4*(u4 N t)*(t)^3)+(N*t*(u3 N t)))
theorem rc_5(N t:ℝ):r_5 N t=c_5 N t:=by
  simp only [r_5,c_5,A,At,Att,B,Bt,Btt,q,R1,R0,deltaN,u0,u1,u2,u3,u4]
  ring

def r_6(N t:ℝ):ℝ:=(N*(A (N+1) t)*((-1+t))^2*(1+N))
def c_6(N t:ℝ):ℝ:=(t*(u4 N t)*(1+N))
theorem rc_6(N t:ℝ):r_6 N t=c_6 N t:=by
  simp only [r_6,c_6,A,At,Att,B,Bt,Btt,q,R1,R0,deltaN,u0,u1,u2,u3,u4]
  ring

theorem reduced_R_coeff(N t:ℝ):reducedR N t=C (r_0 N t)*X^0+C (r_1 N t)*X^1+C (r_2 N t)*X^2+C (r_3 N t)*X^3+C (r_4 N t)*X^4+C (r_5 N t)*X^5+C (r_6 N t)*X^6:=by
  apply Polynomial.funext
  intro x
  simp only [reducedR,Y,Z,v,vt,vtt,f1,f2,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_one,eval_X,r_0,r_1,r_2,r_3,r_4,r_5,r_6]
  ring
theorem reduced_C_coeff(N t:ℝ):reducedC N t=C (c_0 N t)*X^0+C (c_1 N t)*X^1+C (c_2 N t)*X^2+C (c_3 N t)*X^3+C (c_4 N t)*X^4+C (c_5 N t)*X^5+C (c_6 N t)*X^6:=by
  apply Polynomial.funext
  intro x
  simp only [reducedC,Y,Z,u,derivative_add,derivative_mul,derivative_pow,derivative_C,derivative_X,zero_add,add_zero,zero_mul,mul_zero,one_mul,mul_one,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_one,eval_X,eval_natCast,c_0,c_1,c_2,c_3,c_4,c_5,c_6]
  norm_num
  ring

theorem certificate(N t:ℝ):resid N t=
    C (N-3)*X*(P t).derivative*U N t+P t*X*(U N t).derivative-
    C (N+1)*P t*U N t:=by
  rw [resid_factor,cert_factor,reduced_R_coeff,reduced_C_coeff,rc_0,rc_1,rc_2,rc_3,rc_4,rc_5,rc_6]
#print axioms certificate
end AdS5CFT4.Localization.JacobiRank
