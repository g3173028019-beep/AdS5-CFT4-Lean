import AdS5CFT4.Moduli.RGDiskCartGreen
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Actual six-dimensional Laplacian of the disk Green result,
using the two physical squared radii S and T in ℝ²×ℝ⁴.
The simplification Δ²=n²+4AT makes every derivative of the true
radical kernel explicit, including mixed derivatives. A is the
disk radius SQUARED. Work on A>0,T>0, away from the source. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.Harmonic
open Real
def N(A S T:ℝ):ℝ:=A-S-T
def M(A S T:ℝ):ℝ:=A+S+T
def J(A S T:ℝ):ℝ:=A-S+T
def delta(A S T:ℝ):ℝ:=sqrt ((N A S T)^2+4*A*T)
def H(A S T:ℝ):ℝ:=(1+N A S T/delta A S T)/(2*A*T)
def HS(A S T:ℝ):ℝ:= -2/(delta A S T)^3
def HT(A S T:ℝ):ℝ:= -H A S T/T-J A S T/(T*(delta A S T)^3)
def HSS(A S T:ℝ):ℝ:= -6*N A S T/(delta A S T)^5
def HST(A S T:ℝ):ℝ:=6*M A S T/(delta A S T)^5
def HTT(A S T:ℝ):ℝ:= -HT A S T/T+H A S T/T^2-1/(T*(delta A S T)^3)+
    J A S T/(T^2*(delta A S T)^3)+3*J A S T*M A S T/(T*(delta A S T)^5)
theorem square_delta {A S T:ℝ}(Ap:0<A)(Tp:0<T):
    delta A S T^2=(N A S T)^2+4*A*T:=sq_sqrt (by positivity)
theorem delta_pos {A S T:ℝ}(Ap:0<A)(Tp:0<T):0<delta A S T:=by unfold delta;positivity
theorem disk_formula {a u w:ℝ}(ap:0<a)(up:0≤u)(wp:0<w):
    diskGreen a u w=H (a^2) (u^2) (w^2):=by
  rw [exact_disk_green ap up wp]
  unfold H N delta
  rw [show (a^2+u^2+w^2)^2-4*a^2*u^2=(a^2-u^2-w^2)^2+4*a^2*w^2 by ring]
  rfl
theorem deltaS {A S T:ℝ}(Ap:0<A)(Tp:0<T):
    HasDerivAt (fun x=>delta A x T) (-N A S T/delta A S T) S:=by
  have nn:HasDerivAt (fun x=>N A x T) (-1) S:=by unfold N;simpa using (((hasDerivAt_id S).const_sub A).sub_const T)
  unfold delta
  apply ((((nn.pow 2).add_const (4*A*T)).sqrt (show (N A S T)^2+4*A*T≠0 by positivity))).congr_deriv
  change (2*N A S T^1*(-1))/(2*delta A S T)= -N A S T/delta A S T
  field_simp [show delta A S T≠0 from (delta_pos Ap Tp).ne'] <;>ring
theorem deltaT {A S T:ℝ}(Ap:0<A)(Tp:0<T):
    HasDerivAt (delta A S) (M A S T/delta A S T) T:=by
  have nn:HasDerivAt (N A S) (-1) T:=by unfold N;simpa using (hasDerivAt_id T).const_sub (A-S)
  unfold delta
  apply ((((nn.pow 2).add ((hasDerivAt_id T).const_mul (4*A))).sqrt (show (N A S T)^2+4*A*T≠0 by positivity))).congr_deriv
  change (2*N A S T^1*(-1)+4*A*1)/(2*delta A S T)= M A S T/delta A S T
  field_simp [show delta A S T≠0 from (delta_pos Ap Tp).ne'];unfold N M;ring
theorem derivative_S {A S T:ℝ}(Ap:0<A)(Tp:0<T):HasDerivAt (fun x=>H A x T) (HS A S T) S:=by
  have nd:0<delta A S T:=delta_pos Ap Tp
  have nn:HasDerivAt (fun x=>N A x T) (-1) S:=by unfold N;simpa using (((hasDerivAt_id S).const_sub A).sub_const T)
  unfold H
  apply ((((nn.div (deltaS Ap Tp) nd.ne').const_add 1).div_const (2*A*T))).congr_deriv
  unfold HS;field_simp [Ap.ne',Tp.ne',nd.ne']
  linear_combination -(square_delta Ap Tp)
theorem derivative_T {A S T:ℝ}(Ap:0<A)(Tp:0<T):HasDerivAt (H A S) (HT A S T) T:=by
  have nd:0<delta A S T:=delta_pos Ap Tp
  have nn:HasDerivAt (N A S) (-1) T:=by unfold N;simpa using (hasDerivAt_id T).const_sub (A-S)
  unfold H
  apply (((nn.div (deltaT Ap Tp) nd.ne').const_add 1).div
    ((hasDerivAt_id T).const_mul (2*A)) (mul_ne_zero (mul_ne_zero (by norm_num) Ap.ne') Tp.ne')).congr_deriv
  unfold HT H;simp only [Pi.div_apply,id_eq];field_simp [Ap.ne',Tp.ne',nd.ne']
  have id:delta A S T^2+N A S T*M A S T=2*A*J A S T:=by
    rw [square_delta Ap Tp];unfold N M J;ring
  linear_combination -T*id
theorem derivative_SS {A S T:ℝ}(Ap:0<A)(Tp:0<T):HasDerivAt (fun x=>HS A x T) (HSS A S T) S:=by
  have nd:=delta_pos Ap (S:=S) Tp
  unfold HS
  apply ((hasDerivAt_const S (-2:ℝ)).div ((deltaS Ap Tp).pow 3) (pow_ne_zero _ nd.ne')).congr_deriv
  unfold HSS;simp only [Pi.pow_apply];field_simp [nd.ne'] <;>ring
theorem derivative_ST {A S T:ℝ}(Ap:0<A)(Tp:0<T):HasDerivAt (HS A S) (HST A S T) T:=by
  have nd:=delta_pos Ap (S:=S) Tp
  unfold HS
  apply ((hasDerivAt_const T (-2:ℝ)).div ((deltaT Ap Tp).pow 3) (pow_ne_zero _ nd.ne')).congr_deriv
  unfold HST;simp only [Pi.pow_apply];field_simp [nd.ne'] <;>ring
theorem derivative_TS {A S T:ℝ}(Ap:0<A)(Tp:0<T):HasDerivAt (fun x=>HT A x T) (HST A S T) S:=by
  have nd:=delta_pos Ap (S:=S) Tp
  have jj:HasDerivAt (fun s=>J A s T) (-1) S:=by unfold J;simpa using (((hasDerivAt_id S).const_sub A).add_const T)
  unfold HT
  apply ((((derivative_S Ap Tp).neg.div_const T).sub
    (jj.div (((deltaS Ap Tp).pow 3).const_mul T) (mul_ne_zero Tp.ne' (pow_ne_zero _ nd.ne'))))).congr_deriv
  unfold HS HST;simp only [Pi.pow_apply,Pi.neg_apply];field_simp [nd.ne',Tp.ne']
  have id:delta A S T^2-J A S T*N A S T=2*T*M A S T:=by rw [square_delta Ap Tp];unfold J N M;ring
  linear_combination 3*delta A S T^2*id
theorem derivative_TT {A S T:ℝ}(Ap:0<A)(Tp:0<T):HasDerivAt (HT A S) (HTT A S T) T:=by
  have nd:=delta_pos Ap (S:=S) Tp
  have jj:HasDerivAt (J A S) 1 T:=by unfold J;simpa using (hasDerivAt_id T).const_add (A-S)
  unfold HT
  apply (((((derivative_T Ap Tp).neg.div (hasDerivAt_id T) Tp.ne').sub
    (jj.div ((hasDerivAt_id T).fun_mul ((deltaT Ap Tp).pow 3)) (mul_ne_zero Tp.ne' (pow_ne_zero _ nd.ne')))))).congr_deriv
  unfold HTT HT;simp only [Pi.neg_apply,Pi.pow_apply,id_eq];field_simp [Tp.ne',nd.ne'] <;>ring
theorem radial_laplacian {A S T:ℝ}(Ap:0<A)(Tp:0<T):
    4*S*HSS A S T+4*HS A S T+4*T*HTT A S T+8*HT A S T=0:=by
  have nd:=delta_pos Ap (S:=S) Tp
  have e:J A S T*M A S T-2*S*N A S T=delta A S T^2:=by
    rw [square_delta Ap Tp];unfold J M N;ring
  unfold HSS HS HTT HT
  field_simp [Tp.ne',nd.ne']
  linear_combination 12*T*e
#print axioms disk_formula
#print axioms derivative_S
#print axioms derivative_T
#print axioms derivative_TS
#print axioms derivative_TT
#print axioms radial_laplacian
end AdS5CFT4.Moduli.RGWall.Disk.Harmonic
