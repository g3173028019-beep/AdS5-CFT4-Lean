import AdS5CFT4.Localization.SusyRenyiHeat
import AdS5CFT4.Localization.SusyRenyiThermodynamics
import AdS5CFT4.Moduli.RenyiRebuiltFreeModes
/-! # Selected periodic free-field branch versus independent gravity
Charged complex scalar and Weyl effective-action differences from
the actual positive winding sums. The finite multiplet consists
of three complex scalars with ν_i=(q−1)u_i and four Weyl fields
with Spin(6) weights (+++),(+−−),(−+−),(−−+), each divided by 2.
The neutral Maxwell/gauge contribution and edge correction are
the prior independently evaluated oscillator input.
For the literal periodic free-field branch we require 0<q≤1 so
no holonomy crosses the Bernoulli branch boundaries. The
gravitational BPS branch exists at any q>0; do not silently
extend the free polynomial to arbitrary real holonomy or finite
interacting λ.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SusyRenyiFreeField
open SusyRenyiHeat SusyRenyiHyperbolic SusyRenyiThermodynamics

def A(β:ℝ)(n:ℕ):ℝ:=(((n:ℝ)+1)*β)^2/4
def bmode(β ν:ℝ)(n:ℕ):ℝ:=
  -β/(8*π^2)*cos (2*π*((n:ℝ)+1)*ν)*(∫t in Ioi (0:ℝ),proper3 (A β n) t)
def fmode(β ν:ℝ)(n:ℕ):ℝ:=
  β/(8*π^2)*cos (2*π*((n:ℝ)+1)*(ν+1/2))*
    ((∫t in Ioi (0:ℝ),proper3 (A β n) t)+(1/2)*(∫t in Ioi (0:ℝ),proper2 (A β n) t))
def boson(q ν:ℝ):ℝ:=∑'n:ℕ,bmode (2*π*q) ν n
def fermion(q ν:ℝ):ℝ:=∑'n:ℕ,fmode (2*π*q) ν n

theorem winding_pos{β:ℝ}(B:0<β)(n:ℕ):0<A β n:=by unfold A;positivity
theorem bmode_exact{β:ℝ}(B:0<β)(ν:ℝ)(n:ℕ):bmode β ν n=(-2/(π^2*β^3))*mode4 ν n:=by
  unfold bmode mode4
  rw [proper3_integral (winding_pos B n)]
  unfold A
  field_simp [B.ne',pi_ne_zero,show (n:ℝ)+1≠0 by positivity] <;>ring
theorem fmode_exact{β:ℝ}(B:0<β)(ν:ℝ)(n:ℕ):
    fmode β ν n=2/(π^2*β^3)*mode4 (ν+1/2) n+1/(4*π^2*β)*mode2 (ν+1/2) n:=by
  unfold fmode mode4 mode2
  rw [proper3_integral (winding_pos B n),proper2_integral (winding_pos B n)]
  unfold A
  field_simp [B.ne',pi_ne_zero,show (n:ℝ)+1≠0 by positivity] <;>ring

theorem b_periodic(ν:ℝ)(n:ℕ):mode4 ν n=mode4 (ν+1) n:=by
  unfold mode4
  rw [show 2*π*((n:ℝ)+1)*(ν+1)=2*π*((n:ℝ)+1)*ν+((n+1:ℕ):ℝ)*(2*π) by push_cast;ring,cos_add_nat_mul_two_pi]
theorem boson_eval{q ν:ℝ}(Q:0<q)(N:ν∈Icc (-1) 0):
    boson q ν=B4 (ν+1)/(12*π*q^3):=by
  have H:ν+1∈Icc (0:ℝ) 1:=⟨by linarith [N.1],by linarith [N.2]⟩
  have B:0<2*π*q:=by positivity
  unfold boson
  have E:(fun n:ℕ ↦bmode (2*π*q) ν n)=(fun n ↦(-2/(π^2*(2*π*q)^3))*mode4 (ν+1) n):=by
    funext n;rw [bmode_exact B,b_periodic ν n]
  rw [E]
  rw [tsum_mul_left,(sum4 H).tsum_eq]
  field_simp [pi_ne_zero,Q.ne'] <;>ring
theorem fermion_eval{q ν:ℝ}(Q:0<q)(N:ν∈Icc (-(1/2)) (1/2)):
    fermion q ν= -B4 (ν+1/2)/(12*π*q^3)+B2 (ν+1/2)/(8*π*q):=by
  have H:ν+1/2∈Icc (0:ℝ) 1:=⟨by linarith [N.1],by linarith [N.2]⟩
  have B:0<2*π*q:=by positivity
  have J:=((sum4 H).mul_left (2/(π^2*(2*π*q)^3))).add ((sum2 H).mul_left (1/(4*π^2*(2*π*q))))
  simp only [←fmode_exact B] at J
  unfold fermion;rw [J.tsum_eq]
  field_simp [pi_ne_zero,Q.ne'] <;>ring

def deltaB(q ν:ℝ):ℝ:=2*π*(boson q ν-boson q 0)/(q-1)
def deltaF(q ν:ℝ):ℝ:=2*π*(fermion q ν-fermion q 0)/(q-1)
theorem scalar_shift{q ν:ℝ}(Q:0<q)(D:q≠1)(N:ν∈Icc (-1) 0):
    deltaB q ν=ν^2*(ν+1)^2/(6*(q-1)*q^3):=by
  unfold deltaB;rw [boson_eval Q N,boson_eval Q (by constructor <;>norm_num)]
  unfold B4;field_simp [pi_ne_zero,Q.ne',sub_ne_zero.mpr D] <;>ring
theorem fermion_shift{q ν:ℝ}(Q:0<q)(D:q≠1)(N:ν∈Icc (-(1/2)) (1/2)):
    deltaF q ν=ν^2*(-2*ν^2+3*q^2+1)/(12*(q-1)*q^3):=by
  unfold deltaF;rw [fermion_eval Q N,fermion_eval Q (by constructor <;>norm_num)]
  unfold B4 B2;field_simp [pi_ne_zero,Q.ne',sub_ne_zero.mpr D] <;>ring

def v(q u:ℝ):ℝ:=(q-1)*u
def fp(w:Weights)(q:ℝ):ℝ:=(v q w.a+v q w.b+v q w.c)/2
def fa(w:Weights)(q:ℝ):ℝ:=(v q w.a-v q w.b-v q w.c)/2
def fb(w:Weights)(q:ℝ):ℝ:=(-v q w.a+v q w.b-v q w.c)/2
def fc(w:Weights)(q:ℝ):ℝ:=(-v q w.a-v q w.b+v q w.c)/2
def measured(w:Weights)(q:ℝ):ℝ:=
  AdS5CFT4.Moduli.RenyiRebuilt.edgeRestored q+
  deltaB q (v q w.a)+deltaB q (v q w.b)+deltaB q (v q w.c)+
  deltaF q (fp w q)+deltaF q (fa w q)+deltaF q (fb w q)+deltaF q (fc w q)
theorem v_bound{q u:ℝ}(Q:0<q)(T:q≤1)(U0:0≤u)(U1:u≤1):v q u∈Icc (-1) 0:=by
  constructor
  · unfold v
    have H:0≤q*u:=mul_nonneg Q.le U0
    linarith
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr T) U0
theorem w_bound(w:Weights)(q:ℝ):v q w.a+v q w.b+v q w.c=q-1:=by
  unfold v;linear_combination (q-1)*w.total
theorem all_holonomies{q:ℝ}(Q:0<q)(T:q≤1)(w:Weights):
    v q w.a∈Icc (-1) 0 ∧ v q w.b∈Icc (-1) 0 ∧ v q w.c∈Icc (-1) 0 ∧
    fp w q∈Icc (-(1/2)) (1/2) ∧ fa w q∈Icc (-(1/2)) (1/2) ∧
    fb w q∈Icc (-(1/2)) (1/2) ∧ fc w q∈Icc (-(1/2)) (1/2):=by
  have A:=v_bound Q T w.a0 (by linarith [w.total,w.b0,w.c0])
  have B:=v_bound Q T w.b0 (by linarith [w.total,w.a0,w.c0])
  have C:=v_bound Q T w.c0 (by linarith [w.total,w.a0,w.b0])
  have E:=w_bound w q
  refine ⟨A,B,C,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    simp only [fp,fa,fb,fc] <;>linarith [A.2,B.2,C.2]

theorem actual_free_bulk{q:ℝ}(Q:0<q)(T:q<1)(w:Weights):
    measured w q=integrated w q:=by
  have D:=T.ne
  obtain ⟨A,B,C,P,I,J,K⟩:=all_holonomies Q T.le w
  unfold measured
  rw [scalar_shift Q D A,scalar_shift Q D B,scalar_shift Q D C,
    fermion_shift Q D P,fermion_shift Q D I,fermion_shift Q D J,fermion_shift Q D K,actual_firstLaw Q]
  unfold fp fa fb fc v AdS5CFT4.Moduli.RenyiRebuilt.edgeRestored
    AdS5CFT4.Moduli.RenyiRebuilt.propagating ratio X x
  have E:w.c=1-w.a-w.b:=by linarith [w.total]
  rw [E]
  field_simp [Q.ne',sub_ne_zero.mpr D] <;>ring

#print axioms boson_eval
#print axioms fermion_eval
#print axioms actual_free_bulk
end AdS5CFT4.Localization.SusyRenyiFreeField
