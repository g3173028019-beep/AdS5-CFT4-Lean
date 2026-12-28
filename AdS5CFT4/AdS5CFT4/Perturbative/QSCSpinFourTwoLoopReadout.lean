import AdS5CFT4.Perturbative.QSCSpinFourTwoLoopBaxter
import AdS5CFT4.Perturbative.TwistTwoGaugeTwoLoop
/-! # Actual L=2,S=4 independent two-loop anomalous dimension
Source spectral readout arXiv:0810.0691 (2.7)--(2.8), through g⁴.
Use literal complex logarithmic derivatives (no branch cut assertion),
and actual coupling derivative of the corrected monic polynomial.
The independent diagrammatic harmonic-sum coefficient is compared only
after solving the long-range Baxter packet and computing its derivatives. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Complex

def Q4second(u:ℂ):ℂ:=12*u^2-13/7
def Q4third(u:ℂ):ℂ:=24*u
def Q4nextPrime(u:ℂ):ℂ:= -768/49*u

theorem next_prime(u:ℂ):HasDerivAt Q4next (Q4nextPrime u) u:=by
  unfold Q4next Q4nextPrime nextQuartic
  have H:=((hasDerivAt_pow 2 u).const_mul (-384/49:ℂ)).add_const (60/49)
  convert H using 1
  ring

theorem prime_derivative(u:ℂ):HasDerivAt Q4prime (Q4second u) u:=by
  unfold Q4prime Q4second
  have H:=((hasDerivAt_pow 3 u).const_mul (4:ℂ)).sub ((hasDerivAt_id' u).const_mul (13/7:ℂ))
  convert H using 1
  · funext x;simp only [Pi.sub_apply];ring
  · ring

theorem second_derivative(u:ℂ):HasDerivAt Q4second (Q4third u) u:=by
  unfold Q4second Q4third
  convert ((hasDerivAt_pow 2 u).const_mul (12:ℂ)).sub_const (13/7) using 1
  ring

def logD1(u:ℂ):ℂ:=Q4prime u/Q4 u
def logD2(u:ℂ):ℂ:=Q4second u/Q4 u-(logD1 u)^2
def logD3(u:ℂ):ℂ:=Q4third u/Q4 u-
    3*Q4second u*Q4prime u/Q4 u^2+2*(Q4prime u)^3/Q4 u^3

theorem logD1_jet {u:ℂ}(N:Q4 u≠0):HasDerivAt logD1 (logD2 u) u:=by
  unfold logD2 logD1
  convert (prime_derivative u).div (Q4_HasDerivAt u) N using 1
  field_simp [N] <;>ring

theorem logD2_jet {u:ℂ}(N:Q4 u≠0):HasDerivAt logD2 (logD3 u) u:=by
  unfold logD2 logD3
  convert ((second_derivative u).div (Q4_HasDerivAt u) N).sub ((logD1_jet N).pow 2) using 1
  unfold logD2 logD1
  norm_num
  field_simp [N] <;>ring

def packetPrime(t u:ℂ):ℂ:=Q4prime u+t*Q4nextPrime u
def packetLD(t u:ℂ):ℂ:=packetPrime t u/Q4packet t u
def mixedLD(u:ℂ):ℂ:=Q4nextPrime u/Q4 u-Q4next u*Q4prime u/Q4 u^2

theorem packet_u_jet(t u:ℂ):HasDerivAt (Q4packet t) (packetPrime t u) u:=by
  unfold Q4packet packetPrime
  exact (Q4_HasDerivAt u).add ((next_prime u).const_mul t)

theorem packet_t_jet {u:ℂ}(N:Q4 u≠0):HasDerivAt (fun t:ℂ=>packetLD t u) (mixedLD u) 0:=by
  have A:HasDerivAt (fun t:ℂ=>packetPrime t u) (Q4nextPrime u) 0:=by
    unfold packetPrime
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (Q4nextPrime u)).const_add (Q4prime u)
  have B:HasDerivAt (fun t:ℂ=>Q4packet t u) (Q4next u) 0:=by
    unfold Q4packet
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (Q4next u)).const_add (Q4 u)
  have K:Q4packet 0 u≠0:=by simpa [Q4packet] using N
  unfold packetLD mixedLD
  convert A.div B K using 1
  simp [packetPrime,Q4packet]
  field_simp [N] <;>ring

def spectralFour:ℂ:=I*(logD3 (I/2)-logD3 (-I/2))+
  2*I*(mixedLD (I/2)-mixedLD (-I/2))

theorem actual_two_loop_readout:spectralFour= -1850/27:=by
  unfold spectralFour logD3 mixedLD
  rw [at_plus,at_minus,prime_plus,prime_minus]
  unfold Q4next Q4nextPrime nextQuartic Q4second Q4third
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four]
  ring

theorem gauge_spinFour_match:(TwistTwo.gammaTwo 4:ℂ)=spectralFour:=by
  rw [actual_two_loop_readout]
  norm_num [TwistTwo.gammaTwo,TwistTwo.hsum,TwistTwo.alt,TwistTwo.nested,TwistTwo.H,
    TwistTwo.pos,TwistTwo.chi,Finset.sum_range_succ]

theorem gauge_full_two_loop (g:ℝ):TwistTwo.gammaThroughTwo g 4=(50/3)*g^2-(1850/27)*g^4:=by
  norm_num [TwistTwo.gammaThroughTwo,TwistTwo.gammaTwo,TwistTwo.hsum,TwistTwo.alt,TwistTwo.nested,
    TwistTwo.H,TwistTwo.pos,TwistTwo.chi,Finset.sum_range_succ]
  <;>ring

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.logD2_jet
#print axioms AdS5CFT4.Perturbative.QSC.packet_t_jet
#print axioms AdS5CFT4.Perturbative.QSC.gauge_spinFour_match
