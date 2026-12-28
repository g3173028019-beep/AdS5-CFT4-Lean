import AdS5CFT4.Perturbative.QSCSpinFourThreeLoopBaxter
import AdS5CFT4.Perturbative.QSCSpinFourLogFive
import AdS5CFT4.Perturbative.QSCSpinFourMixedThree
/-! # Actual S=4 three-loop Baxter spectral coefficient
The physical expansion of (2.8) of arXiv:0810.0691 uses 2 times
the second coupling correction of the logarithmic derivative, the
third derivative of Q₁/Q₀ and the fifth leading log derivative /6.
We prove a true punctured coupling limit for the corrected packet;
the other derivatives are actual previously established jets. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Complex Filter
open scoped Topology

def Q4thirdPrime(u:ℂ):ℂ:=14740/1029*u

theorem third_prime(u:ℂ):HasDerivAt Q4thirdOrder (Q4thirdPrime u) u:=by
  unfold Q4thirdOrder nextQuartic Q4thirdPrime
  convert ((hasDerivAt_pow 2 u).const_mul (7370/1029:ℂ)).add_const (7990/1029) using 1
  ring

def Q4packetThree(t u:ℂ):ℂ:=Q4packet t u+t^2*Q4thirdOrder u
def primePacketThree(t u:ℂ):ℂ:=packetPrime t u+t^2*Q4thirdPrime u
def ldPacketThree(t u:ℂ):ℂ:=primePacketThree t u/Q4packetThree t u

theorem packet_three_u_jet(t u:ℂ):HasDerivAt (Q4packetThree t) (primePacketThree t u) u:=by
  unfold Q4packetThree primePacketThree
  exact (packet_u_jet t u).add ((third_prime u).const_mul (t^2))

def mixedLDtwo(u:ℂ):ℂ:=(Q4thirdPrime u-logD1 u*Q4thirdOrder u-mixedLD u*Q4next u)/Q4 u
def couplingRegular(u t:ℂ):ℂ:=(Q4thirdPrime u-logD1 u*Q4thirdOrder u-
    mixedLD u*Q4next u-t*mixedLD u*Q4thirdOrder u)/Q4packetThree t u

theorem coupling_second_exact {t u:ℂ}(U:Q4 u≠0)(T:t≠0)(N:Q4packetThree t u≠0):
    (ldPacketThree t u-logD1 u-t*mixedLD u)/t^2=couplingRegular u t:=by
  unfold ldPacketThree couplingRegular
  field_simp [T,N]
  unfold primePacketThree packetPrime Q4packetThree Q4packet logD1 mixedLD
  field_simp [U] <;>ring

theorem coupling_second_limit {u:ℂ}(U:Q4 u≠0):
    Tendsto (fun t:ℂ=>(ldPacketThree t u-logD1 u-t*mixedLD u)/t^2) (𝓝[≠] 0) (𝓝 (mixedLDtwo u)):=by
  have S:Q4packetThree 0 u=Q4 u:=by simp [Q4packetThree,Q4packet]
  have N:Q4packetThree 0 u≠0:=by rwa [S]
  have D:Continuous (fun t:ℂ=>Q4packetThree t u):=by unfold Q4packetThree Q4packet;fun_prop
  have C:ContinuousAt (couplingRegular u) 0:=by
    unfold couplingRegular
    exact (by fun_prop : ContinuousAt (fun t:ℂ=>Q4thirdPrime u-logD1 u*Q4thirdOrder u-
        mixedLD u*Q4next u-t*mixedLD u*Q4thirdOrder u) 0).div D.continuousAt N
  have E:couplingRegular u 0=mixedLDtwo u:=by simp [couplingRegular,mixedLDtwo,S]
  have H:Tendsto (couplingRegular u) (𝓝[≠] (0:ℂ)) (𝓝 (couplingRegular u 0)):=
    C.tendsto.mono_left nhdsWithin_le_nhds
  rw [E] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin,(D.continuousAt.eventually_ne N).filter_mono nhdsWithin_le_nhds] with t T K
  exact (coupling_second_exact U T K).symm

theorem logFive_plus:logD5 (I/2)=(169625/324)*I:=by
  unfold logD5
  rw [at_plus,prime_plus]
  unfold Q4second Q4third Q4fourth
  ring_nf
  have I5:I^5=I:=by rw [show (5:ℕ)=4+1 by decide,pow_add,I_pow_four,pow_one,one_mul]
  simp only [I_sq,I_pow_three,I_pow_four,I5]
  ring

theorem logFive_minus:logD5 (-I/2)= -(169625/324)*I:=by
  unfold logD5
  rw [at_minus,prime_minus]
  unfold Q4second Q4third Q4fourth
  ring_nf
  have I5:I^5=I:=by rw [show (5:ℕ)=4+1 by decide,pow_add,I_pow_four,pow_one,one_mul]
  simp only [I_sq,I_pow_three,I_pow_four,I5]
  ring

theorem ratioThree_plus:ratioD3 (I/2)= -(8225/36)*I:=by
  unfold ratioD3 ratioD2 ratioD1 ratioD0 Q4next Q4nextPrime Q4nextSecond nextQuartic
  rw [at_plus,prime_plus]
  unfold Q4second Q4third
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four,show I^5=I by rw [show (5:ℕ)=4+1 by decide,pow_add,I_pow_four,pow_one,one_mul]]
  ring

theorem ratioThree_minus:ratioD3 (-I/2)=(8225/36)*I:=by
  unfold ratioD3 ratioD2 ratioD1 ratioD0 Q4next Q4nextPrime Q4nextSecond nextQuartic
  rw [at_minus,prime_minus]
  unfold Q4second Q4third
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four,show I^5=I by rw [show (5:ℕ)=4+1 by decide,pow_add,I_pow_four,pow_one,one_mul]]
  ring

theorem mixedTwo_plus:mixedLDtwo (I/2)= -(23125/432)*I:=by
  unfold mixedLDtwo mixedLD logD1 Q4thirdPrime Q4thirdOrder Q4next Q4nextPrime nextQuartic
  rw [at_plus,prime_plus]
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four,show I^5=I by rw [show (5:ℕ)=4+1 by decide,pow_add,I_pow_four,pow_one,one_mul]]
  ring

theorem mixedTwo_minus:mixedLDtwo (-I/2)=(23125/432)*I:=by
  unfold mixedLDtwo mixedLD logD1 Q4thirdPrime Q4thirdOrder Q4next Q4nextPrime nextQuartic
  rw [at_minus,prime_minus]
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four,show I^5=I by rw [show (5:ℕ)=4+1 by decide,pow_add,I_pow_four,pow_one,one_mul]]
  ring

def spectralSix:ℂ:=2*I*(mixedLDtwo (I/2)-mixedLDtwo (-I/2))+
    I*(ratioD3 (I/2)-ratioD3 (-I/2))+
    I/6*(logD5 (I/2)-logD5 (-I/2))

theorem actual_three_loop_readout:spectralSix=241325/486:=by
  unfold spectralSix
  rw [mixedTwo_plus,mixedTwo_minus,ratioThree_plus,ratioThree_minus,logFive_plus,logFive_minus]
  ring_nf
  rw [I_sq]
  ring

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.coupling_second_limit
#print axioms AdS5CFT4.Perturbative.QSC.actual_three_loop_readout
