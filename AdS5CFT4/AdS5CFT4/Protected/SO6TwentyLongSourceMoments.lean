import AdS5CFT4.Protected.SO6TwentyWeightedPacketGram
noncomputable section
namespace AdS5CFT4.Protected.TwentyKSource.Long
open AdS5CFT4.Protected.TwentyKSource MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
variable {ι a:Type*}[Fintype ι][DecidableEq ι][Fintype a][DecidableEq a]
def cs:P ι:=sourceC 0 1
def ps:P ι:=prot 0 1
/-- Original raw H*C from independent historical tracefree rows.
Physical multiplier gYM²/(16π²). -/
def rawImage(N:ℕ)(Z:ZFields a ι):P ι:=C (12*(N:ℂ))*cs+C (24:ℂ)*delta Z
def long(N:ℕ):P ι:=cs-C (6/(3*d (N:ℂ)+1))*ps
lemma scalarL(c:ℂ)(p q:P ι):Gaussian.inner (C c*p) q=conj c*Gaussian.inner p q:=by rw [inner_swap_all q (C c*p),iScalarR,map_mul,←inner_swap_all]
lemma conjd(N:ℕ):conj (d (N:ℂ))=d (N:ℂ):=by simp [d,map_sub,map_pow,map_natCast]
lemma cc(N:ℕ)(hA:Adj ι)(hD:(Fintype.card ι:ℂ)=d (N:ℂ)):Gaussian.inner (cs:P ι) cs=16*d (N:ℂ)*(3*d (N:ℂ)+2):=by unfold cs;rw [measured_CC hA 0 1 (by decide),hD]
lemma cp(N:ℕ)(hA:Adj ι)(hD:(Fintype.card ι:ℂ)=d (N:ℂ)):Gaussian.inner (cs:P ι) ps=160*d (N:ℂ)/3:=by unfold cs ps;rw [actual_CP hA 0 1 (by decide),hD]
lemma pc(N:ℕ)(hA:Adj ι)(hD:(Fintype.card ι:ℂ)=d (N:ℂ)):Gaussian.inner (ps:P ι) cs=160*d (N:ℂ)/3:=by rw [inner_swap_all,cp N hA hD];simp [map_mul,map_div₀,conjd,map_ofNat]
lemma pp(N:ℕ)(hA:Adj ι)(hD:(Fintype.card ι:ℂ)=d (N:ℂ)):Gaussian.inner (ps:P ι) ps=80*d (N:ℂ)*(3*d (N:ℂ)+1)/9:=by unfold ps;rw [actual_PP hA 0 1 (by decide),hD]
lemma cd(N:ℕ)(hN:0<N)(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z):Gaussian.inner cs (delta Z)=32*d (N:ℂ)*N:=by unfold cs;exact actual_CD _ (by exact_mod_cast hN.ne') Z G
lemma dc(N:ℕ)(hN:0<N)(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z):Gaussian.inner (delta Z) cs=32*d (N:ℂ)*N:=by rw [inner_swap_all,cd N hN Z G];simp [map_mul,map_ofNat,map_natCast,conjd]
lemma pd(N:ℕ)(hN:0<N)(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z):Gaussian.inner ps (delta Z)= -80*d (N:ℂ)*N/3:=by
 unfold ps prot;rw [iSubL,scalarL,actual_ED _ (by exact_mod_cast hN.ne') Z G,actual_CD _ (by exact_mod_cast hN.ne') Z G];norm_num [map_div₀,map_ofNat];ring
/-- Protected row orthogonal to actual original C image from measured
packets, no selfadjointness assumption. Historical original H rows
and coordinate identification remain physical inputs. -/
theorem protected_orth_image(N:ℕ)(hN:0<N)(hA:Adj ι)(hD:(Fintype.card ι:ℂ)=d (N:ℂ))(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z):Gaussian.inner ps (rawImage N Z)=0:=by
 unfold rawImage;rw [addR,iScalarR,iScalarR,pc N hA hD,pd N hN Z G];ring
theorem measured_image_moments(N:ℕ)(hN:0<N)(hA:Adj ι)(hD:(Fintype.card ι:ℂ)=d (N:ℂ))(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z):
 Gaussian.inner cs (rawImage N Z)=576*(N:ℂ)*d (N:ℂ)*(d (N:ℂ)+2)∧
 Gaussian.inner (rawImage N Z) (rawImage N Z)=2304*(N:ℂ)^2*d (N:ℂ)*(3*d (N:ℂ)+16):=by
 constructor
 · unfold rawImage;rw [addR,iScalarR,iScalarR,cc N hA hD,cd N hN Z G];ring
 · unfold rawImage
   simp_rw [addL,addR,scalarL,iScalarR]
   rw [cc N hA hD,cd N hN Z G,dc N hN Z G,actual_DD _ (by exact_mod_cast hN.ne') Z G]
   simp [map_mul,map_ofNat,map_natCast];ring
lemma nonzero_den(N:ℕ)(hN:2≤N):3*d (N:ℂ)+1≠0:=by
 have H:2≤(N:ℝ):=by exact_mod_cast hN
 have E:0<3*((N:ℝ)^2-1)+1:=by nlinarith
 unfold d;exact_mod_cast E.ne'
theorem actual_long_norm(N:ℕ)(hN:2≤N)(hA:Adj ι)(hD:(Fintype.card ι:ℂ)=d (N:ℂ)):
 Gaussian.inner (long N:P ι) (long N)=144*d (N:ℂ)*(d (N:ℂ)+2)*(d (N:ℂ)-1)/(3*d (N:ℂ)+1):=by
 unfold long
 simp_rw [iSubL,iSubR,scalarL,iScalarR]
 rw [cc N hA hD,cp N hA hD,pc N hA hD,pp N hA hD]
 simp [map_div₀,map_mul,map_add,map_ofNat,conjd]
 field_simp [nonzero_den N hN]
 ring_nf
 have E:1+d (N:ℂ)*3≠0:=by simpa only [add_comm,mul_comm] using nonzero_den N hN
 field_simp [E] <;>ring
theorem original_long_image_pair(N:ℕ)(hN:0<N)(hA:Adj ι)(hD:(Fintype.card ι:ℂ)=d (N:ℂ))(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z):
 Gaussian.inner (long N:P ι) (rawImage N Z)=576*(N:ℂ)*d (N:ℂ)*(d (N:ℂ)+2):=by
 unfold long;rw [iSubL,scalarL,protected_orth_image N hN hA hD Z G,mul_zero,sub_zero,(measured_image_moments N hN hA hD Z G).1]
def mu0(n D:ℝ):ℝ:=144*D*(D+2)*(D-1)/(3*D+1)
def mu1(n D:ℝ):ℝ:=576*n*D*(D+2)
def mu2(n D:ℝ):ℝ:=2304*n^2*D*(3*D+16)
lemma actual_real_moments(N:ℕ)(hN:2≤N)(hA:Adj ι)(hD:(Fintype.card ι:ℂ)=d (N:ℂ))(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z):
 (Gaussian.inner (long N:P ι) (long N)).re=mu0 N ((N:ℝ)^2-1)∧
 (Gaussian.inner (long N:P ι) (rawImage N Z)).re=mu1 N ((N:ℝ)^2-1)∧
 (Gaussian.inner (rawImage N Z) (rawImage N Z)).re=mu2 N ((N:ℝ)^2-1):=by
 have hP:0<N:=by omega
 have M0:Gaussian.inner (long N:P ι) (long N)=(mu0 N ((N:ℝ)^2-1):ℂ):=by rw [actual_long_norm N hN hA hD];unfold mu0 d;push_cast <;>ring
 have M1:Gaussian.inner (long N:P ι) (rawImage N Z)=(mu1 N ((N:ℝ)^2-1):ℂ):=by rw [original_long_image_pair N hP hA hD Z G];unfold mu1 d;push_cast <;>ring
 have M2:Gaussian.inner (rawImage N Z) (rawImage N Z)=(mu2 N ((N:ℝ)^2-1):ℂ):=by rw [(measured_image_moments N hP hA hD Z G).2];unfold mu2 d;push_cast <;>ring
 rw [M0,M1,M2];simp
lemma exact_long_mean(n D:ℝ)(hD:3≤D):mu1 n D/mu0 n D=4*n*(3*D+1)/(D-1):=by
 have A:D≠0:=by linarith
 have B:D+2≠0:=by linarith
 have C:D-1≠0:=by linarith
 have E:3*D+1≠0:=by linarith
 unfold mu0 mu1;field_simp [A,B,C,E];ring
lemma exact_long_variance(n D:ℝ)(hD:3≤D):mu2 n D/mu0 n D-(mu1 n D/mu0 n D)^2=96*n^2*(3*D+1)*(D-3)/((D+2)*(D-1)^2):=by
 rw [exact_long_mean n D hD]
 have A:D≠0:=by linarith
 have B:D+2≠0:=by linarith
 have C:D-1≠0:=by linarith
 have E:3*D+1≠0:=by linarith
 unfold mu0 mu2;field_simp [A,B,C,E];ring
/-- Actual selected long-source Rayleigh mean/variance, conditional on
original HP=0 and H*C field identification. -/
theorem physical_long_variance(N:ℕ)(hN:2≤N)(hA:Adj ι)(hD:(Fintype.card ι:ℂ)=d (N:ℂ))(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z):
 let D:ℝ:=(N:ℝ)^2-1
 let norm:ℝ:=(Gaussian.inner (long N:P ι) (long N)).re
 let first:ℝ:=(Gaussian.inner (long N:P ι) (rawImage N Z)).re
 let second:ℝ:=(Gaussian.inner (rawImage N Z) (rawImage N Z)).re
 first/norm=4*(N:ℝ)*(3*D+1)/(D-1)∧second/norm-(first/norm)^2=96*(N:ℝ)^2*(3*D+1)*(D-3)/((D+2)*(D-1)^2):=by
 dsimp only
 rcases actual_real_moments N hN hA hD Z G with ⟨M0,M1,M2⟩
 rw [M0,M1,M2]
 have H:2≤(N:ℝ):=by exact_mod_cast hN
 have DD:3≤(N:ℝ)^2-1:=by nlinarith
 exact ⟨exact_long_mean _ _ DD,exact_long_variance _ _ DD⟩
theorem long_variance_positive(N:ℕ)(hN:3≤N):0<96*(N:ℝ)^2*(3*((N:ℝ)^2-1)+1)*((N:ℝ)^2-1-3)/(((N:ℝ)^2-1+2)*((N:ℝ)^2-1-1)^2):=by
 have H:3≤(N:ℝ):=by exact_mod_cast hN
 have A:0<(N:ℝ)^2-1-3:=by nlinarith
 have B:0<(N:ℝ)^2-1-1:=by nlinarith
 have C:0<(N:ℝ)^2-1+2:=by nlinarith
 have E:0<3*((N:ℝ)^2-1)+1:=by nlinarith
 positivity
#print axioms protected_orth_image
#print axioms measured_image_moments
#print axioms physical_long_variance
#print axioms long_variance_positive
end AdS5CFT4.Protected.TwentyKSource.Long
