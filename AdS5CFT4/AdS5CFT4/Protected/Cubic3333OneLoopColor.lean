import AdS5CFT4.Protected.CubicLoopAdjointExchange
/-! Genuine A1 insertion color tensors for the two weight-three
harmonic channels (m=1,2), in the dual centered matrix-unit chart.
The 6⁴ is the independent four symmetrized cubic traces, the
m=2 denominator is (2!)², and i²=-1 converts the two bracket
insertions back to the ordinary structure-constant convention.
Compare Arutyunov/Frolov/Petkou/Sokatchev hep-th/0301058 (A.1).
The physical diagrammatic insertion reduction is a separate input. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
open scoped Classical

def loopM1Core(N:ℕ):ℂ:=∑b:I N,∑i:I N,∑j:I N,∑u:I N,∑v:I N,∑w:I N,∑z:I N,
 D i u v*D j w z*
 cubic (T (swap j)) (lie (T b) (T (swap u))) (T (swap v))*
 cubic (T (swap i)) (lie (T (swap b)) (T (swap w))) (T (swap z))

def loopM2Core(N:ℕ):ℂ:=∑b:I N,∑i:I N,∑j:I N,∑u:I N,∑v:I N,∑w:I N,∑z:I N,
 D i u v*D j w z*
 cubic (lie (T b) (T (swap j))) (T (swap u)) (T (swap v))*
 cubic (lie (T (swap b)) (T (swap i))) (T (swap w)) (T (swap z))

lemma loop_m1_factor(N:ℕ):loopM1Core N=∑b:I N,∑i:I N,∑j:I N,
 oneLiePair (T b) (T i) (T (swap j))*oneLiePair (T (swap b)) (T j) (T (swap i)):=by
 unfold loopM1Core oneLiePair
 simp_rw [sum_mul,mul_sum]
 apply sum_congr rfl;intro b hb
 apply sum_congr rfl;intro i hi
 apply sum_congr rfl;intro j hj
 apply sum_congr rfl;intro u hu
 apply sum_congr rfl;intro v hv
 apply sum_congr rfl;intro w hw
 apply sum_congr rfl;intro z hz
 simp only [D];ring

lemma loop_m2_factor(N:ℕ):loopM2Core N=∑b:I N,∑i:I N,∑j:I N,
 plainPair (T i) (lie (T b) (T (swap j)))*plainPair (T j) (lie (T (swap b)) (T (swap i))):=by
 unfold loopM2Core plainPair
 simp_rw [sum_mul,mul_sum]
 apply sum_congr rfl;intro b hb
 apply sum_congr rfl;intro i hi
 apply sum_congr rfl;intro j hj
 apply sum_congr rfl;intro u hu
 apply sum_congr rfl;intro v hv
 apply sum_congr rfl;intro w hw
 apply sum_congr rfl;intro z hz
 simp only [D];ring

theorem actual_loop_m1{N:ℕ}(hN:N≠0):
 loopM1Core N=(factor2 N/2)^2*(2*(N:ℂ)*((N:ℂ)^2-1)):=by
 rw [loop_m1_factor]
 simp_rw [marked_pair_actual hN _ _ _ (T_trace hN _)]
 have E(b i j:I N):
  -(factor2 N/2)*trace (T i*lie (T b) (T (swap j)))*
   (-(factor2 N/2)*trace (T j*lie (T (swap b)) (T (swap i))))=
  (factor2 N/2)^2*(trace (T i*lie (T b) (T (swap j)))*
   trace (T j*lie (T (swap b)) (T (swap i)))):=by ring
 simp_rw [E,←mul_sum]
 change (factor2 N/2)^2*contractedExchange N=_
 rw [actual_contracted_exchange hN]

theorem actual_loop_m2{N:ℕ}(hN:N≠0):
 loopM2Core N=(factor2 N)^2*(2*(N:ℂ)*((N:ℂ)^2-1)):=by
 rw [loop_m2_factor]
 simp_rw [plain_pair_actual hN _ _ (T_trace hN _) (lie_trace _ _)]
 have E(b i j:I N):
  factor2 N*trace (T i*lie (T b) (T (swap j)))*
   (factor2 N*trace (T j*lie (T (swap b)) (T (swap i))))=
  (factor2 N)^2*(trace (T i*lie (T b) (T (swap j)))*
   trace (T j*lie (T (swap b)) (T (swap i)))):=by ring
 simp_rw [E,←mul_sum]
 change (factor2 N)^2*contractedExchange N=_
 rw [actual_contracted_exchange hN]

def cM1(N:ℕ):ℂ:= -(6:ℂ)^4*loopM1Core N
def cM2(N:ℕ):ℂ:= -(6:ℂ)^4*loopM2Core N/4

theorem loop_channels_equal{N:ℕ}(hN:N≠0):cM1 N=cM2 N:=by
 rw [cM1,cM2,actual_loop_m1 hN,actual_loop_m2 hN]
 ring

theorem normalized_loop_color{N:ℕ}(hN:3≤N):
 cM1 N/(norm3 N)^2= -(18:ℂ)*N/((N:ℂ)^2-1):=by
 have P:0<N:=by omega
 rw [cM1,actual_loop_m1 P.ne',norm3_color N P,actual_color_norm P.ne',factor2]
 obtain ⟨A,B,C⟩:=rank_factors hN
 field_simp [A,B,C]
 ring

#print axioms actual_loop_m1
#print axioms actual_loop_m2
#print axioms loop_channels_equal
#print axioms normalized_loop_color
end AdS5CFT4.Protected.CubicColor
