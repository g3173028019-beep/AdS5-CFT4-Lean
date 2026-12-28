import AdS5CFT4.Protected.AnalyticSpinTwoNorm
import AdS5CFT4.Protected.AnalyticVectorComparison
import AdS5CFT4.Protected.MixedKKSpinTwoMetric
/-! Independent analytic-superspace spin-two readout of the mixed
22pp short tower. Bulk and CFT coefficients use independently
normalized two-point measures. SCFT analytic ansatz and protection
of the selected bottom multiplet are explicit physical inputs;
this does not establish the full interacting correlator. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open Matrix RoundFive MixedExchange MixedExchange.VectorVertex
open scoped ComplexConjugate
theorem spin_invariant_norm(k:ℕ)(x y w:M)(hx:x.det≠0)(hy:(y-w).det≠0):
 projectedTopNorm k (x 1 1/x.det) (y-w)*((y-w).det/x.det)^(k+2)=
 ((k:ℂ)+2)^2*((k:ℂ)+1)*((k:ℂ)+5)/4*(vectorTensor x)^2*scalar (Y y) (Y w)^k/x.det^(k+4):=by
 rw [top_norm k _ _ hy,true_vector_tensor,Y_pair]
 simp only [div_pow,mul_pow]
 rw [pow_add (y-w).det k 2]
 rw [show k+4=(k+2)+2 by omega,pow_add x.det]
 field_simp [hy,hx] <;>ring
def spinR(k:ℕ):ℝ:=
 ((scalar ep (bar6 ep))^2*scalar (bar6 ep) ep^k).re^2/
 ((scalar ep (bar6 ep)).re^2*(scalar (bar6 ep) ep).re^(k+2)*(scalar ep (bar6 ep)).re^k)
lemma actual_spinR(k:ℕ):spinR k=1:=by
 unfold spinR
 rw [SpinTwo.ep_norm.2,scalar_symm (bar6 ep) ep,SpinTwo.ep_norm.2]
 simp only [←Complex.ofReal_ofNat,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
 norm_num [pow_add]
 have H:0<(2:ℝ)^k:=by positivity
 field_simp [H.ne'] <;>ring
def spinCFTsq(N k:ℕ):ℝ:=scalarSq N (k+2)*
 (2*((k:ℝ)+1)*((k:ℝ)+2)/(((k:ℝ)+3)*((k:ℝ)+4)))^2/
 (((k:ℝ)+2)^2*((k:ℝ)+1)*((k:ℝ)+5)/4)*spinR k
theorem actual_spin_CFT{N k:ℕ}(hN:0<N)(hp:((NumberPrimary.genericMat (N:=N))^(k+2)).trace≠0):
 spinCFTsq N k=32*((k:ℝ)+2)^2*((k:ℝ)+1)/
 (((k:ℝ)+3)^2*((k:ℝ)+4)^2*((k:ℝ)+5)*(N:ℝ)^2):=by
 rw [spinCFTsq,actual_scalarSq hN hp,actual_spinR]
 push_cast
 have Nn:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 have A:0<(k:ℝ)+1:=by positivity
 have B:0<(k:ℝ)+2:=by positivity
 have C:0<(k:ℝ)+3:=by positivity
 have D:0<(k:ℝ)+4:=by positivity
 have E:0<(k:ℝ)+5:=by positivity
 field_simp [Nn,A.ne',B.ne',C.ne',D.ne',E.ne'] <;>ring
theorem spin_independent_bridge{N k:ℕ}(hN:0<N)(hp:((NumberPrimary.genericMat (N:=N))^(k+2)).trace≠0):
 spinCFTsq N k=SpinTwo.OPEsq N k:=by rw [actual_spin_CFT hN hp,SpinTwo.selected_coefficient N k hN]
def spinCFTsqSU(N k:ℕ):ℝ:=scalarSqSU N (k+2)*
 (2*((k:ℝ)+1)*((k:ℝ)+2)/(((k:ℝ)+3)*((k:ℝ)+4)))^2/
 (((k:ℝ)+2)^2*((k:ℝ)+1)*((k:ℝ)+5)/4)*spinR k
theorem spin_finite_SU{N k:ℕ}(hN:2≤N)(hp:((NumberPrimary.SUmat N)^(k+2)).trace≠0):
 spinCFTsqSU N k=32*((k:ℝ)+2)^2*((k:ℝ)+1)/
 (((k:ℝ)+3)^2*((k:ℝ)+4)^2*((k:ℝ)+5)*((N:ℝ)^2-1)):=by
 unfold spinCFTsqSU scalarSqSU
 rw [NumberPrimary.finite_SU (by omega:0<N) hp,actual_spinR]
 rw [Nat.cast_sub (Nat.one_le_pow 2 N (by omega:0<N))];push_cast
 have H:(0:ℝ)<(N:ℝ)^2-1:=by
   have HN:2≤(N:ℝ):=by exact_mod_cast hN
   nlinarith
 have Q:0<2*((N:ℝ)^2-1):=by positivity
 have A:0<(k:ℝ)+1:=by positivity
 have B:0<(k:ℝ)+2:=by positivity
 have C:0<(k:ℝ)+3:=by positivity
 have D:0<(k:ℝ)+4:=by positivity
 have E:0<(k:ℝ)+5:=by positivity
 field_simp [(Real.sqrt_pos.mpr Q).ne',H.ne',A.ne',B.ne',C.ne',D.ne',E.ne']
 rw [Real.sq_sqrt Q.le]
 ring
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.spin_invariant_norm
#print axioms AdS5CFT4.Protected.Analytic.spin_independent_bridge
#print axioms AdS5CFT4.Protected.Analytic.spin_finite_SU
