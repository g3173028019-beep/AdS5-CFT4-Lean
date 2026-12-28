import AdS5CFT4.Protected.AdjointHilbertModes
import AdS5CFT4.Protected.ChiralThreeDictionary
/-! # Finite-N (2,k,k) from both sides with one normalized real 20′ component
Four null squares realize the unit-norm tensor diag(1,1,−1,−1,0,0)/2.
Its normalized overlap with Z^k and Z†^k is 1/2. The independent CFT answer
comes from an actual joint Gaussian in the Hilbert–Schmidt adjoint basis.
In the traceless theory the trace polynomial must be nonzero: e.g. one
cannot normalize a vanishing odd trace at N=2. No claim of a finite-N bulk
loop correction or proof of interacting non-renormalization is made. -/
noncomputable section
namespace AdS5CFT4.Protected.NumberPrimary
open Real MeasureTheory RoundFive ChiralKK Witten Witten.Contact
open scoped ComplexConjugate
def waveZ:Six:=![1,Complex.I,0,0,0,0]
def waveBar:Six:=![1,-Complex.I,0,0,0,0]
def waveH:Fin 4→Six:=![![1,0,Complex.I,0,0,0],![1,0,-Complex.I,0,0,0],
 ![0,1,0,Complex.I,0,0],![0,1,0,-Complex.I,0,0]]
theorem wave_null:(scalar waveZ waveZ=0 ∧ scalar waveBar waveBar=0) ∧
 (∀j,scalar (waveH j) (waveH j)=0) ∧ scalar waveZ waveBar=2:=by
 norm_num [scalar,waveZ,waveBar,Fin.sum_univ_succ,Complex.I_mul_I]
 intro j;fin_cases j <;> norm_num [waveH,Fin.sum_univ_succ,Complex.I_mul_I]
lemma polar_pair (j:Fin 4):scalar (waveH j) waveZ*scalar (waveH j) waveBar=1:=by
 fin_cases j <;> norm_num [scalar,waveH,waveZ,waveBar,Fin.sum_univ_succ,Complex.I_mul_I]
/-- k=j+2, with no prohibited self-contractions at the separated sites. -/
def charge2 (j:ℕ):Charges:=⟨1,j+1,1,by omega,by omega,by omega⟩
lemma charge2_sites (j:ℕ):sites (charge2 j)=2*((j:ℝ)+2)^2:=by
 unfold sites Charges.k₁ Charges.k₂ Charges.k₃ charge2;push_cast;ring
lemma invariant_for (j:ℕ) (i:Fin 4):
 tensorInvariant (waveH i) waveZ waveBar (charge2 j).p (charge2 j).q (charge2 j).r=(2:ℂ)^(j+1):=by
 unfold tensorInvariant;change _^1*_^(j+1)*_^1=_
 rw [wave_null.2.2,pow_one,pow_one,mul_comm _ (scalar (waveH i) waveBar),←mul_assoc,
   mul_comm (scalar (waveH i) waveBar),polar_pair,one_mul]
def bulkComponent (N j:ℕ) (x y w:E4):ℂ:=
 (∑i:Fin 4,unitWitten N (charge2 j) (waveH i) waveZ waveBar x y w)/(4*(2:ℂ)^(j+2))
theorem bulk_value {N:ℕ} (hn:0<N) (j:ℕ) {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 bulkComponent N j x y w=
 ((((j:ℝ)+2)/(sqrt 2*N)*angularShape (charge2 j).data x y w:ℝ):ℂ):=by
 unfold bulkComponent
 simp_rw [normalized_all hn _ _ _ _ (wave_null.2.1 _) wave_null.1.1 wave_null.1.2 hxy hyw hxw,
   invariant_for]
 rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,charge2_sites,sqrt_mul (by norm_num : (0:ℝ)≤2),
    sqrt_sq (by positivity : 0≤(j:ℝ)+2)]
 have rr:Real.sqrt 2=2*(Real.sqrt 2)⁻¹:=by
   field_simp [(sqrt_pos.mpr (by norm_num:(0:ℝ)<2)).ne']
   nlinarith only [Real.sq_sqrt (by norm_num:(0:ℝ)≤2)]
 have coeff (J A:ℝ):sqrt 2*J/N*A=2*(J/(sqrt 2*N)*A):=by
   conv_lhs=>rw [rr]
   simp only [div_eq_mul_inv,mul_inv_rev];ring
 rw [coeff]
 generalize ((j:ℝ)+2)/(sqrt 2*N)*angularShape (charge2 j).data x y w=A
 push_cast
 rw [pow_succ (2:ℂ) (j+1)]
 field_simp <;> ring
theorem finite_U {N k:ℕ} (hk:(((genericMat (N:=N))^k).trace)≠0):
 normalized ((genericMat (N:=N))^k).trace=(k:ℝ)/(sqrt 2*N):=by
 rw [unit_insertion _ (U_trace_degree N k) hk]
 simp [sqrt_mul (by norm_num : (0:ℝ)≤2),←sq,sqrt_sq (Nat.cast_nonneg N)]
theorem finite_SU {N k:ℕ} (hN:0<N) (hk:(((SUmat N)^k).trace)≠0):
 normalized ((SUmat N)^k).trace=(k:ℝ)/sqrt (2*((N^2-1:ℕ):ℝ)):=by
 rw [unit_insertion _ (SU_trace_degree N k) hk]
 simp [adjointIndex,dim_adjoint hN]
/-- Direct comparison after stripping only the spacetime propagators. -/
theorem actual_U_pair {N:ℕ} (hn:0<N) (j:ℕ) (hk:((genericMat (N:=N)^(j+2)).trace)≠0)
 {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 bulkComponent N j x y w=
 ((normalized (genericMat (N:=N)^(j+2)).trace*angularShape (charge2 j).data x y w:ℝ):ℂ):=by
 rw [bulk_value hn j hxy hyw hxw,finite_U hk];push_cast;rfl
end AdS5CFT4.Protected.NumberPrimary
#print axioms AdS5CFT4.Protected.NumberPrimary.actual_U_pair
#print axioms AdS5CFT4.Protected.NumberPrimary.finite_SU
