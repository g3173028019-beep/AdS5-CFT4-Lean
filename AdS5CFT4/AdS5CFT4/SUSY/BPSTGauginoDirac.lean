import AdS5CFT4.SUSY.BPSTGauginoModes

/-! Actual covariant Weyl equation of the two supersymmetry modes
in the same finite-color BPST gauge. The connection term
ε_abc A^b_i λ^c is essential: the free derivative is not zero.
The superconformal mode has a second genuine numerator derivative,
which vanishes only after the independent Weyl contraction. -/
noncomputable section
open scoped Matrix BigOperators
namespace AdS5CFT4.SUSY.BPSTGaugino
open AdS5CFT4.Localization.BPSTConnection AdS5CFT4.Localization.BPSTWeylSpin
open AdS4CFT3.OneLoop.Frame (eps)

def coeffMix (a:Fin 3)(i j:Fin 4):M:=
 ∑b:Fin 3,∑c:Fin 3,(eps a b c*eta b i j) • qa c
def mix (q:X)(a:Fin 3)(i:Fin 4):M:=
 ∑b:Fin 3,∑c:Fin 3,(eps a b c*ell b i q) • qa c
lemma mix_expand (q:X)(a:Fin 3)(i:Fin 4):
 mix q a i=∑ j:Fin 4,q j • coeffMix a i j:=by
 calc
  _=∑b:Fin 3,∑c:Fin 3,∑j:Fin 4,q j • ((eps a b c*eta b i j) • qa c):=by
    unfold mix ell
    simp only [Finset.mul_sum,Finset.sum_smul]
    apply Finset.sum_congr rfl;intro b hb
    apply Finset.sum_congr rfl;intro c hc
    apply Finset.sum_congr rfl;intro j hj
    rw [smul_smul]
    congr 1;ring
  _=∑b:Fin 3,∑j:Fin 4,∑c:Fin 3,q j • ((eps a b c*eta b i j) • qa c):=by
    apply Finset.sum_congr rfl;intro b hb;exact Finset.sum_comm
  _=∑j:Fin 4,∑b:Fin 3,∑c:Fin 3,q j • ((eps a b c*eta b i j) • qa c):=Finset.sum_comm
  _=_:=by simp [coeffMix,Finset.smul_sum]

lemma coeff_read (a:Fin 3)(j:Fin 4):
 (∑ i:Fin 4,bar i*coeffMix a i j)=(2:ℝ) • (bar j*qa a):=by
 unfold coeffMix
 simp only [Finset.mul_sum,Matrix.mul_smul,RCLike.real_smul_eq_coe_smul (K:=ℂ),
   RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_ofNat]
 exact color_spin a j
theorem actual_interference (q:X)(a:Fin 3):
 (∑i:Fin 4,bar i*mix q a i)=(2:ℝ) • ∑j:Fin 4,q j • (bar j*qa a):=by
 simp only [mix_expand,Finset.mul_sum,Matrix.mul_smul]
 rw [Finset.sum_comm]
 simp only [←Finset.smul_sum,coeff_read,smul_smul]
 simp_rw [mul_comm _ (2:ℝ),←smul_smul]
 rw [Finset.smul_sum]

def covMode (F:ℝ→X→Fin 3→M)(r:ℝ)(q:X)(a:Fin 3)(i:Fin 4):M:=
 dxMode F r q a i+∑b:Fin 3,∑c:Fin 3,(eps a b c*A r q b i) • F r q c
def WeylDirac (F:ℝ→X→Fin 3→M)(r:ℝ)(q:X)(a:Fin 3):M:=
 ∑i:Fin 4,bar i*covMode F r q a i

lemma cov_SS {r:ℝ}(hr:0<r)(q:X)(a:Fin 3)(i:Fin 4):
 covMode SS r q a i=slope r q i • qa a+(2*profile r q/D r q) • mix q a i:=by
 unfold covMode
 rw [actual_SS_derivative hr]
 congr 1
 unfold mix SS A
 simp only [smul_smul,Finset.smul_sum]
 apply Finset.sum_congr rfl;intro b hb
 apply Finset.sum_congr rfl;intro c hc
 congr 1;ring

theorem zero_SS {r:ℝ}(hr:0<r)(q:X)(a:Fin 3):WeylDirac SS r q a=0:=by
 unfold WeylDirac
 simp only [cov_SS hr,Matrix.mul_add,Matrix.mul_smul,Finset.sum_add_distrib]
 have H1:(∑i:Fin 4,slope r q i • (bar i*qa a))=
  (-4*profile r q/D r q) • ∑i:Fin 4,q i • (bar i*qa a):=by
   simp only [Finset.smul_sum,smul_smul,slope]
   apply Finset.sum_congr rfl;intro i hi
   congr 1;ring
 rw [H1,←Finset.smul_sum,actual_interference,smul_smul,←add_smul]
 have C: -4*profile r q/D r q+(2*profile r q/D r q)*2=0:=by ring
 rw [C,zero_smul]

lemma cov_SC {r:ℝ}(hr:0<r)(q:X)(a:Fin 3)(i:Fin 4):
 covMode SC r q a i=covMode SS r q a i*slash q+profile r q • (qa a*sig i):=by
 unfold covMode
 rw [actual_SC_derivative hr,actual_SS_derivative hr]
 simp only [SS,SC,add_mul,Matrix.smul_mul,Finset.sum_mul]
 abel

theorem zero_SC {r:ℝ}(hr:0<r)(q:X)(a:Fin 3):WeylDirac SC r q a=0:=by
 unfold WeylDirac
 simp only [cov_SC hr,Matrix.mul_add,Matrix.mul_smul,←mul_assoc,Finset.sum_add_distrib]
 rw [←Finset.sum_mul,←Finset.smul_sum]
 change WeylDirac SS r q a*slash q+profile r q • (∑i:Fin 4,bar i*qa a*sig i)=0
 rw [zero_SS hr,numerator_spin,zero_mul,smul_zero,add_zero]

/-- Independent opposite-chirality supersymmetry variation from the
literal self-dual curvature is zero, unlike the two left modes. -/
theorem opposite_variation {r:ℝ}(hr:0<r)(q:X)(a:Fin 3):
 (∑ i:Fin 4,∑ j:Fin 4,(F r q a i j:ℂ) • genOpp i j)=0:=by
 simp only [curvature hr,Complex.ofReal_mul,mul_smul,←Finset.smul_sum]
 rw [chirality_zero,smul_zero]
#print axioms actual_interference
#print axioms zero_SS
#print axioms zero_SC
#print axioms opposite_variation
end AdS5CFT4.SUSY.BPSTGaugino
