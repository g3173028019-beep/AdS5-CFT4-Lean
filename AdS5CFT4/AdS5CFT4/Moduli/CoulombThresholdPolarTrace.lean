import AdS5CFT4.Moduli.CoulombThresholdFrame
/-! Literal original six Hermitian color matrices and selected source
Tr[(u·X)^2]. The transverse mode expansion is inserted before taking
the trace, so no independent flavor weight is assigned by hand. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open MultiPhoton StaticForce Matrix Finset Complex
open scoped BigOperators ComplexConjugate
def modeValue{N:ℕ}(B:RootPair N→FullScalarFrame)(W:RootPair N→Fin 5→ℂ)
 (I:Fin 6)(r:RootPair N):ℂ:=
 ∑j:Fin 5,(mode (B r) j I:ℂ)*W r j
def trueFields{N:ℕ}(d:Fin 6→Fin N→ℝ)(B:RootPair N→FullScalarFrame)
 (W:RootPair N→Fin 5→ℂ)(I:Fin 6):Color N:=scalarField (d I) (modeValue B W I)
def polarizedField{N:ℕ}(d:Fin 6→Fin N→ℝ)(B:RootPair N→FullScalarFrame)
 (W:RootPair N→Fin 5→ℂ)(u:RealSix):Color N:=
 ∑I:Fin 6,(u I:ℂ) • trueFields d B W I
def markedModeValue{N:ℕ}(B:RootPair N→FullScalarFrame)(W:RootPair N→Fin 5→ℂ)
 (u:RealSix)(r:RootPair N):ℂ:=
 ∑j:Fin 5,(coefficient (B r) u j:ℂ)*W r j
lemma actual_mode_polarization{N:ℕ}(B:RootPair N→FullScalarFrame)(W:RootPair N→Fin 5→ℂ)
 (u:RealSix)(r:RootPair N):
 (∑I:Fin 6,(u I:ℂ)*modeValue B W I r)=markedModeValue B W u r:=by
 unfold modeValue markedModeValue coefficient dot
 simp only [mul_sum,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
 rw [sum_comm]
 apply sum_congr rfl;intro j _
 apply sum_congr rfl;intro I _
 ring
lemma rootMatrix_sum{N:ℕ}(u:RealSix)(r:RootPair N)(w:Fin 6→ℂ):
 (∑I:Fin 6,(u I:ℂ) • rootMatrix r (w I))=rootMatrix r (∑I:Fin 6,(u I:ℂ)*w I):=by
 ext a b
 unfold rootMatrix
 simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.single_apply]
 simp only [mul_add,sum_add_distrib]
 congr 1
 · by_cases H:r.val.1=a ∧ r.val.2=b
   · simp only [if_pos H,←mul_div_assoc,←sum_div]
   · simp only [if_neg H,mul_zero,sum_const_zero]
 · by_cases K:r.val.2=a ∧ r.val.1=b
   · simp only [if_pos K,map_sum,map_mul,Complex.conj_ofReal,←mul_div_assoc,←sum_div]
   · simp only [if_neg K,mul_zero,sum_const_zero]
theorem actual_matrix_polarizedField{N:ℕ}(d:Fin 6→Fin N→ℝ)(B:RootPair N→FullScalarFrame)
 (W:RootPair N→Fin 5→ℂ)(u:RealSix):
 polarizedField d B W u=scalarField (fun a=>∑I:Fin 6,u I*d I a) (markedModeValue B W u):=by
 unfold polarizedField trueFields scalarField
 simp only [smul_add,sum_add_distrib,smul_sum]
 congr 1
 · ext a b
   by_cases H:a=b
   · subst b
     simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.diagonal_apply,Complex.ofReal_sum,Complex.ofReal_mul]
   · simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.diagonal_apply,H]
 · rw [sum_comm]
   apply sum_congr rfl;intro r _
   rw [rootMatrix_sum,actual_mode_polarization]
theorem actual_polarized_trace{N:ℕ}(d:Fin 6→Fin N→ℝ)(B:RootPair N→FullScalarFrame)
 (W:RootPair N→Fin 5→ℂ)(u:RealSix):
 (polarizedField d B W u*polarizedField d B W u).trace=
  (∑a:Fin N,(∑I:Fin 6,(u I:ℂ)*(d I a:ℂ))^2)+
  ∑r:RootPair N,(‖markedModeValue B W u r‖^2:ℝ):=by
 rw [actual_matrix_polarizedField,actual_scalar_trace]
 simp [Complex.ofReal_sum,Complex.ofReal_mul]
#print axioms actual_matrix_polarizedField
#print axioms actual_polarized_trace
end AdS5CFT4.Moduli.CoulombThreshold
