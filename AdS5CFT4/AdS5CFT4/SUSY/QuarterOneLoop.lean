import AdS5CFT4.SUSY.QuarterColorRing
import AdS5CFT4.Perturbative.QuarticMixing
import AdS5CFT4.Perturbative.TracelessVertex
import AdS5CFT4.Perturbative.SevenNonplanar

/-! # Lift the quartic commuting-ring diagnostic through the actual one-loop vertex
N times the determinant double trace minus twice the Konishi single trace
is annihilated by the original finite-colour trace-joining operator. Its
value vanishes on the entire traceless SU(2) slice, but remains 3N on an
explicit commuting witness for every N≥3. One-loop vanishing is not all-order
protection. -/
noncomputable section
namespace AdS5CFT4.SUSY.QuarterColor
open AdS5CFT4.Gauge AdS5CFT4.Perturbative Matrix
open scoped Matrix
def doubleOp (N:ℕ) : Pol (Fin N) ℂ :=
  obs [false,false]*obs [true,true]-obs [false,true]*obs [false,true]
def konishi (N:ℕ) : Pol (Fin N) ℂ := blockFour-alternatingFour
def corrected (N:ℕ) : Pol (Fin N) ℂ := N*doubleOp N-2*konishi N

theorem actual_kernel (N:ℕ) : oneLoop (corrected N)=0 ∧ projectedLoop (1/(N:ℂ)) (corrected N)=0 := by
  have D : oneLoop (doubleOp N)=12*konishi N := by
    rw [doubleOp,oneLoop_sub,double_trace_XX_ZZ,double_trace_XZ_XZ];unfold konishi;ring
  have K:oneLoop (konishi N)=6*(N:Pol (Fin N) ℂ)*konishi N := by simpa only [konishi,Fintype.card_fin] using
    (quartic_konishi (ι:=Fin N) (R:=ℂ))
  have T:oneLoop (corrected N)=0 := by
    rw [corrected,oneLoop_sub,ThreeMagnon.Seven.loop_nat,D,
      show (2:Pol (Fin N) ℂ)=((2:ℕ):Pol (Fin N) ℂ) by rfl,ThreeMagnon.Seven.loop_nat,K]
    ring
  exact ⟨T,(projectedLoop_eq _ _).trans T⟩

theorem eval_double {N:ℕ} (Z W:Colour N ℂ) : readAt Z W (doubleOp N)=quartic Z W := by
  simp [doubleOp,map_sub,map_mul,obs_at,valueWord,quartic,trPair,pow_two]

theorem trace_descendant {N:ℕ} (Z W:Colour N ℂ) :
    -2*readAt Z W (konishi N)=(bracket Z W*bracket Z W).trace := by
  have cyclic (a b c e:Colour N ℂ) : (a*b*c*e).trace=(e*a*b*c).trace := by
    rw [Matrix.trace_mul_comm (a*b*c) e];simp [Matrix.mul_assoc]
  have a:=cyclic Z W W Z
  have b:=cyclic W Z Z W
  have c:=cyclic W W Z Z
  have e:=cyclic W Z W Z
  have expn:bracket Z W*bracket Z W=Z*W*Z*W-Z*W*W*Z-W*Z*Z*W+W*Z*W*Z := by unfold bracket;noncomm_ring
  rw [expn,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_sub,a,b,c,a,e]
  simp only [konishi,map_sub,blockFour,alternatingFour,obs_at,valueWord,Bool.false_eq_true,ite_false,ite_true,mul_one]
  simp only [Matrix.mul_assoc];ring

theorem eval_corrected {N:ℕ} (Z W:Colour N ℂ) :
    readAt Z W (corrected N)=N*quartic Z W+(bracket Z W*bracket Z W).trace := by
  rw [corrected,map_sub,map_mul,map_mul,map_natCast,map_ofNat,eval_double,←trace_descendant]
  ring

theorem kernel_null_at_two (Z W:Colour 2 ℂ) (z:Z.trace=0) (w:W.trace=0) :
    readAt Z W (corrected 2)=0 := by rw [eval_corrected,two_colour_descendant Z W z w];push_cast;ring

theorem nonzero_protected_candidate {N:ℕ} (N3:3≤N) :
    corrected N≠0 ∧ projectedLoop (1/(N:ℂ)) (corrected N)=0 ∧
    ∃Z W:Colour N ℂ,Z.trace=0 ∧ W.trace=0 ∧ bracket Z W=0 ∧ readAt Z W (corrected N)=3*N := by
  obtain ⟨Z,W,z,w,f,q⟩:=three_or_more N3
  have e:readAt Z W (corrected N)=3*N := by rw [eval_corrected,f,q,zero_mul,Matrix.trace_zero];ring
  refine ⟨?_,(actual_kernel N).2,Z,W,z,w,f,e⟩
  intro bad;rw [bad,map_zero] at e
  have nz:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
  exact (mul_ne_zero (by norm_num) nz) e.symm

#print axioms actual_kernel
#print axioms kernel_null_at_two
#print axioms nonzero_protected_candidate
end AdS5CFT4.SUSY.QuarterColor
