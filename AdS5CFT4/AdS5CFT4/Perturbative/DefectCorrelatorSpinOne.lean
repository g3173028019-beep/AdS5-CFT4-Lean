import AdS5CFT4.Perturbative.DefectKonishiTadpoleFunnel

/-! Actual finite k color sewing for the hard l=1 part of the
rank-jump D3-D5 one-fluctuation two-point source (1705.08679 §2.1).
The physical hard propagator projector coefficients K_1,K_2 are
source inputs. The classical color generators really lie in the
spin-one block, their exact trace Gram and projector are computed,
and the complete contraction with the length-two SO(6)-singlet
Konishi source selects exclusively the mass squared 6 propagator.
No planar offdiag approximation for the k-block color measurement. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectCorrelator
open Matrix Finset
open AdS5CFT4.Localization.RankJumpNahm (M X Y Z comm XY YZ ZX)
open AdS5CFT4.Perturbative.DefectKonishi (trace_bracket_invariance quadratic_rotation cartan_square)

def generator(k:ℕ)(j:Fin 3):M k := ![X k,Y k,Z k] j
def gramScale(k:ℕ):ℂ:=(k:ℂ)*((k:ℂ)^2-1)/12

theorem comm_reverse {k:ℕ}(a b:M k):comm a b= -comm b a:=by
  unfold AdS5CFT4.Localization.RankJumpNahm.comm
  abel

theorem cross_trace(k:ℕ):((X k)*(Y k)).trace=0 ∧
    ((X k)*(Z k)).trace=0 ∧ ((Y k)*(Z k)).trace=0:=by
  have A:=trace_bracket_invariance (Z k) (X k) (X k)
  have B:=trace_bracket_invariance (Y k) (Z k) (Z k)
  have D:=trace_bracket_invariance (X k) (Y k) (Y k)
  change (comm (Z k) (X k)*X k).trace=(Z k*comm (X k) (X k)).trace at A
  change (comm (Y k) (Z k)*Z k).trace=(Y k*comm (Z k) (Z k)).trace at B
  change (comm (X k) (Y k)*Y k).trace=(X k*comm (Y k) (Y k)).trace at D
  rw [ZX,Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_mul_comm (Y k) (X k)] at A
  rw [YZ,Matrix.smul_mul,Matrix.trace_smul] at B
  rw [XY,Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_mul_comm (Z k) (Y k)] at D
  simp [AdS5CFT4.Localization.RankJumpNahm.comm] at A B D
  exact ⟨A,B,D⟩

theorem generator_gram(k:ℕ)(i j:Fin 3):
    (generator k i*generator k j).trace=if i=j then gramScale k else 0:=by
  obtain ⟨A,B,D⟩:=cross_trace k
  have E:=quadratic_rotation k
  have H:=cartan_square k
  have F:((Y k)*(X k)).trace=0:=(Matrix.trace_mul_comm _ _).trans A
  have G:((Z k)*(X k)).trace=0:=(Matrix.trace_mul_comm _ _).trans B
  have J:((Z k)*(Y k)).trace=0:=(Matrix.trace_mul_comm _ _).trans D
  fin_cases i <;> fin_cases j <;> simp [generator,gramScale,A,B,D,E.1,E.2,H,F,G,J]

theorem C_nonzero(k:ℕ)(K:2≤k):gramScale k≠0:=by
  have E:(2:ℝ)≤k:=by exact_mod_cast K
  have P:0<(k:ℝ)*((k:ℝ)^2-1)/12:=by
    apply div_pos (mul_pos (by linarith) _) (by norm_num)
    nlinarith [sq_nonneg ((k:ℝ)-2)]
  have J:(((k:ℝ)*((k:ℝ)^2-1)/12:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr P.ne'
  push_cast at J
  exact J

def spinOneProjector(k:ℕ)(a:M k):M k :=
  ∑ j:Fin 3,(((generator k j*a).trace/gramScale k):ℂ)•generator k j

theorem projector_generator(k:ℕ)(K:2≤k)(i:Fin 3):
    spinOneProjector k (generator k i)=generator k i:=by
  unfold spinOneProjector
  simp_rw [generator_gram]
  rw [sum_eq_single i]
  · simp [C_nonzero k K]
  · intro j _ J;simp [J]
  · simp

/-- Cartesian adjoint spin-one coupling; orientation ε123=+1. -/
def eps(i j l:Fin 3):ℂ :=
  if (i=0∧j=1∧l=2)∨(i=1∧j=2∧l=0)∨(i=2∧j=0∧l=1) then 1
  else if (i=1∧j=0∧l=2)∨(i=2∧j=1∧l=0)∨(i=0∧j=2∧l=1) then -1 else 0

theorem actual_skew_collective(k:ℕ)(i:Fin 3):
    (∑j:Fin 3,∑l:Fin 3,(-Complex.I*eps i j l)•comm (generator k l) (generator k j))=
      (-2:ℂ)•generator k i:=by
  have YX:comm (Y k) (X k)=-(Complex.I•Z k):=by rw [comm_reverse,XY]
  have ZY:comm (Z k) (Y k)=-(Complex.I•X k):=by rw [comm_reverse,YZ]
  have XZ:comm (X k) (Z k)=-(Complex.I•Y k):=by rw [comm_reverse,ZX]
  fin_cases i <;> norm_num [generator,eps,Fin.sum_univ_succ,XY,YZ,ZX,YX,ZY,XZ,
    smul_smul,Complex.I_mul_I,smul_neg]
  <;> module

/-- Restricted source propagator in the original hard scalar sector,
applied to a literal color matrix. p0,p6 stand for the independent
spacetime Green kernels at m²=0,6, with common normalization. -/
def hardL1(k:ℕ)(p0 p6:ℂ)(i j:Fin 3)(a:M k):M k :=
  (if i=j then 2*p0/3+p6/3 else 0)•spinOneProjector k a+
    ((p0-p6)/3)•(∑l:Fin 3,(-Complex.I*eps i j l)•
      comm (generator k l) (spinOneProjector k a))

theorem actual_collective_propagator(k:ℕ)(K:2≤k)(p0 p6:ℂ)(i:Fin 3):
    ∑j:Fin 3,hardL1 k p0 p6 i j (generator k j)=p6•generator k i:=by
  unfold hardL1
  simp_rw [projector_generator k K]
  rw [sum_add_distrib,←smul_sum,actual_skew_collective]
  have H:∑j:Fin 3,(if i=j then 2*p0/3+p6/3 else 0)•generator k j=
      (2*p0/3+p6/3)•generator k i:=by
    rw [sum_eq_single i]
    · simp
    · intro b _ J;simp [Ne.symm J]
    · simp
  rw [H,smul_smul]
  module

#print axioms generator_gram
#print axioms projector_generator
#print axioms actual_collective_propagator
end AdS5CFT4.Perturbative.DefectCorrelator
