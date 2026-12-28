import AdS5CFT4.Moduli.CoulombKineticMinimum
/-! The same kinetic quotient for residual velocities in arbitrary
centralizer blocks. Unlike a chosen diagonal eigenvalue path,
entries inside a coincident block can be non-diagonal. Their
horizontal energy and the vertical color energy are pointwise
orthogonal because they have disjoint root support. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombKinetic
open Matrix Finset
open scoped Matrix BigOperators

def generalJet {N:ℕ}(x:Positions N)(Y:Scalars N)(A:Color N):Scalars N:=
  fun I=>Y I+(-Complex.I) • bracket A (diagonalScalars x I)
def blockJet {N:ℕ}(x:Positions N)(R:Scalars N)(K A:Color N):Scalars N:=
  fun I=>R I+gaugeVariation x (K-A) I
def generalEnergy {N:ℕ}(g:ℝ)(x:Positions N)(Y:Scalars N)(A:Color N):ℝ:=
  (∑I,((generalJet x Y A I)ᴴ*generalJet x Y A I).trace.re)/(2*g^2)
def generalGauss {N:ℕ}(x:Positions N)(Y:Scalars N)(A:Color N):Color N:=
  ∑I,bracket (diagonalScalars x I) (generalJet x Y A I)
def residualEnergy {N:ℕ}(g:ℝ)(R:Scalars N):ℝ:= (∑I,frobeniusSq (R I))/(2*g^2)

theorem general_split {N:ℕ}(x:Positions N)(Y R:Scalars N)(K A:Color N)
    (split:∀I,Y I=gaugeVariation x K I+R I):generalJet x Y A=blockJet x R K A:=by
  funext I
  rw [generalJet,blockJet,split]
  unfold gaugeVariation bracket
  simp only [sub_mul,mul_sub,smul_sub,neg_smul]
  abel

theorem block_entry_norm {N:ℕ}(x:Positions N)(R:Scalars N)(K A:Color N)
    (block:∀I J,Commute (diagonalScalars x J) (R I))(I:Fin 6)(a b:Fin N):
    Complex.normSq (blockJet x R K A I a b)=Complex.normSq (R I a b)+
      (displacement x a b I)^2*Complex.normSq ((K-A) a b):=by
  rw [blockJet,Matrix.add_apply,gaugeVariation_entry]
  by_cases h:x a=x b
  · simp [displacement,h]
  · have E:R I a b=0:=(diagonal_centralizer_iff x (R I)).mp (block I) a b h
    rw [E,Complex.normSq_zero,zero_add,zero_add,Complex.normSq_mul,Complex.normSq_mul,
      Complex.normSq_neg,Complex.normSq_I,one_mul,Complex.normSq_ofReal,pow_two,mul_comm]

theorem general_energy_split {N:ℕ}(g:ℝ)(x:Positions N)(Y R:Scalars N)(K A:Color N)
    (split:∀I,Y I=gaugeVariation x K I+R I)(block:∀I J,Commute (diagonalScalars x J) (R I)):
    generalEnergy g x Y A=residualEnergy g R+angular x K A/(2*g^2):=by
  rw [generalEnergy,general_split x Y R K A split]
  simp only [trace_adjoint_mul_self,Complex.ofReal_re,frobeniusSq,block_entry_norm x R K A block]
  simp_rw [sum_add_distrib]
  rw [add_div,residualEnergy]
  simp only [frobeniusSq]
  congr 1
  unfold angular
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp [massSq,sum_mul]

theorem general_gauss_equal {N:ℕ}(x:Positions N)(Y R:Scalars N)(K A:Color N)
    (split:∀I,Y I=gaugeVariation x K I+R I)(block:∀I J,Commute (diagonalScalars x J) (R I)):
    generalGauss x Y A=gauss x (0:Positions N) K A:=by
  rw [generalGauss,general_split x Y R K A split,gauss]
  apply sum_congr rfl
  intro I _
  rw [blockJet,residual_jet]
  have H:bracket (diagonalScalars x I) (R I)=0:=sub_eq_zero.mpr (block I I).eq
  have H₀:diagonalScalars (0:Positions N) I=0:=by simp [diagonalScalars]
  rw [H₀,zero_add]
  have J:bracket (diagonalScalars x I) (R I+gaugeVariation x (K-A) I)=
    bracket (diagonalScalars x I) (R I)+bracket (diagonalScalars x I) (gaugeVariation x (K-A) I):=by
    unfold bracket;simp only [mul_add,add_mul];abel
  rw [J,H,zero_add]

theorem general_equal_gauss {N:ℕ}{g:ℝ}(hg:g≠0)(x:Positions N)(Y R:Scalars N)(K A:Color N)
    (split:∀I,Y I=gaugeVariation x K I+R I)(block:∀I J,Commute (diagonalScalars x J) (R I)):
    generalEnergy g x Y A=residualEnergy g R ↔ generalGauss x Y A=0:=by
  rw [general_energy_split g x Y R K A split block,add_eq_left,div_eq_zero_iff,
    or_iff_left (by positivity:2*g^2≠0),angular_zero_iff,general_gauss_equal x Y R K A split block,
    gauss_iff_residual]

theorem general_min {N:ℕ}{g:ℝ}(hg:g≠0)(x:Positions N)(Y R:Scalars N){K:Color N}
    (hK:K.IsHermitian)(split:∀I,Y I=gaugeVariation x K I+R I)
    (block:∀I J,Commute (diagonalScalars x J) (R I)):
    IsLeast {e:ℝ|∃A:Color N,A.IsHermitian∧e=generalEnergy g x Y A} (residualEnergy g R):=by
  constructor
  · refine ⟨K,hK,?_⟩
    symm
    apply (general_equal_gauss hg x Y R K K split block).mpr
    rw [general_gauss_equal x Y R K K split block,gauss_iff_residual]
    intro a b _;simp
  · intro e he
    obtain ⟨A,_,rfl⟩:=he
    rw [general_energy_split g x Y R K A split block]
    have H:0≤angular x K A/(2*g^2):=div_nonneg (angular_nonneg x K A) (by positivity)
    linarith

#print axioms general_energy_split
#print axioms general_equal_gauss
#print axioms general_min
end AdS5CFT4.Moduli.CoulombKinetic
