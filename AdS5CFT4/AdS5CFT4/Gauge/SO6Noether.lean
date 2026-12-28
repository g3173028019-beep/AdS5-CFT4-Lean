import AdS5CFT4.Gauge.SO6ScalarEquation
/-! Exact local non-Abelian Noether identity of the chosen 5d
parity-even scalar/gauge matrix action. The double divergence of the
antisymmetric displacement is not simply set to zero: it becomes
the field-strength commutator, precisely canceled by the variation
of the scalar-dependent gauge kinetic term. The Chern-Simons
sector is separate (its Bianchi identity required for full EOM).
-/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators

def contract(f:Ix→Ix→Mat):Mat:=∑i:Ix,∑j:Ix,(lorentz i*lorentz j)•f i j

theorem contract_swap(f:Ix→Ix→Mat):contract (fun i j=>f j i)=contract f:=by
  unfold contract
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  rw [mul_comm]

theorem contract_sub(f g:Ix→Ix→Mat):
    contract (fun i j=>f i j-g i j)=contract f-contract g:=by
  unfold contract
  simp_rw [smul_sub,Finset.sum_sub_distrib]

theorem contract_smul(a:ℝ)(f:Ix→Ix→Mat):
    contract (fun i j=>a•f i j)=a•contract f:=by
  unfold contract
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [smul_comm (lorentz i*lorentz j)]

theorem contract_neg(f:Ix→Ix→Mat):contract (fun i j=> -f i j)= -contract f:=by
  simpa using contract_smul (-1) f

theorem cov2_neg(g:ℝ)(A:Ix→Mat)(dA:Ix→Ix→Mat)(X:Mat)(dX:Ix→Mat)
    (ddX:Ix→Ix→Mat)(a b:Ix):
    cov2 g A dA (-X) (fun i=> -dX i) (fun i j=> -ddX i j) a b=
      -cov2 g A dA X dX ddX a b:=by
  unfold cov2 cov bracket
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub,smul_smul,Matrix.mul_assoc,neg_mul,mul_neg]
  module

def displacementCov2(g:ℝ)(A:Ix→Mat)(dA:Ix→Ix→Mat)
    (Q:Ix→Ix→Mat)(dQ:Ix→Ix→Ix→Mat)(ddQ:Ix→Ix→Ix→Ix→Mat)
    (a b i j:Ix):Mat:=
  cov2 g A dA (Q i j) (fun k=>dQ k i j) (fun k l=>ddQ k l i j) a b

theorem actual_displacement_cov2_anti(g:ℝ)(A:Ix→Mat)(dA:Ix→Ix→Mat)
    (Q:Ix→Ix→Mat)(dQ:Ix→Ix→Ix→Mat)(ddQ:Ix→Ix→Ix→Ix→Mat)
    (q:∀i j,Q j i= -Q i j)(dq:∀a i j,dQ a j i= -dQ a i j)
    (dd:∀a b i j,ddQ a b j i= -ddQ a b i j)(a b i j:Ix):
    displacementCov2 g A dA Q dQ ddQ a b j i=
      -displacementCov2 g A dA Q dQ ddQ a b i j:=by
  unfold displacementCov2
  simp_rw [q i j,dq _ i j,dd _ _ i j]
  exact cov2_neg g A dA (Q i j) (fun k=>dQ k i j) (fun k l=>ddQ k l i j) a b

theorem actual_double_divergence(g:ℝ)(A:Ix→Mat)(dA:Ix→Ix→Mat)
    (Q:Ix→Ix→Mat)(dQ:Ix→Ix→Ix→Mat)(ddQ:Ix→Ix→Ix→Ix→Mat)
    (q:∀i j,Q j i= -Q i j)(dq:∀a i j,dQ a j i= -dQ a i j)
    (dd:∀a b i j,ddQ a b j i= -ddQ a b i j)
    (smooth:∀a b i j,ddQ a b i j=ddQ b a i j):
    contract (fun i j=>displacementCov2 g A dA Q dQ ddQ j i i j)=
      (-g/2)•contract (fun i j=>bracket (curvature g A dA i j) (Q i j)):=by
  let X:=fun i j=>displacementCov2 g A dA Q dQ ddQ j i i j
  let Y:=fun i j=>displacementCov2 g A dA Q dQ ddQ i j i j
  let C:=fun i j=>bracket (curvature g A dA i j) (Q i j)
  have B:contract Y= -contract X:=by
    calc contract Y=contract (fun i j=>Y j i):=(contract_swap Y).symm
         _=contract (fun i j=> -X i j):=by
           congr 1;funext i j
           exact actual_displacement_cov2_anti g A dA Q dQ ddQ q dq dd j i i j
         _= -contract X:=contract_neg X
  have J(i j:Ix):X i j-Y i j= -g•C i j:=by
    unfold X Y C displacementCov2
    rw [actual_cov_commutator g A dA _ _ _ j i (smooth j i i j),
      curvature_antisymmetric g A dA j i]
    unfold bracket
    simp only [neg_mul,mul_neg,neg_smul,smul_sub]
    module
  have E:contract X-contract Y= -g•contract C:=by
    rw [←contract_sub]
    simp_rw [J]
    exact contract_smul (-g) C
  rw [B] at E
  change contract X=(-g/2)•contract C
  calc contract X=(1/2:ℝ)•(contract X-(-contract X)):=by module
       _=(1/2:ℝ)•(-g•contract C):=by rw [E]
       _=_:=by module

def gaugeEuler(g:ℝ)(T:Mat)(P:Ix→Mat)(DQ:Ix→Ix→Ix→Mat)(j:Ix):Mat:=
  (-1/2:ℝ)•(∑i:Ix,(lorentz i*lorentz j)•DQ i i j)+
    (g/2)•lorentz j•scalarCurrent T (P j)

/-- Divergence of the true vector Euler row: DDQ is the actual
twice-covariant derivative of Q. The derivative of [S,P] also
contains DS, so it cannot be replaced by a bare linear current. -/
def gaugeDivergence(g:ℝ)(T:Mat)(P DP:Ix→Mat)(DDQ:Ix→Ix→Ix→Ix→Mat):Mat:=
  (-1/2:ℝ)•contract (fun i j=>DDQ j i i j)+
    (g/2)•(∑i:Ix,lorentz i•currentDerivative T⁻¹ (P i) (DP i))

theorem actual_noether_identity {T:Mat}(hn:T.det≠0)(g:ℝ)
    (A:Ix→Mat)(dA:Ix→Ix→Mat)(P DP:Ix→Mat)
    (dQ:Ix→Ix→Ix→Mat)(ddQ:Ix→Ix→Ix→Ix→Mat)
    (dq:∀a i j,dQ a j i= -dQ a i j)
    (dd:∀a b i j,ddQ a b j i= -ddQ a b i j)
    (smooth:∀a b i j,ddQ a b i j=ddQ b a i j):
    let F:=curvature g A dA
    let Q:=fun i j=>displacement T (F i j)
    gaugeDivergence g T P DP (displacementCov2 g A dA Q dQ ddQ)+g•bracket T (scalarEuler g T P DP F)=0:=by
  let F:=curvature g A dA
  let Q:=fun i j=>displacement T (F i j)
  have Qanti(i j:Ix):Q j i= -Q i j:=by
    unfold Q F displacement
    rw [curvature_antisymmetric g A dA j i]
    noncomm_ring
  have D:=actual_double_divergence g A dA Q dQ ddQ Qanti dq dd smooth
  change gaugeDivergence g T P DP (displacementCov2 g A dA Q dQ ddQ)+
    g•bracket T (scalarEuler g T P DP F)=0
  rw [gaugeDivergence,D,actual_scalarEuler_comm hn]
  change (-1/2:ℝ)•((-g/2)•contract (fun i j=>bracket (F i j) (Q i j)))+
    (g/2)•(∑i:Ix,lorentz i•currentDerivative T⁻¹ (P i) (DP i))+
    g•((-(1/2):ℝ)•(∑i:Ix,lorentz i•currentDerivative T⁻¹ (P i) (DP i))+
      (-(1/4):ℝ)•contract (fun i j=>bracket (F i j) (Q i j)))=0
  module

#print axioms actual_double_divergence
#print axioms actual_noether_identity
end AdS5CFT4.Gauge.SO6
