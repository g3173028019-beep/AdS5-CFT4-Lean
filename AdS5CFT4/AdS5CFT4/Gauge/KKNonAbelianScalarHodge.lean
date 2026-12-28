import AdS5CFT4.Gauge.KKNonAbelianCartesian
/-! Actual local five-dimensional Hodge star of a two-form on an
oriented signature frame 01234. Its ten independent three-form
components and the ten complementary wedge terms give
(*P)∧Q/ε₅=½ Σ εμεν Pμν Qμν. This is the original electric
five-form scalar-source contraction, not a fitted quadratic norm.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

abbrev TwoForm:=X→X→ℝ
def formSkew(P:TwoForm):Prop:=∀μ ν,P μ ν= -P ν μ
abbrev StarSlots:=Fin 10→ℝ
/-- Slot order 234,134,124,123,034,024,023,014,013,012,
the complements of the lexicographically ordered pairs. -/
def starTwo(ε:X→ℝ)(P:TwoForm):StarSlots:=
    ![ε 0*ε 1*P 0 1,-ε 0*ε 2*P 0 2,ε 0*ε 3*P 0 3,-ε 0*ε 4*P 0 4,
      ε 1*ε 2*P 1 2,-ε 1*ε 3*P 1 3,ε 1*ε 4*P 1 4,ε 2*ε 3*P 2 3,
      -ε 2*ε 4*P 2 4,ε 3*ε 4*P 3 4]
def wedgeStarTwo(H:StarSlots)(Q:TwoForm):ℝ:=
    H 0*Q 0 1-H 1*Q 0 2+H 2*Q 0 3-H 3*Q 0 4+
    H 4*Q 1 2-H 5*Q 1 3+H 6*Q 1 4+H 7*Q 2 3-H 8*Q 2 4+H 9*Q 3 4
def hodgeWedge(ε:X→ℝ)(P Q:TwoForm):ℝ:=wedgeStarTwo (starTwo ε P) Q

theorem form_diagonal_zero(P:TwoForm)(hp:formSkew P)(i:X):P i i=0:=by linarith [hp i i]
theorem actual_hodgeWedge(ε:X→ℝ)(P Q:TwoForm)(hp:formSkew P)(hq:formSkew Q):
    hodgeWedge ε P Q=(∑μ:X,∑ν:X,ε μ*ε ν*P μ ν*Q μ ν)/2:=by
  unfold hodgeWedge wedgeStarTwo starTwo
  simp [Fin.sum_univ_succ]
  rw [form_diagonal_zero P hp 0,form_diagonal_zero P hp 1,form_diagonal_zero P hp 2,
    form_diagonal_zero P hp 3,form_diagonal_zero P hp 4]
  rw [hp 1 0,hp 2 0,hp 3 0,hp 4 0,hp 2 1,hp 3 1,hp 4 1,hp 3 2,hp 4 2,hp 4 3]
  rw [hq 1 0,hq 2 0,hq 3 0,hq 4 0,hq 2 1,hq 3 1,hq 4 1,hq 3 2,hq 4 2,hq 4 3]
  ring
theorem hodgeWedge_symm(ε:X→ℝ)(P Q:TwoForm):hodgeWedge ε P Q=hodgeWedge ε Q P:=by
  simp [hodgeWedge,wedgeStarTwo,starTwo]
  ring
theorem hodgeWedge_neg_left(ε:X→ℝ)(P Q:TwoForm):
    hodgeWedge ε (-P) Q= -hodgeWedge ε P Q:=by
  simp [hodgeWedge,wedgeStarTwo,starTwo]
  ring
theorem hodgeWedge_neg_right(ε:X→ℝ)(P Q:TwoForm):
    hodgeWedge ε P (-Q)= -hodgeWedge ε P Q:=by
  simp [hodgeWedge,wedgeStarTwo,starTwo]
  ring

def curvatureForm(F:X→X→Mat)(i j:I):TwoForm:=fun μ ν=>F μ ν i j
def scalarSource(F:X→X→Mat)(ε:X→ℝ):Mat:=fun j k=>
    ∑i:I,hodgeWedge ε (curvatureForm F i j) (curvatureForm F i k)
theorem actual_scalarSource_symm(F:X→X→Mat)(ε:X→ℝ)(j k:I):
    scalarSource F ε j k=scalarSource F ε k j:=by
  unfold scalarSource
  apply Finset.sum_congr rfl
  intro i _
  exact hodgeWedge_symm _ _ _

/-- d(*Fij∧DYi∧DYj) on five horizontal and one vertical leg:
D(*F) has four horizontal legs, hence drops. Each D²Y=FY
term contributes with the actual sign from the three-form *F.
Overall Eq.(3) coefficient is −L³/2 for the unit B=gA source. -/
def raw_scalar_Bianchi(L:ℝ)(F:X→X→Mat)(ε:X→ℝ)(y w:Vec):ℝ:=
    -L^3/2*(∑i:I,∑j:I,∑k:I,
      (-hodgeWedge ε (curvatureForm F i j) (curvatureForm F i k)*y k*w j+
        hodgeWedge ε (curvatureForm F i j) (curvatureForm F j k)*y k*w i))

theorem actual_scalar_Bianchi_pair(L:ℝ)(F:X→X→Mat)(ε:X→ℝ)
    (hf:∀μ ν,skew (F μ ν))(y w:Vec):
    raw_scalar_Bianchi L F ε y w=L^3*matPair (scalarSource F ε) w y:=by
  have N (i j:I):curvatureForm F j i= -curvatureForm F i j:=by
    funext μ ν
    exact hf μ ν j i
  have E:(∑i:I,∑j:I,∑k:I,hodgeWedge ε (curvatureForm F i j) (curvatureForm F j k)*y k*w i)=
      -(∑i:I,∑j:I,∑k:I,hodgeWedge ε (curvatureForm F i j) (curvatureForm F i k)*y k*w j):=by
    rw [Finset.sum_comm]
    simp only [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [N i j,hodgeWedge_neg_left]
    ring
  unfold raw_scalar_Bianchi
  simp only [Finset.sum_add_distrib,neg_mul,Finset.sum_neg_distrib]
  rw [E]
  have J:(∑i:I,∑j:I,∑k:I,hodgeWedge ε (curvatureForm F i j) (curvatureForm F i k)*y k*w j)=
      matPair (scalarSource F ε) w y:=by
    unfold matPair dot action Matrix.mulVec dotProduct scalarSource
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [J]
  ring
#print axioms actual_hodgeWedge
#print axioms actual_scalarSource_symm
#print axioms actual_scalar_Bianchi_pair
end AdS5CFT4.Gauge.KKNonAbelian
