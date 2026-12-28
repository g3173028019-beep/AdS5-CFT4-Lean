import AdS5CFT4.Perturbative.MHVDoubleBoxThreeCut
/-! Actual two ways of placing the one-loop four-point subamplitude
on an outer s-channel cut. Unlike the three-tree cut, this uses
the physical scalar-box off-cut completion for the one-loop MHV
superamplitude (the numerator was already measured on its cut).
A scalar dressing multiplies the literal sewn exterior form, and
pulls through its linear Berezin projection. Both orientations
give the same double-box numerator and correctly routed edges. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleBoxSew
open MHVCut Matrix

abbrev M4 := Matrix (Fin 2) (Fin 2) ℂ
def P (K : Kin) : M4 := p K 0+p K 1

theorem cutP (K : Kin) : p K 4+p K 5=P K := K.leftMom.symm
theorem right_sub_t (K : Kin) : (p K 5+p K 2).det=d2 K := by
  have E:p K 2+p K 3= -(p K 4+p K 5):=K.rightMom
  have A:p K 5+p K 2= -(p K 3+p K 4):=by
    calc
      _=(p K 2+p K 3)+(p K 4+p K 5)-(p K 3+p K 4):=by abel
      _=_:=by rw [E];abel
  rw [A,Matrix.det_neg]
  norm_num [d2]
theorem left_sub_t (K : Kin) : (p K 1-p K 5).det=d1 K := by
  unfold d1
  congr 1
  calc
    _=(p K 0+p K 1)-p K 5-p K 0 := by abel
    _=_:=by rw [show p K 0+p K 1=p K 4+p K 5 from K.leftMom];abel

def leftRails (K : Kin) (l : M4) :=
  l.det*(l-p K 0).det*(l-P K).det
def rightRails (K : Kin) (r : M4) :=
  r.det*(r+p K 3).det*(r-P K).det
def fullDen (K : Kin) (l r : M4) :=
  leftRails K l*(l-r).det*rightRails K r

def rightBox (K : Kin) (r : M4) :=
  r.det*(r-p K 4).det*(r-p K 4-p K 5).det*(r+p K 3).det
def leftBox (K : Kin) (l : M4) :=
  l.det*(l-p K 0).det*(l-p K 0-p K 1).det*(l-p K 4).det

-- Once the two cut edges on either side are removed, retain precisely
-- the one outer and the four box denominators. No division by zero
-- through the original on-shell denominator is used.
def remainingRight (K : Kin) (r : M4) := d1 K*(p K 4-r).det*rightRails K r
def remainingLeft (K : Kin) (l : M4) := leftRails K l*(l-p K 4).det*d2 K

theorem right_edge_product (K : Kin) (r : M4) :
    d1 K*rightBox K r=remainingRight K r := by
  unfold rightBox remainingRight rightRails
  rw [show r-p K 4-p K 5=r-P K by rw [←cutP];abel,
    show p K 4-r= -(r-p K 4) by abel,Matrix.det_neg]
  norm_num
  ring

theorem left_edge_product (K : Kin) (l : M4) :
    d2 K*leftBox K l=remainingLeft K l := by
  unfold leftBox remainingLeft leftRails P
  rw [show l-p K 0-p K 1=l-(p K 0+p K 1) by abel]
  ring

theorem massless_bispinor (u v : W) : (mom u v).det=0 := by
  simp [Matrix.det_fin_two,mom]
  ring

theorem outer_cut_edges (K : Kin) :
    (p K 4).det=0 ∧ (p K 4-P K).det=0 := by
  constructor
  · apply massless_bispinor
  · rw [←cutP,show p K 4-(p K 4+p K 5)= -p K 5 by abel,Matrix.det_neg]
    simp [p,massless_bispinor]

def measuredDressed (K : Kin) (F : ℂ) : ℂ :=
  MHVCut.topReadout (F • MHVCut.cutGrade
    (K.u 0) (K.u 1) (K.u 2) (K.u 3) (K.u 4) (K.u 5))/(ptL K*ptR K)

theorem measured_dressing (K : Kin) (F : ℂ) :
    measuredDressed K F=F*cut K := by
  unfold measuredDressed cut ptL ptR MHVCut.coefficient
  rw [map_smul,smul_eq_mul,mul_div_assoc]

-- Input: the four-dimensional one-loop MHV scalar box completion
-- on the regular off-cut patch. Its subamplitude coefficient is
-- the previously measured one-loop numerator −s_sub t_sub.
def rightDressing (K : Kin) (r : M4) :=
  -(p K 4+p K 5).det*(p K 5+p K 2).det/rightBox K r
def leftDressing (K : Kin) (l : M4) :=
  -(p K 0+p K 1).det*(p K 1-p K 5).det/leftBox K l

theorem actual_right_placement (K : Kin) (R : Regular K) (r : M4)
    (h1 : d1 K≠0) (h2 : d2 K≠0) (hB:rightBox K r≠0):
    measuredDressed K (rightDressing K r) * remainingRight K r=
      s K^2*t K*tree K := by
  rw [measured_dressing,actual_scalar_box_cut K R h1 h2,←right_edge_product]
  unfold rightDressing
  rw [cutP,right_sub_t]
  change (-s K*d2 K/rightBox K r)*(-(s K*t K)*tree K/(d1 K*d2 K))*
    (d1 K*rightBox K r)=s K^2*t K*tree K
  field_simp [h1,h2,hB]

theorem actual_left_placement (K : Kin) (R : Regular K) (l : M4)
    (h1 : d1 K≠0) (h2 : d2 K≠0) (hB:leftBox K l≠0):
    measuredDressed K (leftDressing K l) * remainingLeft K l=
      s K^2*t K*tree K := by
  rw [measured_dressing,actual_scalar_box_cut K R h1 h2,←left_edge_product]
  unfold leftDressing
  rw [left_sub_t]
  change (-s K*d1 K/leftBox K l)*(-(s K*t K)*tree K/(d1 K*d2 K))*
    (d2 K*leftBox K l)=s K^2*t K*tree K
  field_simp [h1,h2,hB]

/-- BRY hep-ph/9702424 Eq.(12), q=-r. The signs from reversing
a two-spinor matrix cancel in its determinant. -/
theorem actual_momentum_double_box (K : Kin) (l r : M4) :
    l.det*(l-p K 0).det*(l-p K 0-p K 1).det*
      (l+(-r)).det*(-r).det*(-r-p K 3).det*(-r-p K 2-p K 3).det=
        fullDen K l r := by
  unfold fullDen leftRails rightRails
  have E:p K 2+p K 3= -(P K):=K.rightMom.trans (congrArg Neg.neg (cutP K))
  rw [show l-p K 0-p K 1=l-P K by unfold P;abel,
    show l+-r=l-r by abel,
    show -r-p K 3= -(r+p K 3) by abel,
    show -r-p K 2-p K 3= -(r+(p K 2+p K 3)) by abel,
    E, show r+-P K=r-P K by abel]
  simp only [Matrix.det_neg,Fintype.card_fin]
  norm_num
  ring

end AdS5CFT4.Perturbative.DoubleBoxSew
#print axioms AdS5CFT4.Perturbative.DoubleBoxSew.actual_right_placement
#print axioms AdS5CFT4.Perturbative.DoubleBoxSew.actual_left_placement
#print axioms AdS5CFT4.Perturbative.DoubleBoxSew.actual_momentum_double_box
