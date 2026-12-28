import AdS5CFT4.Gauge.TwistedMagneticProduct
/-! Physical source unit A^I/L; F^I = L a_I dω = −L a_I dx dy/y².
All three Maxwell equations, true raised fields and the actual
five-dimensional stress; the Chern–Simons source vanishes since the
two-forms occupy the same two-plane. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic
open Matrix Real
open scoped BigOperators
abbrev Three:=Fin 3→ℝ
def gauge (L a y:ℝ):I→ℝ
  | .inl _=>0 | .inr i=> L*a*omega y i
def F (L a y:ℝ):I→I→ℝ
  | .inr i,.inr j=> -L*a/y^2*eps i j | _,_=>0
def upF (l H W r y L a:ℝ)(i j:I):ℝ:=∑k:I,∑q:I,inv l H W r y i k*inv l H W r y j q*F L a y k q
def fSq (l H W r y L a:ℝ):ℝ:=∑i:I,∑j:I,F L a y i j*upF l H W r y L a i j
def stress (l H W r y L a:ℝ)(i j:I):ℝ:=
  ((∑k:I,∑q:I,F L a y i k*inv l H W r y k q*F L a y j q)-
    met l H W r y i j*fSq l H W r y L a/6)/2
def raisedClosed (W y L a:ℝ):I→I→ℝ
  | .inr i,.inr j=> -(L*a)*y^2/W^2*eps i j | _,_=>0

theorem actual_F {y:ℝ}(hy:0<y)(L a r:ℝ)(i j:I):
    pdir i (fun _ t=>gauge L a t j) r y-pdir j (fun _ t=>gauge L a t i) r y=F L a y i j:=by
  rcases i with i|i <;>rcases j with j|j
  · simp [pdir,MagneticBTZ.dx,gauge,F]
  · simp [pdir,MagneticBTZ.dx,dy,gauge,F]
  · simp [pdir,MagneticBTZ.dx,dy,gauge,F]
  · have D:HasDerivAt (fun t:ℝ=>L*a*omega t 0) (L*a/y^2) y:=by
      have J:= (inverse_jet hy).const_mul (-(L*a))
      convert J using 1
      · funext t
        simp [omega,one_div,neg_div]
      · ring
    fin_cases i <;>fin_cases j <;>norm_num [pdir,dy,gauge,F,eps,omega,D.deriv]
    <;>field_simp [hy.ne'] <;>ring

theorem actual_raised {W y:ℝ}(hw:0<W)(hy:0<y)(l H r L a:ℝ)(i j:I):
    upF l H W r y L a i j=raisedClosed W y L a i j:=by
  rcases i with i|i <;>rcases j with j|j
  · simp [upF,inv,F,raisedClosed,Fintype.sum_sum_type]
  · simp [upF,inv,F,raisedClosed,Fintype.sum_sum_type]
  · simp [upF,inv,F,raisedClosed,Fintype.sum_sum_type]
  · fin_cases i <;>fin_cases j <;>norm_num [upF,inv,F,hi,raisedClosed,eps,Fintype.sum_sum_type,Fin.sum_univ_two] <;>
      field_simp [hw.ne',hy.ne'] <;>ring

theorem actual_norm {W y:ℝ}(hw:0<W)(hy:0<y)(l H r L a:ℝ):
    fSq l H W r y L a=2*(L*a/W)^2:=by
  unfold fSq;simp_rw [actual_raised hw hy]
  norm_num [Fintype.sum_sum_type,Fin.sum_univ_two,F,raisedClosed,eps]
  field_simp [hw.ne',hy.ne'];ring

def matter (W L a:ℝ)(i:I):ℝ:=match i with
  | .inl _=> -(L*a/W)^2/6 | .inr _=>(L*a/W)^2/3
theorem actual_stress {W y:ℝ}(hw:0<W)(hy:0<y)(l H r L a:ℝ)(i j:I):
    stress l H W r y L a i j=matter W L a i*met l H W r y i j:=by
  unfold stress;rw [actual_norm hw hy]
  rcases i with i|i <;>rcases j with j|j
  · simp [met,matter,F,inv,Fintype.sum_sum_type];ring
  · simp [met,matter,F,inv,Fintype.sum_sum_type]
  · simp [met,matter,F,inv,Fintype.sum_sum_type]
  · fin_cases i <;>fin_cases j <;>
      norm_num [Fin.sum_univ_two,F,eps,inv,hi,met,hg,matter,Fintype.sum_sum_type] <;>
      field_simp [hw.ne',hy.ne'] <;>ring

theorem CS_zero (L a b y:ℝ)(i j k q:I):
    F L a y i j*F L b y k q-F L a y i k*F L b y j q+F L a y i q*F L b y j k=0:=by
  rcases i with i|i <;>rcases j with j|j <;>rcases k with k|k <;>rcases q with q|q <;>simp [F]
  fin_cases i <;>fin_cases j <;>fin_cases k <;>fin_cases q <;>norm_num [eps] <;>ring

#print axioms actual_F
#print axioms actual_raised
#print axioms actual_norm
#print axioms actual_stress
#print axioms CS_zero
end AdS5CFT4.Gauge.TwistedMagnetic
