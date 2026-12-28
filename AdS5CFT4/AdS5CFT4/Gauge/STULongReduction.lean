import AdS5CFT4.Gauge.STULongEinsteinMatter
import AdS5CFT4.Gauge.STULongWarpRicci
import AdS5CFT4.Gauge.STULongScalarEquation
/-! Actual longitudinal selected 5D Einstein rows iff the external
3D Einstein rows and the dynamical transverse scale equation.
In Einstein frame the six local matter scalars are B, two
constrained x_i, and three dual electric axions; the 3D metric
still carries all Einstein constraints. No decoupled master
spectrum is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators
structure Event where
  L : ℝ
  B : ℝ
  b : V
  H : V2
  D : N→N→N→N→ℝ
  x : V
  dx : N→V
  θ : N→V
  sym : ∀i j,H i j=H j i
def originalExternal(P:Event):Prop:=∀j k:N,
  Ric P.B P.b P.H P.D (ext j) (ext k)=src5 P.L P.B P.x P.dx P.θ (ext j) (ext k)
def originalInternal(P:Event):Prop:=∀j:X,3≤j.val→
  Ric P.B P.b P.H P.D j j=src5 P.L P.B P.x P.dx P.θ j j
def chargeNorm(P:Event):ℝ:=∑i:N,y P.B (P.x i)*normθ (P.θ i)
def breathing(P:Event):Prop:=lap P.H=potential P.L P.B P.x/3-chargeNorm P/6
def reducedExternal(P:Event):Prop:=∀j k:N,
  baseRic P.D j k=6*P.b j*P.b k+kinX P.dx (ext j) (ext k)+
    (∑i:N,y P.B (P.x i)*P.θ i j*P.θ i k/2)-potential P.L P.B P.x*g0 j k
theorem Ric_ext(P:Event)(j k:N):
    Ric P.B P.b P.H P.D (ext j) (ext k)=baseRic P.D j k+2*g0 j k*lap P.H-6*P.b j*P.b k:=by
  rw [actual_Ric P.B P.b P.H P.D P.sym]
  fin_cases j <;>fin_cases k <;>norm_num [RicExpected,liftRic,ext,g0,δ,η,STULongDual.η,grad]
  all_goals ring
theorem Ric_int(P:Event)(j:X)(hj:3≤j.val):
    Ric P.B P.b P.H P.D j j= -exp (6*P.B)*lap P.H:=by
  rw [actual_Ric P.B P.b P.H P.D P.sym]
  simp [RicExpected,liftRic,δ,show ¬j.val<3 by omega]
theorem internal_iff(P:Event):originalInternal P↔breathing P:=by
  unfold originalInternal breathing chargeNorm
  constructor
  · intro H
    have E:=H 3 (by decide)
    rw [Ric_int P 3 (by decide),src5int P.L P.B P.x P.dx P.θ 3 (by decide)] at E
    have Z:exp (6*P.B)≠0:=(exp_pos _).ne'
    have A: exp (6*P.B)*(lap P.H-(potential P.L P.B P.x/3-(∑i:N,y P.B (P.x i)*normθ (P.θ i))/6))=0:=by
      linear_combination -E
    exact sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_left Z)
  · intro H j hj
    rw [Ric_int P j hj,src5int P.L P.B P.x P.dx P.θ j hj,H];ring
theorem external_read(P:Event)(B:breathing P):
    originalExternal P↔reducedExternal P:=by
  unfold originalExternal reducedExternal
  constructor
  · intro H j k
    have E:=H j k
    rw [Ric_ext,src5ext] at E
    unfold breathing chargeNorm at B
    rw [B] at E
    norm_num [Fin.sum_univ_three] at E ⊢
    -- retain arbitrary metric and all three physical gradients
    linear_combination E
  · intro H j k
    rw [Ric_ext,src5ext,H j k]
    unfold breathing chargeNorm at B
    rw [B]
    norm_num [Fin.sum_univ_three]
    ring
theorem actual_Einstein_equivalence(P:Event):
    (originalExternal P∧originalInternal P)↔(reducedExternal P∧breathing P):=by
  constructor
  · rintro ⟨A,B⟩
    have H:breathing P:=(internal_iff P).mp B
    exact ⟨(external_read P H).mp A,H⟩
  · rintro ⟨A,B⟩
    exact ⟨(external_read P B).mpr A,(internal_iff P).mpr B⟩
#print axioms actual_Einstein_equivalence
end AdS5CFT4.Gauge.STULong
