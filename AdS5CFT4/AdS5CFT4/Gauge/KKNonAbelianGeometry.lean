import AdS5CFT4.Gauge.SO6MatrixFields
/-! Actual horizontal distribution of a round S5 metric bundle
with arbitrary noncommuting SO(6) angular source B. The
dimensionless connection is the physical connection appearing
in DY=dY+B Y (if original gauge field is A, B=g A).
This is the metric part only, with fixed round fibre and no
assertion of the nonlinear IIB equations or five-form completion. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

abbrev I:=Fin 6
abbrev X:=Fin 5
abbrev Vec:=I→ℝ
abbrev Base:=X→ℝ
abbrev Mat:=Matrix I I ℝ
abbrev BMat:=Matrix X X ℝ
abbrev Conn:=X→Mat

def dot(u v:Vec):ℝ:=∑i:I,u i*v i
def action(A:Mat)(u:Vec):Vec:=A*ᵥ u
def skew(A:Mat):Prop:=∀i j,A i j= -A j i
def tangent(y u:Vec):Prop:=dot y u=0
def unit(y:Vec):Prop:=dot y y=1

theorem dot_comm(u v:Vec):dot u v=dot v u:=by unfold dot;simp_rw [mul_comm]
theorem skew_pair(A:Mat)(h:skew A)(u v:Vec):dot u (action A v)= -dot (action A u) v:=by
  unfold dot action Matrix.mulVec dotProduct
  simp_rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f:=fun i j=>u i*(A i j*v j))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h j i]
  ring
theorem generator_tangent(A:Mat)(h:skew A)(y:Vec):tangent y (action A y):=by
  unfold tangent
  have J:=skew_pair A h y y
  rw [dot_comm (action A y) y] at J
  linarith
theorem neg_tangent {y u:Vec}(h:tangent y u):tangent y (-u):=by
  unfold tangent dot at *
  simp_rw [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  rw [h,neg_zero]
theorem sum_tangent(B:Conn)(h:∀μ,skew (B μ))(x:Base)(y:Vec):
    tangent y (fun i=>∑μ:X,x μ*action (B μ) y i):=by
  unfold tangent dot
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have E(μ:X):(∑i:I,y i*(x μ*action (B μ) y i))=x μ*dot y (action (B μ) y):=by
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have Z(μ:X):dot y (action (B μ) y)=0:=generator_tangent (B μ) (h μ) y
  simp_rw [E,Z,mul_zero]
  simp

def verticalPart(B:Conn)(x:Base)(y u:Vec):Vec:=fun i=>u i+∑μ:X,x μ*action (B μ) y i
def horizontal(B:Conn)(x:Base)(y:Vec):Vec:=fun i=> -∑μ:X,x μ*action (B μ) y i
theorem horizontal_tangent(B:Conn)(h:∀μ,skew (B μ))(x:Base)(y:Vec):
    tangent y (horizontal B x y):=neg_tangent (sum_tangent B h x y)
theorem true_DY_horizontal(B:Conn)(x:Base)(y:Vec):
    verticalPart B x y (horizontal B x y)=0:=by funext i;simp [verticalPart,horizontal]
theorem true_DY_vertical(B:Conn)(y u:Vec):verticalPart B 0 y u=u:=by
  funext i;simp [verticalPart]

def basePair(g:BMat)(x z:Base):ℝ:=∑μ:X,∑ν:X,g μ ν*x μ*z ν
def bundleMetric(g:BMat)(B:Conn)(L:ℝ)(y:Vec)(x z:Base)(u v:Vec):ℝ:=
    basePair g x z+L^2*dot (verticalPart B x y u) (verticalPart B z y v)
theorem actual_horizontal_metric(g:BMat)(B:Conn)(L:ℝ)(y:Vec)(x z:Base):
    bundleMetric g B L y x z (horizontal B x y) (horizontal B z y)=basePair g x z:=by
  rw [bundleMetric,true_DY_horizontal,true_DY_horizontal]
  simp [dot]
theorem actual_fibre_metric(g:BMat)(B:Conn)(L:ℝ)(y u v:Vec):
    bundleMetric g B L y 0 0 u v=L^2*dot u v:=by
  rw [bundleMetric,true_DY_vertical,true_DY_vertical]
  simp [basePair]
theorem actual_orthogonal(g:BMat)(B:Conn)(L:ℝ)(y u:Vec)(x:Base):
    bundleMetric g B L y x 0 (horizontal B x y) u=0:=by
  rw [bundleMetric,true_DY_horizontal,true_DY_vertical]
  simp [basePair,dot]
theorem gauge_action_isometry_jet(A:Mat)(h:skew A)(u v:Vec):
    HasDerivAt (fun t:ℝ=>dot (fun i=>u i+t*action A u i) (fun i=>v i+t*action A v i)) 0 0:=by
  unfold dot
  have J:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>
    (((hasDerivAt_id' (0:ℝ)).mul_const (action A u i)).const_add (u i)).fun_mul
      (((hasDerivAt_id' (0:ℝ)).mul_const (action A v i)).const_add (v i)))
  apply J.congr_deriv
  simp only [one_mul,zero_mul,add_zero,Finset.sum_add_distrib]
  have A0:=skew_pair A h u v
  unfold dot at A0
  linarith
#print axioms generator_tangent
#print axioms horizontal_tangent
#print axioms actual_horizontal_metric
#print axioms gauge_action_isometry_jet
end AdS5CFT4.Gauge.KKNonAbelian
