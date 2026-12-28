import AdS5CFT4.Moduli.LLMCrossingAxis
/-! The actual ambient mixed S³×S³ Riemann curvature at the
genuine black/white crossing. The original LLM base, actual
round-sphere coordinate Gram, literal partial derivatives and
full Christoffel contraction are used; the restricted axial
submanifold by itself would not establish this sectional curvature. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Crossing
open Real Set MeasureTheory Filter Matrix Mixed Complex
open scoped Topology Matrix BigOperators

def chartBase(q:Fin 4→ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  let H:=warp hInv q
  let u:=HalfPlane.fieldX black (xy q) (q 3)
  let v:=HalfPlane.fieldY black (xy q) (q 3)
  !![-H,-H*u,-H*v,0; -H*u,1/H-H*u^2,-H*u*v,0;
    -H*v,-H*u*v,1/H-H*v^2,0; 0,0,0,1/H]
def chart:BlockChart where
  B:=chartBase
  P:=warp spherePlus
  M:=warp sphereMinus
  plus:=sphereChart
  minus:=sphereChart
def center(y:ℝ):ChartPoint:=(point y,0,0)
def invBase(y:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  Matrix.diagonal (fun k=>if k=0 then -(1/(2*y)) else 2*y)

theorem actual_center_base {y:ℝ}(hy:0<y):
    chartBase (point y)=Matrix.diagonal (fun k=>if k=0 then -2*y else 1/(2*y)):=by
  have z:xy (point y)=0:=rfl
  have Y:point y 3=y:=rfl
  have h:warp hInv (point y)=2*y:=by unfold warp;rw [z,Y,(center_warps hy).1]
  unfold chartBase
  rw [h,z,Y,(center_connection y).1,(center_connection y).2]
  ext i j
  fin_cases i <;>fin_cases j <;>simp [Matrix.diagonal]
  all_goals ring

theorem actual_inverse {y:ℝ}(hy:0<y):chartBase (point y)*invBase y=1:=by
  rw [actual_center_base hy,invBase,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext k
  by_cases k0:k=0 <;>simp [k0,hy.ne'] <;>field_simp

theorem actual_sphere_warps {y:ℝ}(hy:0<y):
    chart.P (point y)=y ∧ chart.M (point y)=y:=by
  change warp spherePlus (point y)=y ∧ warp sphereMinus (point y)=y
  unfold warp
  rw [show xy (point y)=0 from rfl,show point y 3=y from rfl]
  exact (center_warps hy).2

theorem actual_jet {y:ℝ}(hy:0<y)(k:Fin 4):
    (chartJet chart (center y)).dP k=(if k=3 then 1 else 0) ∧
    (chartJet chart (center y)).dM k=(if k=3 then 1 else 0):=by
  have P:=sphere_axis_jets hy spherePlus (by intro s h;simp [spherePlus]) k
  have M:=sphere_axis_jets hy sphereMinus (by intro s h;simp [sphereMinus]) k
  exact ⟨P.deriv,M.deriv⟩

/-- The mixed Riemann entry divided by the true two tangent norms in
the round charts, at an arbitrary angular normal-frame pair i,j. -/
def curvature(y:ℝ)(i j:Fin 3):ℝ:=
  let q:=center y
  riemann chart q (inv (invBase y) (chart.P q.1) (chart.M q.1))
    (chartJet chart q) (.p i) (.m j)/(chart.P q.1*chart.M q.1)

theorem actual_section {y:ℝ}(hy:0<y)(i j:Fin 3):curvature y i j= -1/(2*y):=by
  have p(k:Fin 4):=(actual_jet hy k).1
  have m(k:Fin 4):=(actual_jet hy k).2
  have w:=actual_sphere_warps hy
  have r:invBase y 3 3=2*y:=by simp [invBase,Matrix.diagonal]
  change riemann chart (center y) (inv (fun k l=>invBase y k l) (chart.P (point y)) (chart.M (point y)))
    (chartJet chart (center y)) (.p i) (.m j)/(chart.P (point y)*chart.M (point y))=_
  rw [w.1,w.2]
  rw [height_section chart (center y) (fun k l=>invBase y k l) (chartJet chart (center y)) y y (2*y) 1 1 p m r i j]
  field_simp <;>ring

theorem curvature_axis_limit (i j:Fin 3):
    Tendsto (fun y=>y*curvature y i j) (𝓝[>] 0) (𝓝 (-1/2)) ∧
    Tendsto (fun y=>curvature y i j) (𝓝[>] 0) atBot:=by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
    rw [actual_section hy]
    field_simp [show y≠0 from (show 0<y from hy).ne']
  · have h:Tendsto (fun y:ℝ=>y⁻¹) (𝓝[>] 0) atTop:=tendsto_inv_nhdsGT_zero
    have z:=h.const_mul_atTop_of_neg (show -(1/2:ℝ)<0 by norm_num)
    apply z.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
    rw [actual_section hy]
    ring

#print axioms actual_inverse
#print axioms actual_section
#print axioms curvature_axis_limit
end AdS5CFT4.Moduli.LLM.Crossing
