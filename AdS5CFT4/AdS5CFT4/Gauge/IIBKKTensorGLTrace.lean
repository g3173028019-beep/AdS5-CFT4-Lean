import AdS5CFT4.Gauge.IIBKKTensorGLCells
/-! Full normal-coordinate product Ricci variation in the TT external
scalar-harmonic sector. Mixed/internal rows vanish from the actual
trace/divergence constraints; the external row carries the correct
internal Laplacian mass. No maximally symmetric external curvature
is imposed. This is the uncontracted finite-mode GL geometric bridge. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear.GL
open Matrix Real
open scoped BigOperators
set_option maxRecDepth 2000
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBProduct (I J M MM block)

def modeRicci(g s:M)(E S:DDMat I)(P:ModeJet)(i j:J):ℝ:=
  linearRicci (block g s) (metricPerturb P) (blockSecond E S) (secondPerturb P) i j
def modeTrace(g:M)(P:ModeJet):ℝ:=∑k:I,∑l:I,g⁻¹ k l*P.H l k
def traceDerivative(g:M)(P:ModeJet)(a:I):ℝ:=∑k:I,∑l:I,g⁻¹ k l*P.D a l k
def tensorDiv(g:M)(P:ModeJet)(a:I):ℝ:=∑k:I,∑l:I,g⁻¹ k l*P.D l a k
def tensorDivRight(g:M)(P:ModeJet)(a:I):ℝ:=∑k:I,∑l:I,g⁻¹ k l*P.D k l a
def angularLaplacian(s:M)(P:ModeJet):ℝ:=∑k:I,∑l:I,s⁻¹ k l*P.DDY k l

theorem modeRicci_cells(g s:M)(E S:DDMat I)(P:ModeJet)(i j:J):
    modeRicci g s E S P i j=∑k:J,∑l:J,cell g s E S P i j k l:=
  linearRicci_cells _ _ _ _ _ _

theorem split_cells {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j:J):
    modeRicci g s E S P i j=
      (∑k:I,∑l:I,cell g s E S P i j (.inl k) (.inl l))+
      (∑k:I,∑l:I,cell g s E S P i j (.inr k) (.inr l)):=by
  have A(k l:I):cell g s E S P i j (.inl k) (.inr l)=0:=(mixed_contract0 hg hs E S P i j k l).1
  have B(k l:I):cell g s E S P i j (.inr k) (.inl l)=0:=(mixed_contract0 hg hs E S P i j k l).2
  rw [modeRicci_cells]
  simp_rw [Fintype.sum_sum_type,A,B]
  simp

theorem external_mode_row {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j:I):
    modeRicci g s E S P (.inl i) (.inl j)=
      P.Y*linearRicci g P.H E P.F i j-angularLaplacian s P*P.H i j/2:=by
  rw [split_cells hg hs]
  simp_rw [ext_ext_cell hg hs,ext_int_cell hg hs]
  have A:P.Y*linearRicci g P.H E P.F i j=
      ∑k:I,∑l:I,P.Y*linearCell g P.H E P.F i j k l:=by
    rw [linearRicci_cells];simp_rw [Finset.mul_sum]
  rw [←A]
  have B:(∑k:I,∑l:I,-(s⁻¹ k l*P.DDY k l*P.H i j)/2)=
      (-P.H i j/2)*angularLaplacian s P:=by
    unfold angularLaplacian
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro l _
    ring
  rw [B]
  ring

theorem internal_mode_row {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j:I):
    modeRicci g s E S P (.inr i) (.inr j)= -P.DDY j i*modeTrace g P/2:=by
  rw [split_cells hg hs]
  simp_rw [int_ext_cell hg hs,int_int_cell hg hs,Finset.sum_const_zero,add_zero]
  unfold modeTrace
  rw [show -P.DDY j i*(∑k:I,∑l:I,g⁻¹ k l*P.H l k)/2=
    (-P.DDY j i/2)*(∑k:I,∑l:I,g⁻¹ k l*P.H l k) by ring]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro l _
  ring

theorem left_mixed_mode_row {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j:I):
    modeRicci g s E S P (.inl i) (.inr j)=P.DY j*(tensorDiv g P i-traceDerivative g P i)/2:=by
  rw [split_cells hg hs]
  simp_rw [left_mixed_ext_cell hg hs,left_mixed_int_cell hg hs,Finset.sum_const_zero,add_zero]
  unfold tensorDiv traceDerivative
  simp_rw [←Finset.sum_sub_distrib]
  rw [show P.DY j*(∑k:I,∑l:I,(g⁻¹ k l*P.D l i k-g⁻¹ k l*P.D i l k))/2=
    (P.DY j/2)*(∑k:I,∑l:I,(g⁻¹ k l*P.D l i k-g⁻¹ k l*P.D i l k)) by ring]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro l _
  ring

theorem right_mixed_mode_row {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(i j:I):
    modeRicci g s E S P (.inr i) (.inl j)=P.DY i*(tensorDivRight g P j-traceDerivative g P j)/2:=by
  rw [split_cells hg hs]
  simp_rw [right_mixed_ext_cell hg hs,right_mixed_int_cell hg hs,Finset.sum_const_zero,add_zero]
  unfold tensorDivRight traceDerivative
  simp_rw [←Finset.sum_sub_distrib]
  rw [show P.DY i*(∑k:I,∑l:I,(g⁻¹ k l*P.D k l j-g⁻¹ k l*P.D j l k))/2=
    (P.DY i/2)*(∑k:I,∑l:I,(g⁻¹ k l*P.D k l j-g⁻¹ k l*P.D j l k)) by ring]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro l _
  ring

theorem inverse_symm(g:M)(h:g.IsSymm):∀i j:I,g⁻¹ j i=g⁻¹ i j:=by
  have H:g⁻¹ᵀ=g⁻¹:=by rw [Matrix.transpose_nonsing_inv,h]
  intro i j
  exact congrArg (fun B:M=>B i j) H

theorem right_div_equals_div(g:M)(P:ModeJet)(hg:g.IsSymm)(sym:∀a i j,P.D a i j=P.D a j i)(a:I):
    tensorDivRight g P a=tensorDiv g P a:=by
  unfold tensorDivRight tensorDiv
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro l _
  rw [inverse_symm g hg k l,sym l k a]

/-- TT point jet conditions in external normal coordinates. Their
physical meaning is literal vanishing of the external tensor trace,
its derivative, and the external divergence. The entry symmetry
is the actual derivative symmetry of the metric perturbation. -/
structure TTJet(g:M)(P:ModeJet):Prop where
  symmetricMetric:g.IsSymm
  symmetricD:∀a i j,P.D a i j=P.D a j i
  trace0:modeTrace g P=0
  traceD0:∀a,traceDerivative g P a=0
  divergence0:∀a,tensorDiv g P a=0

theorem actual_TT_product_rows {g s:M}(hg:g.det≠0)(hs:s.det≠0)(E S:DDMat I)(P:ModeJet)(tt:TTJet g P):
    (∀i j:I,modeRicci g s E S P (.inl i) (.inl j)=
      P.Y*linearRicci g P.H E P.F i j-angularLaplacian s P*P.H i j/2) ∧
    (∀i j:I,modeRicci g s E S P (.inr i) (.inr j)=0) ∧
    (∀i j:I,modeRicci g s E S P (.inl i) (.inr j)=0) ∧
    (∀i j:I,modeRicci g s E S P (.inr i) (.inl j)=0):=by
  refine ⟨external_mode_row hg hs E S P,?_,?_,?_⟩
  · intro i j;rw [internal_mode_row hg hs,tt.trace0,mul_zero,zero_div]
  · intro i j;rw [left_mixed_mode_row hg hs,tt.divergence0,tt.traceD0,sub_self,mul_zero,zero_div]
  · intro i j;rw [right_mixed_mode_row hg hs,
      right_div_equals_div g P tt.symmetricMetric tt.symmetricD,tt.divergence0,tt.traceD0,sub_self,mul_zero,zero_div]

#print axioms external_mode_row
#print axioms internal_mode_row
#print axioms actual_TT_product_rows
end AdS5CFT4.Gauge.IIBLinear.GL
