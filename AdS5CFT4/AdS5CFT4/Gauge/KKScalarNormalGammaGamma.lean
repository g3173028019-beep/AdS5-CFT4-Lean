import AdS5CFT4.Gauge.KKScalarNormalMetric
/-! Direct original Einstein ΓΓ contraction for a block metric
varying only along one spacelike normal coordinate, in arbitrary
slice dimension. This is the same first-derivative EH representative
as the earlier true graviton action, up to the normal boundary
divergence. The lapse derivative cancels from the full contraction. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators Matrix
set_option backward.isDefEq.respectTransparency false
variable {κ:Type*}[Fintype κ][DecidableEq κ]
def normalTable(a ad:ℝ)(Hd W:SMat κ)(k i j:NIdx κ):ℝ:=
    match k,i,j with
    | .inl _,.inl _,.inl _=>ad/(2*a)
    | .inl _,.inr μ,.inr ν=> -Hd μ ν/(2*a)
    | .inr μ,.inl _,.inr ν=>W μ ν/2
    | .inr μ,.inr ν,.inl _=>W μ ν/2
    | _,_,_=>0

def normalRow(G:NIdx κ→NIdx κ→NIdx κ→ℝ)(i j:NIdx κ):ℝ:=
    ∑k:NIdx κ,∑l:NIdx κ,(G k i l*G l j k-G k i j*G l k l)

theorem normal_trace_sum(W:SMat κ):(∑i:κ,W i i)=W.trace:=rfl
theorem normal_square_sum(W:SMat κ):
    (∑i:κ,∑j:κ,W i j*W j i)=(W*W).trace:=rfl

theorem actual_normal_row_rr(a ad:ℝ)(Hd W:SMat κ):
    normalRow (normalTable a ad Hd W) nr nr=
      (W*W).trace/4-ad/(4*a)*W.trace:=by
  unfold normalRow nr normalTable
  simp only [Fintype.sum_sum_type,Fin.sum_univ_one,mul_zero,zero_mul,sub_zero,zero_sub,
    Finset.sum_const_zero,add_zero,zero_add]
  simp_rw [div_mul_div_comm,Finset.sum_sub_distrib,Finset.sum_div,←Finset.mul_sum]
  rw [normal_trace_sum,normal_square_sum]
  ring

theorem actual_normal_row_tan(a ad:ℝ)(Hd W:SMat κ)(i j:κ):
    normalRow (normalTable a ad Hd W) (.inr i) (.inr j)=
      -(∑k:κ,(Hd i k*W k j+W k i*Hd j k))/(4*a)+
        Hd i j/(4*a)*(ad/a+W.trace):=by
  unfold normalRow normalTable
  simp only [Fintype.sum_sum_type,Fin.sum_univ_one,mul_zero,zero_mul,sub_zero,zero_sub,
    Finset.sum_const_zero,add_zero,zero_add]
  simp_rw [div_mul_div_comm,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul]
  rw [normal_trace_sum]
  by_cases h:a=0
  · simp [h]
  · field_simp [h] <;>ring

theorem actual_slice_linear_trace(H Hd:SMat κ)(hd:Hdᵀ=Hd):
    (∑i:κ,∑j:κ,H⁻¹ i j*Hd i j)=(H⁻¹*Hd).trace:=by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have E:=congrFun (congrFun hd i) j
  change Hd j i=Hd i j at E
  rw [E]

theorem actual_slice_pair_trace(H A:SMat κ)(hs:Hᵀ=H):
    (∑i:κ,∑j:κ,H⁻¹ i j*A i j)=(H⁻¹*A).trace:=by
  have E:(H⁻¹)ᵀ=H⁻¹:=by rw [Matrix.transpose_nonsing_inv,hs]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have J:=congrFun (congrFun E i) j
  change H⁻¹ j i=H⁻¹ i j at J
  rw [J]

theorem actual_slice_quadratic_trace(H Hd:SMat κ)(hs:Hᵀ=H):
    (∑i:κ,∑j:κ,H⁻¹ i j*(∑k:κ,Hd i k*(H⁻¹*Hd) k j))=
      ((H⁻¹*Hd)*(H⁻¹*Hd)).trace:=by
  change (∑i:κ,∑j:κ,H⁻¹ i j*(Hd*(H⁻¹*Hd)) i j)=_
  rw [actual_slice_pair_trace H _ hs,←Matrix.mul_assoc]

def normalGG(a ad:ℝ)(H Hd:SMat κ):ℝ:=
    ∑i:NIdx κ,∑j:NIdx κ,(normalBlock a H)⁻¹ i j*normalRow (normalConnection a ad H Hd) i j

theorem actual_normal_GG {a:ℝ}(ha:a≠0)(ad:ℝ)(H Hd:SMat κ)(hH:H.det≠0)(hs:Hᵀ=H)(hd:Hdᵀ=Hd):
    normalGG a ad H Hd=(((H⁻¹*Hd).trace)^2-((H⁻¹*Hd)*(H⁻¹*Hd)).trace)/(4*a):=by
  have E:normalConnection a ad H Hd =normalTable a ad Hd (H⁻¹*Hd):=by
    funext k i j
    exact actual_normal_christoffel ha ad H Hd hH hd k i j
  unfold normalGG
  rw [E,actual_normal_block_inverse ha H hH]
  simp [Fintype.sum_sum_type,normalBlock,normalCell,Matrix.fromBlocks]
  rw [show Sum.inl (0:Fin 1)=nr from rfl,actual_normal_row_rr]
  simp_rw [actual_normal_row_tan]
  let W:=H⁻¹*Hd
  have Q:=actual_slice_quadratic_trace H Hd hs
  have Q':(∑i:κ,∑j:κ,H⁻¹ i j*(∑k:κ,W k i*Hd j k))=(W*W).trace:=by
    rw [←Q,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    have E':H⁻¹ j i=H⁻¹ i j:=by
      have Z: (H⁻¹)ᵀ=H⁻¹:=by rw [Matrix.transpose_nonsing_inv,hs]
      exact congrFun (congrFun Z i) j
    rw [E']
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  change _=(((W.trace)^2)-(W*W).trace)/(4*a)
  simp_rw [mul_add,mul_div_assoc,←mul_neg,Finset.sum_add_distrib,Finset.sum_div,Finset.sum_neg_distrib,
    Finset.mul_sum,←Finset.sum_mul]
  rw [Q,Q',actual_slice_linear_trace H Hd hd]
  field_simp [ha] <;>ring
#print axioms actual_normal_row_rr
#print axioms actual_normal_row_tan
#print axioms actual_normal_GG
end AdS5CFT4.Gauge.KKNonAbelian
