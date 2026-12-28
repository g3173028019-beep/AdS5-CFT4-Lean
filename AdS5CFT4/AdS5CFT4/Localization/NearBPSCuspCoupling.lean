import AdS5CFT4.Localization.NearBPSCuspSphere
/-! Actual DGRT scalar polarization along a varying longitude.
The proper sphere tangent is normalized before taking the cross
product with x. Its first epsilon variation at the unshifted line
recovers (43)-(45), including the crucial -tanh τ σ' term.
-/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.NearBPSCusp
def graphTangent(t ψ d:ℝ):Vec:=fun i↦timeTangent t ψ i+d*angleTangent t ψ i
theorem actual_graph(t:ℝ){ψ:ℝ→ℝ}{d:ℝ}(D:HasDerivAt ψ d t)(i:Fin 3):
    HasDerivAt (fun t↦point t (ψ t) i) (graphTangent t (ψ t) d i) t:=by
  fin_cases i
  · simpa [point,graphTangent,timeTangent,angleTangent] using k_jet t
  · have P:=(h_jet t).fun_mul D.cos
    simpa [point,graphTangent,timeTangent,angleTangent,mul_assoc,mul_comm,mul_left_comm,neg_mul,mul_neg] using P
  · have P:=(h_jet t).fun_mul D.sin
    simpa [point,graphTangent,timeTangent,angleTangent,mul_assoc,mul_comm,mul_left_comm] using P
lemma graph_speed(t ψ d:ℝ):
    dot (graphTangent t ψ d) (graphTangent t ψ d)=h t^2*(1+d^2):=by
  simp [graphTangent,dot,Fin.sum_univ_three,timeTangent,angleTangent]
  have A:=sphere_identity t
  have B:=Real.sin_sq_add_cos_sq ψ
  linear_combination h t^2*A+(h t^2*k t^2+h t^2*d^2)*B
lemma graph_cross(t ψ d:ℝ):
    cross (point t ψ) (graphTangent t ψ d)=
      fun i↦h t*(![h t*d,sin ψ-k t*cos ψ*d,-cos ψ-k t*sin ψ*d]:Vec) i:=by
  ext i
  fin_cases i <;> simp [cross,point,graphTangent,timeTangent,angleTangent]
  · linear_combination h t^2*d*Real.sin_sq_add_cos_sq ψ
  · linear_combination h t*sin ψ*sphere_identity t
  · linear_combination -h t*cos ψ*sphere_identity t
def scalarCoupling(t ψ d:ℝ):Vec:=fun i↦
  cross (point t ψ) (graphTangent t ψ d) i/
    sqrt (dot (graphTangent t ψ d) (graphTangent t ψ d))
theorem exact_coupling(t ψ d:ℝ):
    scalarCoupling t ψ d=fun i↦
      (![h t*d,sin ψ-k t*cos ψ*d,-cos ψ-k t*sin ψ*d]:Vec) i/sqrt (1+d^2):=by
  unfold scalarCoupling
  rw [graph_cross,graph_speed,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (h_pos t).le]
  ext i;dsimp only
  field_simp [(h_pos t).ne']
  <;> ring
def varied(t σ δ ε:ℝ):Vec:=scalarCoupling t (ε*σ) (ε*δ)
lemma base_coupling(t σ δ:ℝ):varied t σ δ 0=(![0,0,-1]:Vec):=by
  unfold varied
  rw [exact_coupling]
  ext i;fin_cases i <;> simp
theorem actual_scalar_variation(t σ δ:ℝ)(i:Fin 3):
    HasDerivAt (fun ε↦varied t σ δ ε i) ((![h t*δ,σ-k t*δ,0]:Vec) i) 0:=by
  have J:HasDerivAt (fun ε:ℝ↦ε*δ) δ 0:=by simpa using (hasDerivAt_id (0:ℝ)).mul_const δ
  have P:HasDerivAt (fun ε:ℝ↦ε*σ) σ 0:=by simpa using (hasDerivAt_id (0:ℝ)).mul_const σ
  have G:HasDerivAt (fun ε:ℝ↦sqrt (1+(ε*δ)^2)) 0 0:=by
    have D:HasDerivAt (fun ε:ℝ↦1+(ε*δ)^2) 0 0:=by simpa using (J.pow 2).const_add 1
    simpa using D.sqrt (by norm_num:1+(0*δ)^2≠0)
  have G0:sqrt (1+((0:ℝ)*δ)^2)≠0:=by simp
  simp_rw [varied,exact_coupling]
  fin_cases i
  · simpa using (J.const_mul (h t)).fun_div G G0
  · have S:=P.sin.fun_sub ((P.cos.const_mul (k t)).fun_mul J)
    simpa using S.fun_div G G0
  · have C:=P.cos.fun_neg.fun_sub ((P.sin.const_mul (k t)).fun_mul J)
    simpa using C.fun_div G G0
#print axioms actual_graph
#print axioms exact_coupling
#print axioms actual_scalar_variation
end AdS5CFT4.Localization.NearBPSCusp
