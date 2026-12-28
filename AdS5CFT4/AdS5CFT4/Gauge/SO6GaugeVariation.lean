import AdS5CFT4.Gauge.SO6MatrixFields
/-! Actual nonlinear gauge-potential variations on the five-dimensional
finite-color matrix action (parity-even terms). F is varied as its
original affine-plus-commutator curvature, not as an independent
two-form. The original scalar kinetic term produces the full
noncommuting adjoint current [T⁻¹,DT]. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear (EntryJet)

theorem addJet {A B:ℝ→Mat}{dA dB:Mat}{t:ℝ}
    (a:EntryJet A dA t)(b:EntryJet B dB t):
    EntryJet (fun y=>A y+B y) (dA+dB) t:=by
  intro i j;exact (a i j).fun_add (b i j)

theorem subJet {A B:ℝ→Mat}{dA dB:Mat}{t:ℝ}
    (a:EntryJet A dA t)(b:EntryJet B dB t):
    EntryJet (fun y=>A y-B y) (dA-dB) t:=by
  intro i j;exact (a i j).fun_sub (b i j)

theorem smulJet {A:ℝ→Mat}{dA:Mat}{t:ℝ}(g:ℝ)(a:EntryJet A dA t):
    EntryJet (fun y=>g•A y) (g•dA) t:=by
  intro i j;exact (a i j).const_mul g

theorem constantJet(A:Mat)(t:ℝ):EntryJet (fun _=>A) 0 t:=by
  intro i j;exact hasDerivAt_const _ _

theorem bracketJet {A B:ℝ→Mat}{dA dB:Mat}{t:ℝ}
    (a:EntryJet A dA t)(b:EntryJet B dB t):
    EntryJet (fun y=>bracket (A y) (B y))
      (bracket dA (B t)+bracket (A t) dB) t:=by
  have E:=subJet (productJet a b) (productJet b a)
  unfold bracket
  convert E using 1
  abel

def variedA(A B:Ix→Mat)(t:ℝ)(i:Ix):Mat:=A i+t•B i
def variedPart(dA dB:Ix→Ix→Mat)(t:ℝ)(i j:Ix):Mat:=dA i j+t•dB i j

theorem actual_curvature_variation(g:ℝ)(A B:Ix→Mat)(dA dB:Ix→Ix→Mat)(i j:Ix):
    EntryJet (fun t=>curvature g (variedA A B t) (variedPart dA dB t) i j)
      (cov g (A i) (B j) (dB i j)-cov g (A j) (B i) (dB j i)) 0:=by
  have E:=addJet (subJet (affineJet (dA i j) (dB i j) 0) (affineJet (dA j i) (dB j i) 0))
    (smulJet g (bracketJet (affineJet (A i) (B i) 0) (affineJet (A j) (B j) 0)))
  unfold variedA variedPart curvature cov
  convert E using 1
  simp [bracket]
  module

theorem actual_scalar_cov_variation(g:ℝ)(A B T dT:Mat):
    EntryJet (fun t:ℝ=>cov g (A+t•B) T dT) (g•bracket B T) 0:=by
  have J:=addJet (constantJet dT 0) (smulJet g (bracketJet (affineJet A B 0) (constantJet T 0)))
  unfold cov
  simpa [bracket] using J

/-- True scalar gauge coupling, not just its leading quadratic vertex. -/
theorem exact_scalar_current {T:Mat}(hn:T.det≠0)(P B:Mat):
    (bracket B T*T⁻¹*P*T⁻¹).trace= -(B*scalarCurrent T P).trace:=by
  have LT:=Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hn)
  have RT:=Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hn)
  unfold bracket scalarCurrent
  have E:(B*T-T*B)*T⁻¹*P*T⁻¹=
      B*(T*T⁻¹)*P*T⁻¹-T*(B*T⁻¹*P*T⁻¹):=by noncomm_ring
  rw [E,LT,mul_one,Matrix.trace_sub,Matrix.trace_mul_comm T (B*T⁻¹*P*T⁻¹)]
  have Q:B*T⁻¹*P*T⁻¹*T=B*T⁻¹*P:=by rw [Matrix.mul_assoc _ T⁻¹ T,RT,mul_one]
  rw [Q]
  unfold bracket
  rw [Matrix.mul_sub,Matrix.trace_sub]
  simp only [Matrix.mul_assoc]
  ring

theorem actual_scalar_connection_variation {T:Mat}(hn:T.det≠0)(g:ℝ)(A B dT:Mat):
    HasDerivAt (fun t:ℝ=>scalarDensity T (cov g (A+t•B) T dT))
      (g/2*(B*scalarCurrent T (cov g A T dT)).trace) 0:=by
  have H:=true_scalar_variation (constantJet T 0) (actual_scalar_cov_variation g A B T dT) hn
  apply H.congr_deriv
  simp only [zero_mul,Matrix.trace_zero,zero_div,zero_sub,zero_smul,add_zero,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  rw [exact_scalar_current hn]
  ring

theorem actual_gauge_connection_variation {T:Mat}(hn:T.det≠0)(g:ℝ)
    (A B:Ix→Mat)(dA dB:Ix→Ix→Mat)(i j:Ix):
    HasDerivAt (fun t=>gaugeDensity T (curvature g (variedA A B t) (variedPart dA dB t) i j))
      (((cov g (A i) (B j) (dB i j)-cov g (A j) (B i) (dB j i))*
        displacement T (curvature g A dA i j)).trace/4) 0:=by
  have H:=true_gauge_variation (constantJet T 0) (actual_curvature_variation g A B dA dB i j) hn
  apply H.congr_deriv
  have VA:variedA A B 0=A:=by funext i;simp [variedA]
  have VP:variedPart dA dB 0=dA:=by funext i j;simp [variedPart]
  rw [VA,VP]
  simp [displacement,Matrix.mul_assoc]

#print axioms actual_curvature_variation
#print axioms actual_scalar_connection_variation
#print axioms actual_gauge_connection_variation
end AdS5CFT4.Gauge.SO6
