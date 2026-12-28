import AdS5CFT4.Localization.LensSU2Quaternion
/-! Homogeneous SU(2) subsector on the physical Lorentzian round
cylinder. The original right-invariant curvature and action were
independently verified in SUSY.PWMMConnection/Magnetic/Action/Equation.
We specialize that actual formula here to one fundamental matrix
connection, not a new guess for the one-dimensional potential.
Their cold-cache old Frame dependency is not rebuilt; the measured
2/R noncoordinate curvature coefficient is the explicit prior input. -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron
open Matrix Complex Quaternion
open AdS5CFT4.Localization.LensHolonomy (qMat qMat_one qMat_mul qMat_star qMat_unit)
open scoped Matrix Quaternion
abbrev M:=Matrix (Fin 2) (Fin 2) ℂ
def axisQ(i:Fin 3):ℍ[ℝ]:=if i=0 then ⟨0,1,0,0⟩ else if i=1 then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩
def J(i:Fin 3):M:=Complex.I • qMat (axisQ i)
def eps(i j k:Fin 3):ℝ:=(if (i,j,k)=(0,1,2)∨(i,j,k)=(1,2,0)∨(i,j,k)=(2,0,1) then 1 else
   if (i,j,k)=(0,2,1)∨(i,j,k)=(2,1,0)∨(i,j,k)=(1,0,2) then -1 else 0)
theorem generator_product(i j:Fin 3):
    J i*J j=(if i=j then 1 else 0)+Complex.I • ∑k:Fin 3,(eps i j k:ℂ) • J k:=by
  fin_cases i <;>fin_cases j <;>ext a b <;>fin_cases a <;>fin_cases b <;>
    apply Complex.ext <;>norm_num [J,axisQ,qMat,eps,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three,
      Matrix.one_apply,Complex.I_mul_I,smul_eq_mul] <;>ring
theorem hermitian(i:Fin 3):(J i)ᴴ=J i:=by
  fin_cases i <;>ext a b <;>fin_cases a <;>fin_cases b <;>
  apply Complex.ext <;>norm_num [J,axisQ,qMat,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Matrix.conjTranspose_apply,Complex.star_def,smul_eq_mul,Complex.I_mul_I]
theorem gen_trace(i:Fin 3):trace (J i)=0:=by
  fin_cases i <;>apply Complex.ext <;>norm_num [J,axisQ,qMat,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Matrix.trace,Fin.sum_univ_two,smul_eq_mul]
theorem gen_square(i:Fin 3):J i*J i=1:=by
  rw [generator_product];fin_cases i <;>norm_num [eps,Fin.sum_univ_three]
theorem gen_trace_pair(i j:Fin 3):(J i*J j).trace=if i=j then 2 else 0:=by
  rw [generator_product,Matrix.trace_add,Matrix.trace_smul]
  simp [Matrix.trace_sum,Matrix.trace_smul,gen_trace]
  split <;>simp
def X(R f:ℝ)(i:Fin 3):M:=((-f/R:ℝ):ℂ) • J i
def E(R v:ℝ)(i:Fin 3):M:=X R v i
def spatialF(R f:ℝ)(i j:Fin 3):M:=
  (∑k:Fin 3,(((2/R)*eps i j k:ℝ):ℂ) • X R f k)+
     (-Complex.I) • (X R f i*X R f j-X R f j*X R f i)
theorem actual_curvature(R f:ℝ)(hr:R≠0)(i j:Fin 3):
    spatialF R f i j=∑k:Fin 3,(((2*f*(f-1)/R^2)*eps i j k:ℝ):ℂ) • J k:=by
  have Z:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr
  unfold spatialF X
  rw [smul_mul_smul,smul_mul_smul,generator_product,generator_product]
  fin_cases i <;>fin_cases j <;>
  simp [eps,Fin.sum_univ_three,smul_smul,smul_sub,smul_add] <;>
  push_cast <;>field_simp [Z] <;>simp [Complex.I_mul_I] <;>module
def cyc1(i:Fin 3):Fin 3:=if i=0 then 1 else if i=1 then 2 else 0
def cyc2(i:Fin 3):Fin 3:=if i=0 then 2 else if i=1 then 0 else 1
def B(R f:ℝ)(i:Fin 3):M:=spatialF R f (cyc1 i) (cyc2 i)
theorem magnetic_read(R f:ℝ)(hr:R≠0)(i:Fin 3):
    B R f i=((2*f*(f-1)/R^2:ℝ):ℂ) • J i:=by
  rw [B,actual_curvature R f hr]
  fin_cases i <;>norm_num [cyc1,cyc2,eps,Fin.sum_univ_three,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow] <;>
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)] <;>push_cast <;>rfl
theorem actual_time_jet {f:ℝ→ℝ}{t v:ℝ}(hf:HasDerivAt f v t)(R:ℝ)(i:Fin 3)(a b:Fin 2):
    HasDerivAt (fun t=>X R (f t) i a b) (E R v i a b) t:=by
  unfold X E
  apply ((((hf.neg.div_const R).ofReal_comp).mul_const (J i a b))).congr_deriv
  simp [X,smul_eq_mul]
theorem pure_gauge_scalars(R:ℝ)(hr:R≠0)(i j:Fin 3):
    spatialF R 0 i j=0∧spatialF R 1 i j=0:=by
  rw [actual_curvature R 0 hr,actual_curvature R 1 hr]
  simp
#print axioms generator_product
#print axioms actual_curvature
#print axioms actual_time_jet
#print axioms pure_gauge_scalars
end AdS5CFT4.Gauge.CylinderSphaleron
